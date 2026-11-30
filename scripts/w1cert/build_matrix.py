"""Build M~[sigma,tau] = sum_{X_p<=t0} prod_p c_{X_p} <sigma|prod_p chi_{X_p/2}(U_p)|tau> on the
spin-network set L = {c(sigma) <= C} of the cube graph, with a rigorous floating-point error bound
per entry (a-priori gamma_n bounds on every summation, abs-value networks carried alongside).
c_X = (X+1) w^{X(X+2)}, w = 779/1000 (heat-kernel character coefficients)."""
import sys, time, itertools, numpy as np, resource, os
from fractions import Fraction as Fr
import cube
from cube import *
u = 2.0 ** -53
C = int(sys.argv[1]); t0 = int(sys.argv[2]); out = sys.argv[3]
w = Fr(779, 1000)
cX = [float((X + 1) * w ** (X * (X + 2))) for X in range(t0 + 1)]  # rel err <= u each
nets = networks(C); n = len(nets)
print("C", C, "t0", t0, "n", n, flush=True)

vcache = {}
def vert2(v, As, Bs, X, Ks):
    key = (v, As, Bs, tuple(X[p] for p, _, _ in faces_at[v]), Ks)
    r = vcache.get(key)
    if r is not None: return r
    ab = ab_part(v, As, Bs, Ks); xp = x_part(v, X, Ks)
    val = float(np.sum(ab * xp))
    # abs-sum of all elementary terms: same contractions with |tensors|
    es = inc[v]
    Ls = [np.abs(Lten(As[i], Bs[i], Ks[i])) for i in range(3)]
    aba = np.einsum('abc,def,adx,bey,cfz->xyz', np.abs(iota(v, As)), np.abs(iota(v, Bs)), *Ls, optimize=True)
    fl = {p: 'pqr'[i] for i, (p, e1, e2) in enumerate(faces_at[v])}
    subs, ops = [], []
    for i, e in enumerate(es):
        p, q = edge_faces[e]
        ops.append(np.abs(Rten(e, X[p], X[q], Ks[i]))); subs.append(fl[p] + fl[q] + 'xyz'[i])
    xa = np.einsum(','.join(subs) + '->xyz', *ops)
    vabs = float(np.sum(aba * xa))
    nterms = np.prod([As[i] + 1 for i in range(3)]) * np.prod([Bs[i] + 1 for i in range(3)]) \
        * np.prod([X[p] + 1 for p, _, _ in faces_at[v]]) * np.prod([k + 1 for k in Ks])
    # each elementary term: product of <= 14 floats with rel err <= 2u (CG from exact sqrt) -> 40u;
    # summation of nterms terms in any order -> nterms*u.  gamma inflated x2.
    err = 2.0 * (nterms + 40) * u * vabs
    r = (val, abs(val) + err)
    vcache[key] = r
    return r

sub = cube._sub
def melem2(sig, tau, X):
    kr = []
    for e in range(12):
        p, q = edge_faces[e]
        r = krange(sig[e], tau[e], X[p], X[q])
        if not r: return 0.0, 0.0
        kr.append(r)
    T, Ta, Tb = [], [], []
    nk = 1
    for v in range(8):
        es = inc[v]; As = tuple(sig[e] for e in es); Bs = tuple(tau[e] for e in es)
        sh = tuple(len(kr[e]) for e in es)
        t = np.zeros(sh); ta = np.zeros(sh); tb = np.zeros(sh)
        for idx in itertools.product(*[range(s) for s in sh]):
            Ks = tuple(kr[es[i]][idx[i]] for i in range(3))
            val, up = vert2(v, As, Bs, X, Ks)
            t[idx] = val; ta[idx] = abs(val); tb[idx] = up
        T.append(t); Ta.append(ta); Tb.append(tb)
    for e in range(12): nk *= len(kr[e])
    val = float(np.einsum(sub, *T, optimize='greedy'))
    P = float(np.einsum(sub, *Ta, optimize='greedy'))
    U = float(np.einsum(sub, *Tb, optimize='greedy'))
    # |fl(sum prod v_fl) - sum prod v| <= (U - P) + gamma_{8 nk} * U  (products of 8 factors, nk terms)
    err = (U - P) + 2.0 * (8 * nk + 16) * u * U
    return val, err

chk = {}
for e in range(12): chk.setdefault(max(edge_faces[e]), []).append(e)
def xassign(sig, tau):
    outl = []; X = [0] * 6
    def rec(p):
        if p == 6: outl.append(tuple(X)); return
        for x in range(t0 + 1):
            X[p] = x
            if all(krange(sig[e], tau[e], X[edge_faces[e][0]], X[edge_faces[e][1]]) for e in chk.get(p, [])): rec(p + 1)
    rec(0); return outl

Nn = [np.sqrt(np.prod([s + 1 for s in sg])) for sg in nets]  # rel err <= 14u
M = np.zeros((n, n)); Er = np.zeros((n, n))
start = 0
if os.path.exists(out + '.partial.npz'):
    z = np.load(out + '.partial.npz'); M = z['M']; Er = z['Er']; start = int(z['row'])
    print("resume from row", start, flush=True)
t1 = time.time()
for i in range(start, n):
    for j in range(i, n):
        s, t = nets[i], nets[j]
        tot = 0.0; totabs = 0.0; terr = 0.0; nx = 0
        for X in xassign(s, t):
            cw = 1.0
            for p in range(6): cw *= cX[X[p]]
            val, err = melem2(s, t, X)
            if val == 0.0 and err == 0.0: continue
            tot += cw * val; totabs += cw * abs(val); terr += cw * err; nx += 1
        N = Nn[i] * Nn[j]
        m = N * tot
        # c-weights (6 factors, rel 7u), X-sum of nx terms, N (29u): gamma bound on |N|*(totabs) plus propagated err
        e = N * terr * (1 + 1e-12) + 2.0 * (nx + 60) * u * N * totabs + 4 * u * abs(m)
        M[i, j] = M[j, i] = m; Er[i, j] = Er[j, i] = e * (1 + 1e-9) + 1e-300
    if i % 10 == 0 or i == n - 1:
        np.savez(out + '.partial.npz', M=M, Er=Er, row=i + 1)
        print("row %d/%d  t=%.0fs  cache=%d  rss=%dMiB" % (i + 1, n, time.time() - t1, len(vcache),
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024), flush=True)
np.savez(out, M=M, Er=Er, nets=np.array(nets), C=C, t0=t0)
print("done", time.time() - t1, flush=True)
