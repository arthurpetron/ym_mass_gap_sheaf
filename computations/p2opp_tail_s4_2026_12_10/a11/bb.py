"""A11 item 1: branch-and-bound certificate of  p(x) = c|u_0(x)|^2 - sum_{k>=1}|u_k(x)|^2 - tail >= 0  on SU(2)^3
(link 0 contracted on the slice), i.e. h(x) <= c, with NO Gram matrix: exact local feature expansion + second-order Taylor
model with an absolute-coefficient remainder.  Boxes: products of gnomonic cubes (8 cells of S^3 per link).
Status of a CERTIFIED run: rigorous* (float64, no directed rounding; S=2 ex float model).  U(1)-true method.
usage: bb.py TAG C MAXBOX [SYM]   (SYM=1 uses q_a -> -q_a invariance if verified numerically on the fly)."""
import numpy as np, sys, os, json, time, heapq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common11 import *
tag, C, MAXBOX = sys.argv[1], float(sys.argv[2]), int(float(sys.argv[3])); SYM = len(sys.argv) > 4 and sys.argv[4] == '1'
Xt, tail = load(tag); m = Xt.shape[-1]
# monomials in delta in R^4, degree <= 2
MON = [()] + [(i,) for i in range(4)] + [(i, j) for i in range(4) for j in range(i, 4)]
n0 = np.array([sum(1 for v in mo if v == 0) for mo in MON]); nb = np.array([len(mo) for mo in MON]) - n0
def monvals(D):
    return np.stack([np.prod(D[:, list(mo)], 1) if mo else np.ones(len(D)) for mo in MON], 1)
rng = np.random.default_rng(5); DS = rng.normal(size=(60, 4)) * 0.5; MV = monvals(DS); MVp = np.linalg.pinv(MV)
e0 = np.array([1., 0, 0, 0])
def Cfit(c):
    """phi(c*(e0+delta)) = Cmat @ mon(delta); returns (14,15)."""
    P = FP.phis(qmul(c[None], e0[None] + DS)); Cm = (MVp @ P).T
    return Cm
r_ = Cfit(np.array([0.3, 0.5, -0.1, 0.8]) / np.linalg.norm([0.3, 0.5, -0.1, 0.8]))
chk = np.abs(FP.phis(qmul(np.array([0.3, 0.5, -0.1, 0.8])[None] / np.linalg.norm([0.3, 0.5, -0.1, 0.8]), e0[None] + DS[:5])) - (monvals(DS[:5]) @ r_.T)).max()
assert chk < 1e-12, chk
# index sets over the 15^3 monomial triples
J = np.array(np.meshgrid(range(15), range(15), range(15), indexing='ij')).reshape(3, -1).T
N0 = n0[J]; NB = nb[J]; tot0 = N0.sum(1); totb = NB.sum(1)
i_const = np.flatnonzero((tot0 == 0) & (totb == 0))[0]
lin = []   # (triple index, link a, coord i)
for a in range(3):
    for i in range(1, 4):
        t = [0, 0, 0]; t[a] = MON.index((i,)); lin.append(int(np.ravel_multi_index(t, (15, 15, 15))))
lin = np.array(lin)
quad = []  # (triple idx, p, q) with p<=q in 0..8 ; coefficient multiplies beta_p beta_q
for a in range(3):
    for b in range(a, 3):
        for i in range(1, 4):
            for j in range(1, 4):
                if a == b and j < i: continue
                t = [0, 0, 0]
                if a == b: t[a] = MON.index((i, j))
                else: t[a] = MON.index((i,)); t[b] = MON.index((j,))
                quad.append((int(np.ravel_multi_index(t, (15, 15, 15))), 3 * a + i - 1, 3 * b + j - 1))
qi = np.array([z[0] for z in quad]); qp = np.array([z[1] for z in quad]); qq = np.array([z[2] for z in quad])
used = np.zeros(len(J), bool); used[i_const] = True; used[lin] = True; used[qi] = True; irem = np.flatnonzero(~used)
CELLS = [(ax, sg) for ax in range(4) for sg in (1, -1)]
def cube_q(cell, y):
    ax, sg = cell; y = np.atleast_2d(y); q = np.insert(y, ax, sg, axis=1); return q / np.linalg.norm(q, axis=1, keepdims=True)
def link_geom(cell, lo, hi):
    mid = 0.5 * (lo + hi); qc = cube_q(cell, mid)[0]
    V = np.array(np.meshgrid(*[[lo[k], hi[k]] for k in range(3)], indexing='ij')).reshape(3, -1).T
    r = float(np.arccos(np.clip(cube_q(cell, V) @ qc, -1, 1)).max()) * (1 + 1e-12) + 1e-15
    vol = float(np.prod(hi - lo) / (1 + mid @ mid) ** 2)          # Haar density (1+|y|^2)^-2 at midpoint (progress only)
    return qc, r, vol
def bound(links):
    qs = [l[0] for l in links]; rs = np.array([l[1] for l in links]); s = np.sin(np.minimum(rs, np.pi / 2)); s = np.where(rs >= np.pi / 2, 1.0, s)
    Cs = [Cfit(q) for q in qs]
    Y = np.einsum('abck,ai->ibck', Xt, Cs[0], optimize=True); Y = np.einsum('ibck,bj->ijck', Y, Cs[1]); Y = np.einsum('ijck,cl->ijlk', Y, Cs[2]).reshape(-1, m)
    a = Y[i_const]; g = Y[lin]                                         # (9,m)
    W = np.prod([np.where(N0[:, k] > 0, (rs[k] ** 2 / 2) ** N0[:, k], 1.0) * s[k] ** NB[:, k] for k in range(3)], 0)
    rho = np.abs(Y[irem]).T @ W[irem]                                  # (m,)
    sl = np.repeat(s, 3)
    Lk = np.sqrt((np.abs(g.reshape(3, 3, m)) ** 2).sum(1)).T @ s       # (m,)
    Qc = Y[qi]                                                        # (nq,m)
    Qmax = np.abs(Qc).T @ (sl[qp] * sl[qq])
    err = 2 * np.abs(a) * rho + 2 * Lk * (Qmax + rho) + (Qmax + rho) ** 2
    wgt = -np.ones(m); wgt[0] = C
    p0 = C * abs(a[0]) ** 2 - np.sum(np.abs(a[1:]) ** 2) - tail
    G = 2 * np.real(np.conj(a) * g) @ wgt                              # (9,)
    H = np.einsum('k,pk,qk->pq', wgt, np.conj(g), g).real
    Hq = np.zeros((9, 9)); np.add.at(Hq, (qp, qq), 2 * np.real(np.conj(a)[None, :] * Qc) @ wgt)
    Hq = 0.5 * (Hq + Hq.T)                                            # beta^T Hq beta reproduces sum coef beta_p beta_q
    H = H + Hq
    lmin = np.linalg.eigvalsh(H)[0]
    Gn = np.sqrt((G.reshape(3, 3) ** 2).sum(1))
    LB = p0 - Gn @ s + min(0.0, lmin) * (s @ s) - C * err[0] - err[1:].sum()
    return LB, p0, C * abs(a[0]) ** 2
t0 = time.time(); stats = dict(tag=tag, c=C, sym=SYM, boxes=0, cert=0, cert_vol=0.0, fail=None, maxdepth=0, rmin_cert=9)
cells = CELLS[::2] if SYM else CELLS
if SYM:   # numeric check of the sign symmetry q_a -> -q_a
    qq_ = haar(np.random.default_rng(3), 200); h1 = hval(Xt, tail, qq_)[0]
    for a_ in range(3):
        q2 = qq_.copy(); q2[:, a_] *= -1; assert np.abs(hval(Xt, tail, q2)[0] - h1).max() < 1e-10
lo0, hi0 = -np.ones(3), np.ones(3)
stack = []
for c1 in cells:
    for c2 in cells:
        for c3 in cells:
            stack.append(((c1, lo0, hi0), (c2, lo0, hi0), (c3, lo0, hi0), 0))
totvol = (2 * np.pi ** 2 / (2 if SYM else 1)) ** 3
hist = {}
while stack and stats['boxes'] < MAXBOX:
    *L, dep = stack.pop(); geo = [link_geom(*l) for l in L]
    LB, p0, sc = bound(geo); stats['boxes'] += 1; stats['maxdepth'] = max(stats['maxdepth'], dep)
    if p0 < 0: stats['fail'] = dict(p0=p0, q=[g[0].tolist() for g in geo]); break
    if LB > 1e-12 * sc:
        stats['cert'] += 1; v = float(np.prod([g[2] for g in geo])); stats['cert_vol'] += v
        rmax = max(g[1] for g in geo); stats['rmin_cert'] = min(stats['rmin_cert'], rmax); hist[dep] = hist.get(dep, 0) + 1
        continue
    k = int(np.argmax([g[1] for g in geo])); cell, lo, hi = L[k]; d = int(np.argmax(hi - lo)); mid = 0.5 * (lo[d] + hi[d])
    hiA = hi.copy(); hiA[d] = mid; loB = lo.copy(); loB[d] = mid
    for lohi in ((lo, hiA), (loB, hi)):
        L2 = list(L); L2[k] = (cell, lohi[0], lohi[1]); stack.append((*L2, dep + 1))
    if stats['boxes'] % 2000 == 0:
        print(json.dumps(dict(boxes=stats['boxes'], cert=stats['cert'], frac=stats['cert_vol'] / totvol, stack=len(stack), secs=round(time.time() - t0))), flush=True)
stats['open'] = len(stack); stats['cert_frac_haar_approx'] = stats['cert_vol'] / totvol; stats['secs'] = time.time() - t0
stats['certified'] = bool(not stack and stats['fail'] is None); stats['depth_hist'] = hist; stats['res'] = res('bb')
stats['status'] = 'rigorous* (float64) if certified; else partial' 
print(json.dumps(stats, indent=1)); json.dump(stats, open('bb_%s_c%s_%d.json' % (tag, C, MAXBOX), 'w'), indent=1)
