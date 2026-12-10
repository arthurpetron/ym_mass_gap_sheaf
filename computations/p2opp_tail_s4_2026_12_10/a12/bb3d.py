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
# --- A11 v2 enclosure: exponential coordinates x_a = c_a exp(t_a), exact 2nd-order Taylor (delta0 = -|t_a|^2/2 + O(t^4)
# cancels exactly at 2nd order), remainder by GLOBAL spin-graded third-derivative bound (unitary invariance):
#   || d^n/dtau^n u_S || <= M_n(S) = sum_blk ||X_S^blk||_F prod_a (s_a+1) * sigma_blk^n,  sigma_blk = sqrt(sum s_a^2), |v| = 1.
SP = np.array([0] + [1] * 4 + [2] * 9)
def Mconst(Xs):
    out = np.zeros(4)
    for s1 in range(3):
        for s2 in range(3):
            for s3 in range(3):
                B = Xs[np.ix_(SP == s1, SP == s2, SP == s3)]; nf = np.sqrt(np.sum(np.abs(B) ** 2)) * (s1 + 1) * (s2 + 1) * (s3 + 1)
                sg = np.sqrt(s1 * s1 + s2 * s2 + s3 * s3); out += nf * sg ** np.arange(4)
    return out          # [M0 (global sup bound), M1, M2, M3]
M0c = Mconst(Xt[..., :1]); M1c = Mconst(Xt[..., 1:])
i_d0 = []
for a in range(3):
    t = [0, 0, 0]; t[a] = MON.index((0,)); i_d0.append(int(np.ravel_multi_index(t, (15, 15, 15))))
i_d0 = np.array(i_d0)
# v3: LOCAL remainder.  delta = (cos|t|-1, sin|t| t^) = (-|t|^2/2, t) + (O(r^4/24), O(r^3/6)); each per-link monomial factor is split into
# exact homogeneous parts of degree 0,1,2 in t plus a rest; the remainder of u_k is sum_j |Y_jk| * (bound of all degree>=3 / rest products).
def mon_b(r):
    b = np.zeros((15, 4))                       # columns: deg0, deg1, deg2, rest
    for jj, mo in enumerate(MON):
        z0 = sum(1 for v in mo if v == 0); zb = len(mo) - z0
        if len(mo) == 0: b[jj, 0] = 1
        elif mo == (0,): b[jj, 2] = r * r / 2; b[jj, 3] = r ** 4 / 24
        elif z0 == 0 and zb == 1: b[jj, 1] = r; b[jj, 3] = r ** 3 / 6
        elif z0 == 2: b[jj, 3] = r ** 4 / 4
        elif z0 == 1: b[jj, 3] = r ** 3 / 2 * (1 + r * r / 6)
        else: b[jj, 2] = r * r; b[jj, 3] = r ** 4 / 3 + r ** 6 / 36
    return b
DEG = np.array([0, 1, 2, 99])
LOWMASK = (DEG[:, None, None] + DEG[None, :, None] + DEG[None, None, :]) <= 2
def rem_weights(rs):
    bs = [mon_b(r) for r in rs]
    full = np.einsum('ip,jq,kr->ijkpqr', *bs)
    tot = full.sum((3, 4, 5)); low = (full * LOWMASK).sum((3, 4, 5))
    return (tot - low).reshape(-1)
LLIP = float(os.environ['LLIP']) if os.environ.get('LLIP') else None
def bound(links):
    """v4 RATIO Taylor model: v = u_{>=1}/u_0, exact 2-jet of v at the centre, quotient remainder N/u0min with
    N = R_u - R_0 T2v - (l0 qv + q0 lv + q0 qv); vector (l2 over modes) norms.  Returns (margin_upper = c - h_upper, c - h0, 1)."""
    qs = [l[0] for l in links]; rs = np.array([l[1] for l in links]); r2 = float(rs @ rs)
    Cs = [Cfit(q) for q in qs]
    Y = np.einsum('abck,ai->ibck', Xt, Cs[0], optimize=True); Y = np.einsum('ibck,bj->ijck', Y, Cs[1]); Y = np.einsum('ijck,cl->ijlk', Y, Cs[2]).reshape(-1, m)
    a = Y[i_const]; g = Y[lin]; Qc = Y[qi]; d0 = Y[i_d0]
    Qk = np.zeros((9, 9, m), complex); np.add.at(Qk, (qp, qq), Qc); Qk = 0.5 * (Qk + np.transpose(Qk, (1, 0, 2)))
    for A in range(3):
        for i in range(3): Qk[3 * A + i, 3 * A + i] += -0.5 * d0[A]
    rho_k = np.abs(Y).T @ rem_weights(rs)
    a0 = a[0]; g0 = g[:, 0]; Q0 = Qk[:, :, 0]
    l0 = np.sqrt((np.abs(g0.reshape(3, 3)) ** 2).sum(1)) @ rs; q0 = np.linalg.norm(Q0, 2) * r2
    u0min = abs(a0) - l0 - q0 - rho_k[0]
    if LLIP is not None: u0min = max(u0min, abs(a0) * np.exp(-LLIP * rs.sum()))
    if u0min <= 0: return -1.0, 0.0, 1.0
    ph = a0 / abs(a0)                                   # u0 real>0 up to phase; work with u/ph
    a1 = a[1:] / ph; g1 = g[:, 1:] / ph; Q1 = Qk[:, :, 1:] / ph; a0r = abs(a0); g0r = (g0 / ph); Q0r = Q0 / ph
    v0 = a1 / a0r
    gv = (g1 - g0r[:, None] * v0[None, :]) / a0r
    S = 0.5 * (g0r[:, None, None] * gv[None, :, :] + g0r[None, :, None] * gv[:, None, :])
    Qv = (Q1 - Q0r[:, :, None] * v0[None, None, :] - S) / a0r
    nv0 = np.linalg.norm(v0)
    lv = sum(np.linalg.norm(gv[3 * A:3 * A + 3], 2) * rs[A] for A in range(3))
    qv = np.sqrt(np.sum([np.linalg.norm(Qv[:, :, k], 2) ** 2 for k in range(m - 1)])) * r2
    N = np.linalg.norm(rho_k[1:]) + rho_k[0] * (nv0 + lv + qv) + l0 * qv + q0 * (lv + qv) + 0 * abs(np.imag(g0r)).sum()
    Rv = N / u0min
    h0 = nv0 ** 2 + tail / a0r ** 2
    Gh = 2 * np.real(np.conj(v0)[None, :] * gv).sum(1)
    H2 = np.real(np.conj(gv) @ gv.T) + 2 * np.real(np.einsum('k,pqk->pq', np.conj(v0), Qv))
    lmax = np.linalg.eigvalsh(0.5 * (H2 + H2.T))[-1]; Gn = np.sqrt((Gh.reshape(3, 3) ** 2).sum(1))
    hup = (nv0 ** 2 + Gn @ rs + max(0.0, lmax) * r2 + 2 * lv * qv + qv ** 2 + 2 * (nv0 + lv + qv) * Rv + Rv ** 2 + tail / u0min ** 2)
    global DBG; DBG=dict(h0=h0, first=float(Gn@rs), quad=float(max(0,lmax)*r2), lq=float(2*lv*qv+qv**2), Rterm=float(2*(nv0+lv+qv)*Rv+Rv**2), Rv=float(Rv), N=float(N), rho_u=float(np.linalg.norm(rho_k[1:])), rho0=float(rho_k[0]), u0min=float(u0min), a0=float(abs(a0)), lv=float(lv), qv=float(qv), l0=float(l0), q0=float(q0))
    return C - hup, C - h0, 1.0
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
print(json.dumps(stats, indent=1)); json.dump(stats, open('bb3_%s_c%s_%d.json' % (tag, C, MAXBOX), 'w'), indent=1)
