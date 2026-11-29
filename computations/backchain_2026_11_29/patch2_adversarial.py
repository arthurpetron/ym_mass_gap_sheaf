"""W3: adversarial search for the 2-link patch gap 1 - rho_max(U1,U2 | eta) (route G, step H3).
Two links sharing one plaquette p0; after a gauge change the fibre law is
   p(u1,u2) ∝ a(u1) b(u2) f(Re(u1 u2)),  a(u) = prod_{k<m1} f(Re(u S_k)),  b(u) = prod_{k<m2} f(Re(u T_k)),
f = SU(2) heat kernel at w = 0.779 (as a function of x = tr/2), S_k, T_k in SU(2) arbitrary (the outside
staples; m1, m2 <= 5 other plaquettes per link, fewer at free faces).  The patch generator (I-E1)+(I-E2) has
gap 1 - rho_max (two-projection identity).  rho_max = 2nd singular value of D_r^{-1/2} pi D_c^{-1/2} for the
discretised law pi_ij ∝ a_i F_ij b_j on Haar point sets; F is replaced by a randomised rank-R factorisation.
Search: random starts + structured starts + hill climbing on the staples.  Best configurations are re-checked
with an independent IMPORTANCE-RESAMPLED quadrature (points drawn ∝ a resp. b from a 2e5 Haar pool) and an
exact dense SVD.  HEURISTIC (finite search): the minimum found is an UPPER bound on inf_eta gap.
Rigorous comparison (PROVED in the audit): gap >= r = f_min/f_max = 1.921e-3 for every eta (Doeblin).
Usage: python3 -P patch2_adversarial.py"""
import time, resource, math
import numpy as np
rng = np.random.default_rng(2029)
w = 0.779; CS = [(s+1)*w**(s*(s+2)) for s in range(24)]
XG = np.linspace(-1, 1, 16385); U0 = np.ones_like(XG); U1 = 2*XG; tot = CS[0]*U0 + CS[1]*U1
for s in range(2, 24): U0, U1 = U1, 2*XG*U1 - U0; tot = tot + CS[s]*U1
LF = np.log(tot)
def logf(x): return np.interp(x, XG, LF)
r_ratio = math.exp(LF.min() - LF.max())
def haar(n):
    x = rng.normal(size=(n, 4)); return x/np.linalg.norm(x, axis=1, keepdims=True)
CONJ = np.array([1., -1., -1., -1.])
def re_prod(X, S): return X @ (S*CONJ).T          # Re(x s) = x . conj(s)
def lowrank(X, Y, R=160):
    G = np.exp(logf(re_prod(X, Y)))                # N x N kernel F_ij = f(Re(x_i y_j))
    Om = rng.normal(size=(G.shape[1], R)); Qm, _ = np.linalg.qr(G @ Om); Bm = Qm.T @ G
    return G, Qm, Bm
def rho_lr(la, lb, Qm, Bm):
    a = np.exp(la - la.max()); b = np.exp(lb - lb.max())
    r = a*(Qm @ (Bm @ b)); c = b*(Bm.T @ (Qm.T @ a))
    X1 = (a/np.sqrt(r))[:, None]*Qm; Y1 = (b/np.sqrt(c))[:, None]*Bm.T
    _, R1 = np.linalg.qr(X1); _, R2 = np.linalg.qr(Y1)
    s = np.linalg.svd(R1 @ R2.T, compute_uv=False); return s[1]/s[0]
def rho_dense(pi):
    r = pi.sum(1); c = pi.sum(0)
    s = np.linalg.svd(pi/np.sqrt(np.outer(r, c)), compute_uv=False); return s[1]/s[0]
def la_of(X, S): return logf(re_prod(X, S)).sum(1) if len(S) else np.zeros(len(X))
N = 1500
X = haar(N); Y = haar(N); G, Qm, Bm = lowrank(X, Y)
def gap(S, T): return 1 - rho_lr(la_of(X, S), la_of(Y, T), Qm, Bm)
def small_rot(n, eps):
    v = rng.normal(size=(n, 3))*eps; t = np.linalg.norm(v, axis=1, keepdims=True)
    return np.concatenate([np.cos(t), np.sin(t)*v/np.maximum(t, 1e-300)], 1)
def qmul(a, b):
    a0, a1, a2, a3 = a.T; b0, b1, b2, b3 = b.T
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
                     a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], 1)
def climb(S, T, iters=250):
    g = gap(S, T); eps = 0.6
    for it in range(iters):
        S2 = qmul(small_rot(len(S), eps), S) if len(S) else S
        T2 = qmul(small_rot(len(T), eps), T) if len(T) else T
        g2 = gap(S2, T2)
        if g2 < g: S, T, g = S2, T2, g2
        elif it % 25 == 24: eps *= 0.7
    return S, T, g
t0 = time.process_time()
one = np.array([[1., 0, 0, 0]])
print(f"# w={w} r=fmin/fmax={r_ratio:.6g}  proved all-eta bounds: gap >= r^2={r_ratio**2:.3g} (density ratio), gap >= r={r_ratio:.4g} (Doeblin)")
print(f"# flat (no outside plaquettes): gap={gap(np.zeros((0,4)), np.zeros((0,4))):.4f}  [exact 1-w^3={1-w**3:.4f}]")
results = []
for m1, m2 in [(5, 5), (3, 3), (2, 2), (1, 1), (5, 0), (2, 5)]:
    cands = []
    cands.append(("all staples = 1", np.repeat(one, m1, 0), np.repeat(one, m2, 0)))
    cands.append(("aligned S=g, T=g^-1", np.repeat(one, m1, 0), np.repeat(one*CONJ, m2, 0)))
    for k in range(6): cands.append((f"random#{k}", haar(m1), haar(m2)))
    for name, S, T in cands:
        S, T, g = climb(S, T)
        results.append((g, m1, m2, name, S, T))
        print(f"m1={m1} m2={m2} start={name:22s} -> gap(min found)={g:.5f}")
results.sort(key=lambda z: z[0])
print("# verification of the 4 best (independent resampled quadrature, dense SVD, N=3000):")
pool = haar(200000)
for g, m1, m2, name, S, T in results[:4]:
    vals = []
    for rep in range(2):
        la = la_of(pool, S); lb = la_of(pool, T)
        pa = np.exp(la - la.max()); pa /= pa.sum(); pb = np.exp(lb - lb.max()); pb /= pb.sum()
        Xi = pool[rng.choice(len(pool), 3000, p=pa)]; Yi = pool[rng.choice(len(pool), 3000, p=pb)]
        vals.append(1 - rho_dense(np.exp(logf(re_prod(Xi, Yi)))))
    # structure: angles between staples
    cosS = np.round(np.abs(S @ S.T), 2) if len(S) else []
    xs = [float(np.max(re_prod(pool, s[None])[:, 0])) for s in S[:1]]
    ess_a = 1/np.sum(pa**2)
    print(f"  m1={m1} m2={m2} start={name}: search {g:.5f}; verified {vals[0]:.5f}, {vals[1]:.5f}; ESS(a)={ess_a:.0f}")
    print(f"     |S_i.S_j| = {cosS.tolist() if len(S) else '-'}")
    print(f"     |T_i.T_j| = {np.round(np.abs(T @ T.T), 2).tolist() if len(T) else '-'}")
ru = resource.getrusage(resource.RUSAGE_SELF)
print(f"# cpu {time.process_time()-t0:.1f}s maxrss {ru.ru_maxrss/1024:.1f} MiB")
