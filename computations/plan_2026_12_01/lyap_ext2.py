"""PLAN 2026-12-01, test T-P2: exterior-power + common sub-eigenfunction (Lambda^2-Lyapunov) bound for P2opp.
NUMERIC, U(1)-true (group-blind method).  Model: ladder_wt p2opp_net (PW s<=2 per link, 38416 states).
Per step S_th = K^1/2 M_th K^1/2 (PSD).  For any trajectory (th_u, Sigma-rotations g_u) and h >= 0 invariant under the
collective rotations:  ||Lambda^2 P|| <= prod lam0 lam1(th_u),  P h >= prod mu_h(th_u) h  with  mu_h(th) = inf_x (S_th h)(x)/h(x).
Hence the per-step covariance rate is >= r(th) := log(lam0/lam1) - 2 log(lam0/mu_h), inf over th.
mu_h is estimated by a SAMPLED min (an upper estimate of the inf), so r below is OPTIMISTIC; truncation s<=2 also uncertain."""
import numpy as np, sys, os, time
L = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base'
sys.path[:0] = [os.path.join(L, 'p2opp'), L, os.path.join(L, 'traj')]
from p2opp_net import *
from dmat import phi
from scipy.sparse.linalg import LinearOperator, eigsh
P = P2(2); d = P.d; n = d ** 4; S = 2
def q2m(q): a, b, c, dd = q; return np.array([[a + 1j * b, -c + 1j * dd], [c + 1j * dd, a - 1j * b]])
def Phi4(pt):
    v = phi(S, q2m(pt[0]))
    for k in range(1, 4): v = np.kron(v, phi(S, q2m(pt[k])))
    return v
rng = np.random.default_rng(7)
def unitq(m): q = rng.normal(size=(m, 4)); return q / np.linalg.norm(q, axis=1)[:, None]
e = np.array([1., 0, 0, 0])
pts = [np.tile(e, (4, 1))]
for _ in range(150): g = unitq(1)[0]; pts.append(np.tile(g, (4, 1)))          # collective translations of identity
for _ in range(150): z = unitq(4); pts.append(z * (rng.integers(0, 2, 4) * 2 - 1)[:, None])
for _ in range(150):                                                           # near-flat configurations
    z = np.tile(unitq(1)[0], (4, 1)) + 0.3 * rng.normal(size=(4, 4)); pts.append(z / np.linalg.norm(z, axis=1)[:, None])
while len(pts) < 1500: pts.append(unitq(4))
def evalf(v):
    out = []
    for i in range(0, len(pts), 100):
        PX = np.array([Phi4(x) for x in pts[i:i + 100]]); out.append(PX @ v)
    return np.concatenate(out)
def top2(t0, t1):
    P.setM(t0, t1); cplx = not (t0 in (0, np.pi) and t1 in (0, np.pi)); dt = complex if cplx else float
    op = LinearOperator((n, n), matvec=lambda v: P.Sop(v.reshape((d,) * 4)).ravel().astype(dt), dtype=dt)
    ev, V = eigsh(op, k=3, which='LA', tol=1e-9); o = np.argsort(-ev); return ev[o], V[:, o]
def Sapply(t0, t1, v): P.setM(t0, t1); return P.Sop(v.reshape((d,) * 4).astype(complex)).ravel()
t00 = time.time()
cands = {}
for nm, th in [('h=Perron(0,0)', (0, 0)), ('h=Perron(0,pi)', (0, np.pi))]:
    ev, V = top2(*th); v = V[:, 0]; fv = evalf(v)
    ph = fv[np.argmax(np.abs(fv))]; v = v * (abs(ph) / ph); fv = fv * (abs(ph) / ph)
    print(f'{nm}: lam0={ev[0]:.6f}; h pointwise: min {fv.real.min():.4e} max {fv.real.max():.4e} |imag| {np.abs(fv.imag).max():.1e}', flush=True)
    cands[nm] = v
v1, v2 = cands['h=Perron(0,0)'], cands['h=Perron(0,pi)']
cands['h=mean'] = v1 / np.linalg.norm(v1) + v2 / np.linalg.norm(v2)
Hv = {k: (v, evalf(v).real) for k, v in cands.items()}
grid = [(a * np.pi / 4, b * np.pi / 4) for a in range(5) for b in range(a, 5)]
print('theta grid (t0<=t1 by symmetry is NOT assumed exact; listed points only)', flush=True)
worst = {k: 9 for k in cands}
for (t0, t1) in grid:
    ev, _ = top2(t0, t1); gap = np.log(ev[0] / ev[1]); line = f'({t0/np.pi:.2f}pi,{t1/np.pi:.2f}pi) gap {gap:.4f}'
    for k, (v, hv) in Hv.items():
        if hv.min() <= 0: line += f' | {k}: h not positive'; continue
        sh = evalf(Sapply(t0, t1, v)).real; mu = (sh / hv).min(); r = gap - 2 * np.log(ev[0] / mu)
        worst[k] = min(worst[k], r); line += f' | {k}: lam0/mu {ev[0]/mu:.3f} r {r:+.4f}'
    print(line, flush=True)
print('inf_theta r (optimistic: sampled mu, s<=2):', {k: round(v, 4) for k, v in worst.items()}, ' need >= 0.0107', flush=True)
res('end')
