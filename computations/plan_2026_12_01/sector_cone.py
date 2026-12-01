"""PLAN 2026-12-01, test T-P2d: sector-adapted (anisotropic) quadratic cone for P2opp, single step.  NUMERIC, U(1)-true method.
Cone C = {t e + w_s + w_n : ||w_s|| <= ks t, ||w_n|| <= kn t}, e = Perron(0,0) (collective singlet), w_s in the collective-singlet
sector minus e, w_n in the non-singlet sectors.  Sectors and e are invariant under the Sigma-rotations (steering).
For S = S_th:  e-comp >= c0 - bs ks - bn kn =: D;  s-comp <= bs + Nss ks + Nsn kn;  n-comp <= bn + Nns ks + Nnn kn,
Nab = ||P_a S P_b||.  tau = max(s-comp/(ks D), n-comp/(kn D)); Hilbert diameter of tau*ball in a symmetric norm cone gives
contraction tau per step (Birkhoff for general cones).  Rate = -log tau, inf over th, optimised over (ks, kn)."""
import numpy as np, sys, os, time
L = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base'
sys.path[:0] = [os.path.join(L, 'p2opp'), L]
from p2opp_net import *
from scipy.sparse.linalg import LinearOperator, eigsh, svds
P = P2(2); d = P.d; n = d ** 4; sh = (d,) * 4
def Sv(th, v): P.setM(*th); return P.Sop(v.reshape(sh).astype(complex)).ravel()
def sing(v): return P.singlet_proj(P.singlet_proj(v.reshape(sh), 'R'), 'L').ravel()
op = LinearOperator((n, n), matvec=lambda v: Sv((0, 0), v), dtype=complex)
ev, V = eigsh(op, k=1, which='LA', tol=1e-10); e = V[:, 0] / np.linalg.norm(V[:, 0])
print('e singlet check |e - Pi_s e| =', np.linalg.norm(sing(e) - e), flush=True)
def Ps(v): w = sing(v); return w - np.vdot(e, w) * e
def Pn(v): return v - sing(v)
PR = {'s': Ps, 'n': Pn}
def bnorm(th, a, b):
    A = LinearOperator((n, n), matvec=lambda v: PR[a](Sv(th, PR[b](v))), rmatvec=lambda v: PR[b](Sv(th, PR[a](v))), dtype=complex)
    return svds(A, k=1, tol=1e-6, return_singular_vectors=False, random_state=0)[0]
H = np.pi / 2; Q = np.pi / 4
grid = [(0, 0), (0, Q), (0, H), (0, 3 * Q), (0, np.pi), (Q, Q), (Q, H), (H, H), (Q, 3 * Q)]
rows = []
for th in grid:
    t = time.time(); Se = Sv(th, e); c0 = np.vdot(e, Se).real; bs = np.linalg.norm(Ps(Se)); bn = np.linalg.norm(Pn(Se))
    N = {(a, b): bnorm(th, a, b) for a in 'sn' for b in 'sn'}
    rows.append((c0, bs, bn, N))
    print(f'th=({th[0]/np.pi:.2f}pi,{th[1]/np.pi:.2f}pi): bs/c0 {bs/c0:.4f} bn/c0 {bn/c0:.4f} Nss/c0 {N["s","s"]/c0:.4f} Nsn/c0 {N["s","n"]/c0:.4f} '
          f'Nns/c0 {N["n","s"]/c0:.4f} Nnn/c0 {N["n","n"]/c0:.4f} ({time.time()-t:.0f}s)', flush=True)
best = (-9, None)
for ks in np.geomspace(1e-2, 1e2, 81):
    for kn in np.geomspace(1e-3, 1e2, 91):
        w = 9
        for c0, bs, bn, N in rows:
            D = c0 - bs * ks - bn * kn
            if D <= 0: w = -9; break
            tau = max((bs + N['s', 's'] * ks + N['s', 'n'] * kn) / (ks * D), (bn + N['n', 's'] * ks + N['n', 'n'] * kn) / (kn * D))
            w = min(w, -np.log(tau))
        if w > best[0]: best = (w, (ks, kn))
print(f'best (ks,kn) = {best[1]}, single-step sector-cone rate inf over grid = {best[0]:.4f} (need >= 0.0107)', flush=True)
res('end')
