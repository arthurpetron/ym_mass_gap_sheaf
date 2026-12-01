"""PLAN 2026-12-01, test T-P2b: Birkhoff contraction on a ROUND (Lorentz) cone in L^2 for P2opp.  NUMERIC, U(1)-true method.
Cone C_k = {v = t e + w : w ⟂ e, ||w|| <= k t}, e a collective-singlet unit vector (so Sigma-rotations / steering preserve C_k).
For S = S_th = K^1/2 M_th K^1/2 (Hermitian PSD):  c0 = <e,Se>, b = ||P_perp S e||, r = ||P_perp S P_perp||.
Then S C_k ⊂ C_k' with k' = (b + r k)/(c0 - b k)  (needs c0 > b k), and Birkhoff's theorem for the cone (any closed convex
cone) gives projective contraction tau = tanh(Delta/4) = k'/k per step (Hilbert metric of a round cone = Klein model).
Per-step rate >= -log(k'/k), uniform over every sequence of th and every collective rotation (all steps use the same cone).
Feasible iff c0 - r > 2b.  All three numbers are L^2 (quadratic) quantities: no sup/inf over configurations.
Model: PW s<=2 per link (38416 states). r from eigsh on P_perp S P_perp (complex space: an upper bound for the real form)."""
import numpy as np, sys, os, time
L = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base'
sys.path[:0] = [os.path.join(L, 'p2opp'), L]
from p2opp_net import *
from scipy.sparse.linalg import LinearOperator, eigsh
P = P2(2); d = P.d; n = d ** 4
def Sv(t0, t1, v): P.setM(t0, t1); return P.Sop(v.reshape((d,) * 4).astype(complex)).ravel()
def top(t0, t1, k=2):
    op = LinearOperator((n, n), matvec=lambda v: Sv(t0, t1, v), dtype=complex)
    ev, V = eigsh(op, k=k, which='LA', tol=1e-10); o = np.argsort(-ev); return ev[o], V[:, o]
def quants(t0, t1, e):
    Se = Sv(t0, t1, e); c0 = np.vdot(e, Se).real; b = np.linalg.norm(Se - np.vdot(e, Se) * e)
    def mv(v): v = v - np.vdot(e, v) * e; w = Sv(t0, t1, v); return w - np.vdot(e, w) * e
    r = eigsh(LinearOperator((n, n), matvec=mv, dtype=complex), k=1, which='LA', tol=1e-10, return_eigenvectors=False)[0].real
    return c0, b, r
E = {}
for nm, th in [('e=Perron(0,0)', (0, 0)), ('e=Perron(0,pi)', (0, np.pi))]:
    ev, V = top(*th); v = V[:, 0]; v = v * np.exp(-1j * np.angle(v[np.argmax(np.abs(v))])); E[nm] = v / np.linalg.norm(v)
m = E['e=Perron(0,0)'] + E['e=Perron(0,pi)']; E['e=mean'] = m / np.linalg.norm(m)
print('overlap <P(0,0),P(0,pi)> =', abs(np.vdot(E['e=Perron(0,0)'], E['e=Perron(0,pi)'])), flush=True)
grid = [(a * np.pi / 4, b * np.pi / 4) for a in range(5) for b in range(5)]
tab = {k: [] for k in E}
for (t0, t1) in grid:
    ev, V = top(t0, t1); line = f'({t0/np.pi:.2f}pi,{t1/np.pi:.2f}pi) static gap {np.log(ev[0]/ev[1]):.4f}'
    for k, e in E.items():
        c0, b, r = quants(t0, t1, e); tab[k].append((c0, b, r))
        line += f' | {k}: c0/lam0 {c0/ev[0]:.3f} b/c0 {b/c0:.4f} r/c0 {r/c0:.4f} feas {"Y" if c0 - r > 2 * b else "N"}'
    print(line, flush=True)
for k, rows in tab.items():
    best = (-9, None)
    for kap in np.geomspace(1e-3, 1e3, 601):
        worst = 9
        for c0, b, r in rows:
            if c0 - b * kap <= 0: worst = -9; break
            kp = (b + r * kap) / (c0 - b * kap); worst = min(worst, -np.log(kp / kap) if kp > 0 else 9)
        if worst > best[0]: best = (worst, kap)
    print(f'{k}: best kappa {best[1]}, per-step Lorentz-cone rate (inf over grid) = {best[0]:.4f}  (need >= 0.0107)', flush=True)
res('end')
