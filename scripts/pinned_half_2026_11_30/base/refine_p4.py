"""Local refinement (Nelder-Mead on 4 quaternions) of the sampled sup cross-ratio for P4adj, theta = 0 and pi."""
import numpy as np, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0]); sys.path.insert(0, __file__.rsplit('/', 2)[0])
import two_step_birkhoff as tsb
from dmat import *
from scipy.optimize import minimize
def q2U(q):
    q = q / np.linalg.norm(q); a, b, c, d = q
    return np.array([[a + 1j * b, -c + 1j * d], [c + 1j * d, a - 1j * b]])
for theta in (0.0, np.pi / 2, np.pi):
    A = (tsb.lam[:, None] * tsb.Dop(theta)) * tsb.lam[None, :]
    def G(x, y): return np.real(phi(tsb.S, x) @ A @ phi(tsb.S, y).conj())
    def neg(v):
        x, xp, y, yp = [q2U(v[4 * k:4 * k + 4]) for k in range(4)]
        return -(np.log(G(x, y)) + np.log(G(xp, yp)) - np.log(G(x, yp)) - np.log(G(xp, y)))
    best = 0
    rng = np.random.default_rng(1)
    starts = [np.r_[1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1.0]] + [rng.standard_normal(16) for _ in range(6)]
    for v0 in starts:
        r = minimize(neg, v0, method='Nelder-Mead', options={'maxiter': 3000, 'xatol': 1e-6, 'fatol': 1e-9})
        best = max(best, -r.fun)
    print(f'theta={theta:.3f}: refined sup log cross-ratio >= {best:.4f}, tau >= {np.tanh(best/4):.5f}, per-step rate <= {-0.5*np.log(np.tanh(best/4)):.4f}', flush=True)
