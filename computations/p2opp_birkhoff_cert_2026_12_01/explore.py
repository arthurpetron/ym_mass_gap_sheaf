"""Exploration (NUMERIC, float): static (pi/2,pi/2) 8-step block B = K^1/2 T^7 K^1/2, T = K^1/2 M K^1/2 (PW s<=2).
Gram-kernel cone bound: Delta <= 4 artanh(sup_x tan^2 a(x)), tan^2 a(x) = B(x,x)/(lam0^7 |v0(x)|^2) - 1."""
import numpy as np, sys, time
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H]
import kstep_birkhoff as KB
from p2opp_net import res
from scipy.sparse.linalg import LinearOperator, eigsh
P = KB.P; d = P.d; n = d ** 4
th = (np.pi / 2, np.pi / 2); P.setM(*th)
kh = (P.net.w ** (P.net.diagK / 2)).ravel()
def T(v): return P.Sop(v.reshape((d,) * 4)).ravel()
op = LinearOperator((n, n), matvec=T, dtype=complex)
t = time.time(); ev, V = eigsh(op, k=40, which='LM', tol=1e-9); o = np.argsort(-np.abs(ev)); ev, V = ev[o], V[:, o]
print('eigs', np.round(ev[:40] / ev[0], 4), f'({time.time()-t:.0f}s)', flush=True)
print('min eig sign check: most negative among top-|.|:', ev.min() / ev[0])
res('eig')
e0 = V[:, 0]; l0 = ev[0]
X = KB.points(200)
PX = np.array([KB.Phi4(x) for x in X])            # Phi(x)
v0 = PX @ (kh * e0)
Bd = np.real(np.einsum('ij,ji->i', PX, KB.block([(th, None)] * 7, X)))
t2 = Bd / (l0 ** 7 * np.abs(v0) ** 2) - 1
print('tan^2 a(x) sampled: max', t2.max(), 'median', np.median(t2), ' -> 4 artanh(max) =', 4 * np.arctanh(min(t2.max(), 0.999999)))
r = np.abs(ev[1:] / ev[0]) ** 7
print('sum_k>=1 r_k^7 (k<40):', r.sum(), ' r_40^7 =', r[-1])
# sector-triangle sup bounds on v_k
idx = KB.PR if False else None
res('end')
