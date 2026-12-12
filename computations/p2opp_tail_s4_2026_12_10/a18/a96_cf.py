"""A96 stage 3: numeric F->F and F->op constants of Y -> PV(W_psi Y W_psi^*) (lower bounds by power iteration) vs ||W||^2 = 4.1114. U(1)-false, numeric."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a96_common import *
t00 = time.time(); rng = np.random.default_rng(5)
def T(Y, psi):
    Hr, Hi = Hparts(Y, psi); return compress(Hr) + 1j * compress(Hi)   # coordinates of PV(W Y W^*), norm == Frobenius
def Tadj(c, psi):
    G = expand(c.real) + 1j * expand(c.imag)   # n x n  (PV is a projection, expand(compress) = PV)
    va = va_of(psi); M = G[np.ix_(RO, RO)]      # R^T G R
    return va.conj()[:, None] * M * va[None, :]
def pw(psi, it=12):
    Y = rng.standard_normal((m, m)) + 1j * rng.standard_normal((m, m)); Y /= np.linalg.norm(Y); s = 0
    for i in range(it):
        c = T(Y, psi); s = float(np.sqrt((c ** 2).sum()) if c.dtype != complex else np.sqrt((abs(c) ** 2).sum()))
        Y = Tadj(c, psi); nY = np.linalg.norm(Y); Y /= nY
    return s, float(np.sqrt(nY))
out = {}
for psi in (0.0, math.pi / 2):
    s, s2 = pw(psi); out[f'FtoF_psi{psi:.3f}'] = dict(last_ratio=s, sqrt_eig=s2); print('psi', psi, s, s2, 'wall', round(time.time() - t00, 1), 'rss', rss(), flush=True)
# F->op: alternating maximisation of ||W^* PV(u v^*) W||_F over unit u,v (lower bound), psi = 0, pi/2
for psi in (0.0, math.pi / 2):
    best = 0
    for trial in range(3):
        u = rng.standard_normal(n) + 1j * rng.standard_normal(n); v = rng.standard_normal(n) + 1j * rng.standard_normal(n); u /= np.linalg.norm(u); v /= np.linalg.norm(v)
        for it in range(6):
            G = np.outer(u, v.conj()); c = compress(G.real) + 1j * compress(G.imag); Yv = Tadj(c, psi); val = float(np.linalg.norm(Yv))
            # gradient step: <Y, T^*(uv^*)> = <T Y, u v^*> ; update u,v by power step on Gp = expand(PV(uv^*)) ... use top singular pair of M = PV(G) mapped through W W^*
            Gp = expand(c.real) + 1j * expand(c.imag); va = va_of(psi); Wd = None
            Mm = Gp  # stationary condition proxy: top singular pair of PV(uv^*) weighted by R D D^* R^T (diag)
            dd = np.zeros(n); np.add.at(dd, RO, np.abs(va) ** 2)  # diag of W W^*
            A = dd[:, None] * Gp * dd[None, :]
            U_, s_, Vh = np.linalg.svd(A, full_matrices=False) if False else (None, None, None)
            u = (dd[:, None] * Gp * dd[None, :]) @ v; u /= np.linalg.norm(u); v = (dd[:, None] * Gp * dd[None, :]).conj().T @ u; v /= np.linalg.norm(v)
        best = max(best, val)
    out[f'FtoOp_lower_psi{psi:.3f}'] = best; print('FtoOp lb psi', psi, best, 'wall', round(time.time() - t00, 1), flush=True)
json.dump(out, open(A96 + '/a96_cf.json', 'w'), indent=1); print('DONE stage3')
