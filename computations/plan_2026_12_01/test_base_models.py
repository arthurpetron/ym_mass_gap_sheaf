"""quick checks: Hermiticity, alpha-periodicity, conjugation invariance of P3U, truncation trend; small S only."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from base_models import *
rng = np.random.default_rng(0)
for M, args in [(P3U(3), (0.7, 1.3, 0.4)), (P3corner(3), (1.1,)), (P2adj(1), (1.1,))]:
    M.set(*args); u = rng.normal(size=M.n) + 1j * rng.normal(size=M.n); v = rng.normal(size=M.n) + 1j * rng.normal(size=M.n)
    print(type(M).__name__, 'herm err', abs(np.vdot(u, M.Sop(v)) - np.conj(np.vdot(v, M.Sop(u)))) / abs(np.vdot(u, M.Sop(v))), flush=True)
# P3corner: alpha and 4pi - alpha (A vs A^-1 class) and alpha=2pi vs f(-W) analogue
M = P3corner(4)
for a in [0, 1.0, 4 * np.pi - 1.0, 2 * np.pi, 2 * np.pi + 1.0, 2 * np.pi - 1.0]:
    M.set(a); lam, _, _ = M.spectrum(3); print(f'P3corner S4 alpha={a:.3f}: lam {lam.round(6)} gap {np.log(lam[0]/lam[1]):.5f}', flush=True)
# P3U: conjugation invariance -> gap depends on (alpha,beta,gamma) only; check B axis azimuth via Gr_y mix
M = P3U(4)
for args in [(1.0, 2.0, 0.7), (1.0, 2.0, np.pi - 0.7)]:
    M.set(*args); lam, _, _ = M.spectrum(3); print('P3U', args, lam.round(6), flush=True)
U = M.T(1.0); B = expm(2.0 * (np.cos(0.7) * M.Gr[2] + np.sin(0.7) * (np.cos(1.2) * M.Gr[0] + np.sin(1.2) * M.Gr[1])))
F = M.F; M.factors = [lambda x: apply1(F, x, 0), lambda x: apply1(F, x, 1), M.conj_op(M.H, B @ U, 0)]
lam, _, _ = M.spectrum(3); print('P3U same with B axis azimuth 1.2 (should equal first line):', lam.round(6), flush=True)
res('end')
