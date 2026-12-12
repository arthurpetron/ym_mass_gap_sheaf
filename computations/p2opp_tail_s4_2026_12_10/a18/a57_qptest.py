"""A57: structure of P_V (Pi1^{(x)3}) and timing of a fast Qp for rank-1 / low-rank seeds (NUMERIC diagnostics).
Checks: rank Pi1; P_V positivity on PSD inputs; trace preservation; ||(I-P_V)G'|| (is G' in V?); timing old Qp vs fast route."""
import numpy as np, os, sys, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common25 import n, dd, rotor_parts, kreal, res, Gp, Q, npl, Pi1
out = {}
w, Wv = np.linalg.eigh(Pi1); out['Pi1_rank'] = int((w > 0.5).sum()); out['Pi1_eigs_off01'] = float(np.min(np.abs(w * (1 - w)).max()))
# is Pi1 a unital conditional expectation on End(C^14)?  vec(I_14) fixed?
I14 = np.eye(14).reshape(-1); out['Pi1_I_fixed'] = float(np.abs(Pi1 @ I14 - I14).max())
# trace functional fixed?  (Pi1^T vec(I) = vec(I) <=> trace preserving; Pi1 symmetric)
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
rng = np.random.default_rng(57)
v = rng.standard_normal(n); v /= np.linalg.norm(v); X = np.outer(v, v)
t = time.time(); P_old = PVk(X); out['t_old_PVk'] = time.time() - t
# fast: u = U v (U = Q diag(1, i)); M = u u^*; PV(M) = PV(Re) + i PV(Im); back to K-real only when needed
t = time.time(); u = Q[:, :npl] @ v[:npl] + 1j * (Q[:, npl:] @ v[npl:]); M = np.outer(u, u.conj())
Pr = dd.PVfull(np.ascontiguousarray(M.real)); Pim = dd.PVfull(np.ascontiguousarray(M.imag)); del M; out['t_fast_PV_orig'] = time.time() - t
t = time.time(); Z, lk = kreal(Pr, Pim); Z = 0.5 * (Z + Z.T); out['t_kreal'] = time.time() - t; out['fast_vs_old'] = float(np.abs(Z - P_old).max()); out['kleak'] = lk
H = Pr + 1j * Pim; del Pr, Pim
e = np.linalg.eigvalsh(H); out['PV_rank1_eig_min'] = float(e[0]); out['PV_rank1_eig_max'] = float(e[-1]); out['PV_rank1_tr'] = float(e.sum()); out['PV_rank1_neg_mass'] = float(-e[e < 0].sum())
del H, e; res('pv')
G = Gp(np.pi / 2); G = 0.5 * (G + G.T); PG = PVk(G); out['G_fro'] = float(np.linalg.norm(G)); out['PV_G_fro'] = float(np.linalg.norm(PG)); out['Pperp_G_fro'] = float(np.linalg.norm(G - PG))
eg = np.linalg.eigvalsh(G)[:3]; ep = np.linalg.eigvalsh(PG)[:3]; out['lmin_G'] = [float(x) for x in eg]; out['lmin_PVG'] = [float(x) for x in ep]
out['dimV_est'] = out['Pi1_rank'] ** 3
print(json.dumps(out, indent=1)); res('end')
