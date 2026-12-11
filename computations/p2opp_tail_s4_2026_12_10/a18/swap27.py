"""A27 goal 1: the a1 <-> a2 swap operator S12 = A^{(x)3}, A = coefficient matrix of f -> f o sigma, sigma(g) = k g^-1 k^-1 (inv o c_k), on the
three free links (no link permutation, linear).  Checks (NUMERIC float, supporting the algebraic proof in Addendum 27):
 A unitary/real, A Y^t_{ab} A^-1 = eps Y^t_{ba} (charge swap) for all t <= 4; sigma fixes the psi-line pointwise; [S, P_V] = 0; [A, R1] = 0 ([S, K] = 0);
 S' = U^* S U real orthogonal (K-real basis), S' C_k(rho,3rho) S'^T = C_k(3rho,rho) for all 9 Fourier coefficients (hence for every psi), diagonal content of S'."""
import numpy as np, sys, os, json, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data26/kod')); os.environ.setdefault('BTAG', 'kod')
from common25 import Q, npl, n, dd, Pi1
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']; from common import phis_q; sys.argv = argv
sys.path.insert(0, '/workspace/ladder_wt/scripts/pinned_half_2026_11_30'); import rotor
d = 14; info = {}
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(7); qs = rng.normal(size=(400, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; Pq = phis_q(qs)
inv = lambda q: q * np.array([1, -1, -1, -1.]); kq = np.array([0, 0, 0, 1.])
def sigma(q): return qmul(qmul(np.broadcast_to(kq, q.shape), inv(q)), np.broadcast_to(inv(kq), q.shape))
def jc(q): jj = np.array([0, 0, 1., 0]); return qmul(qmul(np.broadcast_to(jj, q.shape), q), np.broadcast_to(inv(jj), q.shape))
At, *_ = np.linalg.lstsq(Pq, phis_q(sigma(qs)), rcond=None); A = At.T; R1t, *_ = np.linalg.lstsq(Pq, phis_q(jc(qs)), rcond=None); R1 = R1t.T.real
info['A_fit_err'] = float(np.abs(Pq @ At - phis_q(sigma(qs))).max()); info['A_imag_max'] = float(np.abs(A.imag).max())
A = A.real if info['A_imag_max'] < 1e-12 else A; info['A_unitary'] = float(np.abs(A.conj().T @ A - np.eye(d)).max()); info['A_invol'] = float(np.abs(A @ A - np.eye(d)).max())
info['A_entries'] = sorted(set(np.round(np.real(A[np.abs(A) > 1e-9]), 10).tolist()))
gp = np.linspace(0, 2 * np.pi, 41); ql = np.stack([np.sin(gp), 0 * gp, np.cos(gp), 0 * gp], 1); info['sigma_fixes_psi_line'] = float(np.abs(sigma(ql) - ql).max())
yres = 0.0; eps = set()
for t in range(5):
    for a in range(t + 1):
        for b in range(t + 1):
            Y = np.real(rotor.Ymat(2, t, a, b).toarray()); Z = A @ Y @ np.linalg.inv(A); Ys = np.real(rotor.Ymat(2, t, b, a).toarray())
            nrm = np.sum(Ys * Ys); s = np.sum(np.real(Z) * Ys) / nrm if nrm > 0 else 1.0; eps.add(round(float(s), 9)); yres = max(yres, float(np.abs(Z - s * Ys).max()))
info['A_Y_Ainv_minus_eps_Y_swap'] = yres; info['eps_values'] = sorted(eps); info['A_R1_commutator'] = float(np.abs(A @ R1 - R1 @ A).max())
info['Pi1_shape'] = list(Pi1.shape)
if Pi1.shape[0] == d * d: info['Pi1_commutator'] = float(np.abs(np.kron(A, A) @ Pi1 @ np.kron(A, A).conj().T - Pi1).max())
S = np.kron(np.kron(A, A), A); print('S built', flush=True)
SQ = Q.T @ (S @ Q); Sp = SQ.copy(); Sp[:npl, npl:] = 0; Sp[npl:, :npl] = 0
info['S_g1_offblock'] = float(max(np.abs(SQ[:npl, npl:]).max(), np.abs(SQ[npl:, :npl]).max())); del SQ
info['Sp_orth'] = float(np.abs(Sp @ Sp.T - np.eye(n)).max()); info['Sp_diag_frac'] = float(np.sum(np.diag(Sp) ** 2) / n); info['Sp_trace'] = float(np.trace(Sp))
P = dd.PVfull(np.eye(n)); info['PV_idem'] = float(np.abs(P @ P - P).max()); info['S_PV_commutator'] = float(np.abs(S @ P - P @ S).max()); del P, S
cmax = []; crel = []
for k in range(9):
    Co = np.fromfile(os.path.join(HERE, 'data26/kod', f'C{k}.bin'), dtype=np.float64).reshape(n, n); Cd = np.fromfile(os.path.join(HERE, 'data26/kdo', f'C{k}.bin'), dtype=np.float64).reshape(n, n)
    X = Sp @ Co @ Sp.T - Cd; cmax.append(float(np.abs(X).max())); crel.append(float(np.linalg.norm(X) / np.linalg.norm(Cd))); info.setdefault('C_od_minus_C_do_fro', []).append(float(np.linalg.norm(Co - Cd))); del Co, Cd, X
    print(k, cmax[-1], crel[-1], flush=True)
info['Sp_C_od_SpT_minus_C_do_absmax'] = cmax; info['rel_fro'] = crel; info['sum_absmax'] = float(sum(cmax))
r_ = resource.getrusage(resource.RUSAGE_SELF); info.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024)
np.save(os.path.join(HERE, 'data27', 'Sp.npy'), Sp)
json.dump(info, open(os.path.join(HERE, 'swap27.json'), 'w'), indent=1); print(json.dumps(info))
