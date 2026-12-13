"""A114 (a114_sym.py): promotion of U_- = (Ad_i)^{(x)3} (f -> f(i g i^{-1}) on each free link; a113_sym best map '-iqi') to a full-matrix check.
(1) u_- (14 x 14): reality, orthogonality, involution, (signed) diagonality; K-real M_-: K off-block leakage, M^T M = I, M^2 = I.
(2) intertwining with the Theorem-J gauge: M_- U'(dl) = U'(-dl) M_-  (Ad_i(e^{j dl}) = e^{-j dl}).
(3) full-matrix defects ||G'(pi - psi) - M_- G'(psi) M_-^T|| (Frobenius, rel to ||G'||_F, and max-abs) at five cached (t0, t1) builds, psi in {pi/3, 1.1};
    transported frame ||Gt(pi/2 - d) - M_- Gt(pi/2 + d) M_-^T|| at (3pi/4, pi/64), d in {0.3, 0.7}.
(4) [M_-, P_V]: ||P_V(M X M^T) - M P_V(X) M^T||_F / ||P_V X||_F for 2 random symmetric X; ||P_V(M L M^T)||_F for the A110 witness L at (3pi/4, pi/64, pi/2).
rigorous* (float64) finite identities.  U(1)-false."""
import numpy as np, os, json, time, resource, gc, math
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a114_lib import *
from common25 import dd, rotor_parts, kreal
t00 = time.time(); out = {}
um, fi = u_adi(); out['u_minus'] = dict(fi, orth=float(np.abs(um.T @ um - np.eye(d)).max()), invol=float(np.abs(um @ um - np.eye(d)).max()),
    offdiag_max=float(np.abs(um - np.diag(np.diag(um))).max()), diag=[round(float(x), 12) for x in np.diag(um)])
M, kb = kop(um); out['M_minus'] = dict(Kblock_max=kb, orth=float(np.abs(M.T @ M - np.eye(n)).max()), invol=float(np.abs(M @ M - np.eye(n)).max()),
    sym=float(np.abs(M - M.T).max()), offdiag_max=float(np.abs(M - np.diag(np.diag(M))).max()))
print('U-', out['u_minus'], out['M_minus'], flush=True)
iw = {}
for dl in (0.3, 1.1):
    Up, k1 = kop(u_left(dl)[0]); Um, k2 = kop(u_left(-dl)[0]); iw[str(dl)] = dict(defect=float(np.abs(M @ Up - Um @ M).max()), Kb=[k1, k2]); del Up, Um; gc.collect()
out['intertwine_Uprime'] = iw; print('intertwine', iw, flush=True)
pts = {'(3pi/4,pi/64)': '/tmp/ym35/a112/k01', '(3pi/4+pi/64,pi/64)': '/tmp/ym35/a113/k11', '(3pi/4,pi/32)': '/tmp/ym35/a112/k02',
       '(3pi/4+pi/32,pi/64)': '/tmp/ym35/a113/k21', '(3pi/4+pi/64,0)': '/tmp/ym35/a113/k10'}
fd = {}
for nm, D in pts.items():
    for psi in (PI / 3, 1.1):
        A = Gp(D, PI - psi); B = M @ Gp(D, psi) @ M.T; nf = float(np.linalg.norm(A)); X = A - B
        fd[f'{nm}|psi={psi:.6f}'] = dict(rel_fro=float(np.linalg.norm(X)) / nf, maxabs=float(np.abs(X).max()), normG_fro=nf, nontrivial_rel=float(np.linalg.norm(A - Gp(D, psi))) / nf)
        del A, B, X; gc.collect()
    print(nm, {k: v['rel_fro'] for k, v in fd.items() if k.startswith(nm)}, time.time() - t00, mem(), flush=True)
out['full_matrix_defect'] = fd; td = {}
for dd_ in (0.3, 0.7):
    A = Gt('/tmp/ym35/a112/k01', -dd_); B = M @ Gt('/tmp/ym35/a112/k01', dd_) @ M.T; X = A - B
    td[str(dd_)] = dict(rel_fro=float(np.linalg.norm(X) / np.linalg.norm(A)), maxabs=float(np.abs(X).max())); del A, B, X; gc.collect()
out['transported_defect'] = td; print('transported', td, flush=True)
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
pv = {}; r2 = np.random.default_rng(11)
for t in range(2):
    X = r2.normal(size=(n, n)); X = 0.5 * (X + X.T); X[:npl, npl:] = 0; X[npl:, :npl] = 0
    P1 = PVk(M @ X @ M.T); P2 = M @ PVk(X) @ M.T; pv[f'random{t}'] = dict(rel=float(np.linalg.norm(P1 - P2) / np.linalg.norm(P2)), PVX_fro=float(np.linalg.norm(P2))); del X, P1, P2; gc.collect()
L = ld('/tmp/ym35/a110/n01/L.bin'); L = 0.5 * (L + L.T); pv['witness_n01'] = dict(L_fro=float(np.linalg.norm(L)), PV_L_fro=float(np.linalg.norm(PVk(L))), PV_MLM_fro=float(np.linalg.norm(PVk(M @ L @ M.T))))
out['PV_commutator'] = pv; print('PV', pv, flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, 'a114_sym.json'), 'w'), indent=1); print('DONE', flush=True)
