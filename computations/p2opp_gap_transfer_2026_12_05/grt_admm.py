"""Fixed-psi transfer certificate by ADMM (moment SDP on 3 free links, 2744 dims), cold or warm start, best-dual tracking (as psi_admm2).
Certifies g(x) = r B_t(x,x)/s0 - E(x,x)/s0 >= g_lower for EVERY x with link 0 at q(psi) (3 links free), via the S-fixed transport lemma:
for any dual S, Phi_F^T C conj Phi_F = Phi_F^T (S + P_V(C - S)) conj Phi_F, so g >= n*lambda_min(S + P_V(C - S)) (|Phi_F|^2 = n);
float64 check, Weyl allowance 10 n eps max|ev|, projection residual.  rigorous* (float spectral data).  At psi = 0 the diagonal U(1) gives
blocks (used only to speed up ADMM; the final check is on the full matrix).  Usage: grt_admm.py psi r cpu_budget [warm.npz] [every]"""
import numpy as np, sys, os, json, time, resource
import scipy.linalg as SL
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from grt_common import *
from elimk import single_Y, Q1
ps, r, budget = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]); warm = sys.argv[4] if len(sys.argv) > 4 and sys.argv[4] != '-' else None
EVERY = int(sys.argv[5]) if len(sys.argv) > 5 else 5
tagf = os.path.join(HERE, f'grt_{ps}_{r}')
Ys = single_Y()[0]; Bm = np.array([Y.toarray().ravel() for Y in Ys]).astype(complex); Bm /= np.linalg.norm(Bm, axis=1)[:, None]; Pi1 = (Bm.T @ Bm.conj()).astype(np.complex64)
def to_T(Am): return np.ascontiguousarray(Am.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, -1)
def from_T(T): return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def PVt(T):
    T = Pi1 @ T; T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 0, 2)).reshape(196, -1); T = Pi1 @ T
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(2, 1, 0)).reshape(196, -1); T = Pi1 @ T
    return np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 2, 0)).reshape(196, -1)
def PV(Am): return from_T(PVt(to_T(Am)))
cfile = os.path.join(HERE, f'grt_C_{ps}_{r}.npy')
if not os.path.exists(cfile):
    import subprocess; subprocess.run([sys.executable, '-P', os.path.join(HERE, 'grt_C.py'), str(ps), str(r)], check=True)
C = np.load(cfile).astype(np.complex64)
Qf = (Q1[:, None, None] + Q1[None, :, None] + Q1[None, None, :]).ravel()
blocks = [np.flatnonzero(Qf == q) for q in sorted(set(Qf))]
mask = Qf[:, None] == Qf[None, :]; offb = float(np.linalg.norm(C[~mask])) / float(np.linalg.norm(C))
if not (ps == 0.0 and offb < 1e-6): blocks = [np.arange(n)]
del mask
print('psi', ps, 'r', r, 'offblock', offb, 'nblocks', len(blocks), flush=True)
def psd(W):
    Y = np.zeros_like(W)
    for I in blocks:
        Wb = W[np.ix_(I, I)]; Wb = 0.5 * (Wb + Wb.conj().T); ev, Q = SL.eigh(Wb, driver='evr', check_finite=False); Y[np.ix_(I, I)] = (Q * np.maximum(ev, 0)) @ Q.conj().T
    return Y
def lmin(F):
    return min(float(SL.eigh(0.5 * (F[np.ix_(I, I)] + F[np.ix_(I, I)].conj().T), eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0]) for I in blocks)
ck = tagf + '.npz'
if warm:
    w = np.load(warm); Y = w['Y'].astype(np.complex64); U = w['U'].astype(np.complex64); rho = float(w['rho']); it = int(w['it']) if 'it' in w.files else 0; del w
else:
    Y = np.eye(n, dtype=np.complex64); U = np.zeros((n, n), np.complex64); rho = float(np.linalg.norm(C)) / float(np.sqrt(n)); it = 0
ALPHA = 1.6; t0 = time.process_time(); log = []
def est():
    S = -rho * U; S = 0.5 * (S + S.conj().T); F = PV(C - S); F += S; return lmin(F)
best = est() if (warm or it) else -np.inf; bit = it
np.savez(ck + '.tmp.npz', Y=Y, U=U, rho=rho, it=it); os.replace(ck + '.tmp.npz', ck); print('start est', best, 'rho', rho, flush=True)
while time.process_time() - t0 < budget:
    Z = Y - U - C / rho; Pz = PV(Z); del Z
    Pz[np.diag_indices(n)] += (n - float(np.real(np.trace(Pz)))) / n
    Xh = ALPHA * Pz + (1 - ALPHA) * Y; rp = float(np.linalg.norm(Pz - Y)); del Pz
    Wm = Xh + U; del Xh; Wm = 0.5 * (Wm + Wm.conj().T); Yn = psd(Wm)
    U = Wm - Yn; rd = float(rho * np.linalg.norm(Yn - Y)); Y = Yn; del Wm, Yn; it += 1
    if it % EVERY == 0:
        e = est(); info = dict(it=it, rp=rp, rd=rd, rho=rho, obj=float(np.real(np.vdot(C, Y))) / n, est=e, cpu=round(time.process_time() - t0, 1)); log.append(info); print(info, flush=True)
        if e > best: best = e; bit = it; np.savez(ck + '.tmp.npz', Y=Y, U=U, rho=rho, it=it); os.replace(ck + '.tmp.npz', ck)
        if e > 0 and it - bit >= 3 * EVERY: break
w = np.load(ck); U = w['U']; rho = float(w['rho']); print('best est', best, 'at it', bit, flush=True); del Y
S = (-rho * U).astype(complex); S = 0.5 * (S + S.conj().T); del U
Cd = np.load(cfile); Pi1 = Pi1.astype(complex)
Dm = Cd - S; del Cd; E = PV(Dm); del Dm; rv = float(np.linalg.norm(PV(E) - E)); F = S + E; del E, S
F = 0.5 * (F + F.conj().T); ev = SL.eigh(F, eigvals_only=True, driver='evr', overwrite_a=True, check_finite=False); del F
er = float(10 * n * np.finfo(float).eps * np.abs(ev).max()); gl = n * (float(ev[0]) - er - rv)
out = dict(psi=ps, r=r, it=it, best_it=bit, best_est32=best, warm=warm, lmin=float(ev[0]), eig_err=er, resid=rv, g_lower=gl, certified=bool(gl > 0),
           cpu_s=time.process_time(), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, log=log)
json.dump(out, open(tagf + '.json', 'w'), indent=1); print({k: v for k, v in out.items() if k != 'log'}, flush=True)
