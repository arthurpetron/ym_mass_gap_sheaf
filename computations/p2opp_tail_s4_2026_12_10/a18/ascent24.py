"""A24 item 3: single-psi re-solve at an off-centre diagonal twist (pi/2+a, pi/2+a): maximise lambda_min(P_V G_tw(psi) + L) over L in V_perp
(complex Hermitian, full 2744) by smoothed projected spectral ascent from a centre multiplier L_c.  NUMERIC (float eigh); a positive value is a
numeric single-point primal witness only (no psi window, no verify walk).  Step: D = P_perp(sum_i w_i v_i v_i^*) over the bottom k eigenpairs
(softmin weights, temperature tau), backtracking line search on lambda_min.
usage: ascent24.py c psi a datadir Lname iters   (datadir relative to a18/, holds texb22 output for twist offset a)"""
import numpy as np, sys, os, json, resource, time
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import Kern, mode_tensor, phis_q
import kern as KM
sys.argv = argv
import scipy.linalg as sl
c, p, a, DD, Lname, iters = float(argv[1]), float(argv[2]), float(argv[3]), os.path.join(HERE, argv[4]), argv[5], int(argv[6])
def _ex_block(key, th):
    assert abs(th[0] - np.pi / 2 - a) < 1e-12 and abs(th[1] - np.pi / 2 - a) < 1e-12
    off = np.load(os.path.join(DD, 'texb_SP4_off.npy')); tot = int(off[-1]); b = KM.keys.index(key); m = len(KM.BLK[key])
    with open(os.path.join(DD, 'texb_SP4.bin'), 'rb') as f:
        f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
KM.ex_block = _ex_block
sys.path.insert(0, HERE); from common18 import *
S0 = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0'])
K = Kern([(np.pi / 2 + a, np.pi / 2 + a)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tau = (K.cut + 1e-8) * K.NORM2; del K
X = np.tensordot(W, phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0], axes=([S0], [0])).reshape(n, -1); del W
Z = np.load(os.path.join(DATA, 'basis.npz')); Qs = [Z[f'Q{i}'] for i in range(4)]; Pi1 = Z['Pi1']; del Z
class _D(Data):
    def __init__(self): self.Pi1 = Pi1; self.Qs = Qs
dd = _D()
w = -np.ones(X.shape[1]); w[0] = c; Xr = np.ascontiguousarray(X.real); Xi = np.ascontiguousarray(X.imag); del X
Gr = (Xr * w) @ Xr.T + (Xi * w) @ Xi.T; Gr[np.diag_indices(n)] -= tau / n; Gr = dd.PVfull(Gr)
Gi = (Xi * w) @ Xr.T - (Xr * w) @ Xi.T; Gi = dd.PVfull(Gi); del Xr, Xi
wl = np.load(os.path.join(DATA, Lname + '.npz')); Lr = dd.full([wl[f'L0_{b}'] for b in range(4)]); del wl
M = np.empty((n, n), complex); M.real = Gr + Lr; M.imag = Gi; del Gr, Lr        # M = P_V G_tw + L
def lmin(A): return float(sl.eigh(A, eigvals_only=True, subset_by_index=[0, 0], driver='evr')[0])
def Pperp(Dm): Pr = dd.PVfull(Dm.real.copy()); Pim = dd.PVfull(Dm.imag.copy()); Dm.real -= Pr; del Pr; Dm.imag -= Pim; return Dm
l0 = lmin(M); log = [dict(it=0, lmin=l0)]; print('start', l0, flush=True); res('start'); kk = 24; eta = 1e-6; best = l0
for it in range(1, iters + 1):
    ev, V = sl.eigh(M, subset_by_index=[0, kk - 1], driver='evr')
    T = max(1e-8, 0.5 * (ev[min(5, kk - 1)] - ev[0])); wt = np.exp(-(ev - ev[0]) / T); wt /= wt.sum()
    Dm = (V * wt) @ V.conj().T; del V; Dm = Pperp(Dm); Dm /= np.sqrt(np.sum(np.abs(Dm) ** 2))   # unit Frobenius direction
    cands = []
    for f in (0.5, 1.0, 2.0, 4.0):
        M += (f * eta) * Dm; cands.append((lmin(M), f)); M -= (f * eta) * Dm
    lb, fb = max(cands)
    if lb > best:
        M += (fb * eta) * Dm; best = lb; eta *= fb
    else:
        eta *= 0.25
    del Dm
    log.append(dict(it=it, lmin=best, eta=eta, ev0=float(ev[0]), ev_k=float(ev[-1]), T=T)); print(log[-1], flush=True)
    if eta < 1e-12: break
lfin = float(np.linalg.eigvalsh(M)[0]); res('end')
out = dict(c=c, psi=p, twist_offset=[a, a], start=Lname, lmin_start=l0, lmin_final_full_eigvalsh=lfin, iters=len(log) - 1, log=log,
           note='NUMERIC single-point primal search; L_final - L_start in V_perp by construction (P_perp steps)')
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024)
tag = os.environ.get('TAG', 'tw'); json.dump(out, open(os.path.join(HERE, f'ascent24_{tag}.json'), 'w'), indent=1)
