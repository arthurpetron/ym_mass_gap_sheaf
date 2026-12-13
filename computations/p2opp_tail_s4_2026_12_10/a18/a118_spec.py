"""A118 (a118_spec.py): exact role of the hard eigen-cut cut = 1e-7 in build25 G' and the holomorphic polynomial replacement G'_poly.
build25/famsdp Kern (static ex model) diagonalises every charge block T_b(t) = ex_block (Hermitian at real twist t = (t0, t1)), s = lam^7, keeps
mode k iff |s_k| >= cut s0; mode_tensor columns sqrt(|s_k|/s0) Kh v_k with weight -1 (Perron column weight +c); dropped modes are covered by the
scalar tail -tau/n I, tau = (cut + 1e-8) NORM2.  So G'_hard(t) = c x0 x0^* - sum_{k kept} |r_k| x_k x_k^* - tau/n I  (r_k = s_k/s0 signed),
G'_true(t) = c x0 x0^* - sum_{all k} |r_k| x_k x_k^*.
G'_poly(t) := c x0 x0^* - sum_{all k != Perron} r_k x_k x_k^* - tau/n I = c x0x0^* - Phi Kh T_b(t)^7 (1 - P0) Kh Phi^* / s0 - tau/n I (pre-P_V):
a polynomial in the entries of T_b(t) plus the Perron Riesz projector -> holomorphic in complex (t0, t1) where the Perron eigenvalue stays isolated.
G'_true - G'_poly = tau/n I - 2 sum_{lam_k < 0} |r_k| x_k x_k^*, so G'_poly <= G'_true iff the negative-mode sum is dominated by the tail.
This script, at one twist (TEXB cache), computes (pre-P_V, psi = pi/2, then P_V + K-real basis exactly as build25):
  D' = G'_poly - G'_hard = -sum_{dropped, lam>0} r x x^* + sum_{dropped, lam<0} |r| x x^*   (saved to OUTD, scratch)
  N' = 2 sum_{all lam<0, non-Perron} |r| x x^*   (must be <= tau/n I for validity)
plus counts of negative modes above cut/2 and cut.  rigorous* (float64 eigh / eigvalsh).  U(1)-false."""
import numpy as np, sys, os, json, resource, time, gc
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE); from common18 import Data, n
TA = float(os.environ['TA']); TB = float(os.environ['TB']); TEXB = os.environ['TEXB']; TAG = os.environ['STAG']; OUTD = os.environ['OUTD']; t00 = time.time()
off = np.load(os.path.join(TEXB, 'texb_SP4_off.npy')); tot = int(off[-1])
def exb(key):
    b = KM.keys.index(key); m = len(KM.BLK[key])
    with open(os.path.join(TEXB, 'texb_SP4.bin'), 'rb') as f:
        f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
CUT = 1e-7; d = 14; S0 = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0'])
ph = phis_q(np.array([1.0, 0, 0.0, 0]))[0]                       # psi = pi/2: (sin, 0, cos, 0)
s0 = max(float(np.max(np.linalg.eigvalsh(exb(key)) ** 7)) for key in KM.keys)      # pass 1: Perron (values only, low memory)
kP = [k for k in KM.keys if abs(float(np.max(np.linalg.eigvalsh(exb(k)) ** 7)) - s0) < 1e-12 * s0] if False else None
info = dict(twist=[np.pi / 2 + TA, np.pi / 2 + TB], s0=s0)
def accum(mode):
    """mode 'D': D = -sum_{dropped, lam>0} r xx^* + sum_{dropped, lam<0} |r| xx^*;  mode 'N': N = 2 sum_{lam<0} |r| xx^* (Perron excluded). real/imag parts."""
    Ar = np.zeros((n, n)); Ai = np.zeros((n, n)); cnt = dict(kept_pos=0, kept_neg=0, drop_pos=0, drop_neg=0, neg_above_half_cut=0); mx = 0.0; perron = None; lmT = np.inf; l1 = 0.0
    for key in KM.keys:
        lam, V = np.linalg.eigh(exb(key)); I = KM.BLK[key]; r = lam ** 7 / s0
        j0 = int(np.argmax(lam)); lmT = min(lmT, float(lam[0])); l1 = max(l1, float(np.max(np.delete(lam, j0))) if abs(lam[j0] ** 7 / s0 - 1) < 1e-12 else float(lam[-1]))
        if abs(r[j0] - 1.0) < 1e-12: r = r.copy(); r[j0] = 0.0; perron = str(key)
        kept = np.abs(r) >= CUT; neg = r < 0
        cnt['kept_pos'] += int(np.sum(kept & (r > 0))); cnt['kept_neg'] += int(np.sum(kept & neg)); cnt['drop_pos'] += int(np.sum(~kept & (r > 0))); cnt['drop_neg'] += int(np.sum(~kept & neg))
        cnt['neg_above_half_cut'] += int(np.sum(neg & (np.abs(r) >= CUT / 2)))
        if neg.any(): mx = max(mx, float(np.max(np.abs(r[neg]))))
        J = np.flatnonzero((~kept & (r != 0)) if mode == 'D' else neg)
        for c0 in range(0, len(J), 32):
            Jc = J[c0:c0 + 32]; Vf = np.zeros((d ** 4, len(Jc)), complex); Vf[I] = KM.kh[I][:, None] * V[:, Jc] * np.sqrt(np.abs(r[Jc]))[None, :]
            X = np.tensordot(Vf.reshape((d,) * 4 + (len(Jc),)), ph, axes=([S0], [0])).reshape(n, -1); del Vf
            w = -np.sign(r[Jc]) if mode == 'D' else np.full(len(Jc), 2.0)
            Xr = np.ascontiguousarray(X.real); Xi = np.ascontiguousarray(X.imag); del X
            Ar += (Xr * w) @ Xr.T; Ar += (Xi * w) @ Xi.T; Ai += (Xi * w) @ Xr.T; Ai -= (Xr * w) @ Xi.T; del Xr, Xi
        del lam, V; gc.collect()
    info['lam_min_T'] = lmT; info['lam1_T_nonperron'] = l1; info['lam0_T'] = s0 ** (1 / 7)
    return Ar, Ai, cnt, mx, perron
Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Qs = [Z[f'Q{i}'] for i in range(4)]; Pi1 = Z['Pi1']; del Z
npl = Qs[0].shape[1] + Qs[1].shape[1]; Q = np.ascontiguousarray(np.hstack(Qs)); del Qs
class _D(Data):
    def __init__(self): self.Pi1 = Pi1
dd = _D()
def toKreal(Mr, Mi):
    Gr = dd.PVfull(Mr); Gi = dd.PVfull(Mi)
    A = Q.T @ (Gr @ Q); del Gr; B = Q.T @ (Gi @ Q); del Gi; Gp = np.empty((n, n))
    Gp[:npl, :npl] = A[:npl, :npl]; Gp[npl:, npl:] = A[npl:, npl:]; Gp[:npl, npl:] = -B[:npl, npl:]; Gp[npl:, :npl] = B[npl:, :npl]
    lk = float(np.sqrt(np.linalg.norm(A[:npl, npl:]) ** 2 + np.linalg.norm(B[:npl, :npl]) ** 2)); del A, B; return 0.5 * (Gp + Gp.T), lk
Ar, Ai, cnt, mx, perron = accum('D'); info.update(counts=cnt, max_neg_ratio=mx, perron_block=perron)
Dp, lk = toKreal(Ar, Ai); del Ar, Ai; gc.collect(); ev = np.linalg.eigvalsh(Dp); info.update(Dprime_lmin=float(ev[0]), Dprime_lmax=float(ev[-1]), Dprime_Kleak=lk)
Dp.tofile(OUTD); del Dp, ev; gc.collect()
Ar, Ai, _, _, _ = accum('N'); Np, lk2 = toKreal(Ar, Ai); del Ar, Ai; gc.collect(); evn = np.linalg.eigvalsh(Np); info.update(Nprime_lmax=float(evn[-1]), Nprime_lmin=float(evn[0])); del Np
tau = (CUT + 1e-8) * 285.7400595219444;   # build25 tau = (cut + 1e-8) * K.NORM2 (NORM2 = 285.74, eig mode)
info.update(tau=tau, tau_over_n=tau / n, validity_margin=tau / n - float(evn[-1]))
ru = resource.getrusage(resource.RUSAGE_SELF); info.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(info, open(os.path.join(HERE, f'a118_spec_{TAG}.json'), 'w'), indent=1); print(json.dumps(info), 'DONE', flush=True)
