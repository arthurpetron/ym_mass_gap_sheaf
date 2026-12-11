"""A25 build: K-real data for an off-centre twist (pi/2+TA, pi/2+TB) (env TA, TB; texb22 data in env TEXB; output dir env OUT25; TAG).
K = g1 o conj (antiunitary, K^2 = 1) commutes with G_a(psi) and with P_V (Addendum 25, proved).  K-real basis U = Q diag(1_{n+}, i 1_{n-}),
Q = [Q0 Q1 | Q2 Q3] from data18/basis.npz (g1 = +1 on Q0, Q1; -1 on Q2, Q3).  For Hermitian M = Mr + i Mi commuting with K:
  U^* M U = [[Q+^T Mr Q+, -Q+^T Mi Q-], [Q-^T Mi Q+, Q-^T Mr Q-]]   (real symmetric), and the dropped parts Q+^T Mr Q-, Q+-^T Mi Q+- vanish exactly.
Writes: 17 samples of G'(psi_j) = U^* P_V G_a(psi_j) U (psi_j = 2 pi j / 17), the 9 Fourier coefficient matrices (A_0, A_m = cos m, C_m = sin m, m <= 4)
for c = argv[1] (c P_V G0 + P_V G1, tail included), aliasing norms for m = 5..8, off-grid reconstruction check, op norms; raw float64 .bin files in OUT25
(NOT committed); build25_<TAG>.json.  NUMERIC setup (float)."""
import numpy as np, sys, os, json, resource, time
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import Kern, mode_tensor, phis_q
import kern as KM
sys.argv = argv
TA = float(os.environ['TA']); TB = float(os.environ['TB']); TEXB = os.environ['TEXB']; OUT = os.environ['OUT25']; TAG = os.environ.get('TAG', 'tw'); os.makedirs(OUT, exist_ok=True)
def _ex_block(key, th):
    assert abs(th[0] - np.pi / 2 - TA) < 1e-15 and abs(th[1] - np.pi / 2 - TB) < 1e-15
    off = np.load(os.path.join(TEXB, 'texb_SP4_off.npy')); tot = int(off[-1]); b = KM.keys.index(key); m = len(KM.BLK[key])
    with open(os.path.join(TEXB, 'texb_SP4.bin'), 'rb') as f:
        f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
KM.ex_block = _ex_block
sys.path.insert(0, HERE); from common18 import Data, res, n
c = float(argv[1]); info = dict(c=c, twist_offset=[TA, TB]); t00 = time.time()
Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Qs = [Z[f'Q{i}'] for i in range(4)]; Pi1 = Z['Pi1']; del Z
npl = Qs[0].shape[1] + Qs[1].shape[1]; Q = np.ascontiguousarray(np.hstack(Qs)); del Qs; info['n_plus'] = npl
class _D(Data):
    def __init__(self): self.Pi1 = Pi1
dd = _D()
S0 = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0'])
K = Kern([(np.pi / 2 + TA, np.pi / 2 + TB)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tau = (K.cut + 1e-8) * K.NORM2; info['lam0'] = float(K.s0); del K
info['tau'] = tau; info['m_modes'] = int(W.shape[-1])
def kreal(Mr, Mi):
    """U^* (Mr + i Mi) U (real) and the Frobenius norm of the parts that must vanish under K-symmetry."""
    A = Q.T @ (Mr @ Q); B = Q.T @ (Mi @ Q); Gp = np.empty((n, n))
    Gp[:npl, :npl] = A[:npl, :npl]; Gp[npl:, npl:] = A[npl:, npl:]; Gp[:npl, npl:] = -B[:npl, npl:]; Gp[npl:, :npl] = B[npl:, :npl]
    lk = np.sqrt(np.linalg.norm(A[:npl, npl:]) ** 2 + np.linalg.norm(A[npl:, :npl]) ** 2 + np.linalg.norm(B[:npl, :npl]) ** 2 + np.linalg.norm(B[npl:, npl:]) ** 2)
    del A, B; return Gp, float(lk)
def Gk(p):
    X = np.tensordot(W, phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0], axes=([S0], [0])).reshape(n, -1)
    w = -np.ones(X.shape[1]); w[0] = c; Xr = np.ascontiguousarray(X.real); Xi = np.ascontiguousarray(X.imag); del X
    Gr = (Xr * w) @ Xr.T + (Xi * w) @ Xi.T; Gr[np.diag_indices(n)] -= tau / n; Gr = dd.PVfull(Gr)
    Gi = (Xi * w) @ Xr.T - (Xr * w) @ Xi.T; del Xr, Xi; Gi = dd.PVfull(Gi)
    Gp, lk = kreal(Gr, Gi); nrm = float(np.linalg.norm(Gr) ** 2 + np.linalg.norm(Gi) ** 2) ** 0.5; del Gr, Gi
    return Gp, lk, nrm
J = 17; ps = 2 * np.pi * np.arange(J) / J; leak = 0.0; asym = 0.0; gnorm = 0.0
for j, p in enumerate(ps):
    Gp, lk, nrm = Gk(p); leak = max(leak, lk); asym = max(asym, float(np.abs(Gp - Gp.T).max())); gnorm = max(gnorm, nrm)
    Gp = 0.5 * (Gp + Gp.T); Gp.tofile(os.path.join(OUT, f'S{j}.bin')); del Gp
    print('sample', j, 'leak', lk, 'rel', lk / nrm, 'time', round(time.time() - t00), flush=True)
info.update(K_leak_max_fro=leak, K_leak_rel=leak / gnorm, asym_max=asym, G_fro_max=gnorm); res('samples')
# Fourier coefficients, row chunks
CH = 196; files = [open(os.path.join(OUT, f'C{k}.bin'), 'wb') for k in range(9)]; alias = np.zeros(8)
for r0 in range(0, n, CH):
    r1 = min(n, r0 + CH); Sm = np.stack([np.fromfile(os.path.join(OUT, f'S{j}.bin'), dtype=np.float64, count=(r1 - r0) * n, offset=r0 * n * 8).reshape(r1 - r0, n) for j in range(J)])
    for m in range(5):
        wc = (1.0 if m == 0 else 2.0) * np.cos(m * ps) / J; files[m].write(np.tensordot(wc, Sm, axes=(0, 0)).tobytes())
    for m in range(1, 5):
        ws = 2.0 * np.sin(m * ps) / J; files[4 + m].write(np.tensordot(ws, Sm, axes=(0, 0)).tobytes())
    for m in range(5, 9):
        alias[m - 5] += float(np.sum(np.tensordot(2.0 * np.cos(m * ps) / J, Sm, axes=(0, 0)) ** 2))      # cos m = 5..8 -> alias[0..3]
        alias[m - 1] += float(np.sum(np.tensordot(2.0 * np.sin(m * ps) / J, Sm, axes=(0, 0)) ** 2))      # sin m = 5..8 -> alias[4..7]
    del Sm
for f in files: f.close()
info['alias_fro_m5_8_cos_sin'] = np.sqrt(alias).tolist(); res('coefs')
def loadC(k): return np.fromfile(os.path.join(OUT, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
def coefs(p): return [1.0] + [np.cos(m * p) for m in range(1, 5)] + [np.sin(m * p) for m in range(1, 5)]
def rec(p):
    w = coefs(p); F = np.zeros((n, n))
    for k in range(9): F += w[k] * loadC(k)
    return F
derr = 0.0
for p in (0.123, 1.0471):
    Gp, lk, nrm = Gk(p); Fr = rec(p); derr = max(derr, float(np.abs(Gp - Fr).max() / np.abs(Gp).max())); info.setdefault('offgrid_abs', []).append(float(np.abs(Gp - Fr).max())); del Gp, Fr
info['offgrid_recon_rel'] = derr; del W
nk = []; te = time.time()
for k in range(9):
    A = loadC(k); nk.append(float(np.abs(np.linalg.eigvalsh(0.5 * (A + A.T))).max())); del A
info['eigvalsh_s_each'] = (time.time() - te) / 9; info['nk'] = nk
r_ = resource.getrusage(resource.RUSAGE_SELF); info.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(info, open(os.path.join(HERE, f'build25_{TAG}.json'), 'w'), indent=1); print(json.dumps(info)); res('end')
