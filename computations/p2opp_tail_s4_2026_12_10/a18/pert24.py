"""A24 items 1-2: twist-perturbation measurements and symmetry tests (NUMERIC, float; not a certificate).
Offsets (diagonal twist (pi/2+a, pi/2+a)): c0 = centre (a=0, backchain texb), r1 = rho, r2 = 2 rho, r4 = 4 rho (data22tw), m4 = -4 rho.
Part S (cheap, low rank): G = X diag(dw) X^* - tau I with X = mode evaluation at link 0 = q(psi); Frobenius distances via m x m Grams.
  tests: commutation with g1, g2, g1g2 (the Z2xZ2 of A18), antiunitary symmetries M o conj, relations G_{-a} vs g(G_{+a}) / conj, spectra.
Part N (heavy, full complex 2744): E = P_V(G_tw - G_c0)(psi); ||E||_op, ||E||_F, ||Im E||_op, and lambda_min(P_V G + L_window) at c0 and each offset.
usage: pert24.py c psiS1,... psiN1,...   (env TAG)"""
import numpy as np, sys, os, json, resource
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import Kern, mode_tensor, phis_q
import kern as KM
sys.argv = argv
import scipy.sparse.linalg as sla
R = 0.028166
OFF = dict(c0=(0.0, None), r1=(R, 'data24/r1'), r2=(2 * R, 'data24/r2'), r4=(4 * R, 'data22tw'), m4=(-4 * R, 'data24/m4'))
_orig = KM.ex_block
def _ex_block(key, th):
    a = th[0] - np.pi / 2; assert abs(th[1] - th[0]) < 1e-15
    for tag, (aa, dd_) in OFF.items():
        if abs(a - aa) < 1e-12:
            if dd_ is None: return _orig(key, th)
            D_ = os.path.join(HERE, dd_); off = np.load(os.path.join(D_, 'texb_SP4_off.npy')); tot = int(off[-1]); b = KM.keys.index(key); m = len(KM.BLK[key])
            with open(os.path.join(D_, 'texb_SP4.bin'), 'rb') as f:
                f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
    raise KeyError(a)
KM.ex_block = _ex_block
sys.path.insert(0, HERE); from common18 import *
c = float(sys.argv[1]); psS = [float(x) for x in sys.argv[2].split(',') if x]; psN = [float(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 and sys.argv[3] else []
TAG = os.environ.get('TAG', 'a24'); SKIPS = os.environ.get('SKIPS') == '1'   # SKIPS=1: reuse Part S from pert24_<TAG>.json
if SKIPS: OFF.pop('m4'); psS = []
S0 = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0'])
allps = sorted(set(psS + psN)); Xs = {}; taus = {}; info = json.load(open(os.path.join(HERE, f'pert24_{TAG}.json'))) if SKIPS else dict(c=c, rho=R, offsets={k: v[0] for k, v in OFF.items()})
for tag, (a, _) in OFF.items():
    K = Kern([(np.pi / 2 + a, np.pi / 2 + a)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); taus[tag] = (K.cut + 1e-8) * K.NORM2
    info.setdefault('lam0', {})[tag] = float(K.s0); del K
    for p in allps: Xs[tag, p] = np.ascontiguousarray(np.tensordot(W, phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0], axes=([S0], [0])).reshape(n, -1))
    info.setdefault('m_modes', {})[tag] = int(W.shape[-1]); del W; res('X ' + tag)
info['tau'] = taus
def dw(X): w = -np.ones(X.shape[1]); w[0] = c; return w
# ---------- Part S: symmetry tests in low-rank form
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(3); qs = rng.normal(size=(300, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; Pq = phis_q(qs)
def Rmat(a, b):
    q2 = qmul(qmul(np.broadcast_to(a, qs.shape), qs), np.broadcast_to(b, qs.shape)); Rt, *_ = np.linalg.lstsq(Pq, phis_q(q2), rcond=None); return Rt.T.real
R1 = Rmat(np.array([0, 0, 1., 0]), np.array([0, 0, -1., 0])); R2 = Rmat(np.array([0, 1., 0, 0]), np.array([0, 1., 0, 0]))
info['R_orth'] = [float(np.abs(Rm @ Rm.T - np.eye(14)).max()) for Rm in (R1, R2)]
def g1(X): T = X.reshape(14, 14, 14, -1); return np.einsum('ia,jb,kc,abcm->ijkm', R1, R1, R1, T, optimize=True).reshape(n, -1)
def g2(X): T = X.reshape(14, 14, 14, -1); return np.einsum('ia,jb,kc,cbam->ijkm', R2, R2, R2, T, optimize=True).reshape(n, -1)
def inner(A, B):   # Re tr(G_A G_B), G = X diag(w) X^* - tau I
    (XA, wA, tA), (XB, wB, tB) = A, B; C = XA.conj().T @ XB
    t = np.real(np.trace((wA[:, None] * C) @ (wB[:, None] * C.conj().T)))
    return t - tB * np.real(np.sum(wA * np.sum(np.abs(XA) ** 2, 0))) - tA * np.real(np.sum(wB * np.sum(np.abs(XB) ** 2, 0))) + tA * tB * n
def rdist(A, B): aa = inner(A, A); return float(np.sqrt(max(aa + inner(B, B) - 2 * inner(A, B), 0) / aa))
def spec(A):
    X, w, t = A; Sg = X.conj().T @ X; ev, V = np.linalg.eigh(Sg); Sh = (V * np.sqrt(np.maximum(ev, 0))) @ V.conj().T
    return np.sort(np.linalg.eigvalsh(Sh @ np.diag(w) @ Sh)) - t
S = info.get('sym', [])
for p in psS:
    row = dict(psi=p); A = {tag: (Xs[tag, p], dw(Xs[tag, p]), taus[tag]) for tag in OFF}
    for tag in OFF:
        X, w, t = A[tag]; X1 = g1(X); X2 = g2(X); X12 = g1(X2)
        row[tag] = dict(imagrel=rdist(A[tag], (X.conj(), w, t)) / 2,
                        g1=rdist(A[tag], (X1, w, t)), g2=rdist(A[tag], (X2, w, t)), g12=rdist(A[tag], (X12, w, t)),
                        conj=rdist(A[tag], (X.conj(), w, t)), g1conj=rdist(A[tag], (X1.conj(), w, t)), g2conj=rdist(A[tag], (X2.conj(), w, t)), g12conj=rdist(A[tag], (X12.conj(), w, t)),
                        to_c0=rdist(A['c0'], A[tag]))
        sp_ = spec(A[tag]); row[tag]['spec_extremes'] = [float(sp_[0]), float(sp_[1]), float(sp_[-2]), float(sp_[-1])]
    X, w, t = A['r4']; Xm = A['m4']
    row['m4_vs_r4'] = dict(id=rdist(Xm, A['r4']), conj=rdist(Xm, (X.conj(), w, t)), g1=rdist(Xm, (g1(X), w, t)), g2=rdist(Xm, (g2(X), w, t)), g12=rdist(Xm, (g1(g2(X)), w, t)),
                           g1conj=rdist(Xm, (g1(X).conj(), w, t)), g2conj=rdist(Xm, (g2(X).conj(), w, t)), g12conj=rdist(Xm, (g1(g2(X)).conj(), w, t)))
    s4 = spec(A['r4']); sm = spec(A['m4']); s0 = spec(A['c0']); k = min(len(s4), len(sm), len(s0))
    row['spec_diff'] = dict(r4_m4=float(np.abs(s4[:k] - sm[:k]).max() if len(s4) == len(sm) else -1), r4_c0=float(np.abs(s4[:k] - s0[:k]).max()) if len(s4) == len(s0) else -1, n=[len(s0), len(s4), len(sm)])
    S.append(row); print('S', json.dumps(row), flush=True)
info['sym'] = S
for p in allps: Xs.pop(('m4', p), None)
for k in [k for k in Xs if k[1] not in psN]: Xs.pop(k)
json.dump(info, open(os.path.join(HERE, f'pert24_{TAG}.json'), 'w'), indent=1); res('partS')
# ---------- Part N
Z = np.load(os.path.join(DATA, 'basis.npz')); Qs = [Z[f'Q{i}'] for i in range(4)]; Pi1 = Z['Pi1']; del Z
class _D(Data):
    def __init__(self): self.Pi1 = Pi1; self.Qs = Qs
dd = _D()
def PVc(M): return dd.PVfull(M.real.copy()) + 1j * dd.PVfull(M.imag.copy())
def Gfull(X, t):   # lean: real and imaginary parts separately (G = X diag(w) X^* is Hermitian by construction)
    w = dw(X); Xr = np.ascontiguousarray(X.real); Xi = np.ascontiguousarray(X.imag)
    Gr = (Xr * w) @ Xr.T + (Xi * w) @ Xi.T; Gr[np.diag_indices(n)] -= t / n; Gr = dd.PVfull(Gr)
    Gi = (Xi * w) @ Xr.T - (Xr * w) @ Xi.T; Gi = dd.PVfull(Gi)
    G = np.empty((n, n), complex); G.real = Gr; del Gr; G.imag = Gi; del Gi; return G
def win(p): return 'w715_75' if p <= 0.815 else ('cb3_81_1335' if p <= 1.33 else 'a3_14865')
def opn(M):
    v = sla.eigsh(M, k=1, which='LM', return_eigenvectors=False, tol=1e-6); return float(np.abs(v).max())
N = []
for p in psN:
    nm = win(p); w = np.load(os.path.join(DATA, nm + '.npz')); L = dd.full([w[f'L0_{b}'] for b in range(4)]); del w
    Gc = Gfull(Xs['c0', p], taus['c0']); row = dict(psi=p, L=nm, Gc_imag=float(np.abs(Gc.imag).max()), Gc_op=opn(Gc))
    M = Gc + L; row['lmin_c0'] = float(np.linalg.eigvalsh(M)[0]); del M; row['lmin_c0_noL'] = float(np.linalg.eigvalsh(Gc)[0])
    for tag in ('r1', 'r2', 'r4'):
        E = Gfull(Xs[tag, p], taus[tag]); E -= Gc
        r = dict(op=opn(E), fro=float(np.linalg.norm(E)), imag_op=opn(1j * np.ascontiguousarray(E.imag)), real_op=opn(np.ascontiguousarray(E.real)))
        E += Gc; E += L; r['lmin'] = float(np.linalg.eigvalsh(E)[0]); del E
        r['weyl_lower'] = row['lmin_c0'] - r['op']; r['actual_change'] = r['lmin'] - row['lmin_c0']; row[tag] = r
        print('N', p, tag, json.dumps(r), flush=True); res(f'N {p} {tag}')
    del Gc, L; N.append(row); print('N', json.dumps(row), flush=True)
    info['norms'] = N; json.dump(info, open(os.path.join(HERE, f'pert24_{TAG}.json'), 'w'), indent=1)
r_ = resource.getrusage(resource.RUSAGE_SELF); info.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024)
json.dump(info, open(os.path.join(HERE, f'pert24_{TAG}.json'), 'w'), indent=1); res('end')
