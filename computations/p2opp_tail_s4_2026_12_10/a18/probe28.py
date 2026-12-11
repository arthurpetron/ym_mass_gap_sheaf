"""A28 single-psi dual / primal c-probe at a K-real data set (DATA25, BTAG).  usage: probe28.py Lfile psi TAG
(1) dG/dc: A' = U^* P_V(x0 x0^*) U (x0 = Perron mode vector at psi, recomputed from the kernel at the build twist); spectrum, rank, PSD.
(2) P_V(I) vs I, P_V self-adjointness probe.
(3) Dual witness: Ybar = softmin-weighted bottom eigvecs of G'+L (L = A27 ascent end), Yp = P_V(Ybar) (K-real), Yf = Yp + delta I (delta = -lmin(Yp)+),
    Yf in V and PSD, so for EVERY L in V_perp: lmin(G'(c)+L) <= Tr(Yf G'(c))/Tr(Yf) = b0 + (c - 0.715) b1  (rigorous* float, single psi).
    A few alternating rounds Y <- P_V(PSDpart(Y)) to sharpen.  (4) primal lower bounds lmin(G'(c)+L) for a c list (numeric)."""
import numpy as np, sys, os, json, resource, time
import scipy.linalg as sl
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
argv = sys.argv; Lfile, psi, TAG = argv[1], float(argv[2]), argv[3]
sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import Kern, mode_tensor, phis_q
import kern as KM
sys.argv = argv
_TA = float(os.environ['TA']); _TB = float(os.environ['TB']); TEXB = os.environ['TEXB']
def _ex_block(key, th):
    assert abs(th[0] - np.pi / 2 - _TA) < 1e-15 and abs(th[1] - np.pi / 2 - _TB) < 1e-15
    off = np.load(os.path.join(TEXB, 'texb_SP4_off.npy')); tot = int(off[-1]); b = KM.keys.index(key); m = len(KM.BLK[key])
    with open(os.path.join(TEXB, 'texb_SP4.bin'), 'rb') as f:
        f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
KM.ex_block = _ex_block
from common25 import *
TA, TB = BINFO['twist_offset']; assert abs(TA - _TA) < 1e-15 and abs(TB - _TB) < 1e-15; c0 = float(BINFO['c']); out = dict(btag=BTAG, twist=[np.pi / 2 + TA, np.pi / 2 + TB], psi=psi, Lfile=Lfile, c0=c0); t00 = time.time()
S0 = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0'])
K = Kern([(np.pi / 2 + TA, np.pi / 2 + TB)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); del K
X = np.tensordot(W, phis_q(np.array([np.sin(psi), 0, np.cos(psi), 0]))[0], axes=([S0], [0])).reshape(n, -1); del W
x0 = X[:, 0].copy(); out['m_modes'] = int(X.shape[1]); out['x0_norm2'] = float(np.vdot(x0, x0).real); out['xk_norm2_sum'] = float(np.sum(np.abs(X[:, 1:]) ** 2)); del X
xr = np.ascontiguousarray(x0.real); xi = np.ascontiguousarray(x0.imag)
Ar = dd.PVfull(np.outer(xr, xr) + np.outer(xi, xi)); Ai = dd.PVfull(np.outer(xi, xr) - np.outer(xr, xi)); A, lk = kreal(Ar, Ai); del Ar, Ai
A = 0.5 * (A + A.T); out['A_kreal_leak'] = lk; res('A')
ea = np.linalg.eigvalsh(A); out['A_eigs_top8'] = ea[-8:].tolist(); out['A_eigs_bottom4'] = ea[:4].tolist(); out['A_rank_1e-10rel'] = int(np.sum(np.abs(ea) > 1e-10 * np.abs(ea).max()))
out['A_trace'] = float(np.trace(A)); out['A_PSD'] = bool(ea[0] > -1e-12 * ea[-1])
PI = dd.PVfull(np.eye(n)); out['PV_I_minus_I_max'] = float(np.abs(PI - np.eye(n)).max()); out['PV_I_trace'] = float(np.trace(PI)); del PI
rng = np.random.default_rng(1); R1 = rng.normal(size=(n, n)); R2 = rng.normal(size=(n, n)); out['PV_selfadj_defect'] = float((np.sum(dd.PVfull(R1) * R2) - np.sum(R1 * dd.PVfull(R2))) / np.sqrt(np.sum(R1 * R1) * np.sum(R2 * R2))); del R1, R2
G = Gp(psi); out['trG'] = float(np.trace(G)); out['lmin_G'] = float(sl.eigh(G, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0])
L = np.fromfile(os.path.join(DATA25, Lfile), dtype=np.float64).reshape(n, n); out['PV_L_fro'] = PV_fro(L); res('loaded')
def lmin(Mx): return float(sl.eigh(Mx, eigvals_only=True, subset_by_index=[0, 0], driver='evr', overwrite_a=True, check_finite=False)[0])
out['primal'] = []
for c in (0.715, 0.80, 0.90, 0.9149, 1.0, 1.2, 1.5, 2.0, 5.0, 10.0, 100.0, 1e4):
    Mx = G + L + (c - c0) * A; v = lmin(Mx); del Mx; out['primal'].append(dict(c=c, lmin_GcL=v)); print('primal', c, v, flush=True)
Mx = G + L; ev, V = sl.eigh(Mx, subset_by_index=[0, 31], driver='evr', overwrite_a=True, check_finite=False); del Mx
out['GL_bottom32'] = ev.tolist(); out['x0dir_weight_bottom8'] = [float(V[:, k] @ A @ V[:, k]) for k in range(8)]
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def bound(Yp, tag):
    e = np.linalg.eigvalsh(Yp); dl = max(0.0, -e[0]) * (1 + 1e-9) + 1e-14 * abs(e[-1]); tr = float(np.trace(Yp)) + n * dl
    a0 = float(np.sum(Yp * G)) + dl * out['trG']; a1 = float(np.sum(Yp * A)) + dl * out['A_trace']
    r = dict(tag=tag, delta=dl, Yp_lmin=float(e[0]), Yp_lmax=float(e[-1]), trYf=tr, b0=a0 / tr, b1=a1 / tr, c_dual=(c0 - a0 / a1) if a1 > 0 else None)
    print('dual', r, flush=True); return r
out['dual'] = []; best = None
for T in (None, 1e-6, 3e-6, 1e-5):
    if T is None: wt = np.zeros(len(ev)); wt[0] = 1.0
    else: wt = np.exp(-(ev - ev[0]) / T)
    wt /= wt.sum(); Yb = (V * wt) @ V.T; out['dual'].append(dict(T=T, TrYbar_GL=float(wt @ ev), TrYbar_A=float(np.sum(Yb * A))))
    Yp = PVk(Yb); del Yb; r = bound(Yp, f'T={T}'); out['dual'][-1].update(r)
    if best is None or r['b0'] < best[0]: best = (r['b0'], T, Yp.copy())
    del Yp
Y = best[2]; out['alt'] = []
for it in range(6):
    e, U_ = np.linalg.eigh(Y); pos = np.clip(e, 0, None); Y = (U_ * pos) @ U_.T; del U_; Y /= np.trace(Y); Y = PVk(Y); r = bound(Y, f'alt{it}'); out['alt'].append(r)
    if r['b0'] < best[0]: best = (r['b0'], 'alt', Y.copy())
out['best_b0'] = best[0]; out['best_from'] = str(best[1])
Y = best[2]; out['best_Yf_residual_PVperp_fro'] = float(np.linalg.norm(Y - PVk(Y)))
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'probe28_{TAG}.json'), 'w'), indent=1); print(json.dumps({k: v for k, v in out.items() if k not in ('primal', 'dual', 'alt')})); res('end')

