"""A28 probe 2: the CORRECT rank-1 c-family.  With B = U^* x0 x0^* U (K-real part; x0 = Perron mode at psi) and Bperp = B - P_V(B) in V_perp,
G'(c) + [L + (c - c0) Bperp] = G'(c0) + L + (c - c0) B, a PSD update of rank <= 2 (Perron vector and its K-image).  So for any L in V_perp feasible at c0,
L + (c - c0) Bperp is feasible at every c >= c0 (feasibility monotone in c, proved), and lmin(G'(c0)+L+sB) is a primal lower bound on max_L lmin(G'(c)+L).
usage: probe28b.py Lfile psi TAG  (env DATA25 BTAG TA TB TEXB).  NUMERIC (float)."""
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
x0 = X[:, 0].copy(); del X; xr = np.ascontiguousarray(x0.real); xi = np.ascontiguousarray(x0.imag)
Br = np.outer(xr, xr) + np.outer(xi, xi); Bi = np.outer(xi, xr) - np.outer(xr, xi); B, lk = kreal(Br, Bi); B = 0.5 * (B + B.T); out['B_kodd_fro'] = lk
Ar = dd.PVfull(Br); del Br; Ai = dd.PVfull(Bi); del Bi; A, _ = kreal(Ar, Ai); del Ar, Ai; A = 0.5 * (A + A.T)
eb = np.linalg.eigvalsh(B); out['B_eigs_top3'] = eb[-3:].tolist(); out['B_eigs_bottom2'] = eb[:2].tolist(); out['x0_norm2'] = float(np.vdot(x0, x0).real)
ea = np.linalg.eigvalsh(A); out['A_eigs_top4'] = ea[-4:].tolist(); out['A_eigs_bottom4'] = ea[:4].tolist(); out['A_trace'] = float(np.trace(A)); out['B_trace'] = float(np.trace(B))
out['A_rank_rel1e-10'] = int(np.sum(np.abs(ea) > 1e-10 * np.abs(ea).max())); out['A_minus_B_fro'] = float(np.linalg.norm(A - B)); out['Bperp_fro'] = out['A_minus_B_fro']
out['PV_A_minus_A_fro'] = PV_fro(A) - 0.0
del A; res('B')
G = Gp(psi); L = np.fromfile(os.path.join(DATA25, Lfile), dtype=np.float64).reshape(n, n); G += L; del L
ev = sl.eigh(G, eigvals_only=True, subset_by_index=[0, 5], driver='evr', check_finite=False); out['GL_bottom6'] = ev.tolist()
out['scan'] = []
for c in (0.715, 0.80, 0.9149, 1.0, 1.5, 2.0, 5.0, 10.0, 100.0, 1e4, 1e6):
    M = G + (c - c0) * B; e = sl.eigh(M, eigvals_only=True, subset_by_index=[0, 2], driver='evr', overwrite_a=True, check_finite=False); del M
    out['scan'].append(dict(c=c, lmin=float(e[0]), l2=float(e[1]), l3=float(e[2]))); print(out['scan'][-1], flush=True)
B.tofile(os.path.join(DATA25, f'B28_{TAG}.bin'))
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'probe28b_{TAG}.json'), 'w'), indent=1); print(json.dumps({k: v for k, v in out.items() if k != 'scan'})); res('end')

