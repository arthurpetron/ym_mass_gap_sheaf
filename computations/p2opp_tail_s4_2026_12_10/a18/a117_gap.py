"""A117 (a117_gap.py): exact kernel spectrum around the hard eigen-cut (cut = 1e-7) of build25/famsdp Kern at a twist (pi/2+TA, pi/2+TB) from a texb22 cache (env TEXB).
kern.Kern keeps a mode iff |s| >= cut * s0 with s = lam^7 (7 links, lam = eigenvalue of the ex-model T-block ex_block(key, theta)).  Reports: number kept at cut 1e-7 (= build25 m_modes),
the nearest ratios |s|/s0 above (lam_+) and below (lam_-) the cut, all ratios in [1e-9, 1e-5] with block keys, and for each near-cut mode the norm ||x_k||^2 of its rank-one contribution
to G'(psi = pi/2) (columns of mode_tensor are sqrt(|s|/s0)-weighted, so dropping/adding mode k changes the pre-P_V G by exactly -x_k x_k^*, ||.|| = ||x_k||^2; P_V and K-real basis are
contractions/isometries, so this bounds the jump of G' when the mode crosses the cut).  NUMERIC (float64 eigh).  U(1)-false."""
import numpy as np, sys, os, json, resource, time
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import Kern, mode_tensor, phis_q
import kern as KM
sys.argv = argv
TA = float(os.environ['TA']); TB = float(os.environ['TB']); TEXB = os.environ['TEXB']; TAG = os.environ['GTAG']; t00 = time.time()
def _ex_block(key, th):
    assert abs(th[0] - np.pi / 2 - TA) < 1e-15 and abs(th[1] - np.pi / 2 - TB) < 1e-15
    off = np.load(os.path.join(TEXB, 'texb_SP4_off.npy')); tot = int(off[-1]); b = KM.keys.index(key); m = len(KM.BLK[key])
    with open(os.path.join(TEXB, 'texb_SP4.bin'), 'rb') as f:
        f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
KM.ex_block = _ex_block
CUT = 1e-7; K = Kern([(np.pi / 2 + TA, np.pi / 2 + TB)] * 7, cut=1e-10); s0 = abs(K.s0)
allr = sorted(((float(v / s0), str(k)) for k, s in K.allsv for v in s), reverse=True)
kept = [r for r, _ in allr if r >= CUT]; below = [r for r, _ in allr if r < CUT]
out = dict(twist=[np.pi / 2 + TA, np.pi / 2 + TB], s0=s0, n_kept_cut1e7=len(kept), lam_plus_ratio=min(kept), lam_minus_ratio=max(below) if below else None,
           gap_log10=float(np.log10(min(kept) / max(below))) if below else None, near=[(r, k) for r, k in allr if 1e-9 <= r <= 1e-5])
S0 = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); p = np.pi / 2; ph = phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0]; d = 14; jm = []
for key, I, U, s, Wm in K.modes:      # same column construction as common.mode_tensor, one near-cut mode at a time (memory)
    for j in range(len(s)):
        rt = float(abs(s[j]) / s0)
        if not (1e-9 <= rt <= 1e-5): continue
        v = np.zeros(d ** 4, complex); v[I] = U[:, j] * np.sqrt(rt); x = np.tensordot(v.reshape((d,) * 4), ph, axes=([S0], [0])); x2 = float((np.abs(x) ** 2).sum())
        jm.append(dict(ratio=rt, key=str(key), x2=x2, x2_over_ratio=x2 / rt))
out['near_mode_jump'] = sorted(jm, key=lambda z: -z['ratio'])
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'a117_gap_{TAG}.json'), 'w'), indent=1); print(json.dumps({k: out[k] for k in ('n_kept_cut1e7', 'lam_plus_ratio', 'lam_minus_ratio', 'gap_log10')}), 'DONE', flush=True)
