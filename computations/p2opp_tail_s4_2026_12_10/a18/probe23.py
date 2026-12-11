"""A23 probe: S-fixed TWIST transport of the centre-twist multipliers to an off-centre twist (TA, TB) in the ex model.
For psi on a grid: F(psi) = c P_V G0_tw(psi) + P_V G1_tw(psi) + L_centre (L_centre in V_perp, real, from data18), full 2744 complex Hermitian;
report lambda_min (float eigvalsh; NUMERIC probe, not a certificate).  Needs texb22.py output in env A18DATA_TW.
usage: probe23.py c psi1,psi2,... name1 [name2 ...]"""
import numpy as np, sys, os, json
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import Kern, mode_tensor, phis_q
import kern as KM
sys.argv = argv
TA = float(os.environ['TA']); TB = float(os.environ['TB']); OUTTW = os.environ['A18DATA_TW']
def _ex_block(key, th):
    assert abs(th[0] - np.pi / 2 - TA) < 1e-15 and abs(th[1] - np.pi / 2 - TB) < 1e-15
    off = np.load(os.path.join(OUTTW, 'texb_SP4_off.npy')); tot = int(off[-1]); b = KM.keys.index(key); m = len(KM.BLK[key])
    with open(os.path.join(OUTTW, 'texb_SP4.bin'), 'rb') as f:
        f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
KM.ex_block = _ex_block
sys.path.insert(0, HERE); from common18 import *          # centre data18 (basis Q_b, Pi1, multipliers)
c = float(sys.argv[1]); ps = [float(x) for x in sys.argv[2].split(',')]; names = sys.argv[3:]
S0 = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0'])
K = Kern([(np.pi / 2 + TA, np.pi / 2 + TB)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2; del K
Z = np.load(os.path.join(DATA, 'basis.npz')); Qs = [Z[f'Q{i}'] for i in range(4)]; Pi1 = Z['Pi1']; del Z
class _D(Data):
    def __init__(self): self.Pi1 = Pi1; self.Qs = Qs
dd = _D()
def PVc(M): return dd.PVfull(M.real.copy()) + 1j * dd.PVfull(M.imag.copy())
Lf = {}
for nm in names:
    w = np.load(os.path.join(DATA, nm + '.npz')); Lf[nm] = dd.full([w[f'L0_{b}'] for b in range(4)]); del w
rows = []
for p in ps:
    X = np.tensordot(W, phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0], axes=([S0], [0])).reshape(n, -1)
    G = c * (X[:, :1] @ X[:, :1].conj().T) - X[:, 1:] @ X[:, 1:].conj().T; G[np.diag_indices(n)] -= tail / n; del X
    G = 0.5 * (G + G.conj().T); G = PVc(G); row = dict(psi=p, imag_rel=float(np.abs(G.imag).max() / np.abs(G).max()))
    row['lmin_noL'] = float(np.linalg.eigvalsh(G)[0])
    for nm in names: row[nm] = float(np.linalg.eigvalsh(G + Lf[nm])[0])
    rows.append(row); print(row, flush=True); del G
json.dump(dict(c=c, twist_offset=[TA, TB], rows=rows), open(os.path.join(HERE, f'probe23_{os.environ.get("TAG", "tw")}.json'), 'w'), indent=1); res('end')
