"""A18 recheck helper: absolute off-block (Z2xZ2 leakage) Frobenius norm of P_V(A_k) for every Fourier coefficient k and part (Perron 0, rest 1).
The blocks drop this part; verify18b.py adds delta(psi) <= sum_k |w_k(psi)| (c ||O0_k||_F + ||O1_k||_F) <= sum_k (c ||O0_k|| + ||O1_k||) as an
eigenvalue allowance (Weyl, ||.||_op <= ||.||_F).  NUMERIC (float).  usage: leak18.py"""
import numpy as np, os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common18 import *
Z = np.load(os.path.join(DATA, 'basis.npz')); Pi1 = Z['Pi1']; Qs = [Z[f'Q{i}'] for i in range(4)]; del Z
class _D(Data):
    def __init__(self): self.Pi1 = Pi1; self.Qs = Qs
dd = _D(); out = {}
for part in (0, 1):
    A = np.load(os.path.join(DATA, f'A{part}.npz')); o = []
    for k in range(9):
        Mf = dd.PVfull(dd.full([A[f'{k}_{b}'] for b in range(4)])); tot = float(np.linalg.norm(Mf)) ** 2
        Bl = dd.blocks(Mf); del Mf; inb = sum(float(np.linalg.norm(B)) ** 2 for B in Bl); del Bl
        o.append(float(np.sqrt(max(tot - inb, 0.0)))); print(part, k, o[-1], 'rel', o[-1] / max(tot, 1e-300) ** 0.5, flush=True)
    out[f'off{part}'] = o; del A
json.dump(out, open(os.path.join(HERE, 'leak18.json'), 'w'), indent=1); res('end')
