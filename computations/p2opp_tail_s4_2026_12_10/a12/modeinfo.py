"""A12: signs of s_k (ex model) in mode_tensor column order, and charge block of each X column (psi=0 slice). NUMERIC."""
import numpy as np, sys, os, json
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02')
sys.argv = [sys.argv[0], 'noop', 'x']
import k3
from famsdp import Kern
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7)
sg = []
for key, I, Uu, s, Wm in K.modes:
    for j in range(len(s)):
        if s[j] == K.s0 and j == 0 and key == K.k0[0]: sg.insert(0, float(np.sign(s[j])) * abs(s[j]) / K.s0)
        else: sg.append(float(np.sign(s[j])) * abs(s[j]) / K.s0)
sg = np.array(sg)
st = k3.structure(); X = np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['X']
blk = []
for k in range(X.shape[1]):
    nz = np.flatnonzero(np.abs(X[:, k]) > 1e-13 * np.abs(X[:, k]).max()); b = np.unique(st['bid'][nz]); blk.append(b.tolist())
out = dict(n_modes=len(sg), n_neg=int((sg < 0).sum()), neg_max_abs=float(np.abs(sg[sg < 0]).max()) if (sg < 0).any() else 0.0,
           perron_block=blk[0], n_in_perron_block=int(sum(1 for b in blk if b == blk[0])), multi_block_cols=int(sum(1 for b in blk if len(b) > 1)),
           block_sizes=[int(x) for x in st['nbs']])
np.savez(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'modeinfo.npz'), sg=sg, blk0=np.array([b == blk[0] for b in blk]), blkid=np.array([b[0] for b in blk]))
print(json.dumps(out))
