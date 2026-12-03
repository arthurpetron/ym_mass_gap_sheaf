"""Numeric check of ring symmetries of h at a twist: permutations of the 4 links x per-link inversion q -> q^{-1} (quaternion conj)
x per-link conjugation by fixed elements.  NUMERIC (float)."""
import numpy as np, sys, os, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
a, b = (float(sys.argv[1]), float(sys.argv[2])) if len(sys.argv) > 2 else (0.0, 0.0)
th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7, cut=1e-7); res('kern')
rng = np.random.default_rng(3); Q = rng.normal(size=(40, 4, 4)); Q /= np.linalg.norm(Q, axis=2)[:, :, None]
h0 = K.h(Q.reshape(-1, 16))[0]
inv = np.array([1, -1, -1, -1.])
out = []
for perm in itertools.permutations(range(4)):
    for msk in itertools.product([0, 1], repeat=4):
        Q2 = Q[:, list(perm), :].copy()
        for i in range(4):
            if msk[i]: Q2[:, i, :] *= inv
        h2 = K.h(Q2.reshape(-1, 16))[0]; e = float(np.max(np.abs(h2 - h0) / np.abs(h0)))
        if e < 1e-8: out.append((perm, msk, e))
print('symmetries (perm, inversion mask) with rel err < 1e-8:', len(out))
for o in out: print(o)
# slice-specific: does each slice-link choice map to link 0 under some found symmetry?
json.dump(dict(th=th, syms=[[list(p), list(m), e] for p, m, e in out]), open(f'results/sym_check_{a}_{b}.json', 'w'), indent=1); res('end')
