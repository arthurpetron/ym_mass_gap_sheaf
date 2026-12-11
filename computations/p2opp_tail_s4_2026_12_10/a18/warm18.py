"""Convert the ex9149 psi = 0 ADMM checkpoint (U(1) blocks, complex, original basis) to real Z2xZ2 blocks: Y, U -> Re, then the
diagonal isotypic blocks (= the group twirl).  Writes data18/warm_ex9149.npz.  NUMERIC (warm start only)."""
import numpy as np, sys, os
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H)
sys.argv = [sys.argv[0], 'noop']
import k3
st = k3.structure(); nbs = st['nbs']; boff = np.concatenate([[0], np.cumsum(nbs ** 2)])
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common18 import *
Z = np.load(os.path.join(DATA, 'basis.npz')); Qs = [Z[f'Q{i}'] for i in range(4)]; del Z
w = np.load(os.path.join(H, 'results/k3/ex9149/admm_ckpt.npz')); rho = float(w['rho']); it = int(w['it']); out = dict(rho=rho, it=it)
for key in ('Y', 'U'):
    v = w[key]; Mf = np.zeros((n, n))
    for b, I in enumerate(st['blocks']): Mf[np.ix_(I, I)] = v[boff[b]:boff[b + 1]].reshape(len(I), len(I)).real
    Mf = 0.5 * (Mf + Mf.T)
    for i, Q in enumerate(Qs): out[f'{key}{i}'] = Q.T @ Mf @ Q
    del Mf
np.savez(os.path.join(DATA, 'warm_ex9149.npz'), **out); print('rho', rho, 'it', it, 'trY', sum(np.trace(out[f'Y{i}']) for i in range(4)))
