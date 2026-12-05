"""NUMERIC: sampled min over free links of g = Phi_F^T C conj Phi_F at psi (upper bound on the SDP value n*lambda*), Haar + local refine."""
import numpy as np, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from grt_common import *
from scipy.optimize import minimize
ps, r = float(sys.argv[1]), float(sys.argv[2]); C = np.load(os.path.join(HERE, f'grt_C_{ps}_{r}.npy'))
rng = np.random.default_rng(2); Q = rng.normal(size=(20000, 3, 4)); Q /= np.linalg.norm(Q, axis=2)[:, :, None]
g = np.concatenate([evalq(C, Q[i:i + 2000]) for i in range(0, 20000, 2000)]); o = np.argsort(g)[:6]; loc = []
for i in o:
    res = minimize(lambda z: evalq(C, (z.reshape(1, 3, 4) / np.linalg.norm(z.reshape(3, 4), axis=1)[None, :, None]))[0], Q[i].ravel(), method='Nelder-Mead', options=dict(maxfev=3000))
    loc.append(float(res.fun))
out = dict(psi=ps, r=r, g_min_random=float(g.min()), g_min_local=min(loc), lam_upper=min(loc) / n); print(out); json.dump(out, open(os.path.join(HERE, f'gmin_{ps}_{r}.json'), 'w'), indent=1)
