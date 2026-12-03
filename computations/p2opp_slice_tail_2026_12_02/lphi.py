"""L_phi = sup_q sup_{|v|=1} || k^{1/2} d_v phi(q) ||  (per link, S^3 geodesic units) and ||k^{1/2} phi||^2 per link.  NUMERIC (exact up to float)."""
import numpy as np, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); from blocks import P
idx = P.net.idx; wk = np.array([P.net.w ** P.net.c[P.net.idx.index((s, 0, 0))] for s, a, b in idx])     # per-feature K weight (diag K per link)
rng = np.random.default_rng(0); q = rng.normal(size=(400, 4)); q /= np.linalg.norm(q, axis=1)[:, None]
ph = phis_q(q); n2 = (np.abs(ph) ** 2 * wk).sum(1); e = 1e-6; best = 0
for v in rng.normal(size=(30, 4)):
    vv = v - (q @ v)[:, None] * q; vv /= np.linalg.norm(vv, axis=1)[:, None]
    d = (phis_q(q + e * vv) - phis_q(q - e * vv)) / (2 * e); best = max(best, float(np.sqrt((np.abs(d) ** 2 * wk).sum(1)).max()))
out = dict(norm2_khphi_per_link=[float(n2.min()), float(n2.max())], L_phi=best, wk=wk.tolist())
print(json.dumps(out)); json.dump(out, open('results/lphi.json', 'w'), indent=1)
