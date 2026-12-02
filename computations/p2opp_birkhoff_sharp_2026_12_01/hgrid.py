"""Static-twist grid: H(th) = sup over slice (24^3 grid + local opt) and over 600 random + local opt of h.  NUMERIC."""
import numpy as np, sys, json
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import *
from scipy.optimize import minimize
pts = json.loads(sys.argv[1]); tag = sys.argv[2]; out = []
for a, b in pts:
    th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7)
    def hv(Q): hh, tl, u2 = K.h(Q); return hh + tl
    S = slice_pts(24).reshape(-1, 16); hS = hv(S); R = np.random.default_rng(1).normal(size=(600, 16)); hR = hv(R)
    best = -1
    for x0 in [S[i] for i in np.argsort(-hS)[:3]] + [R[i] for i in np.argsort(-hR)[:3]]:
        r = minimize(lambda q: -hv(q[None])[0], x0, method='L-BFGS-B'); best = max(best, -r.fun)
    Tl = sorted(np.concatenate(list(K.Tspec.values())), key=lambda x: -abs(x))
    o = dict(a=a, b=b, H=float(best), slice_grid=float(hS.max()), random=float(hR.max()), bound=float(4 * np.arctanh(best)), gap_ratio=float(Tl[1] / Tl[0]))
    print(json.dumps(o), flush=True); out.append(o); json.dump(out, open(f'results/hgrid_{tag}.json', 'w'))
res('end')
