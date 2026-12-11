import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, json, sys
from scipy.optimize import minimize
from explore_p import *
N0 = N
c3 = coef[:4].copy()
def pack(z): return c3 + z
targets = sys.argv[2].split(',')
def obj(z, which):
    c = pack(z); g = gfun(c); v = 0.0
    for t in which:
        if t == 'eps': v = max(v, float(np.max(np.abs(g)/K)))
        elif t == 'end2': v = max(v, max(class_sup(g, 2.25*kap1, it=2), class_sup(-g, 2.25*kap1, it=2)))
        elif t == 'v': v = max(v, max(class_sup(g, 3*kap1, it=2), class_sup(-g, 3*kap1, it=2)))
        elif t == 'L1': v = max(v, class_sup(np.abs(g), 3*kap1, it=2))
    return v
res = []
for t in targets:
    which = t.split('+')
    best = None
    for seed in range(3):
        z0 = np.random.default_rng(seed).normal(scale=0.02, size=4) if seed else np.zeros(4)
        r = minimize(obj, z0, args=(which,), method='Nelder-Mead', options=dict(xatol=1e-7, fatol=1e-7, maxiter=1500))
        if best is None or r.fun < best.fun: best = r
    c = pack(best.x)
    out = dict(target=t, obj=float(best.fun), c=[float(q) for q in c], consts=consts(c, lb=True))
    print(json.dumps(out), flush=True); res.append(out)
json.dump(res, open(sys.argv[3], 'w'), indent=1)
