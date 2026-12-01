"""job (2) P3U: local minimisation of the static gap around the grid minimum (Nelder-Mead, S=4, then S=6 check). NUMERIC."""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from base_models import *
from scipy.optimize import minimize
M = P3U(4); cache = {}
def gap(x):
    M.set(*x); lam, _, _ = M.spectrum(k=2); return float(np.log(lam[0] / lam[1]))
best = []
for x0 in [(2 * np.pi, 0.0, 0.0), (np.pi / 4, 7 * np.pi / 4, np.pi), (2 * np.pi - 0.3, 0.3, 1.0), (np.pi, np.pi, np.pi), (3.0, 3.5, 2.5)]:
    r = minimize(gap, x0, method='Nelder-Mead', options=dict(xatol=1e-3, fatol=1e-6, maxfev=150))
    best.append((r.fun, r.x.tolist())); print(f'start {np.round(x0,3)} -> min gap {r.fun:.6f} at {np.round(r.x,4)} ({r.nfev} evals)', flush=True)
b = min(best); M6 = P3U(6); M6.set(*b[1]); lam, _, _ = M6.spectrum(k=2)
print(f'S=6 at best: gap {np.log(lam[0]/lam[1]):.6f}', flush=True)
json.dump(dict(label='NUMERIC', tag='U(1)-true', local_minima=best, S6_at_best=float(np.log(lam[0] / lam[1]))), open('results/p3u_refine.json', 'w'), indent=1)
res('end')
