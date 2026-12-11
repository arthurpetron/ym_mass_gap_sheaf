import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""Optimise the cubic end kernel p for the mixed (p ends, k_4 interior) tail bound E (block_comb_mixed, float constants, b = 0)."""
import numpy as np, json, subprocess, math, tempfile
from scipy.optimize import minimize
from explore_p import *
HERE = os.path.dirname(os.path.abspath(__file__)); BCM = os.path.join(HERE, '..', 'a10', 'block_comb_mixed.py')
c3 = coef[:4].copy()
def E_of(c, nopt=2, keep=None):
    cs = consts(c)
    if not all(math.isfinite(v) for v in cs.values()): return 9.0, cs
    d = tempfile.mkdtemp(dir='/tmp')
    json.dump(dict(target='x', consts=cs), open(d+'/in.json', 'w'))
    subprocess.run([sys.executable, '-P', os.path.join(HERE, 'mk_consts.py'), d+'/in.json', 'x', d+'/c.json'], check=True, capture_output=True)
    subprocess.run([sys.executable, '-P', BCM, d+'/c.json', str(nopt), str(nopt), d+'/o.json'], check=True, capture_output=True)
    o = json.load(open(d+'/o.json'))
    return o['E_upper'], cs
start = json.load(open(os.path.join(HERE, 'opt_p_single.json')))
best = None
for st in start[:2]:
    z0 = np.array(st['c']) - c3
    f = lambda z: E_of(c3 + z)[0]
    r = minimize(f, z0, method='Nelder-Mead', options=dict(xatol=1e-6, fatol=1e-5, maxiter=int(sys.argv[2])))
    print('start', st['target'], 'E', r.fun, 'c', list(c3 + r.x), flush=True)
    if best is None or r.fun < best.fun: best = r
c = c3 + best.x; E3, cs = E_of(c, nopt=3)
out = dict(c=[float(q) for q in c], E_nopt3=E3, consts=cs)
json.dump(out, open(sys.argv[3], 'w'), indent=1); print(json.dumps(out))
