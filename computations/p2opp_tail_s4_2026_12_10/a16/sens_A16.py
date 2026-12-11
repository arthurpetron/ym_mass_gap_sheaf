"""A16 sensitivity of the honest product N_A(c_k) = min_c orbits(rho_Delta(c; L_D)) * slices(c_k -> c; L_Q) to the two
transport constants.  Only the first row (L_D = 2.61, L_Q = 2.536) is on proved constants; other rows are hypothetical (numeric).
Same arithmetic rules as cover_joint_A16.py.  Usage: python3 -P sens_A16.py out.json"""
from flint import arb, ctx
import json, math, sys
import numpy as np
ctx.prec = 110; A = 0.255; TAIL = 0.072575; PI = arb.pi()
def at(c): return (arb(str(c)).sqrt()).atan()
def slices(R, LQ):
    r = math.floor(float((R / arb(str(LQ))).lower()) * 1e6) / 1e6
    if r <= 0: return None
    return 1 + math.ceil(float(((PI / 2 - arb(str(r))) / (2 * arb(str(r)))).upper()))
def rho(c, LD): return math.floor(float(((arb('6.30') - 4 * arb(str(c)).atanh() - arb(str(TAIL))) / (28 * arb(str(LD)))).lower()) * 1e6) / 1e6
_oc = {}
def orbits(r):
    if r in _oc: return _oc[r]
    best = None
    for off in [(0, 0), (r / 2, r / 2), (r, 0), (r / 2, 0), (0, r / 2)]:
        n = int(2 * A / r) + 4; I = np.arange(-n, n + 1); ii, jj = np.meshgrid(I, I, indexing='ij')
        a = r * (ii + jj) + off[0]; b = r * (ii - jj) + off[1]
        keep = (np.maximum(np.abs(a) - A, 0) + np.maximum(np.abs(b) - A, 0)) < r - 1e-12
        tol = 1e-9; key = lambda p: (round(p[0] / tol), round(p[1] / tol)); done = set(); no = 0
        for p in zip(a[keep], b[keep]):
            k = key(p)
            if k in done: continue
            done |= {k, key((p[1], p[0])), key((-p[0], -p[1])), key((-p[1], -p[0]))}; no += 1
        best = no if best is None else min(best, no)
    _oc[r] = best; return best
rows = [('proved: L_D 2.61 (A14), L_Q 2.536 (A15)', 2.61, 2.536), ('L_Q quotient floor 2.4335 (numeric)', 2.61, 2.4335),
        ('L_D float b=0 2.5915 (numeric)', 2.5915, 2.536), ('L_D 2.45 (hypothetical, -6%)', 2.45, 2.536),
        ('both floors-ish 2.45 / 2.4335 (hypothetical)', 2.45, 2.4335), ('L_Q = L2* 2.1467 (conjectural config sup)', 2.61, 2.1467)]
out = []
for lab, LD, LQ in rows:
    d = dict(label=lab, LD=LD, LQ=LQ, best={})
    for ck in (0.65, 0.70, 0.715):
        best = None
        for c in np.round(np.arange(ck + 0.0025, 0.8901, 0.0025), 4):
            N = slices(at(c) - at(ck), LQ)
            if N is None: continue
            p = orbits(rho(float(c), LD)) * N
            if best is None or p < best[0]: best = (p, float(c), orbits(rho(float(c), LD)), N)
        d['best'][str(ck)] = dict(product=best[0], c=best[1], orbits=best[2], slices=best[3])
    out.append(d); print(lab, {k: (v['product'], v['c'], v['orbits'], v['slices']) for k, v in d['best'].items()}, flush=True)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
