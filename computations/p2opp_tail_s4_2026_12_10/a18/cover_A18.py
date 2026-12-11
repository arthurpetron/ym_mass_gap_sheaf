"""A18: certificate counts when each twist centre carries a psi-UNIFORM certificate at level c_k (no psi margin; Lemma C16 with c = c_k):
N = orbits(rho_Delta(c_k)) x pieces, pieces = ceil((pi/2) / ell) psi-intervals of certified length ell per centre (h even about 0 and pi/2).
rho_Delta(c) = (6.30 - 4 artanh c - TAIL)/(28 L_D), L_D = 2.61 (Lemma T-dir, proved), A14 diamond lattice, L3 orbits (same code as a17/cover_A17.py).
Arb radii floored at 1e-6 (rigorous arithmetic).  usage: cover_A18.py out.json"""
import sys, os, json, math
from flint import arb, ctx
import numpy as np
ctx.prec = 110
A = 0.255; LD = 2.61; PI = arb.pi()
_oc = {}
def orbits(r):
    if r in _oc: return _oc[r]
    best = None
    for off in [(0, 0), (r / 2, r / 2), (r, 0), (r / 2, 0), (0, r / 2)]:
        n = int(2 * A / r) + 4; I = np.arange(-n, n + 1)
        ii, jj = np.meshgrid(I, I, indexing='ij')
        a = r * (ii + jj) + off[0]; b = r * (ii - jj) + off[1]
        keep = (np.maximum(np.abs(a) - A, 0) + np.maximum(np.abs(b) - A, 0)) < r - 1e-12
        P = np.stack([a[keep], b[keep]], 1); tol = 1e-9
        key = lambda p: (round(p[0] / tol), round(p[1] / tol)); done = set(); no = 0
        for p in P:
            k = key(p)
            if k in done: continue
            done |= {k, key((p[1], p[0])), key((-p[0], -p[1])), key((-p[1], -p[0]))}; no += 1
        if best is None or no < best[0]: best = (no, len(P))
    _oc[r] = best; return best
def rho_delta(c, TAIL):
    v = (arb('6.30') - 4 * arb(str(c)).atanh() - arb(TAIL)) / (28 * arb(str(LD)))
    return math.floor(float(v.lower()) * 1e6) / 1e6
def pieces(ell):
    if ell is None: return 1
    return math.ceil(float((PI / 2 / arb(str(ell))).upper()))
out = {}
# tails: A17 shift (rigorous; Lemma X(iv): sharp given E alone) and two CONJECTURAL Lemma-X/Birkhoff tails (A18 C: end first-order part
# 0.154 contracted by t = tanh(Delta_sub/4); t = 0.918 (Delta_sub <= 6.3) -> 0.72, t = 0.66 (Delta_sub ~ 3.2 sampled) -> 0.56)
tails = {'A17_rigorous_0.772384': '0.772383171542891', 'conj_t0.918_0.72': '0.72', 'conj_t0.66_0.56': '0.56'}
ells = {'full_line': None, '0.45': 0.45, '0.3': 0.3, '0.06': 0.06, 'S-fixed_0.027': 0.027}
for tn, T in tails.items():
    out[tn] = {}
    for ck in (0.60, 0.65, 0.70, 0.715, 0.72, 0.75, 0.80):
        rd = rho_delta(ck, T); o = orbits(rd)[0]
        out[tn][str(ck)] = dict(rho_twist=rd, orbits=o, **{f'N_{k}': o * pieces(v) for k, v in ells.items()})
        print(tn, ck, out[tn][str(ck)], flush=True)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
