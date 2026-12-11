"""A17: Lemma C16 cover count for the mixed (p ends, k_4 interior) model. Same rules/geometry as a16/cover_joint_A16.py
(arb radii, r floored at 1e-6, N = 1 + ceil((pi/2 - r)/(2r)), A14 diamond lattice, L3 orbits), with
TAIL = Delta shift of the model (A17: 0.772383..., rigorous), c_t = tanh((6.30 - TAIL)/4), and psi constant LQ for the
end kernel p (proved: pointwise L_p <= 3.3783 via Lemma P'(iii); hypothetical rows use the k_4 quotient value 2.536).
usage: cover_A17.py TAIL out.json"""
import sys, os, json, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'a16'))
from flint import arb, ctx
import numpy as np
ctx.prec = 110
A = 0.255; LD = 2.61; PI = arb.pi()
TAIL = sys.argv[1]
CT = ((arb('6.30') - arb(TAIL)) / 4).tanh(); ctf = math.floor(float(CT.lower()) * 1e5) / 1e5
def at(c): return (arb(str(c)).sqrt()).atan()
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
def rho_delta(c):
    v = (arb('6.30') - 4 * arb(str(c)).atanh() - arb(TAIL)) / (28 * arb(str(LD)))
    return math.floor(float(v.lower()) * 1e6) / 1e6
def count(LQs, cks):
    LQ = arb(LQs); res = {}
    def slices_from_R(R):
        r = math.floor(float((R / LQ).lower()) * 1e6) / 1e6
        if r <= 0: return None, r
        q = (PI / 2 - arb(str(r))) / (2 * arb(str(r))); return 1 + math.ceil(float(q.upper())), r
    for ck in cks:
        rows = []
        for c in np.round(np.arange(ck + 0.0025, ctf, 0.0025), 4):
            if rho_delta(float(c)) < 2e-3: continue
            N, r = slices_from_R(at(c) - at(ck))
            if N is None: continue
            rd = rho_delta(float(c)); o = orbits(rd)
            rows.append(dict(c=float(c), rho_twist=rd, orbits=o[0], r_psi=r, slices=N, product=o[0] * N))
        best = min(rows, key=lambda d: d['product']) if rows else None
        res[str(ck)] = best; print('LQ=%s c_k=%g best' % (LQs, ck), best, flush=True)
    return res
out = dict(TAIL=TAIL, c_t=ctf, LD=LD)
print('c_t =', ctf, flush=True)
cks = (0.60, 0.65, 0.70, 0.715, 0.72, 0.75)
out['proved_Lp_3.3783'] = count('3.3783', cks)
out['hyp_LQ_2.536'] = count('2.536', cks)
json.dump(out, open(sys.argv[2], 'w'), indent=1)
