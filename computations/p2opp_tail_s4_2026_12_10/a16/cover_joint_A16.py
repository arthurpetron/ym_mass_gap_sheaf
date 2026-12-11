"""A16: honest combined S = 4 cover count (twist Delta-transport x psi h-transport), joint (twist, psi) h-level covers,
and a volume lower bound for any joint cover by Lemma-P'-type cells.  Rigorous arb arithmetic for radii and slice counts
(rule of A14 C / A15 C); twist-cover geometry is the A10/A14 diamond lattice (exact: diamonds of L1 radius r centred at
(r(i+j), r(i-j)) + off tile the plane; a centre is kept iff its diamond meets the closed box), with orbits under the L3 group
of order 4.  Usage: python3 -P cover_joint_A16.py out.json"""
from flint import arb, ctx
import json, math, sys
import numpy as np
ctx.prec = 110
A = 0.255                       # twist box [pi/2 +- A]^2
LQ = arb('2.536')               # A15 Lemma Q-dual (arb): |d atan sqrt h_e| <= LQ * |d psi|  (link 0)
LD = 2.61                       # A14 Lemma T-dir (arb): Delta(B_th') <= Delta(B_th) + 28 LD |dth|_1
TAIL = 0.072575                 # A8 S=4 tail allowance
CT = arb('0.91491'); PI = arb.pi()
def at(c): return (arb(str(c)).sqrt()).atan()
def slices_from_R(R):           # R = atan-margin available for psi transport (arb); r floored at 1e-6, N = 1 + ceil((pi/2 - r)/(2r))
    r = math.floor(float((R / LQ).lower()) * 1e6) / 1e6
    if r <= 0: return None, r
    q = (PI / 2 - arb(str(r))) / (2 * arb(str(r))); return 1 + math.ceil(float(q.upper())), r
def rho_delta(c):               # twist L1 radius from a centre with sup h <= c (Delta level), floored at 1e-6
    v = (arb('6.30') - 4 * arb(str(c)).atanh() - arb(str(TAIL))) / (28 * arb(str(LD)))
    return math.floor(float(v.lower()) * 1e6) / 1e6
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
out = dict(c_t='0.91491', LQ='2.536', LD=LD, tail=TAIL, A=A)
# (0) the A14 F / A15 E count (orbits(c) x slices(c -> c_t)), reproduced: it uses the margin c -> c_t twice
out['A15_E_rule'] = {}
for c in (0.70, 0.715):
    N, r = slices_from_R(at(0.91491) - at(c)); o = orbits(rho_delta(c))
    out['A15_E_rule'][str(c)] = dict(orbits=o[0], slices=N, product=o[0] * N)
print('A15 E rule (invalid):', out['A15_E_rule'], flush=True)
# (A) honest product: slices certify h <= c_k on the psi-line of each twist centre; P' transports to c (centre level);
#     Delta-transport in twist from c to the target.  N_A(c_k) = min_c orbits(rho(c)) * slices(c_k -> c).
out['A'] = {}
for ck in (0.60, 0.65, 0.70, 0.715, 0.72, 0.75):
    rows = []
    for c in np.round(np.arange(ck + 0.0025, 0.8901, 0.0025), 4):
        N, r = slices_from_R(at(c) - at(ck))
        if N is None: continue
        rd = rho_delta(float(c)); o = orbits(rd)
        rows.append(dict(c=float(c), rho_twist=rd, orbits=o[0], centres=o[1], r_psi=r, slices=N, product=o[0] * N))
    best = min(rows, key=lambda d: d['product'])
    out['A'][str(ck)] = dict(best=best, table=[d for d in rows if abs(d['c'] * 100 - round(d['c'] * 100)) < 1e-9])
    print('A c_k=%g best' % ck, best, flush=True)
# (B) joint h-level product: each twist cell (L1 radius rho, its own G-invariant e) x psi-slices at its centre;
#     h-level twist transport |d atan sqrt h_e| <= Ltw |dth|_1 (A13 C6); psi radius (R - Ltw rho)/LQ.
out['B'] = {}
def nb(ck, Ltw):
    R = at(0.91491) - at(ck); best = None
    rmax = float((R / arb(str(Ltw))).lower())
    for rho in np.linspace(rmax * 0.10, rmax * 0.98, 45):
        rho = math.floor(rho * 1e6) / 1e6
        N, r = slices_from_R(R - arb(str(Ltw)) * arb(str(rho)))
        if N is None: continue
        o = orbits(rho); p = o[0] * N
        if best is None or p < best['product']: best = dict(rho=rho, orbits=o[0], r_psi=r, slices=N, product=p)
    return best
for ck in (0.65, 0.70, 0.715):
    out['B'][str(ck)] = {}
    for lab, Ltw in [('pointwise 3.5*3.3010 (proved, A13 C6)', 3.5 * 3.3010), ('hypothetical 3.5*2.4335', 3.5 * 2.4335), ('hypothetical 3.5*1.0', 3.5)]:
        out['B'][str(ck)][lab] = nb(ck, Ltw); print('B c_k=%g %s' % (ck, lab), out['B'][str(ck)][lab], flush=True)
# (B') volume lower bound for ANY joint cover by cells {LQ|dpsi| + Ltw|dth|_1 <= R} (one global e):
#     cell volume 4ab^2/3 (a = R/LQ, b = R/Ltw), domain (pi/2)(2A)^2, orbits >= cells/4.
out['Bvol'] = {}
for ck in (0.65, 0.70, 0.715):
    R = at(0.91491) - at(ck); row = {}
    for lab, Ltw in [('pointwise', 3.5 * 3.3010), ('3.5*2.4335', 3.5 * 2.4335), ('3.5*1.0', 3.5)]:
        a = R / LQ; b = R / arb(str(Ltw)); cell = 4 * a * b * b / 3
        lb = (PI / 2) * (2 * arb(str(A))) ** 2 / cell / 4
        row[lab] = math.floor(float(lb.lower()))
    out['Bvol'][str(ck)] = row; print("B' volume lower bound c_k=%g" % ck, row, flush=True)
# break-even: largest Ltw at which the B' volume LOWER bound is below the best honest product N_A(c_k)
out['breakeven'] = {}
for ck in (0.65, 0.70, 0.715):
    NA = out['A'][str(ck)]['best']['product']; R = at(0.91491) - at(ck); a = R / LQ
    # (pi/2)(2A)^2 / (4 * 4 a b^2/3) = NA  ->  b^2 = 3 (pi/2)(2A)^2 / (16 a NA); Ltw = R/b
    b = ((3 * (PI / 2) * (2 * arb(str(A))) ** 2) / (16 * a * NA)).sqrt(); out['breakeven'][str(ck)] = float((R / b).upper())
    print('break-even Ltw (volume bound) c_k=%g: %.4f  (= 3.5 x %.4f)' % (ck, out['breakeven'][str(ck)], out['breakeven'][str(ck)] / 3.5), flush=True)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
