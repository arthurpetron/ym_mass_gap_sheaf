"""A14: psi-slice counts from Lemma P' with the averaged constant of Lemma D (rigorous arb arithmetic for proved rows).
r = (atan sqrt c_t - atan sqrt c_k) / L, rounded DOWN at 6 decimals (arb lower bound); N = 1 + ceil((pi/2 - r)/(2r)) with pi upper bound."""
from flint import arb, ctx
import json, math, os
ctx.prec = 110; H = os.path.dirname(os.path.abspath(__file__))
J = json.load(open(os.path.join(H, 'rig_L2dir.json'))); Lrig = min(float(r['L2']) for r in J['runs'] if r['certified'] and r['b'] == 'knots')
Lb0 = min(float(r['L2']) for r in J['runs'] if r['certified'] and r['b'] == 'zero')
ct = arb('0.91491'); PI = arb.pi(); out = dict(c_t='0.91491', L_A14=Lrig, rows=[])
def radius(ck, L):
    v = ((ct.sqrt()).atan() - (arb(str(ck)).sqrt()).atan()) / arb(str(L)); return math.floor(float(v.lower()) * 1e6) / 1e6
def N(r):
    q = (PI / 2 - arb(str(r))) / (2 * arb(str(r))); return 1 + math.ceil(float(q.upper()))
for lab, L, st in [('L_4 (A13, arb)', 3.3909, 'rigorous arithmetic'), ('Lemma D, b = 0 (arb)', Lb0, 'rigorous arithmetic'), ('Lemma D, b-knots (arb)', Lrig, 'rigorous arithmetic'),
                   ('decoupled-route floor (Gaussian at pi, numeric)', 2.6556, 'numeric'), ('L2* config sup (A13, numeric)', 2.1467, 'numeric')]:
    for ck in (0.60, 0.65, 0.70, 0.715, 0.75, 0.80, 0.85, 0.88, 0.90):
        r = radius(ck, L); out['rows'].append(dict(L=lab, Lval=L, status=st, c_k=ck, r=r, slices=N(r))); print(out['rows'][-1])
json.dump(out, open(os.path.join(H, 'psi_grid_P14.json'), 'w'), indent=1)
