"""A15: psi-slice counts from Lemma P' with the quotient-sphere constant of Lemma Q-dual (rigorous arb arithmetic, same rule as A14 psi_grid_P14.py).
r = (atan sqrt c_t - atan sqrt c_k) / L, rounded DOWN at 6 decimals (arb lower bound); N = 1 + ceil((pi/2 - r)/(2r)) with pi upper bound."""
from flint import arb, ctx
import json, math, os
ctx.prec = 110; H = os.path.dirname(os.path.abspath(__file__))
ct = arb('0.91491'); PI = arb.pi(); out = dict(c_t='0.91491', rows=[])
def radius(ck, L):
    v = ((ct.sqrt()).atan() - (arb(str(ck)).sqrt()).atan()) / arb(str(L)); return math.floor(float(v.lower()) * 1e6) / 1e6
def N(r):
    q = (PI / 2 - arb(str(r))) / (2 * arb(str(r))); return 1 + math.ceil(float(q.upper()))
for lab, L, st in [('Lemma D (A14, arb)', 2.675, 'rigorous arithmetic'), ('Lemma Q-dual (A15, arb)', 2.536, 'rigorous arithmetic'),
                   ('quotient route, ridge primal (numeric)', 2.4335, 'numeric'), ('L2* config sup (A13, numeric)', 2.1467, 'numeric')]:
    row = dict(label=lab, L=L, status=st, counts={})
    for ck in (0.60, 0.65, 0.70, 0.715, 0.75, 0.80, 0.85, 0.88, 0.90):
        r = radius(ck, L); row['counts'][str(ck)] = dict(r=r, N=N(r))
    out['rows'].append(row); print(lab, L, [(ck, v['N']) for ck, v in row['counts'].items()])
json.dump(out, open(os.path.join(H, 'psi_grid_P15.json'), 'w'), indent=1)
