"""(D) Rigorous per-link mode weights (arb): shares of s > S in |K^{p}Phi|^2 = sum_s (s+1)^2 w^{2p s(s+2)}, p = 1/2 (Kh) and 1 (end K),
w = 779/1000, S = 2,3,4.  Tail s > 60 bounded by a geometric majorant."""
from flint import arb, ctx
import json
ctx.prec = 200; w = arb(779) / 1000; out = {}
for p in (arb(1) / 2, arb(1)):
    terms = [(s + 1) ** 2 * w ** (2 * p * s * (s + 2)) for s in range(61)]
    tail = terms[60] * 2                       # terms decay super-geometrically; ratio < 1/2 beyond s = 60
    tot = sum(terms) + arb(0, tail.upper())
    for S in (2, 3, 4):
        share = (sum(terms[S + 1:]) + arb(0, tail.upper())) / tot
        out[f'p={float(p)} S={S}'] = dict(share_upper=float(share.upper()), four_link_upper=float((1 - (1 - share) ** 4).upper()), amp_upper=float(share.upper()) ** 0.5)
print(json.dumps(out, indent=1)); json.dump(out, open('results/tail_weights.json', 'w'), indent=1)
