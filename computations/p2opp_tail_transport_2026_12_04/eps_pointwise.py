"""(A-i) Pointwise positivity comparison constants (arb, rigorous): per link k(x) = sum_s (s+1) w^{s(s+2)} U_s(x), x = cos(angle), w = 779/1000;
k_S = truncation s<=S.  eps_S = sup_{x in [-1,1]} |k(x)-k_S(x)|/k(x) by interval subdivision in x (Chebyshev U_s, no division by sin).
Series truncated at s = 60 with tail bound sum_{s>60} (s+1)^2 w^{s(s+2)} (|U_s| <= s+1).  Also inf k (= f_min) and where the sup sits."""
from flint import arb, arb_series, ctx
import json, math
ctx.prec = 120; w = arb(779) / 1000; SMAX = 60
c = lambda s: s * (s + 2)
coef = [(s + 1) * w ** c(s) for s in range(SMAX + 1)]
tail = sum((s + 1) ** 2 * w ** c(s) for s in range(SMAX + 1, SMAX + 40)) * 2
def U(s, x):                      # Chebyshev U_s by recurrence, arb interval x
    if s == 0: return arb(1)
    a, b = arb(1), 2 * x
    for _ in range(s - 1): a, b = b, 2 * x * b - a
    return b
def ks(x, lo, hi):                # sum_{lo<=s<=hi} coef_s U_s(x), recurrence shared
    tot = arb(0); a, b = arb(1), 2 * x
    for s in range(0, hi + 1):
        Us = arb(1) if s == 0 else (2 * x if s == 1 else None)
        if s >= 2: a, b = b, 2 * x * b - a; Us = b
        if s >= lo: tot += coef[s] * Us
    return tot
N = 4000; out = {}
kmin = None
for S in (2, 3, 4, 5, 6, 7):
    sup = arb(0); arg = None
    for i in range(N):
        xl = -1 + 2 * arb(i) / N; xh = -1 + 2 * arb(i + 1) / N; x = (xl + xh) / 2 + arb(0, 1.0 / N)   # interval cell
        k = ks(x, 0, SMAX) + arb(0, tail.upper()); kg = ks(x, S + 1, SMAX) + arb(0, tail.upper())
        if S == 2: kmin = k.lower() if kmin is None else min(kmin, k.lower())
        r = abs(kg).upper() / k.lower() if k.lower() > 0 else math.inf
        if arg is None or r > sup.upper(): sup = arb(r); arg = float(x.mid())
    e = sup.upper(); out[f'S={S}'] = dict(eps_upper=float(e), argmax_cos=arg, E32=float((1 + e) ** 32 - 1),
        dDelta=float(2 * math.log((1 + ((1 + e) ** 32 - 1)) / (1 - ((1 + e) ** 32 - 1)))) if (1 + e) ** 32 - 1 < 1 else None)
    print(S, out[f'S={S}'], flush=True)
out['k_min_lower'] = float(kmin); out['k_e'] = float(sum((s + 1) ** 2 * w ** c(s) for s in range(SMAX + 1)).mid())
json.dump(out, open('eps_pointwise.json', 'w'), indent=1)
