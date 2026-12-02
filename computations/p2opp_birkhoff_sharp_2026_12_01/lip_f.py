"""Rigorous bound on L = sup_alpha |d/dalpha log f(alpha)| for the plaquette weight f(U) = sum_t (t+1) w^{t(t+2)} chi_t(U),
w = 779/1000, chi_t(alpha) = U_t(cos alpha) (Chebyshev 2nd kind).  With x = cos alpha: |df/dalpha| = sqrt(1-x^2) |F'(x)|.
Interval (arb ball) evaluation on a subdivision of [-1,1]; terms t <= 60 exact, tail t > 60 bounded by
sum (t+1)^2 w^{t(t+2)} (|U_t| <= t+1) and sum (t+1) w^{t(t+2)} t(t+1)(t+2)/3 (|U_t'| <= t(t+1)(t+2)/3).  RIGOROUS (arb)."""
from flint import arb, arb_poly, ctx
import json
ctx.prec = 300
w = arb(779) / 1000; T = 60
U = [arb_poly([1]), arb_poly([0, 2])]
for t in range(2, T + 1): U.append(arb_poly([0, 2]) * U[-1] - U[-2])
F = sum((arb_poly([(t + 1) * w ** (t * (t + 2))]) * U[t] for t in range(T + 1)), arb_poly([0]))
Fp = F.derivative()
tail0 = sum((t + 1) ** 2 * w ** (t * (t + 2)) for t in range(T + 1, T + 40)) * 2
tail1 = sum((t + 1) * w ** (t * (t + 2)) * t * (t + 1) * (t + 2) / 3 for t in range(T + 1, T + 40)) * 2
N = 40000; best = arb(0); fmin = None
for i in range(N):
    lo = arb(-1) + arb(2) * i / N; hi = arb(-1) + arb(2) * (i + 1) / N
    x = arb((lo + hi) / 2, (hi - lo) / 2 + arb(2) ** -280)
    s2 = 1 - x * x; s2 = arb(max(0, float(s2.lower())), 0) if False else s2
    num = abs(Fp(x)) + tail1; den = F(x) - tail0
    ub_s = (abs(s2).upper()).sqrt() if True else None
    r = arb(ub_s) * arb(num.upper()) / arb(den.lower())
    if den.lower() <= 0: raise SystemExit('F not bounded below on cell %d' % i)
    if r.upper() > best.upper(): best = arb(r.upper())
    if fmin is None or den.lower() < fmin: fmin = den.lower()
print(json.dumps(dict(L_upper=float(best.upper()) * (1 + 1e-15), F_min_lower=float(fmin), cells=N)))
