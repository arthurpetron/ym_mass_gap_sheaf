
"""E_4 with the rigorous constants (exact rational arithmetic; E_bound is a polynomial with nonnegative coefficients in (gamma, gamma2, eps),
hence monotone, so upper bounds on the constants give an upper bound on E).  dDelta = 2 log((1+E)/(1-E)) enclosed with mpmath iv."""
import sys, json
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as Fr
from comb_bound import E_bound
import mpmath
out = {}
for tag, g, g2 in [('rigorous', Fr('0.00345'), Fr('0.0029')), ('rigorous_g_numeric_g2', Fr('0.00345'), Fr('1.171e-5')), ('numeric', Fr('0.0033252'), Fr('1.171e-5'))]:
    E, F, nm = E_bound(g, g2, Fr('0.6391'))
    iv = mpmath.iv; iv.prec = 80
    Ei = iv.mpf([E.numerator, E.numerator])/E.denominator
    dD = 2*iv.log((1+Ei)/(1-Ei))
    out[tag] = dict(gamma=str(g), gamma2=str(g2), E_upper=float(E)+1e-15, dDelta_upper=float(dD.b), Delta_S4_allowed_lower=6.30-float(dD.b))
    print(tag, out[tag])
json.dump(out, open(sys.argv[1], 'w'), indent=1)
