
"""arb lower bound for gamma2_4 at the configuration c0 = c1 = e, c2 = c3 = -e:
J2/I = int k>(a)^2 k(pi-a)^2 sin^2 a da / int k(a)^2 k(pi-a)^2 sin^2 a da  (positive integrand, so no sign issue).
This is a rigorous LOWER bound on gamma2_4 (sup over configurations). Corrects the numeric 1.171e-5 of Addendum 4."""
from flint import arb, acb, ctx
import json, sys
ctx.prec = 128; w = arb(779)/1000; SMAX = 60
coef = [(s+1)*w**(s*(s+2)) for s in range(SMAX+1)]
tail = arb(0, (sum(arb((s+1)**2)*w**(s*(s+2)) for s in range(SMAX+1, SMAX+40))*2).upper())
def ks(x, lo):
    tot = x*0; a = x*0+1; b = 2*x
    for s in range(0, SMAX+1):
        if s == 0: Us = a
        elif s == 1: Us = b
        else: a, b = b, 2*x*b - a; Us = b
        if s >= lo: tot += coef[s]*Us
    return tot + tail
# numerator uses k_>^2, denominator k^2:
def gnum(a, an):
    c = a.cos(); s2 = a.sin()**2; km = ks(-c, 0); kg = ks(c, 5); return kg*kg*km*km*s2
def gden(a, an):
    c = a.cos(); s2 = a.sin()**2; km = ks(-c, 0); k = ks(c, 0); return k*k*km*km*s2
Jn = acb.integral(gnum, 0, arb.pi()); Jd = acb.integral(gden, 0, arb.pi())
q = Jn.real/Jd.real
print('gamma2_4 >= ', q.str(12), ' lower', float(q.lower()))
json.dump({'gamma2_4_coincident_c0=c1=e_c2=c3=-e': q.str(20), 'lower': float(q.lower()), 'note': 'series to s=60 plus tail ball'}, open(sys.argv[1], 'w'), indent=1)
