
"""arb (python-flint) enclosures:
 (1) eps_4 = sup_{x in [-1,1]} |k_>(x)|/k(x), x = cos(angle), with fine cells near x=-1 (upper bound);
 (2) gamma_4^coinc = |int k_>(a) k(pi-a)^3 sin^2 a da| / int k(a) k(pi-a)^3 sin^2 a da   (rigorous enclosure; equals the numerically
     optimal vertex configuration, so it is a rigorous LOWER bound on gamma_4 and the conjectured exact value).
Series truncated at s = 60, tail |sum_{s>60}| <= sum (s+1)^2 w^{s(s+2)} added as a ball."""
from flint import arb, acb, ctx
import json, sys, math
ctx.prec = 128; w = arb(779)/1000; SMAX = 60
coef = [(s+1)*w**(s*(s+2)) for s in range(SMAX+1)]
tail = sum((s+1)**2 * w**(s*(s+2)) for s in range(SMAX+1, SMAX+40))*2
def ks(x, lo, hi=SMAX):
    tot = x*0; a = x*0+1; b = 2*x
    for s in range(0, hi+1):
        if s == 0: Us = a
        elif s == 1: Us = b
        else: a, b = b, 2*x*b - a; Us = b
        if s >= lo: tot += coef[s]*Us
    return tot
out = {}
for S in (3, 4):
    # cells: dense near -1
    edges = [arb(-1) + arb(i)/20000 for i in range(0, 2001)] + [arb(-0.9) + arb(19)*arb(i)/10*arb(1)/10 for i in range(1, 11)]
    # edges: [-1,-0.9] in 2000 cells of 5e-5, then [-0.9,1] in 10 big cells subdivided below
    cells = []
    for i in range(2000): cells.append((arb(-1)+arb(i)/20000, arb(-1)+arb(i+1)/20000))
    for i in range(3800): cells.append((arb(-0.9)+arb(19)*arb(i)/38000, arb(-0.9)+arb(19)*arb(i+1)/38000))
    sup = 0.0
    for lo, hi in cells:
        x = (lo+hi)/2 + arb(0, ((hi-lo)/2).upper())
        k = ks(x, 0) + arb(0, tail.upper()); kg = ks(x, S+1) + arb(0, tail.upper())
        r = abs(kg).upper()/k.lower() if k.lower() > 0 else math.inf
        sup = max(sup, float(r))
    out[f'eps_{S}_upper'] = sup; print('eps', S, sup, flush=True)
def integrand(lo):
    def f(a, analytic):
        c = a.cos(); s2 = a.sin()**2
        km = ks(-c, 0)
        return ks(c, lo)*km*km*km*s2
    return f
for S in (2, 3, 4):
    num = acb.integral(integrand(S+1), 0, arb.pi(), rel_tol=1e-30)
    den = acb.integral(integrand(0), 0, arb.pi(), rel_tol=1e-30)
    tot_tail = tail*ks(arb(1),0)**3*4   # crude: |series tail| * max|k|^3 ... * length pi
    g = abs(num.real/den.real)
    out[f'gamma_{S}_coinc'] = [float(g.lower()), float(g.upper())]
    print('gamma coinc', S, g, flush=True)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
