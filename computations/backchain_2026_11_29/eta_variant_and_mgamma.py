"""(1) Exact budget for the eta-variant of T_min under seed monotonicity (E2):
    need eta + B < s < 1 with B = 942841/22500000 (k=1, AF offset 5); floor = (1-s)(s-eta-B).
(2) Theorem G: m(gamma) = sup_a gamma a/(gamma+phi(a)) and the eta it certifies, eta = exp(-4m);
    gamma <= 4 on the gauge-invariant sector for heat-bath K_l = E_l (plaquette test function),
    so eta_min(single-link Theorem G) = exp(-4 m(4)).
Usage: python3 -P eta_variant_and_mgamma.py"""
from fractions import Fraction as F
import math, time, resource
t0 = time.process_time()
B = F(942841, 22500000)
print("B =", B, "=", float(B), "; 1 - B =", float(1-B))
for eta, s in [(F(1,5), F(1,4)), (F(3,4), F(9,10)), (F(9,10), F(99,100)), (F(958,1000), F(99995,100000))]:
    D = eta + B
    ok = D < s < 1
    fl = (1-s)*(s-D)
    print(f"eta={eta} ({float(eta)}), seed s={s}: D=eta+B={float(D):.9f}, D<s<1: {ok}, floor=(1-s)(s-D)={float(fl):.3e} = {fl}")
def phi(a):
    return max(12 + 2*math.exp(a/2) + math.exp(a) + 2*math.exp(-a/2) + math.exp(-a),
               6*(1 + math.exp(a/2) + math.exp(-a/2)))
def m_of(g):
    return max(g*a/(g+phi(a)) for a in [i*1e-3 for i in range(1, 8001)])
print("\ngamma   m(gamma)   eta=exp(-4m)")
for g in [0.05, 0.1, 0.136, 0.2, 0.3, 0.5, 1.0, 2.0, 4.0, 6.103, 8.0]:
    m = m_of(g); print(f"{g:6.3f}  {m:.5f}   {math.exp(-4*m):.4f}")
ru = resource.getrusage(resource.RUSAGE_SELF)
print(f"cpu {time.process_time()-t0:.2f}s maxrss {ru.ru_maxrss/1024:.1f} MiB")
# (3) rational q for the bridge CentredPowerDecayVC(q) => twoStepFactor q^2 at eta = 479/500
q = F(9787, 10000); g = 0.137
m = max(g*a/(g+phi(a)) for a in [i*1e-3 for i in range(1, 8001)])
print(f"\nbridge: gamma=0.137 -> m={m:.6f}, exp(-2m)={math.exp(-2*m):.6f} <= q={float(q)}: {math.exp(-2*m) <= float(q)}; q^2={q*q}={float(q*q):.6f} <= 479/500: {q*q <= F(479,500)}")
