"""Theorem G rate function (light cone + Glauber gap => temporal clustering).
Random-scan single-link dynamics, rate-1 Poisson clock per link, any mu-reversible
single-link kernel K_l that reads only the staple links N(l) (|N(l)| = 18 in 4D).
Causal-path generating function with time-advance weight e^{a*dt}:
  spatial link : phi_s(a) = 12 + 2e^{a/2} + e^{a} + 2e^{-a/2} + e^{-a}
  temporal link: phi_t(a) = 6(1 + e^{a/2} + e^{-a/2})
Rate per lattice time step: m(gamma) = sup_a gamma*a/(gamma + phi(a)), phi = max(phi_s, phi_t).
hfine at eta needs m >= -ln(eta)/4.  Part 1 float scan; part 2 exact-rational certificate
(upper bounds on exp by Taylor with remainder) for chosen (a, gamma*).
Usage: python3 -P rate_function.py
"""
import math, resource, time
from fractions import Fraction as F
t0 = time.process_time()
def phi(a):
    s = 12 + 2*math.exp(a/2) + math.exp(a) + 2*math.exp(-a/2) + math.exp(-a)
    t = 6*(1 + math.exp(a/2) + math.exp(-a/2))
    return max(s, t)
def m_of(g):
    best = (0, None)
    for i in range(1, 20001):
        a = i*1e-3
        v = g*a/(g + phi(a))
        if v > best[0]: best = (v, a)
    return best
def gstar(mreq):
    lo, hi = 1e-6, 1e6
    for _ in range(200):
        mid = math.sqrt(lo*hi)
        if m_of(mid)[0] >= mreq: hi = mid
        else: lo = mid
    return hi, m_of(hi)[1]
print("phi(0) =", phi(0.0), "(= 18 neighbours)")
print("eta      m_req      gamma*     a_opt   gamma*/18(naive count)")
for name, eta in [("0.958", 0.958), ("9/10", 0.9), ("3/4", 0.75), ("1/5", 0.2), ("1/12", 1/12)]:
    mreq = -math.log(eta)/4
    g, a = gstar(mreq)
    naive = mreq*math.e**2*18
    print(f"{name:7s} {mreq:.6f}  {g:.5f}   {a:.3f}   naive-count gamma >= {naive:.4f}")
# naive (unweighted) light cone: m = gamma/(e^2 * 18) for gamma small
# ---- exact certificate ----
def exp_upper(x, terms=40):
    """rigorous rational upper bound for e^x, x Fraction (any sign): Taylor + geometric remainder"""
    if x < 0:
        return 1/exp_lower(-x, terms)
    s = F(0); term = F(1)
    for k in range(terms):
        s += term; term = term*x/(k+1)
    # remainder <= term * 1/(1 - x/(terms+1)) when x < terms+1
    assert x < terms+1
    return s + term/(1 - x/(terms+1))
def exp_lower(x, terms=40):
    assert x >= 0
    s = F(0); term = F(1)
    for k in range(terms):
        s += term; term = term*x/(k+1)
    return s
def phi_upper(a):
    h = a/2
    s = 12 + 2*exp_upper(h) + exp_upper(a) + 2*exp_upper(-h) + exp_upper(-a)
    t = 6*(1 + exp_upper(h) + exp_upper(-h))
    return max(s, t)
def ln_lower_neg(eta):  # rigorous lower bound for -ln(eta), eta in (0,1): -ln eta = sum (1-eta)^k/k >= partial sum
    x = 1 - eta; s = F(0); p = F(1)
    for k in range(1, 400):
        p *= x; s += p/k
    return s   # lower bound (all terms positive)
def ln_upper_neg(eta, K=400):
    x = 1 - eta; s = F(0); p = F(1)
    for k in range(1, K):
        p *= x; s += p/k
    return s + p*x/(K*(1-x))  # tail <= x^K/(K(1-x))
print("\nExact-rational certificates (m_cert = g*a/(g+phi_upper(a)) >= m_req_upper):")
for name, eta, a, g in [("0.958", F(958,1000), F(12,5), F(137,1000)),
                        ("9/10", F(9,10), F(23,10), F(337,1000)),
                        ("3/4", F(3,4), F(23,10), F(937,1000)),
                        ("1/5", F(1,5), F(3,1), F(98,10))]:
    mreq_up = ln_upper_neg(eta)/4
    ph = phi_upper(a)
    mc = g*a/(g+ph)
    print(f"eta={name}: a={a}, gamma={g}, phi_upper={float(ph):.6f}, m_cert={float(mc):.6f} >= m_req<={float(mreq_up):.6f} : {mc >= mreq_up}")
ru = resource.getrusage(resource.RUSAGE_SELF)
print(f"cpu {time.process_time()-t0:.2f}s maxrss {ru.ru_maxrss/1024:.1f} MiB")
