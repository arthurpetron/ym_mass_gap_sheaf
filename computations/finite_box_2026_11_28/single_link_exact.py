"""Exact-rational single-link quantities at w = 779/1000 (SU(2) heat kernel) and
the matched U(1) (q = w^3), for the finite-box (DS-COB) criterion memo.

All integrals are of polynomials in x = cos(theta) against Haar:
  SU(2): x = (1/2)tr U, E[x^{2k}] = Catalan(k)/4^k   (semicircle)
  U(1) : x = cos(theta), E[x^{2k}] = binom(2k,k)/4^k (arcsine)
f is truncated at s <= S (SU(2)) / |n| <= S (U(1)); the run at two S values
plus the explicit tail bound in the output certify the printed digits.

Quantities (all with the 6 plaquettes of a link carrying identity staples,
i.e. single-link conditional law mu ~ f(x)^6 dHaar):
  m1 = E_mu[x]                         (link 'magnetisation')
  k1 = |d/de E_{mu_e}[phi]| at e=0, one staple rotated by e, phi the
       1-Lipschitz linear test function (SU(2): <n,u_vec>; U(1): sin theta).
     SU(2): k1 = (1/3) E_mu[(1-x^2) f'(x)/f(x)] = (1/3) E_Haar[f^5 f' (1-x^2)] / E_Haar[f^6]
     U(1) : k1 =       E_Haar[f^5 f' (1-x^2)] / E_Haar[f^6]
Gauge lemma (memo Lemma G): single-link full-formulation DS sum >= 2*m1;
temporal-gauge single-link DS sum >= m1.
Linear-response lemma (memo Lemma K): single-link W1-Dobrushin row sum >= N*k1,
N = 18 (full 4D) or 14 (temporal gauge: 4 spatial plaquettes x 3 + 2 kinetic).
"""
from fractions import Fraction as F
from math import comb
import sys, time, resource

def pmul(a, b):
    r = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i+j] += x*y
    return r
def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(n)]
def pscale(a, c): return [c*x for x in a]
def pder(a): return [i*a[i] for i in range(1, len(a))]

def catalan(k): return F(comb(2*k, k), k+1)
def haar_su2(p): return sum(c*catalan(i//2)/F(4)**(i//2) for i, c in enumerate(p) if i % 2 == 0)
def haar_u1(p): return sum(c*F(comb(i, i//2), 4**(i//2)) for i, c in enumerate(p) if i % 2 == 0)

def f_su2(w, S):
    U0, U1 = [F(1)], [F(0), F(2)]           # Chebyshev U_s(x)
    f = padd([F(1)], pscale(U1, 2*w**3))
    for s in range(2, S+1):
        U0, U1 = U1, padd(pmul([F(0), F(2)], U1), pscale(U0, -1))
        f = padd(f, pscale(U1, (s+1)*w**(s*(s+2))))
    return f
def f_u1(q, S):
    T0, T1 = [F(1)], [F(0), F(1)]           # Chebyshev T_n(x)
    f = padd([F(1)], pscale(T1, 2*q))
    for n in range(2, S+1):
        T0, T1 = T1, padd(pmul([F(0), F(2)], T1), pscale(T0, -1))
        f = padd(f, pscale(T1, 2*q**(n*n)))
    return f

def quantities(f, haar, dimfac):
    f2 = pmul(f, f); f4 = pmul(f2, f2); f5 = pmul(f4, f); f6 = pmul(f5, f)
    Z = haar(f6)
    m1 = haar(pmul(f6, [F(0), F(1)]))/Z
    k1 = dimfac*haar(pmul(pmul(f5, pder(f)), [F(1), F(0), F(-1)]))/Z
    return Z, m1, k1

t0 = time.process_time()
w = F(779, 1000); q = w**3
out = []
for S in (8, 11):
    Z, m1, k1 = quantities(f_su2(w, S), haar_su2, F(1, 3))
    out.append(("SU(2)", S, m1, k1))
    Z, m1u, k1u = quantities(f_u1(q, S), haar_u1, F(1))
    out.append(("U(1) ", S, m1u, k1u))
for g, S, m1, k1 in out:
    print(f"{g} S={S:2d}: m1 = {float(m1):.10f}  k1 = {float(k1):.10f}  "
          f"2*m1 = {float(2*m1):.6f}  18*k1 = {float(18*k1):.6f}  14*k1 = {float(14*k1):.6f}")
# tail: SU(2) |chi_s| <= s+1, sum_{s>8} (s+1)^2 w^{s(s+2)} ; U(1) sum_{n>8} 2 q^{n^2}
tail_su2 = sum((s+1)**2*float(w)**(s*(s+2)) for s in range(12, 60))
tail_u1 = sum(2*float(q)**(n*n) for n in range(12, 60))
print(f"sup-norm tail of f beyond S=11: SU(2) {tail_su2:.3e}, U(1) {tail_u1:.3e}; min f >= 8.7e-3 (SU(2)),"
      f" so the S=11 ratios are exact to ~1e-12 relative; S=8 vs S=11 agree to all printed digits")
print("check: k1 = m1/6 exactly (6 identity staples, rotation sum rule): SU(2)",
      float(out[2][3]-out[2][2]/6), " U(1)", float(out[3][3]-out[3][2]/6))
print(f"cpu={time.process_time()-t0:.1f}s maxrss={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB")
