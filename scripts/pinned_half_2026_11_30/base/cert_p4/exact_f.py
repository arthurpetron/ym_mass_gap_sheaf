"""Exact-rational constants for the P4adj certificate (generator side; check_p4.py re-derives them independently).
f(c) = sum_s (s+1) w^{s(s+2)} U_s(c), c = cos psi = Re(g), w = 779/1000 (heat-kernel weight of the plaquette/kinetic term).
Outputs (all exact Fractions, printed as num/den):
  eps8[k] : sum_{s>=9} (s+1) w^{s(s+2)} sup|U_s^{(k)}|, k = 0,1  (truncation tails; sup|U_s^{(k)}| = U_s^{(k)}(1) = 2^k k! C(s+k+1,2k+1))
  Fmax    : upper bound for sup f = f(1)
  Lk      : upper bound for sup_psi |d log f / d psi| (log-Lipschitz constant of f w.r.t. the bi-invariant geodesic metric)."""
from fractions import Fraction as Fr
from math import comb, factorial, isqrt
import json, sys, time
W = Fr(779, 1000); S0 = 8
def kap(s): return (s + 1) * W ** (s * (s + 2))
def Ud1(s, k): return 2 ** k * factorial(k) * comb(s + k + 1, 2 * k + 1)          # U_s^{(k)}(1) = sup_{[-1,1]} |U_s^{(k)}|
def tail(k, s0=S0 + 1, s1=70):
    t = sum(kap(s) * Ud1(s, k) for s in range(s0, s1 + 1))
    # s > s1: consecutive-term ratio <= 2 * (s+5)^... * w^{2s+3} << 1/2 ; bound tail by 2 * term(s1+1)
    nxt = kap(s1 + 1) * Ud1(s1 + 1, k)
    for s in range(s1 + 1, s1 + 3):   # sanity: ratio check at the start of the tail
        assert kap(s + 1) * Ud1(s + 1, k) <= kap(s) * Ud1(s, k) / 2
    return t + 2 * nxt
def poly(k):          # coefficients of f_8^{(k)} as a function of c: list of exact Fractions (power basis)
    U = [[Fr(1)], [Fr(0), Fr(2)]]
    for s in range(2, S0 + 1):
        a = [Fr(0)] + [2 * x for x in U[-1]]; b = U[-2] + [Fr(0)] * (len(a) - len(U[-2]))
        U.append([x - y for x, y in zip(a, b)])
    P = [Fr(0)] * (S0 + 1)
    for s in range(S0 + 1):
        for i, x in enumerate(U[s]): P[i] += kap(s) * x
    for _ in range(k): P = [i * P[i] for i in range(1, len(P))]
    return P
def ev(P, c):
    r = Fr(0)
    for x in reversed(P): r = r * c + x
    return r
def sqrt_up(q, D=10 ** 12):
    return Fr(isqrt(q.numerator * D * D // q.denominator) + 1, D)
def Lk_bound(N=4000):
    P0, P1 = poly(0), poly(1)
    F2 = sum(kap(s) * Ud1(s, 2) for s in range(0, 80)); F3 = sum(kap(s) * Ud1(s, 3) for s in range(0, 80))
    e0, e1 = tail(0), tail(1)
    best = Fr(0); arg = None
    for i in range(N):
        c0 = Fr(-1) + Fr(2 * i, N); c1 = c0 + Fr(2, N); h = Fr(1, N)
        f0, f1 = ev(P0, c0), ev(P0, c1); d0, d1 = abs(ev(P1, c0)), abs(ev(P1, c1))
        flo = min(f0, f1) - F2 * h * h / 2 - e0               # min of f on [c0,c1] (C^2 interpolation bound + tail)
        dhi = max(d0, d1) + F3 * h * h / 2 + e1               # max of |f'| on [c0,c1]
        cm = Fr(0) if c0 <= 0 <= c1 else min(abs(c0), abs(c1))
        s_up = sqrt_up(1 - cm * cm)
        assert flo > 0
        L = s_up * dhi / flo
        if L > best: best, arg = L, (float(c0), float(c1))
    return best, arg
if __name__ == '__main__':
    t0 = time.time()
    e0, e1 = tail(0), tail(1)
    Fmax = ev(poly(0), Fr(1)) + e0
    Lk, arg = Lk_bound()
    # round Lk up to a short rational
    up = lambda q, D: Fr(-((-q.numerator * D) // q.denominator), D)     # round up to denominator D
    Lk_r = up(Lk, 10 ** 6); e0, e1, Fmax = up(e0, 10 ** 30), up(e1, 10 ** 30), up(Fmax, 10 ** 12)
    out = {'eps8_0': str(e0), 'eps8_1': str(e1), 'Fmax': str(Fmax), 'Lk': str(Lk_r)}
    print('eps8_0 ~ %.3e  eps8_1 ~ %.3e  Fmax ~ %.6f  Lk <= %s (~%.6f, worst c-interval %s); %.1fs' %
          (float(e0), float(e1), float(Fmax), Lk_r, float(Lk_r), arg, time.time() - t0))
    json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else 'exact_constants.json', 'w'), indent=1)
