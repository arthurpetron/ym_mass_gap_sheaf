"""Hilbert-metric (Birkhoff-Hopf) bound for pinned halves: uniform over ALL interface trajectories zeta(t).
For T = D1 K D2 (D diagonal positive), the projective diameter of T equals that of K, so the Birkhoff contraction
tau(T) = tanh(Delta(K)/4) <= (R-1)/(R+1) with R = sup K / inf K.  Sigma-vertex rotations are cone isometries.
Half-square (2+1D, n = 1, L = 1): K_W(W,W') = f_{w^3}(W W'^{-1}) exactly (three class-law heat kernels).
Exact rationals: q = w^3 = (779/1000)^3, f_q(0) = sum (s+1)^2 q^{s(s+2)}, f_q(pi) = sum (-1)^s (s+1)^2 q^{s(s+2)},
tails bounded by a geometric series.  Monotonicity of the S^3 heat kernel in the angle is checked on a grid
(it is the classical radial monotonicity of the sphere heat kernel)."""
from fractions import Fraction as Fr
import math, numpy as np
w = Fr(779, 1000); q = w ** 3
Smax = 8
def part(sign):
    return sum((Fr(-1) ** s if sign else 1) * (s + 1) ** 2 * q ** (s * (s + 2)) for s in range(Smax + 1))
# tail: sum_{s>Smax} (s+1)^2 q^{s(s+2)} <= (Smax+2)^2 q^{(Smax+1)(Smax+3)} / (1 - r), r = ratio bound
s0 = Smax + 1
term0 = (s0 + 1) ** 2 * q ** (s0 * (s0 + 2))
r = Fr((s0 + 2) ** 2, (s0 + 1) ** 2) * q ** (2 * s0 + 3)
tail = term0 / (1 - r)
f0_lo, f0_hi = part(False), part(False) + tail
fpi_lo, fpi_hi = part(True) - tail, part(True) + tail
R_hi = f0_hi / fpi_lo
tau_hi = (R_hi - 1) / (R_hi + 1)
print('q = w^3 =', q, '=', float(q))
print('f_q(0) in [%.12f, %.12f], f_q(pi) in [%.12f, %.12f], tail <= %.3e' % (f0_lo, f0_hi, fpi_lo, fpi_hi, float(tail)))
print('R <= %.10f ; tau <= (R-1)/(R+1) <= %.10f ; rate >= %.6f ; eta_pin = tau^4 <= %.8f' %
      (R_hi, tau_hi, -math.log(tau_hi), float(tau_hi) ** 4))
# rational certificates for Lean
Rr = Fr(math.ceil(float(R_hi) * 10 ** 4) + 1, 10 ** 4)
assert Rr >= R_hi
tr = (Rr - 1) / (Rr + 1)
eta_r = Fr(math.ceil(float(tr ** 4) * 10 ** 5) + 1, 10 ** 5)
assert tr ** 4 <= eta_r
print('Lean-ready: R <=', Rr, '; ((R-1)/(R+1))^4 <=', eta_r, ' (', float(eta_r), ')')
print('  exact partial sums (s<=%d) as fractions have %d / %d digit denominators' % (Smax, len(str(f0_lo.denominator)), len(str(fpi_lo.denominator))))
# monotonicity check of f_q(theta) on a grid
th = np.linspace(1e-6, np.pi - 1e-6, 200001)
fq = sum((s + 1) * float(q) ** (s * (s + 2)) * np.sin((s + 1) * th) / np.sin(th) for s in range(40))
print('grid: f_q decreasing on (0,pi):', bool(np.all(np.diff(fq) < 0)), ' min/max', fq.min(), fq.max())
# compare: one-link heat kernel at w (no gauge averaging): R1 = f(0)/f(pi)
f1 = sum((s + 1) ** 2 * 0.779 ** (s * (s + 2)) for s in range(60)); fp = sum((-1) ** s * (s + 1) ** 2 * 0.779 ** (s * (s + 2)) for s in range(60))
R1 = f1 / fp; t1 = (R1 - 1) / (R1 + 1)
print('single link at w (ungauged): R1 = %.3f, tau = %.6f, rate %.5f; |E| links: tau(|E|) = (R1^|E|-1)/(R1^|E|+1)' % (R1, t1, -math.log(t1)))
for E in (2, 4, 8):
    RE = R1 ** E; print('   |E| = %d: rate >= %.3e' % (E, -math.log((RE - 1) / (RE + 1))))
print('compare: true static full-space gap of the half-square m = 2.47150 (ratio 0.084458)')
