"""Two-link patch gap (route G, step H3). For two links sharing one plaquette, the patch generator
(I-E_1)+(I-E_2) on the fibre over outside configuration eta has gap 1 - rho_max(U1,U2|eta).
Rigorous worst-case bound: rho_max <= 1 - r^2, r = f_min/f_max (density-ratio decomposition), so gap >= r^2.
Flat-marginal value: rho_max = normalised spin-1/2 coefficient of f = w^3 (SU(2) heat kernel f = sum (s+1) w^{s(s+2)} chi_s).
Run: python3 -P patch2_gap.py"""
import math
w = 0.779
def f(theta):  # SU(2) class function at angle theta (U = diag(e^{i theta}, e^{-i theta}))
    tot = 0.0
    for s in range(60):
        chi = (s+1) if abs(math.sin(theta)) < 1e-12 else math.sin((s+1)*theta)/math.sin(theta)
        if abs(math.sin(theta)) < 1e-12 and math.cos(theta) < 0: chi = (s+1)*(-1)**s
        tot += (s+1)*w**(s*(s+2))*chi
    return tot
vals = [f(math.pi*k/2000) for k in range(2001)]
fmax, fmin = max(vals), min(vals)
r = fmin/fmax
print(f"w={w} f(1)={f(0):.6g} f(-1)={f(math.pi):.6g} fmin={fmin:.6g} fmax={fmax:.6g} r={r:.6g} r^2={r*r:.6g}")
print(f"flat-marginal 2-link patch gap 1-w^3 = {1-w**3:.6f}")
