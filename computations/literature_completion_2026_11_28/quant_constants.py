#!/usr/bin/env python3
"""Quantitative constants for LITERATURE-COMPLETION-2026-11-28.

Stdlib only. Recomputes the convention-matching and curvature/Doeblin
numbers cited in the memo, plus SZZ / Hayakawa thresholds.

Not a certificate of any mass-gap statement. One light job.
"""
from __future__ import annotations

import math
from fractions import Fraction
from decimal import Decimal, getcontext

getcontext().prec = 80

W = Fraction(779, 1000)
U = W ** 3  # heat-kernel fundamental character ratio u = w^3


def iv_series(nu: int, x: Decimal, terms: int = 200) -> Decimal:
    """Modified Bessel I_nu(x) via power series, nu integer >= 0."""
    # I_n(x) = sum_{k>=0} (1/(k! (k+n)!)) (x/2)^{2k+n}
    half = x / 2
    # term k=0: (x/2)^n / n!
    term = half ** nu
    for i in range(1, nu + 1):
        term /= i
    s = term
    for k in range(1, terms):
        term *= (half * half) / (k * (k + nu))
        s += term
        if abs(term) < Decimal("1e-50") and k > 10:
            break
    return s


def wilson_beta_from_u(u: Decimal, lo: Decimal = Decimal("0.1"),
                       hi: Decimal = Decimal("8.0"), steps: int = 80) -> Decimal:
    """Solve I_2(beta)/I_1(beta) = u by bisection (SU(2) Wilson char. match)."""
    for _ in range(steps):
        mid = (lo + hi) / 2
        i1 = iv_series(1, mid)
        i2 = iv_series(2, mid)
        ratio = i2 / i1
        if ratio < u:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def hk_series(w: Decimal, sign: int, nmax: int = 80):
    """Heat-kernel class-function sums at identity (sign=+1) or antipode (sign=-1).

    F = sum_s (s+1)^2 sign^s w^{s(s+2)}
    Spp_raw = sum_s (s+1)^2 sign^s s(s+2) w^{s(s+2)}
    The SCOPE-SLAB formula is S'' = Spp_raw / 3  (unit-S^3 Hessian factor).
    """
    F = Decimal(0)
    Spp = Decimal(0)
    last_abs = Decimal(1)
    for s in range(0, nmax + 1):
        coeff = Decimal((s + 1) ** 2)
        expo = s * (s + 2)
        term = coeff * (w ** expo)
        if sign == -1:
            term *= Decimal(-1) ** s
        F += term
        Spp += term * Decimal(s * (s + 2))
        last_abs = abs(term)
        if s > 8 and last_abs < Decimal("1e-40"):
            break
    return F, Spp, last_abs, s


def main():
    print("=== Heat-kernel nome and character coefficient ===")
    w = Decimal(W.numerator) / Decimal(W.denominator)
    u = Decimal(U.numerator) / Decimal(U.denominator)
    print(f"w = {W} = {w}")
    print(f"u = w^3 = {U} = {u}")

    print("\n=== Wilson beta matching I_2(beta)/I_1(beta) = u ===")
    beta_W = wilson_beta_from_u(u)
    i1 = iv_series(1, beta_W)
    i2 = iv_series(2, beta_W)
    print(f"beta_W = {beta_W}")
    print(f"I2/I1 = {i2/i1}  (target u = {u})")
    print(f"residual I2/I1 - u = {i2/i1 - u}")

    print("\n=== SZZ convention ===")
    # SZZ measure exp(N * beta_SZZ * Re Tr U_p), N=2 => exp(2 beta_SZZ Tr U_p)
    # Wilson SU(2): exp((beta_W/2) Tr U_p)  [action beta_W sum (1 - (1/2) Tr)]
    # Hence 2 beta_SZZ = beta_W/2,  beta_SZZ = beta_W/4.
    beta_SZZ = beta_W / 4
    d = 4
    N = 2
    thresh_SZZ = Decimal(1) / Decimal(16 * (d - 1))  # |beta| < 1/(16(d-1)) for SU(N)
    # KS = (N+2)/2 - 1 - 8 N |beta| (d-1)  for SU(N)
    KS = (Decimal(N + 2) / 2) - 1 - 8 * N * beta_SZZ * (d - 1)
    KS_at_thresh = Decimal(0)
    ratio_beta = beta_SZZ / thresh_SZZ
    beta_W_thresh = 4 * thresh_SZZ  # 1/12
    ratio_W = beta_W / beta_W_thresh
    print(f"beta_SZZ := beta_W/4 = {beta_SZZ}")
    print(f"SZZ threshold |beta_SZZ| < 1/(16*(d-1)) = 1/48 = {thresh_SZZ}")
    print(f"equivalent Wilson threshold beta_W < 4/48 = 1/12 = {beta_W_thresh}")
    print(f"KS(SU(2),d=4) = 1 - 48*beta_SZZ = {KS}")
    print(f"beta_SZZ / threshold = {ratio_beta}")
    print(f"beta_W / (1/12) = {ratio_W}")

    # CNS improvement: vertex sigma-model halves the combinatorial factor
    # 4N beta (d-1) instead of 8N beta (d-1)  => threshold twice as large
    thresh_CNS_SZZ_units = 2 * thresh_SZZ  # 1/24
    beta_W_CNS = 4 * thresh_CNS_SZZ_units  # 1/6
    print(f"CNS (vertex sigma-model) threshold in SZZ units: |beta| < 1/24 = {thresh_CNS_SZZ_units}")
    print(f"equivalent Wilson beta_W < 1/6 = {beta_W_CNS}")
    print(f"beta_W / (1/6) = {beta_W / beta_W_CNS}")

    print("\n=== Heat-kernel Bakry-Emery at the centre configuration ===")
    # SCOPE-SLAB: Ric=2 (unit S^3), K = 2 + lambda * (Spp/3) / F   wait
    # They wrote: S'' = sum (s+1)^2 (-1)^s s(s+2) w^{s(s+2)} / 3
    # and 2 F_pi + lambda S'' < 0, F_pi = sum (s+1)^2 (-1)^s w^{s(s+2)}
    # K = 2 + lambda * phi''(pi),  phi = -log f, so phi'' = -f''/f + (f')^2/f^2
    # At antipode a critical point, f'=0, so phi'' = -f''/f.
    # I'll compute F and S'' as in SCOPE and also phi'' = -S''/F with their /3.
    Fp, Spp, tail, smax = hk_series(w, sign=-1)
    Fm, Spp_id, tail_id, _ = hk_series(w, sign=+1)
    Spp_over_3 = Spp / 3
    # At a critical point, if S'' in SCOPE is already the Hessian eigenvalue of log?
    # SCOPE: "2*Fpi*w? no: 2*F_pi + lambda*S'' < 0" and K = 2 + lambda*phi''(pi)
    # so phi''(pi) = S'' / F_pi, with S'' = Spp_raw/3.
    phi_pp_pi = Spp_over_3 / Fp
    # Wait: phi = -log f, f ~ F class function value. If f''/f = Spp_raw_factor,
    # phi'' = -f''/f = -Spp_factor. They say phi''(pi) < 0, and S'' in the
    # certificate 2F + lambda S'' with S'' = sum ... s(s+2) w^... /3 which at
    # antipode has the same sign as F? F_pi > 0, (-1)^s terms...
    # f(-1) = F > 0 small. The second derivative of f along a geodesic...
    # I'll report F, Spp/3, and K = 2 + lambda * (Spp/3)/F  AND
    # K_alt = 2 + lambda * (-(Spp/3)/F) and compare to SCOPE's -159.8
    print(f"F(+1)=f(1) = {Fm}  (tail after s={smax} last={tail_id})")
    print(f"F(-1)=f(-1) = {Fp}  (last={tail})")
    print(f"f(-1)/f(1) = {Fp/Fm}")
    print(f"Spp_raw(-1) = {Spp}")
    print(f"S'' := Spp_raw/3 = {Spp_over_3}")
    ratio1 = (Spp_over_3) / Fp
    ratio2 = -(Spp_over_3) / Fp
    print(f"S''/F(-1) = {ratio1}")
    print(f"-(S'')/F(-1) = {ratio2}")
    for lam, name in [(16, "long slab"), (12, "single slice"),
                      (Decimal("15.8478"), "L=4,N=8 numerical")]:
        K_plus = Decimal(2) + Decimal(lam) * ratio1
        K_minus = Decimal(2) + Decimal(lam) * ratio2
        print(f"  lambda={lam} ({name}): 2+lam*S''/F = {K_plus};  2+lam*(-S''/F) = {K_minus}")

    # even/odd at identity
    fe = Decimal(0)
    fo = Decimal(0)
    for s in range(0, 81):
        term = Decimal((s + 1) ** 2) * (w ** (s * (s + 2)))
        if s % 2 == 0:
            fe += term
        else:
            fo += term
        if s > 8 and abs(term) < Decimal("1e-40"):
            break
    print(f"f_even(1) = {fe}")
    print(f"f_odd(1) = {fo}")
    print(f"f_odd(1)/f_even(1) = {fo/fe}")

    print("\n=== Hayakawa temperature thresholds ===")
    log53 = Decimal(math.log(5 / 3))
    log3 = Decimal(math.log(3))
    print(f"log(5/3) = {log53}")
    print(f"log(3) = {log3}")
    print(f"t* < 2/3  <=>  beta J < log(5/3)")
    print(f"S3: t <= 2  <=>  beta J <= log 3")

    print("\n=== Target gaps for hfine_Tmin ===")
    for name, eta in [("1/12", Decimal(1) / 12),
                      ("1/5", Decimal(1) / 5),
                      ("0.958", Decimal("0.958"))]:
        # lambda1^4 <= eta  =>  lambda1 <= eta^{1/4},  m >= -log(lambda1) = -log(eta)/4
        m = -eta.ln() / 4
        lam = eta ** (Decimal(1) / 4)
        print(f"eta={name}={eta}: lambda1 <= {lam},  m_W >= {m}")

    print("\n=== BE threshold in nome (scan w) ===")
    # Find w* where 2 + 16*phi''(pi) = 0, using phi'' = S''/F or -S''/F
    # We'll scan both and report the one matching SCOPE w*~0.304, K~-159.8
    def K_of_w(wv, lam=16, sign_hess=1):
        F, Spp, _, _ = hk_series(wv, sign=-1)
        phi = sign_hess * (Spp / 3) / F
        return Decimal(2) + Decimal(lam) * phi, phi, F

    # detect which sign matches SCOPE table: at w=0.779, K~-159.8, phi''~-10.11
    for sign_hess, label in [(1, "S''/F"), (-1, "-S''/F")]:
        K, phi, F = K_of_w(w, 16, sign_hess)
        print(f"sign {label} at w=0.779, lam=16: phi''={phi}, K={K}")

    # use the sign that gives K~-160
    sign_hess = -1  # expect this
    Kchk, _, _ = K_of_w(w, 16, sign_hess)
    if Kchk > 0:
        sign_hess = 1
    lo, hi = Decimal("0.20"), Decimal("0.40")
    for _ in range(60):
        mid = (lo + hi) / 2
        Kmid, _, _ = K_of_w(mid, 16, sign_hess)
        # we want K=0 crossing from + (small w) to - (large w)
        if Kmid > 0:
            lo = mid
        else:
            hi = mid
    wstar = (lo + hi) / 2
    Kstar, phistar, _ = K_of_w(wstar, 16, sign_hess)
    print(f"using sign_hess={sign_hess}: w* (K=0, lam=16) = {wstar}, K={Kstar}, phi''={phistar}")
    print(f"u* = w*^3 = {wstar**3}")
    print(f"w/w* = {w/wstar}")
    K779, phi779, _ = K_of_w(w, 16, sign_hess)
    print(f"|phi''(pi)| / (2/16) = {abs(phi779) / (Decimal(2)/16)}  (curvature-defect factor)")

    print("\n=== Villain / matched U(1) ===")
    # q = w^3,  Villain beta_V = -1/(2 log? or) standard: weight q^{n^2} with q = e^{-1/(2 beta)}?
    # DIRECT-779: q = w^3 = 0.4727, beta_V = 0.667
    # If q = exp(-1/(2 beta_V)) then beta_V = -1/(2 log q)
    q = u
    beta_V = -1 / (2 * q.ln())
    print(f"q = u = {q}")
    print(f"if q=exp(-1/(2 beta_V)): beta_V = {beta_V}")
    # alternative q=exp(-beta_V) or exp(-2 beta_V)
    print(f"if q=exp(-beta_V): beta_V = {-q.ln()}")
    print(f"if q=exp(-2 beta_V): beta_V = {-q.ln()/2}")

    print("\nDone.")


if __name__ == "__main__":
    main()
