#!/usr/bin/env python3
# python3 -P
"""Certified heat-kernel coefficient tails, odd/even (centre) ratio,
eta slack, and matched-U(1) free-photon thresholds.

Exact Fractions for all power sums.  Float is used only for logs / asinh
and is labelled as such.  Stdlib only.
"""
from __future__ import annotations

from fractions import Fraction as F
import math


W779 = F(779, 1000)
W12 = F(1, 2)
W35 = F(35, 100)  # 0.35
W720 = F(7, 20)


def u_s(w: F, s: int) -> F:
    return w ** (s * (s + 2))


def coeffW(w: F, s: int) -> F:
    return (s + 1) * u_s(w, s)


def f_even_odd(w: F, nmax: int = 60) -> tuple[F, F, F]:
    """Return (f_even(1), f_odd(1), geometric tail bound on the omitted mass).

    f(1) = sum_s (s+1)^2 w^{s(s+2)}.  After nmax the ratio of consecutive
    terms is <= ((nmax+2)/(nmax+1))^2 w^{2 nmax + 3}.  For every w used
    here and nmax>=40 this ratio is < 1/2, so the tail is <= 2 * next term.
    """
    ev = F(0)
    od = F(0)
    for s in range(nmax + 1):
        term = F((s + 1) ** 2) * u_s(w, s)
        if s % 2 == 0:
            ev += term
        else:
            od += term
    next_term = F((nmax + 2) ** 2) * u_s(w, nmax + 1)
    # ratio bound
    if nmax >= 2:
        ratio = F((nmax + 2) ** 2, (nmax + 1) ** 2) * w ** (2 * nmax + 3)
        assert ratio < F(1, 2), (w, nmax, ratio)
    tail = 2 * next_term
    return ev, od, tail


def tail_f(w: F, S: int, nmax: int = 80) -> F:
    """Certified upper bound on sum_{s>S} (s+1)^2 w^{s(s+2)}."""
    acc = F(0)
    for s in range(S + 1, nmax + 1):
        acc += F((s + 1) ** 2) * u_s(w, s)
    next_term = F((nmax + 2) ** 2) * u_s(w, nmax + 1)
    return acc + 2 * next_term


def tail_u(w: F, S: int) -> F:
    """Convolution-operator 2-norm tail: max_{s>S} u_s = u_{S+1}."""
    return u_s(w, S + 1)


def main() -> None:
    names = [("w=7/20", W720), ("w=0.35", W35), ("w=1/2", W12), ("w=779/1000", W779)]
    print("== coeffW / u_s and truncation tails (exact Fractions, printed as decimals) ==")
    for name, w in names:
        print(f"\n-- {name} = {w} --")
        for s in range(0, 8):
            print(f"  s={s}: u={float(u_s(w,s)):.12g}  coeffW={float(coeffW(w,s)):.12g}")
        ev, od, tail = f_even_odd(w, nmax=50)
        lo = od / (ev + tail)
        hi = (od + tail) / ev
        f1 = ev + od
        fm1 = ev - od
        # enclosure of f(-1)/f(1)
        # f(-1) in [fm1-tail, fm1+tail], f(1) in [f1, f1+tail]
        print(f"  f_even(1)={float(ev):.12g}  f_odd(1)={float(od):.12g}  tail<={float(tail):.3e}")
        print(f"  f_odd/f_even in [{float(lo):.12f}, {float(hi):.12f}]")
        print(f"  f(-1)/f(1) = {float(fm1/f1):.12g}  (midpoint; tail {float(tail):.3e})")
        for S in range(0, 8):
            tf = tail_f(w, S)
            tu = tail_u(w, S)
            print(f"  S={S}: tail_f (mult. L^inf) <= {float(tf):.8g}   "
                  f"tail_u (conv. 2-norm) = u_{S+1} = {float(tu):.8g}")

    print("\n== eta slack (float logs only) ==")
    for name, eta in [("old T4 1/12", F(1, 12)), ("T_min 1/5", F(1, 5)),
                      ("seed-mono cap 0.958", F(958, 1000))]:
        lam = float(eta) ** 0.25
        print(f"  {name:22s}: lambda1 <= {lam:.6f}  <=>  m >= {-math.log(lam):.6f} /step")

    q = W779 ** 3
    print("\n== matched U(1): q = w^3 =", q, f"= {float(q):.12g}")
    print(f"  Villain beta_V = -1/(2 ln q) = {-1/(2*math.log(float(q))):.6f}  (float)")
    print("  U(1) free-photon (spin-wave) heuristic on free-bc [0,W]^3 (float):")
    print("  Emin(W) = 2 asinh(sin(pi/(2(W+1))))")
    for W in (1, 2, 3, 4, 6, 7, 8, 16, 64, 292, 293):
        E = 2 * math.asinh(math.sin(math.pi / (2 * (W + 1))))
        print(f"  W={W:4d}: E~{E:.6f}  lambda1^4 ~ {math.exp(-4*E):.6f}")


if __name__ == "__main__":
    main()
