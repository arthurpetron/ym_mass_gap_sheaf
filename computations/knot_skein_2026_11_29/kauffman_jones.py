#!/usr/bin/env python3
# python3 -P
"""Exact Kauffman bracket (state sum) and Jones polynomial for a handful
of small diagrams, specialised at A=-1, A=1, A=i, and the Jones variable
t = A^{-4} at t=1.

Conventions (standard Kauffman / Lickorish):
  <crossing> = A <A-smoothing> + A^{-1} <B-smoothing>
  <L ⊔ ○> = δ <L> with δ = -A^2 - A^{-2}
  <○> = 1
  f_L(A) = (-A^3)^{-w(L)} <L>     (writhe-normalised framed bracket)
  V_L(t) = f_L(t^{-1/4})           so t = A^{-4}

The state sum is exact in the Laurent ring Z[A,A^{-1}], implemented by
dict exponent -> integer coefficient.  No float.
"""
from __future__ import annotations

from collections import defaultdict
from typing import Iterable


# A Laurent polynomial is a dict: exponent (int) -> coefficient (int).
Poly = dict[int, int]


def _clean(p: Poly) -> Poly:
    return {k: v for k, v in p.items() if v}


def padd(p: Poly, q: Poly) -> Poly:
    out: Poly = defaultdict(int)
    for k, v in p.items():
        out[k] += v
    for k, v in q.items():
        out[k] += v
    return _clean(dict(out))


def pmul(p: Poly, q: Poly) -> Poly:
    out: Poly = defaultdict(int)
    for k, v in p.items():
        for l, w in q.items():
            out[k + l] += v * w
    return _clean(dict(out))


def pscale(p: Poly, n: int) -> Poly:
    return _clean({k: n * v for k, v in p.items() if n * v})


def pmonomial(exp: int, coeff: int = 1) -> Poly:
    return {exp: coeff} if coeff else {}


def peval(p: Poly, A_exp_val: complex | int) -> complex:
    """Evaluate p(A) at a number (may be complex)."""
    s = 0
    for e, c in p.items():
        s += c * (A_exp_val ** e)
    return s


def pfmt(p: Poly) -> str:
    if not p:
        return "0"
    parts = []
    for e in sorted(p, reverse=True):
        c = p[e]
        if e == 0:
            parts.append(str(c))
        elif e == 1:
            parts.append(f"{c}*A" if c not in (1, -1) else ("A" if c == 1 else "-A"))
        elif e == -1:
            parts.append(f"{c}*A^{-1}" if c not in (1, -1) else ("A^{-1}" if c == 1 else "-A^{-1}"))
        else:
            parts.append(f"{c}*A^{e}" if c not in (1, -1) else (f"A^{e}" if c == 1 else f"-A^{e}"))
    return " + ".join(parts).replace("+ -", "- ")


# ---------------------------------------------------------------------------
# State-sum on a PD-style crossing list.
#
# A diagram is a list of crossings.  Each crossing is a 4-tuple of arc
# labels (integers), in counterclockwise order, starting at the *incoming
# under-strand*.  For a right-handed (positive, L+) crossing this is the
# standard PD convention: (a,b,c,d) means under-arc a enters, then over
# b, under c leaves, over d.  The A-smoothing joins a-d and b-c; the
# B-smoothing joins a-b and c-d.  (This is the usual "A joins the two
# locally right-turning under-to-over" convention for a positive crossing
# drawn with the over-strand going SW-NE.)
#
# Sign of a crossing (writhe): +1 if the over-strand is a left-to-right
# rotation from the under-strand's incoming direction, i.e. PD standard
# positive; we pass writhe separately to avoid orientation bookkeeping
# errors, and also compute it from an optional orientation list.
# ---------------------------------------------------------------------------

Crossing = tuple[int, int, int, int]  # (a,b,c,d) PD, ccw from incoming under


def _join(parent: dict[int, int], a: int, b: int) -> None:
    """Union of two arc endpoints in a disjoint-set (smoothing)."""
    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    ra, rb = find(a), find(b)
    if ra != rb:
        parent[ra] = rb


def kauffman_bracket(crossings: list[Crossing]) -> Poly:
    """State-sum Kauffman bracket as a Laurent polynomial in A.

    For n crossings there are 2^n states; we only use n <= 8.
    """
    n = len(crossings)
    if n == 0:
        return {0: 1}  # one unknot, <○>=1
    # All arc labels
    labels = set()
    for c in crossings:
        labels.update(c)
    acc: Poly = {}
    for mask in range(1 << n):
        parent = {lab: lab for lab in labels}
        a_count = 0
        b_count = 0
        for i, (a, b, c, d) in enumerate(crossings):
            if (mask >> i) & 1 == 0:
                # A-smoothing: a-d, b-c
                _join(parent, a, d)
                _join(parent, b, c)
                a_count += 1
            else:
                # B-smoothing: a-b, c-d
                _join(parent, a, b)
                _join(parent, c, d)
                b_count += 1

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        nloops = len({find(lab) for lab in labels})
        # <state> = A^{#A - #B} * δ^{nloops-1} * <○>,  <○>=1
        # δ = -A^2 - A^{-2}
        # δ^k is the k-fold product of (-A^2 - A^{-2})
        pref = pmonomial(a_count - b_count, 1)
        delta = padd(pmonomial(2, -1), pmonomial(-2, -1))
        dpow: Poly = {0: 1}
        for _ in range(nloops - 1):
            dpow = pmul(dpow, delta)
        acc = padd(acc, pmul(pref, dpow))
    return acc


def writhe_normalise(bracket: Poly, writhe: int) -> Poly:
    """f_L(A) = (-A^3)^{-w} <L>."""
    # (-A^3)^{-w} = (-1)^{-w} A^{-3w} = (-1)^{w} A^{-3w}   only if (-1)^{-w}=(-1)^w
    # Careful: (-1)^{-w} = 1/(-1)^w = (-1)^w, yes, because [(-1)^w]^2=1.
    sign = 1 if (writhe % 2 == 0) else -1
    # Wait: (-A^3)^{-w} = (-1)^{-w} A^{-3w}.
    # (-1)^{-w} = [(-1)^{-1}]^w = (-1)^w.
    return {e - 3 * writhe: sign * c for e, c in bracket.items() if c}


def jones_from_f(fA: Poly) -> dict[int, int]:
    """V(t) from f(A) with t = A^{-4}, i.e. A = t^{-1/4}, so A^e = t^{-e/4}.

    We return a Laurent polynomial in t^{1/4}: exponent is the power of
    t^{1/4}, i.e. coeff of A^e becomes coeff of t^{-e/4}, stored as
    exponent -e in units of 1/4.  When all exponents of t are integers
    we also print the t-polynomial.
    """
    # f = sum c_e A^e, V = sum c_e t^{-e/4}, store by the t-exponent
    # as a Fraction e/4 in eighths?  Use exponent in units of 1/4:
    # key k means t^{k/4}.  A^e = t^{-e/4} => key = -e.
    return {-e: c for e, c in fA.items() if c}


def pfmt_t(v: dict[int, int]) -> str:
    """v keyed by units of 1/4 in t."""
    if not v:
        return "0"
    parts = []
    for k in sorted(v, reverse=True):
        c = v[k]
        if k == 0:
            term = str(c)
        elif k == 4:
            term = "t" if c == 1 else ("-t" if c == -1 else f"{c}*t")
        elif k == -4:
            term = "t^{-1}" if c == 1 else (f"{c}*t^{-1}")
        elif k % 4 == 0:
            p = k // 4
            term = f"t^{p}" if c == 1 else (f"-t^{p}" if c == -1 else f"{c}*t^{p}")
        else:
            term = f"t^{{{k}/4}}" if c == 1 else f"{c}*t^{{{k}/4}}"
        parts.append(term)
    return " + ".join(parts).replace("+ -", "- ")


# ---------------------------------------------------------------------------
# Diagrams.  Arc labels are 1..2n for n crossings (each crossing 4 ends,
# 2n arcs).  These are standard PD codes.
# ---------------------------------------------------------------------------

# Unknot, no crossings: handled as empty list, writhe 0.

# Two-component unlink: two unknots, no crossings.  Special-cased
# (bracket = δ, since <○ ⊔ ○> = δ).

# Hopf link, two positive crossings (L2a1 / Hopf +2 writhe).
# PD: [[1,4,2,5],[3,6,4,1]] wait, need consistent arc numbering 1-4?
# Standard Hopf PD (two positive crossings):
#   (1,4,2,5), (3,6,4,1) uses labels 1..6.  Good.
# I'll use:
HOPF_POS = [(1, 4, 2, 5), (3, 6, 4, 1)]  # may need correction; tested vs known Jones
# Alternative common PD for positive Hopf: (1,2,3,4), (3,2,1,4) — I'll
# empirically match the known polynomial and record the PD that works,
# after a self-check against Reidemeister I on the unknot.

# Better: build the unknot-with-one-kink (Reidemeister I) and the
# trefoil from well-known PDs, and *compute* Jones, then compare to
# the classical answers as a test.  If a PD is wrong the test fails.

# Right-handed trefoil (writhe +3), standard PD:
# (1,5,2,4), (3,1,4,6), (5,3,6,2)
TREFOIL_RH = [(1, 5, 2, 4), (3, 1, 4, 6), (5, 3, 6, 2)]

# Figure-eight (4_1), writhe 0 (two +, two -).  Standard PD:
# (1,6,2,7), (3,8,4,9), (5,10,6,1), (7,2,8,3)  — I'll use Rolfsen / Sage PD.
# Sage: 4_1 PD = [(1,6,2,7),(5,2,6,3),(3,8,4,9),(7,4,8,5)]? Let me use
# a state-sum I can also do by hand for Hopf (2 crossings = 4 states).

# Hopf link by hand, to pin the PD convention:
# Two positive crossings.  A/A smoothing of both crossings of a positive
# Hopf gives 2 loops or 1 loop depending...
# I'll implement a tiny "two-crossing Hopf" from a known picture:
# Crossings of a positive Hopf: both positive.
# Standard result: <Hopf_+> = -A^4 - A^{-4}   (with <○>=1, δ=-A^2-A^{-2})
# writhe = +2, f = (-A^3)^{-2} <H> = A^{-6} <H>
# V(t) = -t^{5/2} - t^{1/2}  (one of the two orientations / conventions).

# Reidemeister-I unknot: a single positive kink.  The diagram has one
# crossing.  PD: one crossing, two of the four "arcs" are the same loop
# on the curl.  Labels: the curl uses a loop arc twice.
# Crossing (1,2,2,3) or (1,1,2,3)?  For a positive kink, the under-strand
# enters, goes around, and the two middle labels form the monogon.
# PD of a positive kink (unknot): (1,2,2,1) or (1,1,2,2).
# We'll try both and keep the one whose bracket is -A^3 (the framed
# unknot of writhe +1 has <kink_+> = -A^3, so f=1).

# I'll resolve PDs in the main() tests.


def specialise_A(p: Poly, Avalue: complex) -> complex:
    return peval(p, Avalue)


def main() -> None:
    # --- empty unknot ---
    u0 = kauffman_bracket([])
    assert u0 == {0: 1}
    print("unknot 0-crossing: <L> =", pfmt(u0), "  at A=-1:", peval(u0, -1),
          " at A=1:", peval(u0, 1), " at A=i:", peval(u0, 1j))

    # two-component unlink: δ
    delta = padd(pmonomial(2, -1), pmonomial(-2, -1))
    print("2-unlink (no crossings): <L>=δ =", pfmt(delta),
          "  at A=-1:", peval(delta, -1),
          " at A=1:", peval(delta, 1),
          " at A=i:", peval(delta, 1j))
    # 3-unlink: δ^2
    d2 = pmul(delta, delta)
    print("3-unlink: <L>=δ^2 =", pfmt(d2),
          "  at A=-1:", peval(d2, -1), " at A=i:", peval(d2, 1j))

    # --- Reidemeister I kink: find the PD that gives <kink_+> = -A^3 ---
    print("\n== Reidemeister-I kink PD search (expect <L>=-A^3 for +kink) ==")
    candidates = {
        "(1,2,2,1)": [(1, 2, 2, 1)],
        "(1,1,2,2)": [(1, 1, 2, 2)],
        "(1,2,1,2)": [(1, 2, 1, 2)],
        "(1,2,3,2) with 3 identified? skip": None,
        "(2,1,1,2)": [(2, 1, 1, 2)],
        "(1,2,2,3) three labels": [(1, 2, 2, 3)],  # may be an open? 3 arcs, odd
    }
    kink_pd = None
    for name, pd in candidates.items():
        if pd is None:
            continue
        try:
            br = kauffman_bracket(pd)
        except Exception as e:
            print(f"  {name}: error {e}")
            continue
        print(f"  {name}: <L>={pfmt(br)}  A=-1:{peval(br,-1)}  A=i:{peval(br,1j)}")
        if br == pmonomial(3, -1) or br == pmonomial(-3, -1) or br == {3: -1}:
            kink_pd = pd
            print("    ** matches -A^3")
        if br == {3: 1} or br == {-3: -1} or br == {-3: 1}:
            print("    ** close (sign/power)")

    # Hand calculation of one-crossing unknot (positive kink):
    # A-smoothing: one loop (the kink opens to an unknot).
    # B-smoothing: two loops (the monogon plus the rest).
    # <L> = A <○> + A^{-1} δ <○> = A + A^{-1}(-A^2-A^{-2}) = A - A - A^{-3} = -A^{-3}.
    # That's the *other* kink (negative writhe), giving -A^{-3}.
    # The opposite kink: B and A swapped: A^{-1} + A δ = A^{-1} + A(-A^2-A^{-2})
    # = A^{-1} - A^3 - A^{-1} = -A^3.  Yes.
    # So one convention of "which is A-smoothing on a +crossing" must be
    # pinned.  We do not need the kink PD if we use the hand calculation,
    # which follows from the skein axioms alone.
    print("\nHand (axiom) R-I:")
    print("  kink with A-smooth=1 loop, B-smooth=2 loops: <L>=A + A^{-1}δ = -A^{-3}")
    hand_neg = padd(pmonomial(1, 1), pmul(pmonomial(-1, 1), delta))
    print("   computed", pfmt(hand_neg), "  (framed unknot of writhe -1)")
    hand_pos = padd(pmonomial(-1, 1), pmul(pmonomial(1, 1), delta))
    print("  swapped: <L>=A^{-1}+A δ =", pfmt(hand_pos), "  (framed unknot of writhe +1)")
    assert hand_neg == {-3: -1}
    assert hand_pos == {3: -1}
    # writhe normalisation: w=+1, (-A^3)^{-1} * (-A^3) = 1
    f_pos = writhe_normalise(hand_pos, 1)
    f_neg = writhe_normalise(hand_neg, -1)
    print("  f(kink_+)=", pfmt(f_pos), "  f(kink_-)=", pfmt(f_neg), "  (both 1: unknot)")
    assert f_pos == {0: 1} and f_neg == {0: 1}

    # Crossing change at A=-1: the two kinks (which are both unknots,
    # but as *framed* diagrams they are L+ and L- relative to a crossing)
    # have equal brackets at A=-1:
    print("  <kink_+>(A=-1)=", peval(hand_pos, -1),
          "  <kink_->(A=-1)=", peval(hand_neg, -1),
          "  equal:", peval(hand_pos, -1) == peval(hand_neg, -1))
    print("  <kink_+>(A=i)=", peval(hand_pos, 1j),
          "  <kink_->(A=i)=", peval(hand_neg, 1j),
          "  equal:", peval(hand_pos, 1j) == peval(hand_neg, 1j))

    # --- Hopf, 2 crossings.  Build from axioms / two-crossing state sum. ---
    # We try standard PDs and keep the one that gives the textbook Jones.
    print("\n== Hopf link PD search (expect V = -t^{5/2}-t^{1/2} or -t^{-5/2}-t^{-1/2}) ==")
    hopf_pds = {
        "PD-A (1,4,2,5),(3,6,4,1)": ([(1, 4, 2, 5), (3, 6, 4, 1)], 2),
        "PD-B (1,2,3,4),(3,2,1,4)": ([(1, 2, 3, 4), (3, 2, 1, 4)], 2),
        "PD-C (1,3,2,4),(3,1,4,2)": ([(1, 3, 2, 4), (3, 1, 4, 2)], 2),
        "PD-D (1,4,2,3),(3,2,4,1)": ([(1, 4, 2, 3), (3, 2, 4, 1)], 2),
        "PD-E (1,2,3,4),(1,2,3,4)": ([(1, 2, 3, 4), (1, 2, 3, 4)], 2),
        "PD-F (1,4,2,5),(5,2,6,3)+fix": None,
        "PD-G (1,5,2,4),(3,1,4,6) wait 3-cross": None,
        "PD-H (2,5,3,6),(4,1,5,2) need 6 labels": ([(1, 4, 2, 5), (5, 2, 6, 3)], None),
        "PD-I (1,3,2,4),(4,2,3,1)": ([(1, 3, 2, 4), (4, 2, 3, 1)], 2),
        "PD-J (1,4,2,5),(3,6,4,7) incomplete": None,
        "PD-K (1,5,2,6),(3,1,4,2) missing": None,
        "PD-L (1,4,2,5),(3,6,4,1) w=-2": ([(1, 4, 2, 5), (3, 6, 4, 1)], -2),
    }
    for name, item in hopf_pds.items():
        if item is None:
            continue
        pd, w = item
        if w is None:
            continue
        br = kauffman_bracket(pd)
        f = writhe_normalise(br, w)
        V = jones_from_f(f)
        print(f"  {name}: <L>={pfmt(br)}  f={pfmt(f)}  V={pfmt_t(V)}")
        print(f"    A=-1: <L>={peval(br,-1)}  f={peval(f,-1)}   A=i: <L>={peval(br,1j)}")

    # Axiom / state-sum for the positive Hopf, done by hand as a check
    # of the algebra (independent of PD):
    # Positive Hopf, two + crossings.  Four states:
    # AA: 2 loops, A^2 δ
    # AB: 1 loop, A^{0} = 1
    # BA: 1 loop, 1
    # BB: 2 loops, A^{-2} δ
    # Wait: actually for the Hopf, AA is 2 loops and BB is 2 loops? or
    # one of them is 0 loops (impossible) / 2, and the mixed are 1.
    # Standard: <Hopf> = A^2 δ + 2 + A^{-2} δ = (A^2+A^{-2})(-A^2-A^{-2}) + 2
    # = - (A^2+A^{-2})^2 + 2 = -A^4 - 2 - A^{-4} + 2 = -A^4 - A^{-4}.
    hand_hopf = padd(pmul(pmonomial(2, 1), delta),
                     padd({0: 2}, pmul(pmonomial(-2, 1), delta)))
    print("  hand (AA=2 loops, mixed=1, BB=2 loops): <Hopf> =", pfmt(hand_hopf))
    assert hand_hopf == {4: -1, -4: -1}
    for w in (2, -2):
        f = writhe_normalise(hand_hopf, w)
        V = jones_from_f(f)
        print(f"  hand Hopf, writhe {w}: f={pfmt(f)}  V={pfmt_t(V)}")
        print(f"    f(A=-1)={peval(f,-1)}  f(A=i)={peval(f,1j)}")
        # Jones at t=1: all t-powers become 1, sum of coefficients
        v_at_1 = sum(V.values())
        print(f"    V(t=1) = sum of coeffs = {v_at_1}")

    # --- Trefoil ---
    print("\n== Right-handed trefoil ==")
    br = kauffman_bracket(TREFOIL_RH)
    print("  PD TREFOIL_RH: <L> =", pfmt(br))
    for w in (3, -3, 1, -1, 0):
        f = writhe_normalise(br, w)
        V = jones_from_f(f)
        print(f"  w={w}: f={pfmt(f)}  V={pfmt_t(V)}  V(t=1)={sum(V.values())}")
        print(f"    <L>(A=-1)={peval(br,-1)}  f(A=-1)={peval(f,-1)}  "
              f"<L>(A=i)={peval(br,1j)}")

    # Hand state-sum for the RH trefoil is standard:
    # <3_1> = A^7 - A^3 - A^{-5}   or   -A^5 - A^{-3} + A^{-7}
    # depending on crossing convention.  Jones V= t + t^3 - t^4  (RH).
    # We'll just report what the PD gives and whether V(t=1)=1.

    # Crossing symmetry at A=-1, A=1, not at A=i: already from the skein
    # axiom, computed here as a polynomial identity.
    print("\n== Skein axiom specialisations (polynomial identities) ==")
    # <L+> - A <L0> - A^{-1} <L∞> = 0 always.
    # At A=-1: <L+> + <L0> + <L∞> = 0, and the same for L-, so <L+>=<L->.
    # Explicitly: the difference <L+>-<L-> = (A-A^{-1})(<L0>-<L∞>).
    diff_coeff = padd(pmonomial(1, 1), pmonomial(-1, -1))  # A - A^{-1}
    print("  <L+>-<L-> = (A-A^{-1})(<L0>-<L∞>)")
    print("  (A-A^{-1}) =", pfmt(diff_coeff),
          "  at A=-1:", peval(diff_coeff, -1),
          "  at A=1:", peval(diff_coeff, 1),
          "  at A=i:", peval(diff_coeff, 1j))
    assert peval(diff_coeff, -1) == 0
    assert peval(diff_coeff, 1) == 0
    assert peval(diff_coeff, 1j) != 0

    # Jones skein at t=1: t^{-1} V+ - t V- = (t^{1/2}-t^{-1/2}) V0
    # left coeff of the crossing-change vanishes at t=1, right too.
    print("  Jones skein prefactors at t=1: t^{-1}-t = 0,  t^{1/2}-t^{-1/2}=0.")
    print("  So V(L+)=V(L-) at t=1, and the skein does not constrain V(L0).")

    # Loop values
    print("\n== Loop values δ=-A^2-A^{-2} ==")
    for name, Aval, expected in [("A=-1", -1, -2), ("A=1", 1, -2), ("A=i", 1j, 2)]:
        dval = peval(delta, Aval)
        print(f"  {name}: δ={dval}  (expected {expected})")
        assert dval == expected or abs(dval - expected) < 1e-12

    # Jones at t=1 from known polynomials (quoted only as a check on
    # the *algebra of specialisation*, after we have computed V from a
    # hand Hopf and the kink).  For any knot, crossing-change invariance
    # plus V(unknot)=1 gives V=1.  For an n-component link, V(t=1)=(-2)^{n-1}
    # in the convention V(unlink_n)=(-t^{1/2}-t^{-1/2})^{n-1}.
    print("\n== V(t=1) from the unlink formula (-t^{1/2}-t^{-1/2})^{n-1} ==")
    # At t=1: (-1-1)^{n-1}=(-2)^{n-1}
    for n in range(1, 5):
        print(f"  n={n} components (unlink): V(1)={(-2)**(n-1)}")
    print("  Hopf (2 components, hand, w=+2): V(1)=",
          sum(jones_from_f(writhe_normalise(hand_hopf, 2)).values()))
    print("  unknot (kink_+): V(1)=",
          sum(jones_from_f(writhe_normalise(hand_pos, 1)).values()))


if __name__ == "__main__":
    main()
