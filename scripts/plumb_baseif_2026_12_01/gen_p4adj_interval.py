#!/usr/bin/env python3
"""Generate the exact-rational interval certificate for P4adj (slice a).

Re-derives truncation tails, Fmax and the 5000-interval L_k bound with the
same formulae as scripts/pinned_half_2026_11_30/base/cert_p4/check_p4.py
(independent of p4_cert.py / exact_f.py), reads the float-stage leaf rhos
from p4_certificate.json (and/or level0.npz), applies the checker's 1e-6
relative slack, and emits Lean data + the Lipschitz/exp chain numerals.

The float evaluation of G itself is NOT re-proved here.  Leaf rhos, gmin,
dmin, the 5000 L_k values, and the 20480 leaf minima are a docs-only residual,
script-checked by check_p4.py (and this generator, same formulae); they do
not enter Lean as a hypothesis.  Numerals emitted after that slack (constants,
the L_k *maximum* short upper bound, coverage, exp_up, the one-factor chain)
are Nat inequalities checked by `decide`.  The const-witness theorems in
PinnedHalfP4adjCert are arithmetic on those outputs, not a bound on true τ(θ).

Usage (from anywhere):
  python3 -P gen_p4adj_interval.py \\
      --cert /path/to/p4_certificate.json \\
      --out-dir /path/to/lean/YMGap/RG
"""
from __future__ import annotations
import argparse, json, sys, time
from fractions import Fraction as Fr
from math import comb, isqrt
from pathlib import Path
import sys
sys.set_int_max_str_digits(0)

def ks(s: int, W: Fr = Fr(779, 1000)) -> Fr:
    return (s + 1) * W ** (s * (s + 2))

def dmax(s: int, k: int) -> int:
    if k > s:
        return 0
    l, val = 1, 1
    for _ in range(k):
        val *= 2 * l
        l += 1
    n = s - k
    return val * comb(n + 2 * l - 1, n)

def tail(k: int) -> Fr:
    t = sum(ks(s) * dmax(s, k) for s in range(9, 61))
    last = ks(61) * dmax(61, k)
    nxt = ks(62) * dmax(62, k)
    assert nxt * 2 <= last, 'tail remainder test failed'
    return t + 2 * last

def poly_P0() -> list[Fr]:
    P0 = [Fr(0)] * 9
    for s in range(9):
        for j in range(s // 2 + 1):
            P0[s - 2 * j] += ks(s) * ((-1) ** j) * comb(s - j, j) * 2 ** (s - 2 * j)
    return P0

def ev(P: list[Fr], c: Fr) -> Fr:
    return sum(p * c ** i for i, p in enumerate(P))

def up(q: Fr, D: int) -> Fr:
    return Fr(-((-q.numerator * D) // q.denominator), D)

def exp_up(a: Fr, K: int = 40) -> Fr:
    s, t = Fr(0), Fr(1)
    for k in range(K + 1):
        s += t
        t = t * a / (k + 1)
    assert t < 1, 'exp_up remainder not < 1'
    return s / (1 - t)

def lk_intervals(N: int, P0: list[Fr], e0: Fr, e1: Fr) -> tuple[Fr, list[tuple[int, int, int]]]:
    """Return (best L, list of (i, lhs, rhs) for sq*dhi*Lden <= Lk_num*flo*Lden-style).

    We emit, for each i, a pair (num, den) of the exact L on the interval
    (sq_up * dhi / flo) together with a flag that flo > 0, so Lean can
    check num * Lk_den <= Lk_num * den.
    """
    P1 = [i * P0[i] for i in range(1, 9)]
    F2 = sum(ks(s) * dmax(s, 2) for s in range(61)) + 1
    F3 = sum(ks(s) * dmax(s, 3) for s in range(61)) + 1
    rows = []
    best = Fr(0)
    for i in range(N):
        a = Fr(-1) + Fr(2 * i, N)
        b = a + Fr(2, N)
        h = Fr(1, N)
        flo = min(ev(P0, a), ev(P0, b)) - F2 * h * h / 2 - e0
        dhi = max(abs(ev(P1, a)), abs(ev(P1, b))) + F3 * h * h / 2 + e1
        assert flo > 0, f'flo not positive at i={i}'
        cm = Fr(0) if a <= 0 <= b else min(abs(a), abs(b))
        q = 1 - cm * cm
        sq = Fr(isqrt(q.numerator * 10 ** 24 // q.denominator) + 1, 10 ** 12)
        L = sq * dhi / flo
        if L > best:
            best = L
        # L <= Lk iff L.num * Lk.den <= Lk.num * L.den; we store L as reduced Fr
        rows.append((i, L.numerator, L.denominator))
    return best, rows

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument('--cert', required=True)
    ap.add_argument('--out-dir', required=True)
    ap.add_argument('--N', type=int, default=5000)
    args = ap.parse_args()
    t0 = time.time()
    cert = json.loads(Path(args.cert).read_text())
    C = {k: Fr(v) for k, v in cert['constants'].items()}

    e0, e1 = tail(0), tail(1)
    P0 = poly_P0()
    Fmax = ev(P0, Fr(1)) + e0
    assert e0 <= C['eps8_0'] and e1 <= C['eps8_1'] and Fmax <= C['Fmax']
    print(f'(1) tails/Fmax ok  e0<={float(C["eps8_0"]):.3e} e1<={float(C["eps8_1"]):.3e} '
          f'Fmax<={float(C["Fmax"]):.7f}  ({time.time()-t0:.1f}s)', flush=True)

    best, rows = lk_intervals(args.N, P0, e0, e1)
    assert best <= C['Lk'], (best, C['Lk'])
    print(f'(1b) L_k intervals {args.N}: independent {float(best):.6f} <= cert {float(C["Lk"]):.6f}  '
          f'({time.time()-t0:.1f}s)', flush=True)
    # Short rational upper bounds (den 10^9) so Lean can decide 5000 inequalities.
    LK_UP_DEN = 10 ** 9
    def round_up(q: Fr, D: int) -> int:
        return -((-q.numerator * D) // q.denominator)
    lk_ups = [round_up(Fr(n, d), LK_UP_DEN) for _, n, d in rows]
    assert all(Fr(n, d) <= Fr(u, LK_UP_DEN) for (_, n, d), u in zip(rows, lk_ups))
    assert max(lk_ups) / LK_UP_DEN <= C['Lk']
    print(f'(1c) short L_k ups: max {max(lk_ups)}/{LK_UP_DEN} <= {C["Lk"]}  ({time.time()-t0:.1f}s)', flush=True)

    recs = cert['records']
    nT0, N0x, N0y = cert['nT0'], cert['N0x'], cert['N0y']
    assert nT0 * 5 * N0x * N0x == len(recs)
    assert not cert['failing']
    # coverage + order
    expect = [((t, 0), (fid, i, j), N0x, N0y)
              for t in range(nT0) for fid in range(5)
              for i in range(N0x) for j in range(N0x)]
    got = [((r['t'][0], r['t'][1]), tuple(r['x']), r['Nx'], r['Ny']) for r in recs]
    assert got == expect, 'leaf coverage / order mismatch'
    print(f'(2) coverage ok: {len(recs)} = {nT0}*5*{N0x}*{N0x}  ({time.time()-t0:.1f}s)', flush=True)

    # slack-adjusted leaf rhos, as dyadic-exact float * (1-1e-6), then a common den
    SLACK = Fr(1, 10 ** 6)
    def slack_fr(x: float) -> Fr:
        # exact value of the float, then * (1-1e-6)
        return Fr(x) * (1 - SLACK)

    rhos = [slack_fr(r['rho']) for r in recs]
    rho_min = min(rhos)
    gmin = slack_fr(cert['gmin'])
    dmin = slack_fr(cert['dmin'])
    print(f'(3) slack-adjusted min rho = {float(rho_min):.12f}  '
          f'gmin={float(gmin):.8f} dmin={float(dmin):.8f}', flush=True)

    E = 4 * C['eps8_0'] * (C['Fmax'] + C['eps8_0']) ** 3
    kerr = (1 - E / gmin) / (1 + E / dmin) * (1 - SLACK)
    Lk = C['Lk']
    SQ2, SQ3, PI = Fr(1414214, 10 ** 6), Fr(1732051, 10 ** 6), Fr(355, 113)
    # all leaves share (Nx,Ny,tl)=(16,16,0)
    rr = PI / (2 * nT0)  # tl = 0
    loss = 2 * Lk * (SQ2 / N0x + SQ3 / N0y + rr)
    factor = kerr / exp_up(loss)
    rho_star = rho_min * factor
    RHO_STAR = Fr(3903, 250000)
    TAU_N, TAU_D = 250000 - 3903, 250000 + 3903
    print(f'(4) rho_* hat = {float(rho_star):.12f} >= {float(RHO_STAR)}: {rho_star >= RHO_STAR}', flush=True)
    assert rho_star >= RHO_STAR

    # ---------- emit Lean ----------
    out = Path(args.out_dir)
    out.mkdir(parents=True, exist_ok=True)

    def fr_pair(q: Fr) -> str:
        return f'({q.numerator}, {q.denominator})'

    # Data file: L_k ratios and slack-adjusted rho numerators over a common den
    # Use a fixed den 10^18 for rhos (floor), proven <= slack-adjusted value
    RDEN = 10 ** 18
    rho_nums = [int(r * RDEN) for r in rhos]  # floor, hence a lower bound
    rmin_num = min(rho_nums)
    # re-check chain with the floored values
    rho_min_floored = Fr(rmin_num, RDEN)
    rho_star_floored = rho_min_floored * factor
    assert rho_star_floored >= RHO_STAR, (rho_star_floored, RHO_STAR)
    print(f'(4b) floored-18 rho_* = {float(rho_star_floored):.12f} still >= {float(RHO_STAR)}', flush=True)

    Lk_n, Lk_d = C['Lk'].numerator, C['Lk'].denominator
    assert all(u * Lk_d <= Lk_n * LK_UP_DEN for u in lk_ups)

    data = []
    data.append('/-!')
    data.append('  Generated by scripts/plumb_baseif_2026_12_01/gen_p4adj_interval.py.')
    data.append('  Do not edit by hand.  Regenerated from p4_certificate.json + exact tails.')
    data.append('-/')
    data.append('namespace YMGap.RG.PinnedHalfP4adj')
    data.append('namespace Data')
    data.append('')
    data.append(f'def nTheta : Nat := {nT0}')
    data.append(f'def nFaces : Nat := 5')
    data.append(f'def nX : Nat := {N0x}')
    data.append(f'def nY : Nat := {N0y}')
    data.append(f'def nLeaves : Nat := {len(recs)}')
    data.append(f'def nLk : Nat := {args.N}')
    data.append(f'def rhoDen : Nat := {RDEN}')
    data.append('')
    data.append(f'def rhoMinNum : Nat := {rmin_num}')
    data.append('')
    data.append(f'def lkUpDen : Nat := {LK_UP_DEN}')
    data.append(f'def lkUpMax : Nat := {max(lk_ups)}')
    data.append('')
    data.append(f'def eps80n : Nat := {C["eps8_0"].numerator}')
    data.append(f'def eps80d : Nat := {C["eps8_0"].denominator}')
    data.append(f'def eps81n : Nat := {C["eps8_1"].numerator}')
    data.append(f'def eps81d : Nat := {C["eps8_1"].denominator}')
    data.append(f'def Fmaxn : Nat := {C["Fmax"].numerator}')
    data.append(f'def Fmaxd : Nat := {C["Fmax"].denominator}')
    data.append(f'def Lkn : Nat := {Lk_n}')
    data.append(f'def Lkd : Nat := {Lk_d}')
    # slack-adjusted gmin, dmin as reduced rationals (from float * (1-1e-6); typically short)
    data.append(f'def gminn : Nat := {gmin.numerator}')
    data.append(f'def gmind : Nat := {gmin.denominator}')
    data.append(f'def dminn : Nat := {dmin.numerator}')
    data.append(f'def dmind : Nat := {dmin.denominator}')
    # chain numerals
    data.append(f'def En : Nat := {E.numerator}')
    data.append(f'def Ed : Nat := {E.denominator}')
    data.append(f'def kerrn : Nat := {kerr.numerator}')
    data.append(f'def kerrd : Nat := {kerr.denominator}')
    data.append(f'def lossn : Nat := {loss.numerator}')
    data.append(f'def lossd : Nat := {loss.denominator}')
    eup = exp_up(loss)
    data.append(f'def expUpn : Nat := {eup.numerator}')
    data.append(f'def expUpd : Nat := {eup.denominator}')
    data.append(f'def factorn : Nat := {factor.numerator}')
    data.append(f'def factord : Nat := {factor.denominator}')
    data.append(f'def rhoStarn : Nat := {RHO_STAR.numerator}')
    data.append(f'def rhoStard : Nat := {RHO_STAR.denominator}')
    data.append(f'def tauN : Nat := {TAU_N}')
    data.append(f'def tauD : Nat := {TAU_D}')
    data.append(f'def sq2n : Nat := {SQ2.numerator}')
    data.append(f'def sq2d : Nat := {SQ2.denominator}')
    data.append(f'def sq3n : Nat := {SQ3.numerator}')
    data.append(f'def sq3d : Nat := {SQ3.denominator}')
    data.append(f'def pin : Nat := {PI.numerator}')
    data.append(f'def pid : Nat := {PI.denominator}')
    data.append('')
    data.append('end Data')
    data.append('end YMGap.RG.PinnedHalfP4adj')
    data_path = out / 'PinnedHalfP4adjData.lean'
    data_path.write_text('\n'.join(data) + '\n')
    print(f'wrote {data_path} ({data_path.stat().st_size} bytes) in {time.time()-t0:.1f}s')
    return 0

if __name__ == '__main__':
    sys.exit(main())
