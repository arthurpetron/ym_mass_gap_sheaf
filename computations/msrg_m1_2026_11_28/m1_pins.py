"""M1 (MULTISCALE-RG-SCOPE addendum): certified conditional-pin bounds for the coarse 2x2 loop.
Exact rationals (fractions.Fraction) only; every truncation carries an explicit tail bound.
SU(2) Wilson heat kernel f(U) = sum_s (s+1) w^{s(s+2)} chi_s(U)  (coeffW), w = 1/2, u = w^3 = 1/8.
Conventions: s = 2j; chi_s at half-angle phi is U_s(c), c = cos(phi) (Chebyshev 2nd kind).
Run: python3 -P m1_pins.py   (prlimit --as=1GiB, OMP_NUM_THREADS=1)
"""
from fractions import Fraction as F
from math import comb
import sys, time, resource
T0 = time.process_time()
w = F(1, 2); S = 10                      # spin truncation s <= S (tails certified below)
beta = lambda s: w ** (s * (s + 2))
# ---------- polynomials (ascending Fraction lists) ----------
def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
def pscale(a, k): return [k * x for x in a]
def pmul(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): c[i + j] += x * y
    return c
def peval(a, x):
    r = F(0)
    for co in reversed(a): r = r * x + co
    return r
def pdiv_linear(a, root):              # divide by (c - root); assert exact
    n = len(a) - 1; q = [F(0)] * n; r = a[n]
    for i in range(n - 1, -1, -1): q[i] = r; r = a[i] + r * root
    assert r == 0, "non-exact division"; return q
U = [[F(1)], [F(0), F(2)]]
for s in range(1, S + 2): U.append(padd(pscale([F(0)] + U[s], 2), pscale(U[s - 1], -1)))
# ---------- Bernstein positivity on [lo,hi] (exact, with subdivision) ----------
def to_unit(a, lo, hi):                 # p(lo + (hi-lo) t)
    res = [F(0)]; lin = [lo, hi - lo]; pw = [F(1)]
    for co in a: res = padd(res, pscale(pw, co)); pw = pmul(pw, lin)
    return res
def bern(a):
    n = len(a) - 1
    return [sum(F(comb(k, i), comb(n, i)) * a[i] for i in range(k + 1)) for k in range(n + 1)]
def decast(b):                          # split Bernstein coeffs at t=1/2
    n = len(b) - 1; L = [b[0]]; R = [b[-1]]; cur = b[:]
    for _ in range(n):
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]; L.append(cur[0]); R.append(cur[-1])
    return L, R[::-1]
def positive(a, lo, hi, depth=40):
    stack = [(bern(to_unit(a, lo, hi)), 0)]; pieces = 0
    while stack:
        b, d = stack.pop(); pieces += 1
        if min(b) > 0: continue
        if b[0] <= 0 or b[-1] <= 0 or d >= depth: return False, pieces
        L, R = decast(b); stack += [(L, d + 1), (R, d + 1)]
    return True, pieces
# ---------- certified tails ----------
def tail(S0, P, extra=F(1)):            # >= sum_{s>=S0} (s+2)^P w^{s(s+2)} * extra
    r = 2 ** P * w ** (2 * S0 + 2); assert r < 1
    return extra * (S0 + 2) ** P * w ** (S0 * (S0 + 2)) / (1 - r)
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
def fl(x, d=6): return f"{float(x):.{d}e}"
# ======================= SU(2), two pins (isolated 2^3 block) =======================
# p(x) = f(x) f(xC); E[D^{1/2}(x)] = diag(lambda+,lambda-), |lambda| = |A|/(2cos(phi/2)), A = N/Z,
# Z(c) = sum (s+1) beta_s^2 U_s(c),  N(c) = (1+c) Nt(c),  Nt = sum beta_s beta_{s+1} h_s,
# h_s = ((s+1)U_{s+1} + (s+2)U_s)/(1+c).  rho^2(c) = (1+c) Nt^2 / (2 Z^2).
Z = [F(0)]
for s in range(S + 1): Z = padd(Z, pscale(U[s], (s + 1) * beta(s) ** 2))
Nt = [F(0)]; hs = []
for s in range(S):
    g = padd(pscale(U[s + 1], s + 1), pscale(U[s], s + 2)); h = pdiv_linear(g, F(-1)); hs.append(h)
    Nt = padd(Nt, pscale(h, beta(s) * beta(s + 1)))
TZ = tail(S + 1, 2, w ** 0) * w ** ((S + 1) * (S + 3))               # sum_{s>S} (s+1)^2 beta_s^2
TN = tail(S, 5, 2) * w ** ((S + 1) * (S + 3))                       # sum_{s>=S} beta_s beta_{s+1} * 2(s+1)^3(s+2) (Markov)
ZL = padd(Z, [-TZ])
okZ, pz = positive(ZL, F(-1), F(1)); assert okZ
R = peval(Nt, F(1)) ** 2 / peval(Z, F(1)) ** 2                     # rho_S^2 at c = 1 (aligned pins)
Rp = R * (1 + F(1, 10 ** 9)) + F(1, 10 ** 30)
okall = True; pieces = 0
for sg in (1, -1):
    NN = padd(Nt, [sg * TN])
    Q = padd(pscale(pmul(ZL, ZL), 2 * Rp), pscale(pmul([F(1), F(1)], pmul(NN, NN)), -1))
    ok, pc = positive(Q, F(-1), F(1)); okall &= ok; pieces += pc
say("SU(2) w=1/2, S=%d, tails TZ=%s TN=%s" % (S, fl(TZ, 2), fl(TN, 2)))
say("  certified: sup over pin offset C of rho2(C)^2 <= R' := rho2_S(aligned)^2 (1+1e-9) [Bernstein, both tail signs]: %s (%d pieces)" % (okall, pieces))
rho2_lo = (abs(peval(Nt, F(1))) - TN) / (peval(Z, F(1)) + TZ)        # rigorous lower bound on rho2 (aligned)
say("  rho2 in [%s, sqrt(%s)] ; rho2^4 <= R'^2 = %s" % (fl(rho2_lo, 9), fl(Rp, 12), fl(Rp ** 2, 9)))
say("  => isolated open 2^3 block, decimation map: |u'_block| = |<chi_1/2(P)>/2| <= %s  (gate 0.03)" % fl(Rp ** 2, 6))
# ======================= SU(2), k aligned pins (bulk lower bound on the method) =======================
def fuse(a, b, Smax):
    c = [F(0)] * (Smax + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    for k in range(abs(i - j), min(i + j, Smax) + 1, 2): c[k] += x * y
    return c
fS = [(s + 1) * beta(s) for s in range(S + 1)]
r_tail = tail(S + 1, 2)                                               # sup |f - f_S| <= sum_{s>S}(s+1)^2 beta_s
fmin = sum((s + 1) ** 2 * (-1) ** s * beta(s) for s in range(S + 1)) - r_tail   # f >= f(-1) for heat kernel? use min over grid below
# rigorous min of f_S on [0,pi]: f_S(c) as polynomial in c=cos(phi) via U_s; Bernstein-certify f_S - m > 0
fpoly = [F(0)]
for s in range(S + 1): fpoly = padd(fpoly, pscale(U[s], fS[s]))
m = F(53, 100); okm, _ = positive(padd(fpoly, [-m - r_tail]), F(-1), F(1)); assert okm
eps = r_tail / m
say("  f >= 53/100 certified on SU(2); truncation rel. error eps = %s" % fl(eps, 2))
res = {}
for k in (2, 4, 6):
    a = [F(1)] + [F(0)] * (2 * S * k)
    for _ in range(k): a = fuse(a, fS, S * k)
    uS = a[1] / (2 * a[0]); err = 2 * (((1 + eps) / (1 - eps)) ** k - 1)
    res[k] = (uS - err, uS + err)
    say("  k=%d aligned pins: E[chi/2]_{f^k} in [%s, %s]; (.)^4 >= %s" % (k, fl(uS - err, 9), fl(uS + err, 9), fl((uS - err) ** 4, 6)))
say("  => bulk 3D (k=4): conditional-pin certificate for the coarse loop is >= %s > 0.03 (method cannot pass)" % fl(res[4][0] ** 4, 6))
say("     4D / 3D slice with 2 kinetic pins (k=6): >= %s" % fl(res[6][0] ** 4, 6))
say("  2D slice exact decimation: u' = u^4 = %s = %s; d u'/du = 4u^3 = %s" % (F(1, 8) ** 4, fl(F(1, 8) ** 4, 6), F(4, 8 ** 3)))
# ======================= U(1) control, matched q = u = 1/8 =======================
q = F(1, 8); M = 8
c = {n: q ** (n * n) for n in range(-M, M + 1)}
# two pins: |E e^{ix}| = |2 sum_{m>=0} c_m c_{m+1} T_{2m+1}(y)| / (c_0^2 + 2 sum c_n^2 T_{2n}(y)), y = cos(phi/2) in [0,1]
Tc = [[F(1)], [F(0), F(1)]]
for n in range(1, 2 * M + 3): Tc.append(padd(pscale([F(0)] + Tc[n], 2), pscale(Tc[n - 1], -1)))
NU = [F(0)]; ZU = [c[0] ** 2]
for mm in range(M): NU = padd(NU, pscale(Tc[2 * mm + 1], 2 * c[mm] * c[mm + 1]))
for n in range(1, M + 1): ZU = padd(ZU, pscale(Tc[2 * n], 2 * c[n] ** 2))
tU = 4 * q ** (M * M) / (1 - q)                                       # crude tail on both sums
RU = (peval(NU, F(1)) / peval(ZU, F(1))) ** 2; RUp = RU * (1 + F(1, 10 ** 9)) + F(1, 10 ** 30)
okU = True
for sg in (1, -1):
    NN = padd(NU, [sg * tU]); ZZ = padd(ZU, [-tU])
    QU = padd(pscale(pmul(ZZ, ZZ), RUp), pscale(pmul(NN, NN), -1)); ok, _ = positive(QU, F(0), F(1)); okU &= ok
say("U(1) q=1/8: two-pin sup certified at aligned: %s; rho2 <= sqrt(%s); rho2^4 <= %s" % (okU, fl(RUp, 12), fl(RUp ** 2, 6)))
def ufuse(a, b, Mx):
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            if abs(i + j) <= Mx: r[i + j] = r.get(i + j, 0) + x * y
    return r
for k in (2, 4, 6):
    a = {0: F(1)}
    for _ in range(k): a = ufuse(a, c, M * k)
    uk = a[1] / a[0]   # tail negligible: q^{M^2} ~ 8^-64
    say("  U(1) k=%d aligned pins: E[cos x]_{f^k} = %s ; (.)^4 = %s" % (k, fl(uk, 9), fl(uk ** 4, 6)))
# ---- U(1) exact open 2^3 cube Wilson loop of a coarse face (2-chains = delta of 3-chains, H_2 = 0) ----
import itertools
cubes = list(itertools.product((0, 1), repeat=3)); idx = {cb: i for i, cb in enumerate(cubes)}
plaq = []   # (below cube idx or None, above cube idx or None, is_bottom_face_of_block)
for ax in range(3):
    for pos in range(3):
        for o in itertools.product((0, 1), repeat=2):
            def cube_at(p):
                if p < 0 or p > 1: return None
                cc = list(o); cc.insert(ax, p); return idx[tuple(cc)]
            plaq.append((cube_at(pos - 1), cube_at(pos), ax == 2 and pos == 0))
Mm = 2
from collections import Counter
cz = Counter(); cn = Counter()
for mvec in itertools.product(range(-Mm, Mm + 1), repeat=8):
    ez = en = 0
    for (b, t, bot) in plaq:
        n = (mvec[b] if b is not None else 0) - (mvec[t] if t is not None else 0)
        ez += n * n; en += (n + 1) ** 2 if bot else n * n
    cz[ez] += 1; cn[en] += 1
Zc = sum(v * q ** e for e, v in cz.items()); Nc = sum(v * q ** e for e, v in cn.items())
g = lambda k: q ** (3 * (k - 1) ** 2)                                 # each cube has 3 own outer faces, |n| >= |m|-1
G_all = 1 + 2 * sum(g(k) for k in range(1, 40)); G_tail = 2 * sum(g(k) for k in range(Mm + 1, 40))
tailc = 8 * G_tail * G_all ** 7
Wlo = (Nc - tailc) / (Zc + tailc); Whi = (Nc + tailc) / Zc
say("U(1) exact open 2^3 cube, coarse face loop: W in [%s, %s] (q^4 = %s); tail <= %s" % (fl(Wlo, 9), fl(Whi, 9), fl(q ** 4, 6), fl(tailc, 2)))
ru = resource.getrusage(resource.RUSAGE_SELF)
say("CPU %.1f s, peak RSS %d MB" % (time.process_time() - T0, ru.ru_maxrss // 1024))
open("m1_pins_output.txt", "w").write("\n".join(out) + "\n")
