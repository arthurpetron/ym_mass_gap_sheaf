"""T1 (NEW-ROUTES 2026-11-28): exact-rational budget arithmetic for schedule T with a general seed.
Repo facts used (origin/main b4b81977):
  scaleChain_crossover_floor_off takes ANY seed with 0<=seed<1, hseed : WilsonVacuumSqContraction(seed) at nome 1/64,
  and hbudget : E + (1/10) afA^2 inv(1+5+2) < seed; floor = (1-seed)(seed - D) > 0.
  r3_seedT proves the contraction at seed = timeRate = 1/4; WilsonVacuumSqContraction is monotone in r >= 0
  (B(T y,T y) <= r^2 B(y,y) <= r'^2 B(y,y), B(y,y) >= 0), so every seed in [1/4,1) is available.
  B = 942841/22500000 (afTail_T_value).  fineAtT W n eta  <=>  lambda_1(T)^4 <= eta  (two-step factor on ||T^2 y||^2).
TB-DOB ceiling: kappa_* = R/(R^2+1) for rational R with R^4 >= 1/eta.  CERT-REL boost: kap^16 >= 1/eta,
boosted activity t = w^3 * kap * lamB * EB (certT2_act form), lamB = 25831/25000, EB = 1047083/1000000, tB = 187969/1000000.
"""
from fractions import Fraction as F
B = F(942841, 22500000)
def report(name, seed, eta, R, kap):
    E = sum(eta); D = E + B
    ok = D < seed; floor = (1 - seed) * (seed - D)
    print(f"[{name}] seed={seed} E={float(E):.6f} D=E+B={float(D):.6f} D<seed: {ok}  floor={float(floor):.6g} ({floor if ok else '-'})")
    for n in (2, 3, 4):
        r = R[n]; assert r ** 4 >= 1 / eta[n], (n, r)
        k = kap[n]; assert k ** 16 >= 1 / eta[n]
        print(f"   step {n}: eta={eta[n]} -> kappa_* <= {r/(r*r+1)} = {float(r/(r*r+1)):.6f} (R={r});  CERT-REL boost kap={k}")
    return ok
w2 = F(1, 2); lamB = F(25831, 25000); EB = F(1047083, 1000000); tB = F(187969, 1000000)
cur = [F(1, 2**20), F(1, 100), F(1, 128), F(1, 12), F(1, 12)]
report("current T", F(1, 4), cur, {2: F(27, 8), 3: F(15, 8), 4: F(15, 8)}, {2: F(1385, 1000), 3: F(1169, 1000), 4: F(1169, 1000)})
# best reallocation keeping seed = 1/4 (only step 2 moves)
alt = cur[:]; alt[2] = F(1, 32)
report("seed 1/4, eta2=1/32", F(1, 4), alt, {2: F(119, 50), 3: F(15, 8), 4: F(15, 8)}, {2: F(12422, 10000), 3: F(1169, 1000), 4: F(1169, 1000)})
# seed monotonicity: seed = 9/10, eta_2..4 = 1/4
new = [F(1, 2**20), F(1, 100), F(1, 4), F(1, 4), F(1, 4)]
report("seed 9/10, eta2..4=1/4", F(9, 10), new, {2: F(17, 12), 3: F(17, 12), 4: F(17, 12)}, {2: F(1091, 1000), 3: F(1091, 1000), 4: F(1091, 1000)})
new2 = [F(1, 2**20), F(1, 100), F(3, 10), F(3, 10), F(3, 10)]
report("seed 99/100, eta2..4=3/10", F(99, 100), new2, {2: F(1352, 1000), 3: F(1352, 1000), 4: F(1352, 1000)}, {2: F(1079, 1000), 3: F(1079, 1000), 4: F(1079, 1000)})
print("   limit eta->1: kappa_* -> 1/2 (R -> 1); kap -> 1")
# CERT-REL activities at w = 1/2
for lab, kap in (("eta2=1/128 (current)", F(1385, 1000)), ("eta2=1/32", F(12422, 10000)), ("eta2=1/4", F(1091, 1000)), ("no boost", F(1))):
    t = w2 ** 3 * kap * lamB * EB
    print(f"CERT-REL w=1/2 {lab}: t = {float(t):.6f}  (tB = {float(tB)}; ratio t/0.188 = {float(t/F(188,1000)):.4f})")
# SAW path-sum: largest single-link kappa with kappa*G(kappa) <= ceiling, G from exact c_0..c_7 and mu<=11 tail
c = [1, 12, 132, 1412, 14900, 155892, 1622036, 16812444]
def KG(k):
    g = sum(F(ci) * k ** i for i, ci in enumerate(c)); r = 11 * k
    if r >= 1: return None
    return k * (g + F(c[7]) * k ** 7 * r / (1 - r))
for ceil_lab, ceil in (("216/793", F(216, 793)), ("204/433 (eta=1/4)", F(204, 433))):
    lo, hi = F(0), F(1, 11) - F(1, 10**9)
    for _ in range(60):
        mid = (lo + hi) / 2; v = KG(mid)
        if v is not None and v <= ceil: lo = mid
        else: hi = mid
    print(f"SAW: max uniform single-link kappa with kappa*G <= {ceil_lab}: {float(lo):.5f}  (aligned lower bound 0.0900; partial n<=3 sum at 0.090 = {float(F(9,100)*(1+12*F(9,100)+132*F(9,100)**2+1412*F(9,100)**3)):.4f})")
# ---------------- T1b: schedule collapse (head = 1/64, 779/1000; k = 1; AF offset s = 5 keeps afGap(6)) ----------------
print("--- T1b schedule collapse T_min = (1/64, 779/1000, B-tail); B = (1/10) afA^2 inv(5+1+2) unchanged ---")
for seed, eta in ((F(1, 4), F(1, 5)), (F(9, 10), F(3, 4)), (F(99, 100), F(9, 10))):
    D = eta + B; ok = D < seed
    R = F(1)
    while R ** 4 < 1 / eta: R += F(1, 1000)
    print(f"  seed={seed} eta(0.779)={eta}: D={float(D):.6f} < seed: {ok}; floor={float((1-seed)*(seed-D)):.6g}; lambda_1 <= eta^(1/4) = {float(eta)**0.25:.4f}; TB-DOB kappa_* <= {float(R/(R*R+1)):.4f}")
