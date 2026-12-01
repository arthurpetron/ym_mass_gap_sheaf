"""PLAN 2026-12-01, N-IF1: rigorous (arb interval) Migdal-Kadanoff-type UPPER and LOWER coupling flows, d=4, b=2,
SU(2) heat kernel vs matched U(1) (Villain/heat kernel), from w = 0.779, steps 0..3.
Conventions (same as mk_flow.py / repo coeffW): SU(2) f = sum_s (s+1) a_s chi_s, a_s = w^{s(s+2)} (s = doubled spin);
U(1) f = sum_n a_n e^{in phi}, a_n = q^{n^2}, q = w^3 (so a_1 matches: I2/I1-type matching a_1 = w^3).
UPPER flow (Tomboulis/Ito bond moving, Hoelder): f <- f^zeta, zeta = b^(d-2) = 4, renormalise a_s = <f,chi_s>/((s+1)<f,1>),
   then decimation a_s <- a_s^(b^2) = a_s^4 (exact for character-positive weights).  This is the rigorous upper-bound recursion
   Z_Lambda <= Z_{Lambda'}(a^U) (and its twisted analogue) in Tomboulis 0707.2179; it coincides with the MK heuristic.
LOWER flow: the plaquettes that would be moved are dropped (a -> 0 for them; Z is increasing in character-positive
   coefficients), i.e. zeta = 1, then the same exact decimation: a_s <- a_s^4.  Z_Lambda >= Z_{Lambda'}(a^L).
Rigour: f^4 is computed exactly in the character ring with arb balls on s <= N; the omitted tail r = f - f_N obeys
   ||r||_inf <= eps (|chi_s| <= s+1), so every coefficient of f^4 moves by <= delta = 4 (M+eps)^3 eps (||chi_s||_1 <= 1).
   Coefficients beyond N' carry a Gaussian envelope |B_s| <= C rho^{s^2} propagated by
   C_c <= C^4 H^4 rho^{c^2/8}/(c+1),  H = sum_n (n+1) rho^{n^2/2}   (multiplicity of chi_c in prod chi_{n_i} <= prod(n_i+1)/(c+1),
   sum n_i >= c => sum n_i^2 >= c^2/4); U(1) the same without dimension factors.
Output: CERTIFIED enclosures of a_1 along both flows.  U(1)-false content = SU(2) vs U(1) separation of the upper flow."""
import json, time, resource, sys
from flint import arb, ctx
ctx.prec = 200
W = arb(779) / 1000; N = 48
def env_fit(B, dimfac):
    """choose rho, C with |B_s| <= C rho^{s^2} for s <= len(B)-1 (explicit) -- caller supplies tail envelope separately"""
    return None
def su2_mul(A, Bv, nmax):
    out = [arb(0)] * (nmax + 1)
    for a, x in enumerate(A):
        if x == 0: continue
        for b, y in enumerate(Bv):
            if y == 0: continue
            xy = x * y
            for c in range(abs(a - b), min(a + b, nmax) + 1, 2): out[c] += xy
    return out
def u1_mul(A, Bv, nmax):   # dicts n -> coeff, n >= -nmax..nmax
    out = {}
    for a, x in A.items():
        for b, y in Bv.items():
            c = a + b
            if abs(c) <= nmax: out[c] = out.get(c, arb(0)) + x * y
    return out
def tail_sum(C, rho, N, dim):          # sum_{s>N} dim(s) C rho^{s^2}, rigorous geometric majorant
    s = N + 1; t = arb(0)
    for k in range(200): t += (s + k + 1 if dim else 1) * C * rho ** ((s + k) ** 2)
    last = (s + 200 + 1 if dim else 1) * C * rho ** ((s + 200) ** 2); r = rho ** (2 * (s + 200))
    return (t + last * 2 / (1 - r)) * (1 if dim else 2)   # (U(1): both signs)
def best_env(Bhi, Cprev, rhoprev, N, dim):
    """global envelope for explicit B_0..B_N (upper ends) combined with prior tail envelope (Cprev,rhoprev) for s > N"""
    best = None
    for k in range(1, 200):
        rho = arb(k) / 200
        if rho <= rhoprev: continue
        C = max([Bhi[s] / rho ** (s * s) for s in range(N + 1)] + [Cprev])   # Cprev rho_prev^{s^2} <= Cprev rho^{s^2}
        H = sum(((n + 1) if dim else 1) * rho ** (n * n / 2) for n in range(0, 400)) * (1 if dim else 2)
        sc = C ** 4 * H ** 4
        if best is None or (sc * rho ** (N * N / 8)).upper() < best[0].upper(): best = (sc * rho ** (N * N / 8), rho, C, H)
    return best[1], best[2], best[3]
def step_upper(B, eps, Cenv, rho, dim):
    """B explicit (s=0..N); eps = rigorous sup-norm bound of the omitted tail f - f_N.
    SU(2): f_N^4 exact up to 4N; beyond 4N the true coefficient lies in [0, delta]; the new tail sup is
      sum_{N<s<=4N}(s+1)B'_s + (delta/C0)^4/(4N+1)  (B'_s <= delta^4/((s+1)^3 C0^4)).
    U(1): Gaussian envelope |B_n| <= Cenv rho^{n^2} beyond N (positive-definite f), halving rule (see docstring)."""
    if dim:
        M = sum((s + 1) * abs(B[s]) for s in range(N + 1))
        f2 = su2_mul(B, B, 2 * N); f4 = su2_mul(f2, f2, 4 * N); NN = 4 * N
    else:
        M = abs(B[0]) + 2 * sum(abs(B[n]) for n in range(1, N + 1))
        D = {n: B[abs(n)] for n in range(-N, N + 1)}; f2 = u1_mul(D, D, 2 * N); f4d = u1_mul(f2, f2, N); f4 = [f4d[n] for n in range(N + 1)]; NN = N
    delta = 4 * (M + eps) ** 3 * eps
    f4 = [x + arb(0, delta.upper()) for x in f4]
    c0 = f4[0]; a_new = []
    for s in range(NN + 1):
        lo = max(f4[s].lower(), 0); hi = f4[s].upper()
        v = arb((lo + hi) / 2, (hi - lo) / 2) if hi > lo else arb(lo)
        a_new.append((v / (((s + 1) if dim else 1) * c0)) ** 4)
    B_new = [((s + 1) if dim else 1) * a_new[s] for s in range(NN + 1)]
    if dim:
        eps_next = sum((s + 1) * B_new[s].upper() for s in range(N + 1, NN + 1)) + (delta / c0.lower()) ** 4 / (4 * N + 1)
        eps_next = arb(eps_next.upper()); Cn, rn = None, None
    else:
        rho_g, C_g, H = best_env([abs(x).upper() for x in B], Cenv, rho, N, dim)
        Cn = (C_g ** 4 * H ** 4 / c0.lower()) ** 4; rn = rho_g.sqrt(); eps_next = tail_sum(Cn, rn, N, dim)
    return a_new[:N + 1], B_new[:N + 1], eps_next, Cn, rn, eps, delta
def run(dim, name, a0):
    a = a0; B = [((s + 1) if dim else 1) * a[s] for s in range(N + 1)]
    # initial envelope for s > N: SU(2) B_s=(s+1)w^{s(s+2)} <= 1 * w^{s^2}  for s >= 2 ((s+1)w^{2s} <= 1);  U(1) a_n = q^{n^2} = (w^3)^{n^2}
    Cenv, rho = (arb(1), W) if dim else (arb(1), W ** 3)
    eps = tail_sum(Cenv, rho, N, dim)
    rows = [dict(step=0, a1_upper=str(a[1]), a1_lower=str(a[1]))]
    aL1 = a[1]
    print(f'{name} step 0: a1 = {a[1].str(12)}', flush=True)
    for k in range(1, 4):
        t = time.time()
        a, B, tailnext, Cenv, rho, eps, delta = step_upper(B, eps, Cenv, rho, dim)
        aL1 = aL1 ** 4
        print(f'{name} step {k}: UPPER a1 = {a[1].str(15, radius=True)} (rad {a[1].rad().str(3)}); tail eps_in {float(eps.upper()):.2e} delta {float(delta.upper()):.2e} '
              f'next-tail {float(tailnext.upper()):.2e} | LOWER a1 = {aL1.str(12)} | slack (U-L)/U = {((a[1]-aL1)/a[1]).str(6)}  ({time.time()-t:.0f}s)', flush=True)
        eps = tailnext
        rows.append(dict(step=k, a1_upper=a[1].str(20, radius=True), a1_upper_rad=float(a[1].rad()), a1_lower=aL1.str(20),
                         a2_upper=a[2].str(12), tail_eps=float(eps.upper()), delta=float(delta.upper()), next_tail=float(tailnext.upper()),
                         slack=((a[1] - aL1) / a[1]).str(10)))
    return rows
t0 = time.time()
su2 = run(True, 'SU(2)', [W ** (s * (s + 2)) for s in range(N + 1)])
u1 = run(False, 'U(1) ', [(W ** 3) ** (n * n) for n in range(N + 1)])
out = dict(label='CERTIFIED (arb, prec 200 bits, explicit truncation tails) for the enclosures; the IF verdict is a reading of them',
           N=N, w='779/1000', SU2=su2, U1=u1, cpu_s=time.process_time(), peak_rss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024)
json.dump(out, open('results/mk_bounds.json', 'w'), indent=1)
print(f'[end] cpu {time.process_time():.0f}s rss {out["peak_rss_MiB"]:.0f}MiB', flush=True)
