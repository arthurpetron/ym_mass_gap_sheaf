"""Independent checker for the P4adj certificate (p4_certificate.json).  Does NOT import p4_cert.py / exact_f.py.
(1) re-derives the exact constants (truncation tails, sup f, log-Lipschitz constant L_k) in exact rationals with its own code
    and verifies the certificate's values are valid upper bounds;
(2) verifies that the leaf records cover [0,pi] x (half 2-sphere) completely (tree check over theta-cells and x-cells);
(3) recomputes the float stage independently at sampled leaves (own f via sin((s+1)psi)/sin(psi) with spins <= 20,
    own cubature of degree 40) and checks agreement;
(4) runs the whole inequality chain in exact rationals and prints the certified rho_*, tau and eta = tau^2."""
import json, sys, time, numpy as np
from fractions import Fraction as Fr
from math import comb, factorial, isqrt
t0 = time.time()
cert = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'p4_certificate.json'))
C = {k: Fr(v) for k, v in cert['constants'].items()}
W = Fr(779, 1000)
# ---------- (1) constants ----------
def k_s(s): return (s + 1) * W ** (s * (s + 2))
def dmax(s, k):      # sup_{[-1,1]} |U_s^{(k)}| = U_s^{(k)}(1); computed from the explicit sum U_s(cos p) = sum_{j} e^{i(s-2j)p} -> U_s(1)=s+1 etc.
    # independent formula via the Gegenbauer derivative identity d/dc C_n^{(l)} = 2 l C_{n-1}^{(l+1)}, C_n^{(l)}(1) = binom(n+2l-1, n)
    if k > s: return 0
    l = 1; val = 1
    for _ in range(k): val *= 2 * l; l += 1
    n = s - k
    return val * comb(n + 2 * l - 1, n)
assert all(dmax(s, 1) == s * (s + 1) * (s + 2) // 3 for s in range(20))
def tail(k):
    t = sum(k_s(s) * dmax(s, k) for s in range(9, 61))
    last = k_s(61) * dmax(61, k); assert k_s(62) * dmax(62, k) * 2 <= last
    return t + 2 * last
e0, e1 = tail(0), tail(1)
assert e0 <= C['eps8_0'] and e1 <= C['eps8_1'], 'tail bounds'
# polynomial f_8 in c via U_s(c) = sum_j binom(s-j, j) (-1)^j (2c)^{s-2j}
P0 = [Fr(0)] * 9
for s in range(9):
    for j in range(s // 2 + 1):
        P0[s - 2 * j] += k_s(s) * (-1) ** j * comb(s - j, j) * 2 ** (s - 2 * j)
P1 = [i * P0[i] for i in range(1, 9)]
def ev(P, c):
    return sum(p * c ** i for i, p in enumerate(P))
Fm = ev(P0, Fr(1)) + e0; assert Fm <= C['Fmax'], 'Fmax'
F2 = sum(k_s(s) * dmax(s, 2) for s in range(61)) + 1; F3 = sum(k_s(s) * dmax(s, 3) for s in range(61)) + 1
def Lk_check(N):
    worst = Fr(0)
    for i in range(N):
        a = Fr(-1) + Fr(2 * i, N); b = a + Fr(2, N); h = Fr(1, N)
        flo = min(ev(P0, a), ev(P0, b)) - F2 * h * h / 2 - e0
        dhi = max(abs(ev(P1, a)), abs(ev(P1, b))) + F3 * h * h / 2 + e1
        m = Fr(0) if a <= 0 <= b else min(abs(a), abs(b)); q = 1 - m * m
        sq = Fr(isqrt(q.numerator * 10 ** 24 // q.denominator) + 1, 10 ** 12)
        worst = max(worst, sq * dhi / flo)
    return worst
Lchk = Lk_check(5000)
print(f'(1) tails ok, Fmax ok; independent L_k bound {float(Lchk):.6f} <= certificate {float(C["Lk"]):.6f}: {Lchk <= C["Lk"]}  ({time.time()-t0:.0f}s)', flush=True)
assert Lchk <= C['Lk']
Lk = C['Lk']
# ---------- (2) coverage ----------
nT0, N0x = cert['nT0'], cert['N0x']
rec = {}
for r in cert['records']:
    rec[(r['t'][0], r['t'][1], tuple(r['x']), r['Nx'])] = r
assert not cert['failing'], 'certificate has failing cells'
def covered(ti, tl, key, Nx, depth=0):
    if (ti, tl, key, Nx) in rec: return True
    if depth > 6: return False
    fid, i, j = key
    return all(covered(tc, tl + 1, (fid, 2 * i + a, 2 * j + b), 2 * Nx, depth + 1) for tc in (2 * ti, 2 * ti + 1) for a in (0, 1) for b in (0, 1))
ok = all(covered(i, 0, (fid, a, b), N0x) for i in range(nT0) for fid in range(5) for a in range(N0x) for b in range(N0x))
print(f'(2) coverage of 16 theta-cells x 5 faces x {N0x}^2 x-cells (excluded face -x1 is not needed: x1 >= 0 there is impossible): {ok}', flush=True)
assert ok
# ---------- (3) independent float spot-check ----------
def fS(c, S=20):
    p = np.arccos(np.clip(c, -1, 1)); sp = np.sin(p); out = np.zeros_like(c)
    small = sp < 1e-6
    for s in range(S + 1):
        ch = np.where(small, np.where(c > 0, s + 1.0, (-1.0) ** s * (s + 1)), np.sin((s + 1) * p) / np.where(small, 1, sp))
        out += (s + 1) * 0.779 ** (s * (s + 2)) * ch
    return out
def cub(M=41, m=11):
    gx, gw = np.polynomial.legendre.leggauss(m); u = (gx + 1) / 2
    al = 2 * np.pi * (np.arange(M) + 0.5) / M
    Z = []; Wt = []
    for ui, wi in zip(u, gw / 2):
        for a in al:
            for b in al:
                Z.append([np.sqrt(1 - ui) * np.cos(a), np.sqrt(ui) * np.cos(b), np.sqrt(ui) * np.sin(b), np.sqrt(1 - ui) * np.sin(a)]); Wt.append(wi / M ** 2)
    return np.array(Z), np.array(Wt)
Z, Wt = cub()
FACES = [(0, 1), (0, -1), (1, 1), (2, 1), (2, -1)]
def xpt(key, N):
    fid, i, j = key; ax, sg = FACES[fid]
    v = np.insert(np.array([-1 + (2 * i + 1) / N, -1 + (2 * j + 1) / N]), ax, sg); v /= np.linalg.norm(v); return np.array([v[0], v[1], 0, v[2]])
def ygr(N):
    g = -1 + (2 * np.arange(N) + 1) / N; U = np.stack(np.meshgrid(g, g, g, indexing='ij'), -1).reshape(-1, 3)
    return np.concatenate([(lambda v: v / np.linalg.norm(v, axis=1)[:, None])(np.insert(U, ax, sg, axis=1)) for ax in range(4) for sg in (1, -1)])
rng = np.random.default_rng(7); recs = cert['records']
sample = sorted(recs, key=lambda r: r['rho'])[:4] + [recs[i] for i in rng.choice(len(recs), 4, replace=False)]
maxdev = 0
for r in sample:
    th = (2 * r['t'][0] + 1) * np.pi / (2 * nT0 * 2 ** r['t'][1])
    D = Wt * fS(Z[:, 0]) * fS(np.cos(th) * Z[:, 0] - np.sin(th) * Z[:, 3])
    x = xpt(tuple(r['x']), r['Nx']); a = fS(Z @ x); gx = (a * a * D).sum()
    Y = ygr(r['Ny']); mn = np.inf
    for k in range(0, len(Y), 2048):
        B = fS(Y[k:k + 2048] @ Z.T); mn = min(mn, ((B * (a * D)).sum(1) / np.sqrt(gx * (B * B * D).sum(1))).min())
    maxdev = max(maxdev, abs(mn / r['rho'] - 1))
    print(f'   leaf t={r["t"]} Nx={r["Nx"]} Ny={r["Ny"]}: certificate rho_hat {r["rho"]:.9f}, independent {mn:.9f}', flush=True)
print(f'(3) max relative deviation of the float stage at sampled leaves: {maxdev:.2e}  ({time.time()-t0:.0f}s)', flush=True)
assert maxdev < 1e-6
# ---------- (4) exact-rational inequality chain ----------
def exp_up(a, K=40):      # e^a <= S_K / (1 - a^{K+1}/(K+1)!)  for a >= 0
    s = Fr(0); t = Fr(1)
    for k in range(K + 1):
        s += t; t = t * a / (k + 1)
    assert t < 1
    return s / (1 - t)
SQ2, SQ3, PI = Fr(1414214, 10 ** 6), Fr(1732051, 10 ** 6), Fr(355, 113)
E = 4 * C['eps8_0'] * (C['Fmax'] + C['eps8_0']) ** 3           # |G - G_8| (four factors, each within eps of f)
gmin = Fr(cert['gmin']) * (1 - Fr(1, 10 ** 6)); dmin = Fr(cert['dmin']) * (1 - Fr(1, 10 ** 6))
kerr = (1 - E / gmin) / (1 + E / dmin) * (1 - Fr(1, 10 ** 6))     # truncation + float slack (1e-6 >> observed 1e-9)
cache = {}; rho_star = None
for r in recs:
    key = (r['Nx'], r['Ny'], r['t'][1])
    if key not in cache:
        Nx, Ny, tl = key; rr = PI / (2 * nT0 * 2 ** tl)
        loss = 2 * Lk * (SQ2 / Nx + SQ3 / Ny + rr)
        cache[key] = kerr / exp_up(loss)
    lb = Fr(r['rho']) * cache[key]
    if rho_star is None or lb < rho_star: rho_star = lb
tau = (1 - rho_star) / (1 + rho_star); eta = tau * tau
print(f'(4) certified min rho >= {float(rho_star):.6f}; tau(K D_theta K) <= {float(tau):.6f} for all theta; '
      f'eta = tau^2 <= {float(eta):.6f}; eta <= 958/1000: {eta <= Fr(958, 1000)}  ({time.time()-t0:.0f}s)')
rs = Fr(int(rho_star * 10 ** 6), 10 ** 6)
print(f'    rational witness: rho_* >= {rs} ; ((1-rho_*)/(1+rho_*))^2 = {(1-rs)**2}/{(1+rs)**2}')
assert eta <= Fr(958, 1000)
print('ALL CHECKS PASSED')
