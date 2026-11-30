"""Independent checker for certificate_C{C}_t{t0}.json (+ _data.npz).
Trusted input: the matrix M~ (dyadic floats) and entrywise error bounds Er from build_matrix.py,
i.e. |<sigma|M_trunc|tau> - M~| <= Er.  Everything else is re-derived here; all positivity
checks are EXACT (Python integers / Fractions): each PSD claim is verified as
    G = R R^T + s I + E  with R dyadic (integers / 2^60), s > max_i sum_j |E_ij|  (Gershgorin),
computed with exact integer arithmetic.  No code is shared with certify.py / cube.py."""
import sys, json, math, itertools, numpy as np
from fractions import Fraction as Fr
C = int(sys.argv[1]); t0 = int(sys.argv[2]); tag = 'C%d_t%d' % (C, t0)
cert = json.load(open('certificate_%s.json' % tag)); z = np.load('certificate_%s_data.npz' % tag)
M, Er, nets, v0 = z['M'], z['Er'], [tuple(int(a) for a in x) for x in z['nets']], z['v0']
w = Fr(779, 1000); n = len(nets); Q = lambda s: Fr(s)
ok_all = []
def check(name, cond): print(('PASS ' if cond else 'FAIL ') + name); ok_all.append(bool(cond))

# --- cube graph, built independently: vertices = bit triples, edges = pairs differing in one bit (low->high)
Vs = list(itertools.product((0, 1), repeat=3))
Es = sorted([(a, b) for a in Vs for b in Vs if sum(x != y for x, y in zip(a, b)) == 1 and a < b])
def adm(a, b, c): return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b
def enum(Cmax):
    # all 12-edge doubled spins with every vertex admissible and sum s(s+2) <= Cmax
    res = []
    for s in itertools.product(range(8), repeat=4):  # cheap pre-filter impossible; do recursion
        break
    def rec(i, acc, tot):
        if i == 12:
            sp = dict(zip(Es, acc))
            if all(adm(*[sp[e] for e in Es if v in e]) for v in Vs): res.append(acc)
            return
        for x in range(8):
            t = tot + x * (x + 2)
            if t > Cmax: break
            rec(i + 1, acc + (x,), t)
    rec(0, (), 0); return res
cval = lambda sg: sum(x * (x + 2) for x in sg)
mine = enum(C + 30)
low = sorted(sg for sg in mine if cval(sg) <= C)
# certify.py's edge order: sites ordered lexicographically, edge (v -> v+e_d) for d = 0,1,2 when v_d = 0
E2 = [(v, tuple(v[k] + (k == d) for k in range(3))) for v in Vs for d in range(3) if v[d] == 0]
perm = [Es.index(e) for e in E2]
theirs = sorted(tuple(sg[perm[k]] for k in range(12)) for sg in nets)
check('network list (n=%d) equals independent enumeration of c<=C' % n, theirs == low and len(set(nets)) == n)
Cp = min(cval(sg) for sg in mine if cval(sg) > C)
check("C' = %d" % Cp, Cp == cert['C_prime'])
cs = [cval(sg) for sg in nets]

# --- eps_M >= ||E||_F
fr = lambda x: Fr(float(x))
eps_M = Q(cert['eps_M'])
check('eps_M^2 >= sum Er^2', eps_M ** 2 >= sum(fr(e) ** 2 for e in Er.ravel()) and (Er >= 0).all())
check('M symmetric', np.array_equal(M, M.T))
Mf = [[fr(M[i, j]) for j in range(n)] for i in range(n)]

# --- lambda0(A) lower bound: Rayleigh quotient, exact
d = np.array([float(w) ** (c / 2) for c in cs])
y = [fr(v0[i] / d[i]) for i in range(n)]; K = [w ** c for c in cs]; zv = [K[i] * y[i] for i in range(n)]
num = sum(zv[i] * sum(Mf[i][j] * zv[j] for j in range(n)) for i in range(n))
den = sum(K[i] * y[i] ** 2 for i in range(n)); zz = sum(x * x for x in zv)
l0 = Q(cert['lambda0_A_lower'])
check('lambda0(A) >= %.12f (Rayleigh, exact)' % float(l0), (num - eps_M * zz) / den >= l0)

# --- exact PSD check of G = mu K^{-1} - M~ - eps_M I + tau u u^T
SH = 60
def psd_exact(mu, tau, uvec):
    Kinv = [w ** (-c) for c in cs]
    uf = [fr(x) for x in uvec] if uvec is not None else None
    G = [[-Mf[i][j] + ((mu * Kinv[i] - eps_M) if i == j else 0) + (tau * uf[i] * uf[j] if tau else 0)
          for j in range(n)] for i in range(n)]
    Gf = np.array([[float(g) for g in row] for row in G])
    for ex in range(8, 14):
        s = Fr(float(10.0 ** -ex * np.abs(np.diag(Gf)).max()))
        try: R = np.linalg.cholesky(Gf - float(s) * np.eye(n))
        except np.linalg.LinAlgError: continue
        Ri = [[int(round(R[i, k] * 2 ** SH)) for k in range(i + 1)] for i in range(n)]
        worst = Fr(0)
        for i in range(n):
            row = Fr(0)
            for j in range(n):
                a, b = (Ri[i], Ri[j]) if i <= j else (Ri[j], Ri[i])  # len(a) <= len(b)
                rr = Fr(sum(x * y for x, y in zip(a, b)), 2 ** (2 * SH))
                row += abs(G[i][j] - rr - (s if i == j else 0))
            worst = max(worst, row)
        if s > worst: break
    return s > worst, float(s), float(worst)
uvec = v0 / d
mu1 = Q(cert['lambda1_A_upper']); tau = Q(cert['lambda1_psd']['tau'])
okp, s, wst = psd_exact(mu1, tau, uvec)
check('lambda1(A) <= %.12f  (exact Gershgorin remainder %.3g < shift %.3g)' % (float(mu1), wst, s), okp)
u0 = Q(cert['lambda0_A_upper'])
okp, s, wst = psd_exact(u0, 0, None)
check('lambda0(A) <= %.12f  (exact Gershgorin remainder %.3g < shift %.3g)' % (float(u0), wst, s), okp)

# --- character truncation tail and fmin
term = lambda t: (t + 1) ** 2 * w ** (t * (t + 2))
check('term ratio beyond t0+6 below 1/2', all(term(t + 1) <= term(t) / 2 for t in range(t0 + 6, t0 + 40)))
eps_t0 = Q(cert['eps_t0'])
check('eps_t0 >= sum_{t>t0} (t+1)^2 w^{t(t+2)}', eps_t0 >= sum(term(t) for t in range(t0 + 1, t0 + 6)) + 2 * term(t0 + 6))
# fmin: f(theta) = sum_t (t+1) w^{t(t+2)} sin((t+1)theta)/sin(theta); grid in theta (different from certify's grid in cos)
T = 16; co = [float((t + 1) * w ** (t * (t + 2))) for t in range(T + 1)]
th = np.linspace(0, math.pi, 3000001); hth = th[1] - th[0]
sn = np.sin(th); safe = np.where(sn > 1e-9, sn, 1.0); fth = np.zeros_like(th)
for t in range(T + 1):
    fth += co[t] * np.where(sn > 1e-9, np.sin((t + 1) * th) / safe, (t + 1) * np.cos(th) ** t)
del sn, safe
# |d/dtheta U_t| <= t(t+1)(t+2)/3 ... (|U_t'(c)| sin <= that bound); use the c-derivative bound times |dc/dtheta|<=1
Lth = sum(Fr(t * (t + 1) * (t + 2), 3) * (t + 1) * w ** (t * (t + 2)) for t in range(T + 1))
tail = 2 * sum(term(t) for t in range(T + 1, T + 4))
fmin_chk = Fr(float(fth.min())) - Lth * Fr(float(hth)) / 2 - Fr(1, 10 ** 9) - tail
fmin = Q(cert['fmin_lower'])
check('fmin >= %.10f (theta grid gives %.10f)' % (float(fmin), float(fmin_chk)), fmin_chk >= fmin)
fpi = sum((t + 1) * w ** (t * (t + 2)) * (-1) ** t * (t + 1) for t in range(60))  # f at theta = pi (U_t(-1)=(-1)^t (t+1))
check('f(pi) ~ %.10f consistent' % float(fpi), fpi >= fmin)
rho = Q(cert['rho']); check('rho >= eps_t0/fmin, rho<1', rho * fmin >= eps_t0 and rho < 1)
Mmax = Q(cert['Mmax_trunc']); check('Mmax >= f_<=t0(1)^6', Mmax >= sum(term(t) for t in range(t0 + 1)) ** 6)

# --- block bound and final chain
dblk = Q(cert['d_block']); beta = Q(cert['beta']); theta = Q(cert['theta']); lam1S = Q(cert['lambda1_S_trunc_upper'])
check('d >= w^C\' Mmax', dblk >= w ** Cp * Mmax)
check('beta^2 >= lambda0(A)_upper * d', beta ** 2 >= u0 * dblk)
check('lambda1(S_t) bound', lam1S >= max(mu1 + theta * beta, dblk + beta / theta))
check('block ordering (top eigenvalue in L block)', dblk + beta / theta <= l0 + theta * beta)
ratio = Q(cert['ratio_upper']); eta = Q(cert['eta_upper']); etar = Q(cert['eta_rational_bound'])
check('ratio >= [lam1/(1-rho)^6]/[lambda0/(1+rho)^6]', ratio >= (lam1S / (1 - rho) ** 6) / (l0 / (1 + rho) ** 6))
check('eta >= ratio^4 and eta_r > eta', eta >= ratio ** 4 and etar > eta)
print('certified: lambda1/lambda0 <= %.6f   eta(1) <= %s = %.6g' % (float(ratio), etar, float(etar)))
for nm, val in (('958/1000', Fr(958, 1000)), ('1/5', Fr(1, 5))): print('  eta < %s : %s' % (nm, etar < val))
print('ALL PASS' if all(ok_all) else 'SOME CHECK FAILED')
