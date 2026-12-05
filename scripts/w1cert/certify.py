"""Rigorous assembly of the width-1 two-step factor certificate.
Inputs: M_C{C}_t{t0}.npz (M~ floats = exact dyadic rationals, Er = rigorous entrywise error bounds).
All final inequalities are evaluated in exact rational arithmetic (Fractions); the only floating
steps are (i) the Cholesky-based PSD certificates, each followed by a rigorous residual bound,
and (ii) the fmin grid, with an explicit Lipschitz + rounding allowance.
Writes certificate JSON with every constant as an exact rational string."""
import sys, json, math, numpy as np
from fractions import Fraction as Fr
from cube import networks, c4
u = 2.0 ** -53
C = int(sys.argv[1]); t0 = int(sys.argv[2]); tag = 'C%d_t%d' % (C, t0)
z = np.load('M_%s.npz' % tag); M = z['M']; Er = z['Er']; nets = [tuple(int(a) for a in x) for x in z['nets']]
n = len(nets); w = Fr(779, 1000)
assert np.array_equal(M, M.T) and np.array_equal(Er, Er.T)
cs = [int(sum(c4(s) for s in sg)) for sg in nets]
cert = {'C': C, 't0': t0, 'n': n, 'w': '779/1000'}

def up_sqrt(q):  # rational upper bound of sqrt(q), q Fraction >= 0
    q = Fr(q); s = Fr(math.isqrt(q.numerator * 10**40 // q.denominator) + 1, 10**20)
    while s * s < q: s += Fr(1, 10**20)
    return s
def fr(x): return Fr(float(x))
SC = 10**30
def up(q): q = Fr(q); return Fr(-((-q.numerator * SC) // q.denominator), SC)   # >= q
def dn(q): q = Fr(q); return Fr((q.numerator * SC) // q.denominator, SC)       # <= q

# --- 1. entrywise error -> spectral-norm bound eps_M (Frobenius), exact
eps_M = up_sqrt(sum(fr(e) ** 2 for e in Er.ravel() if e > 0))
cert['eps_M'] = str(eps_M); print("eps_M <=", float(eps_M))

# --- 2. float spectrum of A = D M D, D = w^{c/2}
d = np.array([float(w) ** (c / 2) for c in cs])
A = d[:, None] * M * d[None, :]
ev, P = np.linalg.eigh(A); ev = ev[::-1]; P = P[:, ::-1]
print("float spectrum top 6:", ev[:6]); cert['float_top_eigs'] = [float(x) for x in ev[:6]]
v0 = P[:, 0]

# --- 3. lower bound lambda0(A_true) >= Rayleigh at x = D y, y = D^{-1} v0 (any y is valid)
y = [fr(v0[i] / d[i]) for i in range(n)]
Kf = [w ** c for c in cs]
zv = [Kf[i] * y[i] for i in range(n)]
Mf = [[fr(M[i, j]) for j in range(n)] for i in range(n)]
num = sum(zv[i] * sum(Mf[i][j] * zv[j] for j in range(n)) for i in range(n))
den = sum(Kf[i] * y[i] * y[i] for i in range(n))
zz = sum(x * x for x in zv)
l0 = dn((num - eps_M * zz) / den)
cert['lambda0_A_lower'] = str(l0); print("lambda0(A) >=", float(l0))

# --- PSD certificate: G = mu K^{-1} - M~ - eps_M I + tau u u^T  >= 0  (=> lambda_{1}(A) <= mu, resp. lambda0 <= mu if tau=0)
def psd_cert(mu, tau, uvec):
    mu = Fr(mu); tau = Fr(tau)
    Kinv = [w ** (-c) for c in cs]
    G = np.empty((n, n)); D2 = np.zeros((n, n))  # D2: |G_true - G_fl| bound
    for i in range(n):
        for j in range(n):
            ex = -Mf[i][j]
            if i == j: ex += mu * Kinv[i] - eps_M
            if tau != 0: ex += tau * fr(uvec[i]) * fr(uvec[j])
            g = float(ex); G[i, j] = g
            D2[i, j] = float(abs(ex - Fr(g))) * (1 + 1e-6) + 1e-300
    dF = math.sqrt(float(np.sum(D2 ** 2))) * (1 + 1e-9)
    s = 2 * dF + 1e-9 * float(np.abs(np.diag(G)).max()) + 1e-12
    Gs = G - s * np.eye(n)
    try: R = np.linalg.cholesky(Gs)  # Gs = R R^T
    except np.linalg.LinAlgError: return None
    RR = R @ R.T
    absR = np.abs(R)
    res = np.abs(Gs - RR) + 2.0 * (n + 2) * u * (absR @ absR.T) + 2 * u * np.abs(Gs)
    rF = math.sqrt(float(np.sum(res ** 2))) * (1 + 1e-9)
    mdg = float(np.abs(np.diag(G)).max())
    ok = s > dF + rF + 2 * u * mdg  # diag rounding of G - sI
    return dict(ok=bool(ok), shift=s, delta_F=dF, resid_F=rF, mu=str(mu), tau=str(tau))

# --- 4. upper bound on lambda1(A): bisection on mu with the rank-one deflation along u = D^{-1} v0
uvec = v0 / d
tau = Fr(2) * fr(ev[0]) + 1
lo, hi = ev[1], ev[0]
best = None
for k in range(30):
    mu = Fr(float((lo + hi) / 2)).limit_denominator(10**9)
    r = psd_cert(mu, tau, uvec)
    if r and r['ok']: best = (mu, r); hi = float(mu)
    else: lo = float(mu)
    if hi - lo < 1e-7 * max(1, ev[1]): break
assert best, "no lambda1 certificate"
mu1 = best[0]; cert['lambda1_A_upper'] = str(mu1); cert['lambda1_psd'] = best[1]
print("lambda1(A) <=", float(mu1), best[1])
# --- 5. upper bound on lambda0(A) (needed for the off-diagonal block)
lo, hi = ev[0], ev[0] * 1.01 + 1e-3; bestu = None
for k in range(30):
    mu = Fr(float((lo + hi) / 2)).limit_denominator(10**9)
    r = psd_cert(mu, 0, None)
    if r and r['ok']: bestu = (mu, r); hi = float(mu)
    else: lo = float(mu)
    if hi - lo < 1e-7: break
u0 = bestu[0]; cert['lambda0_A_upper'] = str(u0); cert['lambda0_psd'] = bestu[1]
print("lambda0(A) <=", float(u0))

# --- 6. truncation of the plaquette weight: rho = eps_t0 / fmin
def term(t): return (t + 1) ** 2 * w ** (t * (t + 2))
eps_t0 = up(sum(term(t) for t in range(t0 + 1, t0 + 6)) + 2 * term(t0 + 6))  # ratio < 1/2 beyond
cert['eps_t0'] = str(eps_t0)
# fmin: f(c) = sum_t (t+1) w^{t(t+2)} U_t(c), c = cos theta in [-1,1]; evaluate T=14 terms on a grid
T = 14; coef = [float((t + 1) * w ** (t * (t + 2))) for t in range(T + 1)]
cg = np.linspace(-1.0, 1.0, 400001); h = cg[1] - cg[0]
U0 = np.ones_like(cg); U1 = 2 * cg; f = coef[0] * U0 + coef[1] * U1
for t in range(2, T + 1):
    U0, U1 = U1, 2 * cg * U1 - U0; f = f + coef[t] * U1
Lip = sum(Fr((t + 1) * t * (t + 1) * (t + 2), 3) * w ** (t * (t + 2)) for t in range(T + 1))
tailT = sum(term(t) for t in range(T + 1, T + 4)) * 2
fmin = dn(Fr(float(f.min())) - Lip * Fr(float(h)) / 2 - Fr(1, 10**10) - tailT)
cert['fmin_lower'] = str(fmin); print("fmin >=", float(fmin), "(grid min %.10f at c=%.6f)" % (f.min(), cg[f.argmin()]))
rho = up(eps_t0 / fmin); assert rho < 1
cert['rho'] = str(rho)
fle1 = sum(term(t) for t in range(t0 + 1))
Mmax = up(fle1 ** 6); cert['Mmax_trunc'] = str(Mmax)

# --- 7. high-spin block: C' = min c > C over admissible networks
allc = sorted(set(sum(c4(s) for s in sg) for sg in networks(C + 30)))
Cp = min(c for c in allc if c > C); cert['C_prime'] = Cp
dblk = up(w ** Cp * Mmax)
beta = up_sqrt(u0 * dblk)
# lambda1(S_t) <= max(mu1 + theta beta, dblk + beta/theta); optimise theta on a rational grid
bestr = None
for k in range(1, 4000):
    th = Fr(k, 400)
    val = max(mu1 + th * beta, dblk + beta / th)
    if bestr is None or val < bestr[0]: bestr = (val, th)
lam1S = up(bestr[0])
# the top eigenvalue of the dominating block-diagonal operator must sit in the L block:
assert dblk + beta / bestr[1] <= l0 + bestr[1] * beta, 'block ordering'
ratio = up(up(lam1S / dn((1 - rho) ** 6)) / dn(l0 / up((1 + rho) ** 6)))
eta = up(ratio ** 4)
cert.update(dict(d_block=str(dblk), beta=str(beta), theta=str(bestr[1]), lambda1_S_trunc_upper=str(lam1S),
                 ratio_upper=str(ratio), eta_upper=str(eta)))
print("C'=%d  d=%.4g beta=%.4g theta=%s  lambda1(S_t)<=%.6f  ratio<=%.6f  eta<=%.6g" %
      (Cp, float(dblk), float(beta), bestr[1], float(lam1S), float(ratio), float(eta)))
for nm, val in (("958/1000", Fr(958, 1000)), ("1/5", Fr(1, 5)), ("1/12", Fr(1, 12))):
    print("eta <", nm, ":", eta < val)
# a simple rational eta bound
eta_r = Fr(math.ceil(float(eta) * 10**6) + 1, 10**6); assert eta < eta_r
cert['eta_rational_bound'] = str(eta_r)
json.dump(cert, open('certificate_%s.json' % tag, 'w'), indent=1)
np.savez('certificate_%s_data.npz' % tag, M=M, Er=Er, nets=np.array(nets), cs=np.array(cs), v0=v0)
print("eta(1) <=", eta_r)
