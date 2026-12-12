"""A97 Goal 2: certified C_F = sup_psi ||T_psi||_{F->F}, T_psi(Y) = PV(W_psi Y W_psi^*) on b00.
PROVED: T T^* = PV M_{d(psi)xd(psi)} PV (A96; W W^* = diag d), d_r(psi) = sum_{i: RO_i = r} |va_i(psi)|^2.  d_r(psi) is a trig polynomial in psi (degree checked below).
(1) psi-uniform majorant: d_r(psi) <= D_r := sup_psi d_r(psi) (fine grid + Bernstein margin) => M_{d(psi)} <= M_D (Loewner, diagonal, nonneg) => A(psi) <= PV M_D PV for ALL psi (no psi grid / Weyl-in-psi needed).
(2) tensor majorant: D[i1,i2,i3] <= f1[i1] f2[i2] f3[i3] (tight scaling enforced) => M_D <= (x)_a diag(f_a[i] f_a[j]) (pair-space of link a), PV = Pi1 (x) Pi1 (x) Pi1
    => lambda_max(PV M_D PV) <= prod_a lambda_max(Pi1 diag(f_a f_a^T) Pi1)  (55x55 dense eigenproblems).  rigorous* (float64), U(1)-false.
Also reports the pointwise-psi lower bound by exact power iteration for comparison (non-certifying)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_lib import *
import scipy.optimize as so
t00 = time.time()
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
# ---- d(psi) ----
def d_of(psi):
    va = va_of(psi); return np.bincount(RO, weights=np.abs(va) ** 2, minlength=n)
NG = 4096; PG = 2 * np.pi * (np.arange(NG) + 0.0) / NG
t = time.time(); DS = np.array([d_of(p) for p in PG]); log('d grid', DS.shape, round(time.time() - t, 1))
# trig degree of d_r(psi): FFT of the grid
F = np.fft.rfft(DS, axis=0) / NG; amp = np.abs(F).max(axis=1); deg = int(max(k for k in range(len(amp)) if amp[k] > 1e-13 * amp[0]))
log('d_r trig degree (coeff > 1e-13 rel)', deg, 'coef max by k', [float('%.3g' % a) for a in amp[:deg + 3]])
# sup over psi: trig poly of degree deg => Bernstein |d'| <= deg*sup d; grid step h => sup d <= max_grid * 1/(1 - ...)  use: sup <= max_grid + (h/2) deg sup  => sup <= max_grid / (1 - h deg / 2)
h = 2 * np.pi / NG; fac = 1.0 / (1.0 - h * deg / 2); Dsup = DS.max(axis=0) * fac * (1 + 1e-12); dmaxgrid = float(DS.max()); log('max_r d(psi) grid', dmaxgrid, 'margin factor', fac, 'min nonzero d', float(DS[DS > 0].min()))
injective = bool(np.all(np.bincount(RO, minlength=n) <= 1)); log('RO injective on b00 (rows hit at most once):', injective, 'rows hit', int((np.bincount(RO, minlength=n) > 0).sum()), 'of', n)
D3 = Dsup.reshape(dq, dq, dq); sup_over_psi_of_max = float(Dsup.max()); WN2 = 4.111428885058031
log('max_r sup_psi d =', sup_over_psi_of_max, '(||W||^2 = 4.1114)')
# ---- tensor majorant ----
B = Bc  # 196 x 55, Pi1 = B B^T acting on pair index i*14 + j
def lam_a(u):
    f = np.exp(u); g = np.outer(f, f).ravel(); X = B.T @ (g[:, None] * B); return float(np.linalg.eigvalsh(0.5 * (X + X.T))[-1]), f, X
sup = D3 > 0; lD = np.where(sup, np.log(np.where(sup, D3, 1.0)), 0.0)
def obj(u, rho=2000.0):
    u1, u2, u3 = u[:14], u[14:28], u[28:]; s = 0.0
    for a in range(3): s += np.log(lam_a(u[14 * a:14 * a + 14])[0])
    S = u1[:, None, None] + u2[None, :, None] + u3[None, None, :]; viol = np.where(sup, np.maximum(lD - S, 0.0), 0.0)
    return s + rho * float((viol ** 2).sum())
# init: geometric-mean split of D over supported positions
u0 = np.zeros(42); mxl = lD[sup].max()
for a in range(3): u0[14 * a:14 * a + 14] = mxl / 3.0
best = None
for rho in (50.0, 500.0, 5000.0):
    r = so.minimize(lambda u: obj(u, rho), u0, method='L-BFGS-B', options=dict(maxiter=300, maxfun=40000)); u0 = r.x; log('opt rho', rho, 'f', r.fun, 'nit', r.nit)
def finalize(u):
    u = u.copy(); S = u[:14][:, None, None] + u[14:28][None, :, None] + u[28:][None, None, :]; sh = float(np.max(np.where(sup, lD - S, -1e9)))
    if sh > 0: u[:14] += sh      # tight feasibility: f1 f2 f3 >= D everywhere
    S = u[:14][:, None, None] + u[14:28][None, :, None] + u[28:][None, None, :]; assert np.all(np.where(sup, S - lD, 1.0) >= -1e-15)
    lams = [lam_a(u[14 * a:14 * a + 14])[0] for a in range(3)]; return u, lams, float(np.prod(lams))
u, lams, prod = finalize(u0); log('feasible majorant lambdas', lams, 'prod', prod, 'sqrt', math.sqrt(prod))
# polish: pure feasible-coordinate descent on single f_a[i] with re-tightening
for sweep in range(2):
    for a in range(3):
        for i in range(14):
            bu = u.copy(); bp = finalize(bu)[2]
            for dlt in (-0.2, -0.05, -0.01, 0.01):
                v = u.copy(); v[14 * a + i] += dlt; vv, ll, pp = finalize(v)
                if pp < bp: bp = pp; bu = vv
            u = bu
    u, lams, prod = finalize(u); log('polish sweep', sweep, 'prod', prod, 'sqrt', math.sqrt(prod))
MARG = 1.0 + 1e-10   # float64 eigenvalue / rounding margin (55x55 eigh error ~ 1e-14 rel; D carried (1+1e-12))
C2_cert = prod * MARG; CF_cert = math.sqrt(C2_cert)
# ---- comparison: exact top eigenvalue of PV M_Dsup PV by power iteration (lower bound on the majorant's lambda; non-certifying) and at psi=0 ----
def power(dv, its=30):
    rng = np.random.default_rng(3); G = rng.standard_normal((n, n)); G = 0.5 * (G + G.T); c = compress(G); c /= np.linalg.norm(c); lam = 0
    for it in range(its):
        Gx = expand(c); Gx = dv[:, None] * Gx * dv[None, :]; c2 = compress(Gx); lam = float(np.linalg.norm(c2)); c = c2 / lam
    return lam
lam_sup = power(Dsup); log('power iteration lambda_max(PV M_Dsup PV) (lower bound for the majorant spectrum)', lam_sup, 'sqrt', math.sqrt(lam_sup))
lam0 = power(DS[0]); lamq = power(DS[NG // 4]); log('psi=0 lambda', lam0, 'sqrt', math.sqrt(lam0), 'psi=pi/2 lambda', lamq, 'sqrt', math.sqrt(lamq))
# uniform rest floor
T94 = 4.002e-4; rem_F = 2.561e-4 / WN2; strip_F = 8.668e-5 / WN2; shell = 4.73e-5
rest_cert = CF_cert * (T94 + rem_F + strip_F) + shell; rest_old = 2.0355e-3
out = dict(label='rigorous* (float64) conditional on the proved reduction T T^* = PV M PV (A96) and the proved majorants; U(1)-false', d_trig_degree=deg, grid=NG, bernstein_margin=fac, max_sup_d=sup_over_psi_of_max, RO_injective=injective,
           lams_tensor_majorant=lams, prod=prod, C_F2_cert=C2_cert, C_F_cert=CF_cert, ratio_to_WN2=WN2 / CF_cert, lam_sup_power=lam_sup, CF_sup_power=math.sqrt(lam_sup), lam_psi0=lam0, lam_psipi2=lamq,
           rest_floor_cert=rest_cert, rest_floor_old=rest_old, f=[np.exp(u[14 * a:14 * a + 14]).tolist() for a in range(3)], wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a97_cf.json'), 'w'), indent=1); log('DONE C_F_cert', CF_cert, 'rest floor', rest_cert)
