"""A98 Goal 2 (a98_cf.py): psi-uniform certified C_F = sup_psi ||T_psi||_{F->F}, T_psi(Y) = PV(W Y W^*), for W = W_b00 (A97 check), W_rest (144 blocks), W_all (145 blocks).
PROVED: for any block set S, W_S = [R_b D_b(psi)]_{b in S} has W_S W_S^* = diag(d_S(psi)), d_S,r = sum_{b in S} sum_{i in b: RO_i = r} |va_i(psi)|^2, va_i = ph_{s_i}(psi) kh_i (each column of R_b has ONE entry).  For block-diagonal Y (and for arbitrary Y on the stacked index set),
||T||^2_{F->F} <= lambda_max(PV M_{d_S x d_S} PV)  (TT^* = PV M PV on the full stacked Y).
d_S,r(psi) = sum_s Cmat_S[r,s] g_s(psi), g_s = |ph_s(q(psi))|^2, q = (sin psi, 0, cos psi, 0).  STRUCTURAL PROOF of the harmonic content: fastphi.phis = [1, sqrt2 D^{1/2}_{ab}(q) (4), sqrt3 (ISO^T (D^{1/2} (x) D^{1/2}) ISO)_{ab}(q) (9)]; every entry is a HOMOGENEOUS polynomial of degree t in q
(t = 0, 1, 2); on the circle q = (sin psi, 0, cos psi, 0) a homogeneous degree-t polynomial lies in span{e^{i j psi}: j = -t, -t+2, ..., t}; so |ph_s|^2 lies in span{e^{i j psi}: j even, |j| <= 2t} (<= {0, +-2, +-4}); hence every d_S,r is a trig polynomial of degree 4 with harmonics {0, 2, 4} only.
Here: numeric verification of degrees t_s (scaling q -> 2q), exact 5-coefficient fit of every g_s and random-psi residual.  Tensor majorant as in a97_cf.py.  rigorous* (float64), U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_lib import *
import scipy.optimize as so
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_birkhoff_cert_2026_12_01'); import fastphi as FPx
t00 = time.time()
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
nbk = len(keys)
# ---- (A) structural check of g_s harmonics ----
rng = np.random.default_rng(5); q = rng.normal(size=(6, 4)); q /= np.linalg.norm(q, axis=1)[:, None]
P1 = FPx.phis(q); P2 = FPx.phis(2.0 * q); ts = np.log2(np.abs(P2) / np.maximum(np.abs(P1), 1e-300)); tdeg = np.round(np.median(ts, axis=0)).astype(int)
homog_dev = float(np.max(np.abs(ts - tdeg[None, :])[np.abs(P1) > 1e-6]))
log('phi_s homogeneous degrees (from q -> 2q scaling):', tdeg.tolist(), 'max |log2 ratio - t| over |phi|>1e-6', homog_dev)
PS_ = 2 * np.pi * np.arange(16) / 16 + 0.1234; G_ = np.array([np.abs(phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0]) ** 2 for p in PS_])   # (8,14)
Bas = lambda p: np.array([1, np.cos(2 * p), np.sin(2 * p), np.cos(4 * p), np.sin(4 * p)])
Mb = np.array([Bas(p) for p in PS_]); coef = np.linalg.lstsq(Mb, G_, rcond=None)[0]   # (5,14)
PT_ = rng.uniform(0, 2 * np.pi, 200); Gt = np.array([np.abs(phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0]) ** 2 for p in PT_]); resid = float(np.abs(np.array([Bas(p) for p in PT_]) @ coef - Gt).max())
log('g_s(psi) = |phi_s|^2 : max residual of exact {1,cos2,sin2,cos4,sin4} fit on 200 random psi:', resid, ' |g_s| max', float(Gt.max()))
# ---- (B) d_S for block sets: Cmat[r,s] = sum_{i: RO_i=r, SS_i=s} kh_i^2 ----
Call = np.zeros((n, 14)); Cb00 = np.zeros((n, 14))
for b in range(nbk):
    Ib_ = BL.BLK[keys[b]]; A4b = np.array(np.unravel_index(Ib_, (dq,) * 4)); rest_ = [a for a in range(4) if a != S0]
    ro_ = np.ravel_multi_index(A4b[rest_], (dq,) * 3); ss_ = A4b[S0]; kk = kh[Ib_]; Cm = np.zeros((n, 14)); np.add.at(Cm, (ro_, ss_), np.abs(kk) ** 2); Call += Cm
    if b == b00: Cb00 = Cm
Crest = Call - Cb00
log('Cmat built; nonzero rows all/b00/rest', int((Call.sum(1) > 0).sum()), int((Cb00.sum(1) > 0).sum()), int((Crest.sum(1) > 1e-300).sum()))
NG = 4096; PG = 2 * np.pi * np.arange(NG) / NG; Gg = np.array([Bas(p) for p in PG]) @ coef  # (NG,14) g_s on the grid
h = 2 * np.pi / NG; deg = 4; fac = 1.0 / (1.0 - h * deg / 2)
B = Bc
def lam_a(u):
    f = np.exp(u); g = np.outer(f, f).ravel(); X = B.T @ (g[:, None] * B); return float(np.linalg.eigvalsh(0.5 * (X + X.T))[-1]), f, X
def power(dv, its=30):
    r_ = np.random.default_rng(3); G = r_.standard_normal((n, n)); G = 0.5 * (G + G.T); c = compress(G); c /= np.linalg.norm(c); lam = 0
    for it in range(its):
        Gx = expand(c); Gx = dv[:, None] * Gx * dv[None, :]; c2 = compress(Gx); lam = float(np.linalg.norm(c2)); c = c2 / lam
    return lam
def certify(Cm, name):
    DS = Gg @ Cm.T                      # (NG, n): d_r(psi_j)
    Dsup = DS.max(axis=0) * fac * (1 + 1e-12); D3 = Dsup.reshape(dq, dq, dq); sup = D3 > 1e-300; lD = np.where(sup, np.log(np.where(sup, D3, 1.0)), 0.0); mx = float(Dsup.max())
    def obj(u, rho=2000.0):
        s = 0.0
        for a in range(3): s += np.log(lam_a(u[14 * a:14 * a + 14])[0])
        S = u[:14][:, None, None] + u[14:28][None, :, None] + u[28:][None, None, :]; viol = np.where(sup, np.maximum(lD - S, 0.0), 0.0); return s + rho * float((viol ** 2).sum())
    u0 = np.zeros(42); mxl = lD[sup].max()
    for a in range(3): u0[14 * a:14 * a + 14] = mxl / 3.0
    for rho in (50.0, 500.0, 5000.0): r = so.minimize(lambda u: obj(u, rho), u0, method='L-BFGS-B', options=dict(maxiter=300, maxfun=40000)); u0 = r.x
    def finalize(u):
        u = u.copy(); S = u[:14][:, None, None] + u[14:28][None, :, None] + u[28:][None, None, :]; sh = float(np.max(np.where(sup, lD - S, -1e9)))
        if sh > 0: u[:14] += sh
        S = u[:14][:, None, None] + u[14:28][None, :, None] + u[28:][None, None, :]; assert np.all(np.where(sup, S - lD, 1.0) >= -1e-15)
        lams = [lam_a(u[14 * a:14 * a + 14])[0] for a in range(3)]; return u, lams, float(np.prod(lams))
    u, lams, prod = finalize(u0)
    for sweep in range(2):
        for a in range(3):
            for i in range(14):
                bu = u.copy(); bp = finalize(bu)[2]
                for dlt in (-0.2, -0.05, -0.01, 0.01):
                    v = u.copy(); v[14 * a + i] += dlt; vv, ll, pp = finalize(v)
                    if pp < bp: bp = pp; bu = vv
                u = bu
        u, lams, prod = finalize(u)
    CF = math.sqrt(prod * (1 + 1e-10)); lam_sup = power(Dsup, 25); lam0 = power(DS[0], 25)
    rec = dict(name=name, max_sup_d=mx, grid_max_d=float(DS.max()), lams=lams, prod=prod, C_F_cert=CF, CF_power_sup=math.sqrt(lam_sup), CF_power_psi0=math.sqrt(lam0), ratio_to_WN2=4.111428885058031 / CF)
    log(name, json.dumps(rec)); return rec
out = dict(label='rigorous* (float64) conditional on proved reduction TT^* = PV M PV and proved majorants; U(1)-false', phi_degrees=tdeg.tolist(), homog_dev=homog_dev, g_fit_resid=resid, margin_factor=fac)
for name, Cm in (('b00', Cb00), ('rest(144)', Crest), ('all(145)', Call)): out[name] = certify(Cm, name)
out['wall_s'] = time.time() - t00; json.dump(out, open(os.path.join(HERE, 'a98_cf.json'), 'w'), indent=1); log('DONE')
