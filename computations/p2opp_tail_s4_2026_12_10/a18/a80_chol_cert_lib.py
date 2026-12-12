"""A81: import-only copy of the a80_chol_cert.py helpers (chol_sigma, arc_lb, contour_adaptive, eig0, opn_dense); no main."""
"""A80 Thrust 1 (a80_chol_cert.py): Cholesky-verified sigma_min + arc-adaptive Weyl contour for the A78/A79 sharp2 Kato radius.  U(1)-false.
CHOLESKY LOWER-BOUND LEMMA (proved; rigorous* (float) in use): A = zeta I - T(z) (m x m), c > 0.  If fl(H) = fl(A^H A) - c^2 I has a float Cholesky factor U
(U^H U = fl(H) + E2, |E2| <= gam |U^H||U|, Higham Thm 10.3) and fl(A^H A) = A^H A + E1 (|E1| <= gam |A^H||A|), diagonal shift error E3, then
  A^H A - c^2 I = U^H U - E1 - E2 - E3 >= -(||E1||_F + ||E2||_F + ||E3||_F) I, so  lambda_min(A^H A) >= c^2 - delta,
  delta = gam (||A||_F^2 + ||U||_F^2) + eps (||A||_F^2 + sqrt(m) c^2),  gam := 2 gamma_{m+2} (complex, generous);  sigma_min(A) >= sqrt(c^2 - delta).
c is chosen just below a numeric estimate (inverse iteration on chol(A^H A)), c = sqrt(est)(1 - tau); a failed factorisation lowers c (tau x 10).
ARC-ADAPTIVE WEYL CONTOUR LEMMA (proved): sigma(zeta) := sigma_min(zeta - T) is 1-Lipschitz.  On the arc [th_k, th_k + D] of Gamma = {lam0 + rho e^{i th}},
the point at angle phi from th_k is at chord 2 rho sin(phi/2) from zeta_k and 2 rho sin((D - phi)/2) from zeta_{k+1}, so with certified lower values s_k, s_{k+1}:
  sigma >= max(g1(phi), g2(phi)), g1 = s_k - 2 rho sin(phi/2) (decreasing), g2 = s_{k+1} - 2 rho sin((D - phi)/2) (increasing);
  for any bracket lo <= hi with g1 - g2 >= 0 at lo and <= 0 at hi:  inf_arc sigma >= min(g1(hi), g2(lo))  (phi <= hi uses g1, phi >= lo uses g2).
  This dominates the one-sided bound min(s_k, s_{k+1}) - 2 rho sin(D/4) (midpoint chord to the nearer endpoint; uniform M: 2 rho sin(pi/(2M)), = A79).
Greedy refinement bisects the arc with the smallest bound, from M0 = 8 uniform nodes, recording the trajectory (nodes, s_rig, r); s_rig additionally loses
err_float = 10 m eps (||T||_F + |lam0| + rho) (A79, float error in T).  r_sharp2_chol = sup{r : Delta_2(r) < s_rig} (A78 Local-Taylor lemma, dense norms as A79).
M00(z) = ||W||^2 ||Z00(z)||_F exact dense (A79).  Sizing as A79 (a77 four_N, A78 ncent) with the measured seconds per centre."""
import sys, os, math, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
from scipy.linalg import blas, lapack
from scipy.sparse.linalg import eigs, LinearOperator
C0c = 0.715; WN2 = 4.111428885058031; t00 = time.time(); pi = math.pi; EPS = 2.220446049250313e-16
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b]; HL = harm_list(b)
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
NUQ = [(q, op00rep[REPS[r]]) for q, r, gi in HL if tuple(q) != (0, 0)]
GAM = 2 * (m + 2) * EPS / (1 - (m + 2) * EPS)
def bis(f, lo=0.0, hi=1.0):
    for _ in range(70):
        mm = 0.5 * (lo + hi); lo, hi = (mm, hi) if f(mm) else (lo, mm)
    return lo
def wts(y): return [(abs(q[0]) + abs(q[1]), a * math.exp(-(q[0] * y[0] + q[1] * y[1]))) for q, a in NUQ]
def D_s2(W, n, r): return r * (n['d0'] + n['d1']) + 0.5 * r * r * (n['d00'] + 2 * n['d01'] + n['d11']) + sum(a * (math.expm1(k * r) - k * r - 0.5 * (k * r) ** 2) for k, a in W)
def build(spec):
    x0, x1, y0, y1 = spec; D = {k: np.zeros((m, m), complex) for k in ('T', 'd0', 'd1', 'd00', 'd01', 'd11')}
    for q, r, gi in HL:
        A = image(gi, r, b); e = np.exp(1j * (q[0] * (x0 + 1j * y0) + q[1] * (x1 + 1j * y1))); D['T'] += e * A
        if q[0]: D['d0'] += (1j * q[0] * e) * A; D['d00'] += (-q[0] * q[0] * e) * A
        if q[1]: D['d1'] += (1j * q[1] * e) * A; D['d11'] += (-q[1] * q[1] * e) * A
        if q[0] and q[1]: D['d01'] += (-q[0] * q[1] * e) * A
        del A
    return D
def opn_dense(M): return float(math.sqrt(max(0.0, sl.eigh(M.conj().T @ M, eigvals_only=True, subset_by_index=[m - 1, m - 1], check_finite=False)[0])))
rng = np.random.default_rng(80)
def eig0(T, lam_prev):
    I = np.eye(m); lam_prev = lam_prev + 1e-6 * (1 + 1j); lu = sl.lu_factor(T - lam_prev * I, check_finite=False)
    op = LinearOperator(T.shape, matvec=lambda x: sl.lu_solve(lu, x, check_finite=False), dtype=complex)
    ev = eigs(T, k=4, sigma=lam_prev, OPinv=op, which='LM', return_eigenvectors=False, tol=1e-12, maxiter=2000)
    ev = sorted(ev, key=lambda z: abs(z - lam_prev)); lam = ev[0]; gap = float(min(abs(z - lam) for z in ev[1:]))
    v = rng.standard_normal(m) + 0j; u = v.copy()
    for _ in range(6):
        v = sl.lu_solve(lu, v, check_finite=False); v /= np.linalg.norm(v); u = sl.lu_solve(lu, u, trans=1, check_finite=False); u /= np.linalg.norm(u)
    lam = (u @ (T @ v)) / (u @ v); del lu
    return lam, gap, u, v
def chol_sigma(A, post=False):
    """certified lower bound on sigma_min(A) (Cholesky lemma) + numeric estimate."""
    G = blas.zherk(1.0, A, trans=2, lower=0); AF2 = float(np.linalg.norm(A)) ** 2 * 1.01
    U0, info = lapack.zpotrf(G, lower=0, clean=1)
    if info != 0: return dict(cert=0.0, est=0.0, info0=info)
    v = rng.standard_normal(m) + 1j * rng.standard_normal(m); v /= np.linalg.norm(v)
    for _ in range(12):
        x, _i = lapack.zpotrs(U0, v, lower=0); nx = np.linalg.norm(x); v = x / nx
    est2 = 1.0 / nx; del U0
    tau = 1e-5; out = dict(est=math.sqrt(est2), nfact=1)
    while tau < 0.5:
        c = math.sqrt(est2) * (1 - tau); H = G.copy(); H[np.diag_indices(m)] -= c * c
        U, info = lapack.zpotrf(H, lower=0, clean=1, overwrite_a=1); out['nfact'] += 1
        if info == 0:
            UF2 = float(np.linalg.norm(U)) ** 2 * 1.01; delta = GAM * (AF2 + UF2) + EPS * (AF2 + math.sqrt(m) * c * c)
            out.update(c=c, tau=tau, delta=delta, cert=math.sqrt(max(0.0, c * c - delta)))
            if post:
                Hf = np.triu(G) + np.triu(G, 1).conj().T; Hf[np.diag_indices(m)] -= c * c
                out['delta_post'] = float(np.linalg.norm(U.conj().T @ U - Hf)); out['cert_post'] = math.sqrt(max(0.0, c * c - out['delta_post'] - GAM * UF2))
            return out
        tau *= 10
    out['cert'] = 0.0; return out
def arc_lb(s1, s2, D, rho):
    g1 = lambda p: s1 - 2 * rho * math.sin(p / 2); g2 = lambda p: s2 - 2 * rho * math.sin((D - p) / 2); h = lambda p: g1(p) - g2(p)
    lo, hi = 0.0, D
    if h(0.0) < 0: lo = hi = 0.0
    elif h(D) > 0: lo = hi = D
    else:
        for _ in range(60):
            mm = 0.5 * (lo + hi)
            if h(mm) >= 0: lo = mm
            else: hi = mm
    return min(g1(hi), g2(lo))
def contour_adaptive(T, lam, rho, NMAX, FSTOP=0.01):
    I = np.eye(m); nodes = {}; tn = []
    def ev(th):
        tp = time.time(); r_ = chol_sigma(lam * I + rho * np.exp(1j * th) * I - T); tn.append(time.time() - tp); nodes[th] = r_; return r_['cert']
    for k in range(8): ev(2 * pi * k / 8)
    traj = []
    while True:
        th = sorted(nodes); arcs = []
        for i, a in enumerate(th):
            bb = th[i + 1] if i + 1 < len(th) else th[0] + 2 * pi; arcs.append((arc_lb(nodes[a]['cert'], nodes[th[(i + 1) % len(th)]]['cert'], bb - a, rho), a, bb))
        worst = min(arcs); smin_node = min(nodes[a]['cert'] for a in th)
        traj.append(dict(n=len(th), s_arc=worst[0], smin_node=smin_node, theta_min=min(th, key=lambda a: nodes[a]['cert'])))
        if len(th) >= NMAX or worst[0] >= (1 - FSTOP) * smin_node: break
        ev(0.5 * (worst[1] + worst[2]))
    return nodes, traj, tn
