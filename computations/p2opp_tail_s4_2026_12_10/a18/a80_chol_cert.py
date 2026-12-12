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
OUTD = os.environ.get('OUT80', '/tmp/ym35/a80'); WALLCAP = float(os.environ.get('WALLCAP', '840')); NMAX = int(os.environ.get('NMAX', '40'))
out = dict(label='Cholesky + arc-adaptive Weyl lemmas proved; s_rig / r_sharp2_chol rigorous* (float) at sampled centres; M00 exact float; sizing numeric', U1='U(1)-false', m=m, GAM=GAM)
# ---- benchmark: V_pi0 (1,1) eta = 0.2, 16 uniform nodes, dense SVD vs Cholesky
tp = time.time(); y = (0.2, 0.2); D = build((pi, 0.0, y[0], y[1])); T = D['T']; tb = time.time() - tp
lam = np.linalg.eigvalsh(0.5 * (T + T.conj().T))[-1] + 0j; lam, gap, uu, vv = eig0(T, lam); rho = 0.5 * gap; I = np.eye(m); bench = []
for k in range(16):
    A = (lam + rho * np.exp(2j * pi * k / 16)) * I - T
    tp = time.time(); s = float(sl.svdvals(A, check_finite=False)[-1]); ts = time.time() - tp
    tp = time.time(); cc = chol_sigma(A, post=(k < 4)); tc = time.time() - tp
    bench.append(dict(k=k, svd=s, t_svd=ts, t_chol=tc, svd_minus_cert=s - cc['cert'], **{kk: cc.get(kk) for kk in ('est', 'cert', 'delta', 'tau', 'nfact', 'delta_post', 'cert_post')}))
    log('BENCH', json.dumps({kk: (float('%.6g' % v) if isinstance(v, float) else v) for kk, v in bench[-1].items()}))
out['bench'] = dict(point='V_pi0', u=[1, 1], eta=0.2, rho=rho, build_s=tb, rows=bench, t_svd_mean=float(np.mean([r_['t_svd'] for r_ in bench])), t_chol_mean=float(np.mean([r_['t_chol'] for r_ in bench])),
                    max_svd_minus_cert=max(r_['svd_minus_cert'] for r_ in bench), min_svd_minus_cert=min(r_['svd_minus_cert'] for r_ in bench),
                    max_abs_est_minus_svd=max(abs(r_['est'] - r_['svd']) for r_ in bench))
log('BENCHSUM', json.dumps({k: v for k, v in out['bench'].items() if k != 'rows'})); del D, T
CEN = [('V_pi0', pi, 0.0, (1, 1), (0.0, 0.1, 0.15, 0.2, 0.25, 0.3)), ('dm', pi / 4 + 0.02, pi / 4 + 0.02, (1, 1), (0.2, 0.25)), ('I1', pi / 2, pi / 4, (1, -1), (0.2, 0.25)),
       ('V_pp', pi / 2, pi / 2, (1, -1), (0.2, 0.25)), ('V_00', 0.0, 0.0, (1, 1), (0.2, 0.25)), ('V_pi0', pi, 0.0, (1, 0), (0.2, 0.25))]
rows = []
for name, X0, X1, u, etas in CEN:
    lam = None
    for e in etas:
        if time.time() - t00 > WALLCAP: log('WALLCAP skip', name, u, e); continue
        t_ = {}; tp = time.time(); y = (e * u[0], e * u[1]); D = build((X0, X1, y[0], y[1])); T = D['T']; t_['build'] = time.time() - tp
        tp = time.time()
        if lam is None: lam = np.linalg.eigvalsh(0.5 * (T + T.conj().T))[-1] + 0j
        lam, gap, uu, vv = eig0(T, lam); t_['eig0'] = time.time() - tp; rho = 0.5 * gap
        tp = time.time(); n = {k: opn_dense(D[k]) for k in ('d0', 'd1', 'd00', 'd01', 'd11')}; t_['norms'] = time.time() - tp
        for k in ('d0', 'd1', 'd00', 'd01', 'd11'): del D[k]
        err = 10 * m * EPS * (float(np.linalg.norm(T)) + abs(lam) + rho)
        tp = time.time(); nodes, traj, tn = contour_adaptive(T, lam, rho, NMAX); t_['contour'] = time.time() - tp; t_['per_node'] = float(np.mean(tn))
        W = wts(y)
        for tr in traj:
            s = tr['s_arc'] - err; tr['s_rig'] = s; tr['r'] = bis(lambda r: D_s2(W, n, r) < s) if s > 0 else 0.0
        s16 = None
        if all((2 * pi * k / 16) in nodes for k in range(16)):
            s16 = min(nodes[2 * pi * k / 16]['cert'] for k in range(16)) - 2 * rho * math.sin(pi / 32) - err
        smin = traj[-1]['smin_node']; r_ideal = bis(lambda r: D_s2(W, n, r) < smin - err)
        tp = time.time(); X = T / lam; X2 = X @ X; X4 = X2 @ X2; X7 = X4 @ X2 @ X; del X, X2, X4
        Z = (1 + C0c) * np.outer(vv, uu) / (uu @ vv) - X7; zF = float(np.linalg.norm(Z)); del Z, X7; t_['Z00'] = time.time() - tp
        t_['fixed_s'] = t_['build'] + t_['eig0'] + t_['norms']
        rec = dict(point=name, u=list(u), eta=e, lam0=[lam.real, lam.imag], gap_c=gap, rho=rho, err_float=err, norms_dense=n, traj=traj, n_nodes=len(nodes),
                   s_rig=traj[-1]['s_rig'], r_sharp2_chol=traj[-1]['r'], smin_node_cert=smin, r_ideal_no_lip=r_ideal, s_rig_uniform16_A79rule=s16,
                   theta_min=traj[-1]['theta_min'], nfact_total=sum(v_['nfact'] for v_ in nodes.values()), ZF00=zF, M00=WN2 * zF, timing=t_)
        rows.append(rec); del D, T
        log('C', name, u, e, json.dumps({k: (round(v, 5) if isinstance(v, float) else v) for k, v in rec.items() if k in ('rho', 'n_nodes', 'smin_node_cert', 's_rig', 'r_sharp2_chol', 'r_ideal_no_lip', 'M00', 'theta_min')}), json.dumps({k: round(v, 2) for k, v in t_.items()}))
        json.dump(dict(out, centres=rows), open(os.path.join(OUTD, 'a80_chol_cert_partial.json'), 'w'), default=str)
out['centres'] = rows
SEC_PT = 2482.54 / 202; TAIL = 2.0e-4; AREA = pi ** 2 / 4; RATIO_ALL = 1.0137041913009488
def four_N(eta, M):
    for N in range(16, 40000, 16):
        K = N // 2; e = math.exp(-eta); A_all = (1 + e) / (1 - e); A_out = 2 * e ** (K + 1) / (1 - e)
        B_out = 2 * sum(k * k * e ** k for k in range(K + 1, K + 6000)); B_in = 2 * sum(k * k * e ** k for k in range(1, K + 1))
        if 2 * M * (B_out * A_all + B_in * A_out) <= TAIL: return N
def ncent(r, e):
    s = 0.95 * r / math.sqrt(2); return (AREA / (2 * s) ** 2) * max(1.0, (2 * e) / (2 * s)) ** 2 / 2 if s > 0 else float('inf')
summ = []
for e in (0.1, 0.15, 0.2, 0.25, 0.3):
    sel = [r_ for r_ in rows if r_['eta'] <= e + 1e-12]
    if not any(abs(r_['eta'] - e) < 1e-12 for r_ in sel): continue
    M00max = max(r_['M00'] for r_ in sel); Mt = M00max * RATIO_ALL * 1.25; N = four_N(e, Mt); fh = N * N / 16 * SEC_PT / 3600
    best = None
    for nn in (8, 12, 16, 20, 24, 32, 40):   # stop the greedy refinement after nn nodes (same rule at every centre)
        rs, secs = [], []
        for r_ in sel:
            tr = [t for t in r_['traj'] if t['n'] <= nn][-1]; rs.append(tr['r']); secs.append(r_['timing']['fixed_s'] + tr['n'] * r_['timing']['per_node'])
        rmin = min(rs); sec = sorted(secs)[len(secs) // 2]; nc = ncent(rmin, e); ch = nc * sec / 3600
        cand = dict(nodes_cap=nn, r_min=rmin, binding=sel[int(np.argmin(rs))]['point'], sec_per_centre=sec, cert_centres=nc, cert_hours=ch)
        if best is None or ch < best['cert_hours']: best = cand
    summ.append(dict(eta=e, n_centres_sampled=len(sel), M00_max_sampled=M00max, M_true_model=Mt, N_per_dim=N, fourier_hours=fh, best=best, total_hours=fh + best['cert_hours']))
out['sizing'] = summ
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=r_.ru_maxrss / 1024, cpu_s=r_.ru_utime, wall_s=time.time() - t00, memavail_end_MiB=memav())
json.dump(out, open(os.path.join(HERE, 'a80_chol_cert.json'), 'w'), indent=1, default=str)
for s_ in summ: log('SIZE', json.dumps(s_))
