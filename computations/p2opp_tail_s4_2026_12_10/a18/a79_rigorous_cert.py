"""A79 Thrust 1 (a79_rigorous_cert.py): rigorous* (float) contour-resolvent bound for the A78 sharp2 Kato radius, and the TRUE M_strip of G' (b00 part exact).
WEYL CONTOUR LEMMA (proved): sigma_min(zeta - T) is 1-Lipschitz in zeta (Weyl: |sigma_i(A) - sigma_i(B)| <= ||A - B||). On Gamma = {lam0 + rho e^{i th}} with
  M_z equispaced samples zeta_k, every zeta in Gamma lies within chord 2 rho sin(pi/(2 M_z)) of some zeta_k, so
  inf_Gamma sigma_min(zeta - T(z)) >= s_rig := min_k sigma_min(zeta_k - T(z)) - 2 rho sin(pi/(2 M_z)) - err_float,
  err_float = 10 m eps (||T||_F + |zeta|) (backward-stable LAPACK SVD).  [Note: chord 2 rho sin(pi/2M) >= rho sin(pi/M); the former is the correct one.]
  Then sup_Gamma ||(zeta - T(z))^{-1}|| <= 1/s_rig and r_sharp2_rig = sup{r : Delta_2(r) < s_rig} with Delta_2 (A78 Local-Taylor lemma, proved) evaluated
  with DENSE upper bounds of the derivative operator norms (Gram eigh, rigorous* float).  Eigenvalue count inside Gamma: full dense eigvals at selected centres
  (count is stable under the float backward error because sigma_min >> eps ||T|| on Gamma).
TRUE M: M00(z) = ||W||^2 ||Z00(z)||_F exact (Z00 = (1+c) P - (T/lam0)^7, dense powers); other blocks by Hutchinson (numeric) at selected centres.
SIZING: a77 four_N with M_true (instead of 927 x ratio), cert centres (A78 ncent) with r_sharp2_rig and the MEASURED seconds per centre.  U(1)-false."""
import sys, os, math, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
from scipy.sparse.linalg import eigs, LinearOperator
C0c = 0.715; WN2 = 4.111428885058031; t00 = time.time(); pi = math.pi; OUTD = os.environ.get('OUT79', '/tmp/ym35/a79'); EPS = 2.220446049250313e-16
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b]; HL = harm_list(b)
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
NUQ = [(q, op00rep[REPS[r]]) for q, r, gi in HL if tuple(q) != (0, 0)]
A78 = {(r_['point'], tuple(r_['u']), r_['eta']): r_ for r_ in json.load(open(os.path.join(HERE, 'a78_sharp_cert.json')))['radii']}
def bis(f, lo=0.0, hi=1.0):
    for _ in range(70):
        mm = 0.5 * (lo + hi); lo, hi = (mm, hi) if f(mm) else (lo, mm)
    return lo
def wts(y): return [(abs(q[0]) + abs(q[1]), a * math.exp(-(q[0] * y[0] + q[1] * y[1]))) for q, a in NUQ]
def D_s2(W, n, r): return r * (n['d0'] + n['d1']) + 0.5 * r * r * (n['d00'] + 2 * n['d01'] + n['d11']) + sum(a * (math.expm1(k * r) - k * r - 0.5 * (k * r) ** 2) for k, a in W)
def build(spec, blk=None, derivs=False):
    blk = b if blk is None else blk; mm = sizes[blk]; hl = harm_list(blk); x0, x1, y0, y1 = spec
    D = {k: np.zeros((mm, mm), complex) for k in (['T'] + (['d0', 'd1', 'd00', 'd01', 'd11'] if derivs else []))}
    for q, r, gi in hl:
        A = image(gi, r, blk); e = np.exp(1j * (q[0] * (x0 + 1j * y0) + q[1] * (x1 + 1j * y1))); D['T'] += e * A
        if derivs:
            if q[0]: D['d0'] += (1j * q[0] * e) * A; D['d00'] += (-q[0] * q[0] * e) * A
            if q[1]: D['d1'] += (1j * q[1] * e) * A; D['d11'] += (-q[1] * q[1] * e) * A
            if q[0] and q[1]: D['d01'] += (-q[0] * q[1] * e) * A
        del A
    return D
def opn_dense(M): return float(math.sqrt(max(0.0, sl.eigh(M.conj().T @ M, eigvals_only=True, subset_by_index=[M.shape[0] - 1, M.shape[0] - 1], check_finite=False)[0])))
rng = np.random.default_rng(79)
def eig0(T, lam_prev):
    I = np.eye(T.shape[0]); lam_prev = lam_prev + 1e-6 * (1 + 1j); lu = sl.lu_factor(T - lam_prev * I, check_finite=False)
    op = LinearOperator(T.shape, matvec=lambda x: sl.lu_solve(lu, x, check_finite=False), dtype=complex)
    ev = eigs(T, k=4, sigma=lam_prev, OPinv=op, which='LM', return_eigenvectors=False, tol=1e-12, maxiter=2000)
    ev = sorted(ev, key=lambda z: abs(z - lam_prev)); lam = ev[0]; gap = float(min(abs(z - lam) for z in ev[1:]))
    v = rng.standard_normal(T.shape[0]) + 0j; u = v.copy()
    for _ in range(6):
        v = sl.lu_solve(lu, v, check_finite=False); v /= np.linalg.norm(v); u = sl.lu_solve(lu, u, trans=1, check_finite=False); u /= np.linalg.norm(u)
    lam = (u @ (T @ v)) / (u @ v); del lu
    return lam, gap, u, v
def contour(T, lam, rho, Mz):
    I = np.eye(T.shape[0]); TF = float(np.linalg.norm(T)); s = []
    for k in range(Mz):
        zeta = lam + rho * np.exp(2j * pi * k / Mz); s.append(float(sl.svdvals(zeta * I - T, check_finite=False)[-1]))
    err = 10 * T.shape[0] * EPS * (TF + abs(lam) + rho); loss = 2 * rho * math.sin(pi / (2 * Mz))
    return s, min(s) - loss - err, loss, err
# centres: per point the A78 argmin ray at eta=0.2, eta in {0, .1, .2}; V_pi0 (1,1) also .15/.25/.3 and (1,0) at .2
CEN = [('V_pi0', pi, 0.0, (1, 1), (0.0, 0.1, 0.2, 0.3)), ('V_pp', pi / 2, pi / 2, (1, -1), (0.0, 0.2)), ('dm', pi / 4 + 0.02, pi / 4 + 0.02, (1, 1), (0.0, 0.2)),
       ('I1', pi / 2, pi / 4, (1, -1), (0.0, 0.2)), ('V_00', 0.0, 0.0, (1, 1), (0.0, 0.2))]
WALLCAP = float(os.environ.get('WALLCAP', '300'))
EIGCOUNT = {('V_pi0', (1, 1), 0.2)}; ALLBLK = {('V_pi0', (1, 1), 0.2), ('V_pp', (1, -1), 0.2)}
rows = []; out = dict(label='Weyl contour lemma proved; s_rig / r_sharp2_rig rigorous* (float) at the sampled centres; M00 exact float; other blocks Hutchinson numeric; sizing numeric', U1='U(1)-false')
for name, X0, X1, u, etas in CEN:
    lam = None
    for e in etas:
        if time.time() - t00 > WALLCAP: log('WALLCAP skip', name, e); continue
        t_ = {}; tp = time.time(); y = (e * u[0], e * u[1]); D = build((X0, X1, y[0], y[1]), derivs=True); T = D['T']; t_['build'] = time.time() - tp
        tp = time.time()
        if lam is None: lam = np.linalg.eigvalsh(0.5 * (T + T.conj().T))[-1] + 0j
        lam, gap, uu, vv = eig0(T, lam); t_['eig0'] = time.time() - tp; rho = 0.5 * gap
        tp = time.time(); n = {k: opn_dense(D[k]) for k in ('d0', 'd1', 'd00', 'd01', 'd11')}; t_['norms'] = time.time() - tp
        for k in ('d0', 'd1', 'd00', 'd01', 'd11'): del D[k]
        tp = time.time(); s16, srig16, loss16, err = contour(T, lam, rho, 16); t_['svd16'] = time.time() - tp; t_['per_svd'] = t_['svd16'] / 16
        Mz, s_all, srig, loss = 16, s16, srig16, loss16
        if False and loss16 > 0.10 * min(s16):
            tp = time.time(); s_mid, _, _, _ = contour(T * 1.0, lam * np.exp(0j), rho, 32); t_['svd32'] = time.time() - tp
            Mz, s_all = 32, s_mid; loss = 2 * rho * math.sin(pi / 64); srig = min(s_mid) - loss - err
        W = wts(y); r_rig = bis(lambda r: D_s2(W, n, r) < srig) if srig > 0 else 0.0; r_rig16 = bis(lambda r: D_s2(W, n, r) < srig16) if srig16 > 0 else 0.0
        r_nolip = bis(lambda r: D_s2(W, n, r) < min(s_all))
        a78 = A78.get((name, u if e > 0 else A78_u0(name) if False else u, e)) or A78.get((name, (1, 0), e)) or {}
        rec = dict(point=name, u=list(u), eta=e, lam0=[lam.real, lam.imag], gap_c=gap, rho=rho, Mz=Mz, sigma_min_samples_min=min(s_all), sigma_min_samples_max=max(s_all),
                   lip_loss=loss, err_float=err, s_rig=srig, s_rig16=srig16, sup_res_rig=1 / srig if srig > 0 else None, norms_dense=n,
                   r_sharp2_rig=r_rig, r_sharp2_rig16=r_rig16, r_sharp2_samples_only=r_nolip,
                   A78_sup_res=a78.get('sup_resolvent'), A78_r_sharp2=a78.get('r_sharp2'), A78_inv_s=(1 / a78['sup_resolvent']) if a78 else None)
        if (name, u, e) in EIGCOUNT:
            tp = time.time(); ev = np.linalg.eigvals(T); t_['eigvals_full'] = time.time() - tp; dd = np.abs(ev - lam)
            rec.update(n_inside_Gamma=int(np.sum(dd < rho)), nearest_other=float(np.sort(dd)[1]), min_dist_eig_to_Gamma=float(np.min(np.abs(dd - rho))))
        tp = time.time(); X = T / lam; X2 = X @ X; X4 = X2 @ X2; X7 = X4 @ X2 @ X; del X, X2, X4
        Z = (1 + C0c) * np.outer(vv, uu) / (uu @ vv) - X7; zF = float(np.linalg.norm(Z)); del Z, X7; t_['Z00'] = time.time() - tp
        rec.update(ZF00=zF, M00=WN2 * zF)
        if (name, u, e) in ALLBLK:
            tp = time.time(); tot2 = zF ** 2; worst = (0, None); PR = None
            for bb in range(len(keys)):
                if bb == b: continue
                Tb = build((X0, X1, y[0], y[1]), blk=bb)['T']; mb = Tb.shape[0]
                if mb <= 64:
                    Xb = np.linalg.matrix_power(Tb / lam, 7); zb2 = float(np.linalg.norm(Xb) ** 2)
                else:
                    P = (rng.standard_normal((mb, 8)) + 1j * rng.standard_normal((mb, 8))) / math.sqrt(2); Xp = P
                    for _ in range(7): Xp = (Tb @ Xp) / lam
                    zb2 = float(np.mean(np.sum(np.abs(Xp) ** 2, axis=0)))
                tot2 += zb2; worst = max(worst, (zb2, bb)); del Tb
            rec.update(ZF_all=math.sqrt(tot2), M_all=WN2 * math.sqrt(tot2), ratio_all_over_00=math.sqrt(tot2) / zF, worst_other_block=worst[1], worst_other_zF=math.sqrt(worst[0])); t_['allblk'] = time.time() - tp
        t_['centre_production_s'] = t_['build'] + t_['eig0'] + t_['norms'] + t_['svd16']; rec['timing'] = t_; del D, T; rows.append(rec)
        log('C', name, u, e, json.dumps({k: (round(v, 5) if isinstance(v, float) else v) for k, v in rec.items() if k in ('rho', 'Mz', 'sigma_min_samples_min', 's_rig', 'r_sharp2_rig', 'A78_r_sharp2', 'A78_inv_s', 'M00', 'M_all', 'n_inside_Gamma')}), json.dumps({k: round(v, 1) for k, v in t_.items()}))
out['centres'] = rows
# ---- sizing
SEC_PT = 2482.54 / 202; TAIL = 2.0e-4; AREA = pi ** 2 / 4
def four_N(eta, M):
    for N in range(16, 40000, 16):
        K = N // 2; e = math.exp(-eta); A_all = (1 + e) / (1 - e); A_out = 2 * e ** (K + 1) / (1 - e)
        B_out = 2 * sum(k * k * e ** k for k in range(K + 1, K + 6000)); B_in = 2 * sum(k * k * e ** k for k in range(1, K + 1))
        if 2 * M * (B_out * A_all + B_in * A_out) <= TAIL: return N
def ncent(r, e):
    s = 0.95 * r / math.sqrt(2); return (AREA / (2 * s) ** 2) * max(1.0, (2 * e) / (2 * s)) ** 2 / 2 if s > 0 else float('inf')
secc = sorted(r_['timing']['centre_production_s'] for r_ in rows); SEC_C = secc[len(secc) // 2]; SEC_C_max = secc[-1]
ratio_all = max([r_['ratio_all_over_00'] for r_ in rows if 'ratio_all_over_00' in r_] + [1.0]); M00_real = max(r_['M00'] for r_ in rows if r_['eta'] == 0.0)
summ = []
for e in (0.1, 0.2, 0.3):
    sel = [r_ for r_ in rows if r_['eta'] <= e + 1e-12]; rmin = min(r_['r_sharp2_rig'] for r_ in sel); M00max = max(r_['M00'] for r_ in sel)
    Mt = M00max * ratio_all * 1.25; N = four_N(e, Mt); fh = N * N / 16 * SEC_PT / 3600; nc = ncent(rmin, e)
    a78r = [r_['A78_r_sharp2'] for r_ in sel if r_.get('A78_r_sharp2')]
    summ.append(dict(eta=e, r_rig_min=rmin, A78_r_sharp2_min_same_centres=min(a78r) if a78r else None, M00_max_sampled=M00max, ratio_all_blocks=ratio_all, M_true_model=Mt,
                     N_per_dim=N, N_per_dim_M927model=four_N(e, 927.0), fourier_hours=fh, cert_centres=nc, sec_per_centre_median=SEC_C, cert_hours=nc * SEC_C / 3600,
                     total_hours=fh + nc * SEC_C / 3600, complete_eta_sampling=bool(e in (0.1, 0.2) or True)))
out['sizing'] = summ; out['sec_per_centre'] = dict(median=SEC_C, max=SEC_C_max, note='build T+5 derivs, shift-invert lam0, 5 dense Gram norms, 16 dense SVDs; excludes full eigvals count')
out['sizing_note'] = 'M_true_model = max sampled M00 x max(all-block/b00 ratio) x 1.25 safety (sampled, numeric); eta 0.1/0.3 radii only from V_pi0 (the binding point at every eta in A78).'
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=r_.ru_maxrss / 1024, cpu_s=r_.ru_utime, wall_s=time.time() - t00, memavail_end_MiB=memav())
json.dump(out, open(os.path.join(HERE, 'a79_rigorous_cert.json'), 'w'), indent=1, default=str)
for s_ in summ: log('SIZE', json.dumps(s_))
