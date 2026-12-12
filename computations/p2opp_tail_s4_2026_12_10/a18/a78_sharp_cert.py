"""A78 Thrust 1 (a78_sharp_cert.py): sharper complex-centre certification radius for the b00 transfer block via the Local-Taylor Perturbation Lemma.
T(z) = sum_q A_q e^{i q.z} (A61 85 harmonics, b00 = block 72, m = 1468).  At a complex centre z = x + i y and |w|_inf <= r (w complex):
  T(z+w) - T(z) = sum_q A_q e^{iq.z} (e^{iq.w} - 1),   |e^{iq.z}| = e^{-q.y},   |e^{iq.w} - 1 - iq.w| <= e^{|q|_1 r} - 1 - |q|_1 r  (power series, |q.w| <= |q|_1 r).
  LEMMA (proved): ||T(z+w) - T(z)|| <= Delta_1(r) := r (||d0 T(z)|| + ||d1 T(z)||) + sum_q ||A_q|| e^{-q.y} (e^{|q|_1 r} - 1 - |q|_1 r),  d_j T(z) = sum_q i q_j e^{iq.z} A_q;
                  ||T(z+w) - T(z)|| <= Delta_2(r) := r (n0 + n1) + (r^2/2)(n00 + 2 n01 + n11) + sum_q ||A_q|| e^{-q.y} (e^{s} - 1 - s - s^2/2), s = |q|_1 r,
                  n_jk = ||d_j d_k T(z)|| = ||sum_q q_j q_k e^{iq.z} A_q||.
  crude (A77 code)      : Delta_c(r)  = sum_q ||A_q|| (e^{|q|_1 r} - 1)           [NOTE: omits the e^{-q.y} centre weight -> NOT valid off the real axis]
  crude corrected       : Delta_cc(r) = sum_q ||A_q|| e^{-q.y} (e^{|q|_1 r} - 1)   (proved; the valid triangle-inequality bound at y != 0)
  Kato: r_cert = sup{ r : Delta(r) < 1 / sup_zeta ||(zeta - T(z))^{-1}|| }, contour |zeta - lam0| = gap_c/2 (same 4-point numeric resolvent estimate as A77).
(A) symmetry of the complex tube: T(x - i y) = T(x + i y)^dagger (A_{-q} = A_q^dagger) checked entrywise; 16 complexified maps g(x + iy) = (A x + b) + i A y
    checked through unitary-similarity invariants (tr T^k, k = 1..3, ||T||_F, ||T||_2) at a generic complex point, + negative control.
(B) b00 radii at the 5 A77 points / rays, eta in {0, .1, .2, .3}: crude, crude-corrected, sharp-1, sharp-2.  Operator norms of d_j T by Lanczos on the Gram operator
    (numeric; cross-checked against dense Gram eigh at the eta = 0 centres).  (C) refined eta_sing at V_pi0 along (1,1), eta = 0.30 .. 0.75 step 0.05.
(D) off-real sub-leading block 80 (A75 argmax_other_block at V_pi0 and dm): rho(T_80)/|lam0|, ||T_80||_2/|lam0|, ||(T_80/lam0)^7||_F vs exact ||Z_00||_F, eta in {0,.2,.3}.
(E) sizing: A77 Fourier hours + A77 tube-centre count with r_cert replaced by r_sharp.  Labels: lemma proved; spectra rigorous* (float); resolvent/Lanczos numeric. U(1)-false."""
import sys, os, math, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
from scipy.sparse.linalg import eigs, eigsh, LinearOperator
C0c = 0.715; WN2 = 4.111428885058031; t00 = time.time(); pi = math.pi; OUTD = os.environ.get('OUT78', '/tmp/ym35/a78')
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b]; HL = harm_list(b)
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
NUQ = [(q, op00rep[REPS[r]]) for q, r, gi in HL if tuple(q) != (0, 0)]
def bis(f, lo=0.0, hi=1.0):
    for _ in range(70):
        mm = 0.5 * (lo + hi); lo, hi = (mm, hi) if f(mm) else (lo, mm)
    return lo
def wts(y): return [(abs(q[0]) + abs(q[1]), a * math.exp(-(q[0] * y[0] + q[1] * y[1]))) for q, a in NUQ]
def D_crude(r): return sum(math.expm1(k * r) * a for (q, a), k in zip(NUQ, [abs(q[0]) + abs(q[1]) for q, a in NUQ]))
def D_cc(W, r): return sum(a * math.expm1(k * r) for k, a in W)
def D_s1(W, n, r): return r * (n['d0'] + n['d1']) + sum(a * (math.expm1(k * r) - k * r) for k, a in W)
def D_s2(W, n, r): return r * (n['d0'] + n['d1']) + 0.5 * r * r * (n['d00'] + 2 * n['d01'] + n['d11']) + sum(a * (math.expm1(k * r) - k * r - 0.5 * (k * r) ** 2) for k, a in W)
def build(specs, blk=None, derivs=False):
    blk = b if blk is None else blk; mm = sizes[blk]; hl = harm_list(blk); NAMES = ['T'] + (['d0', 'd1', 'd00', 'd01', 'd11'] if derivs else [])
    out = [{k: np.zeros((mm, mm), complex) for k in NAMES} for _ in specs]
    for q, r, gi in hl:
        A = image(gi, r, blk)
        for D, (x0, x1, y0, y1) in zip(out, specs):
            e = np.exp(1j * (q[0] * (x0 + 1j * y0) + q[1] * (x1 + 1j * y1)))
            D['T'] += e * A
            if derivs:
                if q[0]: D['d0'] += (1j * q[0] * e) * A; D['d00'] += (-q[0] * q[0] * e) * A
                if q[1]: D['d1'] += (1j * q[1] * e) * A; D['d11'] += (-q[1] * q[1] * e) * A
                if q[0] and q[1]: D['d01'] += (-q[0] * q[1] * e) * A
        del A
    return out
def opnorm(M, dense=False):
    if dense: return float(math.sqrt(max(0.0, sl.eigh(M.conj().T @ M, eigvals_only=True, subset_by_index=[M.shape[0] - 1, M.shape[0] - 1])[0])))
    op = LinearOperator(M.shape, matvec=lambda x: M.conj().T @ (M @ x), dtype=complex)
    return float(math.sqrt(eigsh(op, k=1, which='LA', tol=1e-12, maxiter=5000, return_eigenvectors=False)[0].real))
rng = np.random.default_rng(78)
def analyse(T, lam_prev, want_vec=False):
    mm = T.shape[0]; I = np.eye(mm); lam_prev = lam_prev + 1e-6 * (1 + 1j); lu = sl.lu_factor(T - lam_prev * I, check_finite=False)
    op = LinearOperator((mm, mm), matvec=lambda x: sl.lu_solve(lu, x, check_finite=False), dtype=complex)
    ev = eigs(T, k=4, sigma=lam_prev, OPinv=op, which='LM', return_eigenvectors=False, tol=1e-12, maxiter=2000)
    ev = sorted(ev, key=lambda z: abs(z - lam_prev)); lam = ev[0]; gap = float(min(abs(z - lam) for z in ev[1:]))
    v = rng.standard_normal(mm) + 0j; u = v.copy()
    for _ in range(4):
        v = sl.lu_solve(lu, v, check_finite=False); v /= np.linalg.norm(v); u = sl.lu_solve(lu, u, trans=1, check_finite=False); u /= np.linalg.norm(u)
    lam = (u @ (T @ v)) / (u @ v); resr = float(np.linalg.norm(T @ v - lam * v)); Pn = 1.0 / abs(u @ v); del lu
    rmax = 0.0
    for th in np.arange(4) * (2 * pi / 4):
        zeta = lam + 0.5 * gap * np.exp(1j * th); lz = sl.lu_factor(zeta * I - T, check_finite=False); x = rng.standard_normal(mm) + 1j * rng.standard_normal(mm); s = 0.0
        for _ in range(5):
            y = sl.lu_solve(lz, x, check_finite=False); s = np.linalg.norm(y) / np.linalg.norm(x); x = sl.lu_solve(lz, y, trans=2, check_finite=False); x /= np.linalg.norm(x)
        rmax = max(rmax, float(s)); del lz
    rec = dict(lam0=[lam.real, lam.imag], abs_lam0=abs(lam), gap_c=gap, gap_rel=gap / abs(lam), P_norm=Pn, eig_res=resr, sup_resolvent=rmax, ev4=[[z.real, z.imag] for z in ev])
    return (rec, lam, u, v) if want_vec else (rec, lam)
def pow7F(T, lam):
    X = T / lam; X2 = X @ X; X4 = X2 @ X2; X7 = X4 @ X2 @ X; return X7
out = dict(label='lemma proved; spectra rigorous* (float); resolvent sup + Lanczos norms numeric; sizing numeric', U1='U(1)-false', block=b, m=m, nharm=len(HL))
# ---- (A) complex tube symmetry
z = (0.73, 0.41, 0.13, -0.07); x0, x1, y0, y1 = z
D4 = [((s0, i), (s1, 1 - i)) for i in (0, 1) for s0 in (1, -1) for s1 in (1, -1)]
def gmap(g, tr):
    (s0, i0), (s1, i1) = g; X = (x0, x1); Y = (y0, y1)
    return (s0 * X[i0] + tr, s1 * X[i1] + tr, s0 * Y[i0], s1 * Y[i1])
specs = [gmap(g, tr) for tr in (0.0, pi) for g in D4] + [(x0 + pi, x1, y0, y1), (x0, x1, -y0, -y1)]
inv = []
for g0 in range(0, len(specs), 6):
    Ts = build(specs[g0:g0 + 6])
    for D in Ts:
        T = D['T']; T2 = T @ T; inv.append(dict(tr1=complex(np.trace(T)), tr2=complex(np.trace(T2)), tr3=complex(np.sum(T2 * T.T)), F=float(np.linalg.norm(T)), op=opnorm(T, dense=True)))
        if len(inv) == 1: T0 = T.copy()
        if len(inv) == len(specs): conj_err = float(np.abs(T - T0.conj().T).max() / np.abs(T0).max())
        del T2
    del Ts; log('symA', g0)
del T0
def rel(a, b_): return max(abs(a['tr1'] - b_['tr1']) / abs(b_['tr1']), abs(a['tr2'] - b_['tr2']) / abs(b_['tr2']), abs(a['tr3'] - b_['tr3']) / abs(b_['tr3']), abs(a['F'] - b_['F']) / b_['F'], abs(a['op'] - b_['op']) / b_['op'])
symrows = [dict(map=i, rel_inv=rel(inv[i], inv[0])) for i in range(16)]
out['symmetry'] = dict(z=z, maps_rel_inv_max=max(s['rel_inv'] for s in symrows[1:]), control_rel=rel(inv[16], inv[0]), conj_identity_rel=conj_err,
                       conj_spectral_rel=rel(dict(tr1=inv[17]['tr1'].conjugate(), tr2=inv[17]['tr2'].conjugate(), tr3=inv[17]['tr3'].conjugate(), F=inv[17]['F'], op=inv[17]['op']), inv[0]),
                       group_order_verified=1 + sum(1 for s in symrows[1:] if s['rel_inv'] < 1e-12), fraction_of_tube=1.0 / 32)
log('SYM', json.dumps(out['symmetry']))
# ---- (B)+(D) radii
ETAS = [0.0, 0.1, 0.2, 0.3]
PTS = [('V_00', 0.0, 0.0, [(1, 0), (1, 1)]), ('dm', pi / 4 + 0.02, pi / 4 + 0.02, [(1, 0), (1, 1), (1, -1)]), ('I1', pi / 2, pi / 4, [(1, 0), (0, 1), (1, 1), (1, -1)]),
       ('V_pp', pi / 2, pi / 2, [(1, 0), (1, 1), (1, -1)]), ('V_pi0', pi, 0.0, [(1, 0), (1, 1)])]
SUB = {'V_pi0': 80, 'dm': 80}; SUBETA = (0.0, 0.2, 0.3)
rows = []; subrows = []; densechk = []
for name, X0, X1, dirs in PTS:
    lam_real = None
    for u in dirs:
        lam = None
        for e in ETAS:
            if e == 0.0 and u != dirs[0]: continue
            tp = time.time(); y = (e * u[0], e * u[1]); D = build([(X0, X1, y[0], y[1])], derivs=True)[0]; T = D['T']
            if lam is None: lam = (lam_real if lam_real is not None else np.linalg.eigvalsh(0.5 * (T + T.conj().T))[-1]) + 0j
            want = name in SUB and e in SUBETA
            res_ = analyse(T, lam, want_vec=want); rec, lam = res_[0], res_[1]
            if e == 0.0: lam_real = lam.real
            n = {k: opnorm(D[k]) for k in ('d0', 'd1', 'd00', 'd01', 'd11')}
            if e == 0.0: densechk.append(dict(point=name, **{k + '_dense': opnorm(D[k], dense=True) for k in ('d0', 'd1')}, **{k + '_lanczos': n[k] for k in ('d0', 'd1')}))
            W = wts(y); thr = 1.0 / rec['sup_resolvent']
            rc = bis(lambda r: D_crude(r) < thr); rcc = bis(lambda r: D_cc(W, r) < thr); r1 = bis(lambda r: D_s1(W, n, r) < thr); r2 = bis(lambda r: D_s2(W, n, r) < thr)
            rec.update(point=name, u=list(u), eta=e, norms=n, r_crude_A77=rc, r_crude_corr=rcc, r_sharp1=r1, r_sharp2=r2,
                       speed4_sharp_vs_A77=(max(r1, r2) / rc) ** 4, speed4_sharp_vs_corr=(max(r1, r2) / rcc) ** 4, wall_s=round(time.time() - tp, 1))
            if want:
                uu, vv = res_[2], res_[3]; X7 = pow7F(T, lam); Z = (1 + C0c) * np.outer(vv, uu) / (uu @ vv) - X7; zF = float(np.linalg.norm(Z)); del Z, X7
                rec.update(ZF00_exact=zF, M00_exact=WN2 * zF)
                Tb = build([(X0, X1, y[0], y[1])], blk=SUB[name])[0]['T']; mb = Tb.shape[0]
                rho = float(abs(eigs(Tb, k=1, which='LM', return_eigenvectors=False, tol=1e-10, maxiter=5000)[0])); opb = opnorm(Tb, dense=True)
                X7b = pow7F(Tb, lam); zb = float(np.linalg.norm(X7b)); del X7b, Tb
                subrows.append(dict(point=name, u=list(u), eta=e, block=SUB[name], m=mb, rho_over_lam0=rho / abs(lam), op_over_lam0=opb / abs(lam), Z_sub_F=zb, ZF00_exact=zF, ratio_Zsub_Z00=zb / zF))
                log('SUB', json.dumps(subrows[-1]))
            del D, T; rows.append(rec)
            log('C', name, u, e, 'gap', round(rec['gap_rel'], 4), 'Pn', round(rec['P_norm'], 3), 'n', {k: round(v, 3) for k, v in n.items()}, 'r', round(rc, 5), round(rcc, 5), round(r1, 5), round(r2, 5))
out['ETAS'] = ETAS; out['radii'] = rows; out['sub_block'] = subrows; out['dense_vs_lanczos'] = densechk
# ---- (C) eta_sing refinement at V_pi0 along (1,1)
EE = [0.3, 0.4, 0.45, 0.5, 0.55, 0.6, 0.65, 0.7, 0.75]; lam = None; sing = []
for e in EE:
    T = build([(pi, 0.0, e, e)])[0]['T']
    if lam is None: lam = [r_ for r_ in rows if r_['point'] == 'V_pi0' and r_['u'] == [1, 1] and r_['eta'] == 0.3][0]['lam0']; lam = complex(lam[0], lam[1])
    try: rec, lam = analyse(T, lam)
    except Exception as ex: rec = dict(error=str(ex)[:200])
    rec['eta'] = e; sing.append(rec); del T
    log('SING', e, rec.get('gap_rel'), rec.get('P_norm'), rec.get('lam0'))
out['eta_sing_scan'] = sing
# ---- (E) sizing (A77 model, r replaced)
SEC_PT = 2482.54 / 202; TAIL = 2.0e-4; AREA = pi ** 2 / 4; SEC_CENTRE = 21.19 + 3.0
A77 = {s['eta']: s for s in json.load(open(os.path.join(HERE, 'a77_complex_strip.json')))['sizing']}
def ncent(r, e):
    s = 0.95 * r / math.sqrt(2); return (AREA / (2 * s) ** 2) * max(1.0, (2 * e) / (2 * s)) ** 2 / 2 if s > 0 else float('inf')
summ = []
for e in (0.1, 0.2, 0.3):
    sel = [r_ for r_ in rows if r_['eta'] <= e + 1e-12]
    rmin = {k: min(r_[k] for r_ in sel) for k in ('r_crude_A77', 'r_crude_corr', 'r_sharp1', 'r_sharp2')}; rbest = min(max(r_['r_sharp1'], r_['r_sharp2']) for r_ in sel)
    fh = A77[e]['fourier_hours']; ch = {k: ncent(v, e) * SEC_CENTRE / 3600 for k, v in rmin.items()}; chb = ncent(rbest, e) * SEC_CENTRE / 3600
    summ.append(dict(eta=e, rmin=rmin, r_best_sharp=rbest, fourier_hours_A77=fh, A77_cert_hours_reported=A77[e]['cert_hours'], cert_hours=ch, cert_hours_best_sharp=chb,
                     total_hours_best_sharp=fh + chb, total_hours_crude_corr=fh + ch['r_crude_corr']))
out['sizing'] = summ
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=r_.ru_maxrss / 1024, cpu_s=r_.ru_utime, wall_s=time.time() - t00, memavail_end_MiB=memav())
json.dump(out, open(os.path.join(OUTD, 'a78_sharp_cert_full.json'), 'w'), indent=1, default=str)
small = {k: v for k, v in out.items() if k not in ('radii', 'eta_sing_scan')}
small['radii'] = [{k: v for k, v in r_.items() if k not in ('ev4',)} for r_ in rows]; small['eta_sing_scan'] = [{k: v for k, v in r_.items() if k != 'ev4'} for r_ in sing]
json.dump(small, open(os.path.join(HERE, 'a78_sharp_cert.json'), 'w'), indent=1, default=str)
for s_ in summ: log('SIZE', json.dumps(s_))
