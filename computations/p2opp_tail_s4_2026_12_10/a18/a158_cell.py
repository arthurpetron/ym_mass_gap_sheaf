"""A157 (a158_cell.py) + UNION=1: the doubled-t0 cell C1 u C1+ = [3pi/4, 3pi/4 + pi/32] x [0, pi/64] x psi-layer, corners {000, 200, 01|j, 21|j} (witnesses $WDIR/w{000,200,01_j,21_j}.bin), psi-majorant max over F01, F11, F21, t0 width 2 s0 in the t0 error term (same numeric second-difference stand-ins): NUMERIC go/no-go only.
A157 (a158_cell.py): a157_cell.py with ALL corner witnesses read from $WDIR/w{100,200,11_j,21_j}.bin (default /tmp/ym35/a158/best; A157 pure-ADMM set) and the common-projector threshold LC from env (default 5e-5); nothing else changed.
A156 (a157_cell.py): a156_cell.py with the C1+ new-corner witnesses read from /tmp/ym35/a157/best/w{200,21_j}.bin (best of a156 / a157 continuation / a157 ADMM per corner, chosen by exact lmin); nothing else changed.
A156 (a156_cell.py): a117_cell.py re-pointed at the t0-neighbour C1+ = [3pi/4 + pi/64, 3pi/4 + pi/32] x [0, pi/64] x [pi/2 + DA, pi/2 + DB] (A156 cover plan, stage 2).
ONLY changes vs a117_cell.py: corner set {100, 200, 11|j, 21|j} (witnesses 200 and 21|j from a156 stage 1, /tmp/ym35/a156/n*/L.bin), psi-majorant Fourier sets F11 (A114) and F21 (a156_f21.py);
the t0/t1 numeric second-difference stand-ins are the SAME C1-neighbourhood stand-ins as a117 (no G at t0 = 3pi/4 + 3pi/64 or t1 = pi/32, t0 = 3pi/4 + pi/32 is cached): NUMERIC go/no-go only.
Original doc follows.
A117 (a117_cell.py; a115_cell.py with TRUE psi-matched d1^2 at BOTH t0 edges: d11 at t0 = 3pi/4 + pi/64 uses G~(3pi/4+pi/64, pi/32; psi_j) from the new A117 k12 psi-cache,
t1/t0 stand-in block norms Cholesky-certified (A115 lemma) instead of LAPACK 2-norms, separate t0/t1 sides, what-if surpluses for s_psi/2 and s_1/2 at fixed m, Lambda).  Original doc: Schur chord/cell tests in the gauge-transported frame with CHOLESKY-CERTIFIED psi-curvature block norms (no Lanczos convergence caveat).
Lemma (proved): for symmetric M, ||M||_2 <= mu  iff  mu I - M >= 0 and mu I + M >= 0; a successful Cholesky factorization of mu I -+ M certifies (in exact arithmetic) positive definiteness,
hence ||M||_2 < mu.  For rectangular B (p x q), ||B||_2 <= mu iff mu^2 I - B^T B >= 0 (Gram matrix on the smaller side), certified by one Cholesky.  In float64 the Cholesky backward error is
O(dim * eps * ||M||) (~6e-13 relative), far below the 1e-3 relative margin mu = (1 + 1e-3) mu_est used here: rigorous* (float64).  mu_est = Lanczos (eigsh/svds tol 1e-10), only as a guess;
if a factorization fails mu is raised x1.01 (ladder), and the Frobenius norm (an exact upper bound) is the fallback.  Every block norm used below is min(Frobenius, Cholesky-certified mu).
psi-curvature majorant on [dc - h, dc + h] (proved): d_psi^2 Gt = -sum_k (2k)^2 (A'_k cos 2k(d - dc) + B'_k sin 2k(d - dc)) with the dc-rotated exact Fourier coefficients
(A114 / A113 exact degree-16, period-pi expansions F01 = (3pi/4, pi/64), F11 = (3pi/4 + pi/64, pi/64)), so M_B <= sum (2k)^2 min(hypot(a'_B, b'_B), a'_B + b'_B sin(min(2kh, pi/2))).
MODE = chord: 1D psi-chord at (3pi/4, pi/64) (2 corners, F01 only; recertifies A114).  MODE = cell: 3D (t0, t1, psi) cell [3pi/4, 3pi/4 + pi/64] x [0, pi/64] x [pi/2 + DA, pi/2 + DB]
(A112 Trilinear Schur-Decoupled Chord Lemma, transported corollary; 8 corners, 6 distinct: t1 = 0 corners psi-independent by Thm J); psi-curvature = max over F01, F11 of the certified
majorants (edge values; interior-t1 interpolation NUMERIC); t0/t1 curvature = NUMERIC second-difference stand-ins (step pi/64) at both psi endpoints, as a113_cell.py.
Env: MODE, JA, JB (psi = pi/2 + j pi/16), OUTJ.  Common P = span{w < 5e-5} of the weighted corner average; exact Schur-complement Lambda per corner; LMI A_c - m P - Lambda Q >= 0
re-verified by full eigvalsh (rigorous* float64).  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; PI = math.pi; t00 = time.time(); s0 = PI / 64; KMAX = 8; MODE = os.environ['MODE']
JA, JB = int(os.environ['JA']), int(os.environ['JB']); DA, DB = JA * PI / 16, JB * PI / 16; SP = DB - DA; DC = 0.5 * (DA + DB); H = 0.5 * SP
S0, S1, S2, S3, S4, S5 = ['/tmp/ym35/a1%d' % k for k in (10, 11, 12, 13, 14, 15)]
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def dstr(j): return f'{j * PI / 16:+.6f}'
def gt(tag, j):
    if j == 0: return {'01': f'{S0}/G_01.bin', '11': f'{S0}/G_11.bin', '21': f'{S3}/G21.bin', '02': f'{S1}/G_02.bin'}[tag]
    if j == 1: return f'{S2}/Gt01_{dstr(1)}.bin' if tag == '01' else f'{S3}/Gt{tag}_{dstr(1)}.bin'
    if tag == '01' and j % 2 == 0: return f'{S4}/Gt01_{dstr(j)}.bin'
    return f'{S5}/Gt{tag}_{dstr(j)}.bin'
_gt0 = gt
def gt(tag, j):
    if tag == '12': return f'{S1}/G_12.bin' if j == 0 else f'/tmp/ym35/a117/Gt12_{dstr(j)}.bin'
    return _gt0(tag, j)
WDIR = os.environ.get('WDIR', '/tmp/ym35/a158/best'); UNION = os.environ.get('UNION') == '1'; T0W = 2.0 if UNION else 1.0
def wit(tag, j):
    if tag in ('11', '21') or (tag == '01' and UNION): return f'{WDIR}/w{tag}_{j}.bin'
    if tag == '21': return f'/tmp/ym35/a157/best/w21_{j}.bin'
    if tag == '01': return {0: f'{S0}/n01/L.bin', 1: f'{S2}/np/L.bin'}.get(j, f'{S4}/n{j}/L.bin' if j % 2 == 0 else f'{S5}/l{j}/L.bin')
    return {0: f'{S0}/n11/L.bin', 1: f'{S3}/n11p/L.bin'}.get(j, f'{S5}/m{j}/L.bin')
N10 = os.environ.get('N10', '/tmp/ym35/a116/n10t/L.bin')
if MODE == 'chord': C = {f'01|{JA}': (gt('01', JA), wit('01', JA), 1.0), f'01|{JB}': (gt('01', JB), wit('01', JB), 1.0)}; FDS = {'F01': f'{S3}/F01'}
else:
    C = {('000' if UNION else '100'): (f'{S0}/G_00.bin' if UNION else f'{S0}/G_10.bin', f'{WDIR}/w000.bin' if UNION else f'{WDIR}/w100.bin', 2.0), '200': (f'{S1}/G_20.bin', f'{WDIR}/w200.bin', 2.0)}
    for t in (('01', '21') if UNION else ('11', '21')):
        for j in (JA, JB): C[f'{t}|{j}'] = (gt(t, j), wit(t, j), 1.0)
    FDS = {'F11': f'{S4}/F11', 'F21': '/tmp/ym35/a156/F21'}
    if UNION: FDS['F01'] = f'{S3}/F01'
out = dict(UNION=UNION, T0W=T0W, MODE=MODE, psi_interval=[PI / 2 + DA, PI / 2 + DB], s_psi=SP, corners={k: v[:2] for k, v in C.items()})
def Ac(c): L = ld(C[c][1]); A = ld(C[c][0]) + 0.5 * (L + L.T); del L; return A
lm = {}
for c in C:
    A = Ac(c); lm[c] = float(sl.eigh(A, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0]); del A; gc.collect()
out['corner_lmin'] = lm; mmin = min(lm.values()); print('corner lmin', lm, time.time() - t00, flush=True)
Ab = np.zeros((n, n)); wt = sum(v[2] for v in C.values())
for c in C: Ab += (C[c][2] / wt) * Ac(c); gc.collect()
w, E = sl.eigh(Ab, check_finite=False); del Ab; gc.collect(); LC = float(os.environ.get('LC', '5e-5')); out['LC'] = LC; r = int(np.sum(w < LC)); out['rank'] = r; FR = [0.9, 0.95]; lam = {}
for c in C:
    At = E.T @ (Ac(c) @ E); gc.collect()
    for f in FR:
        m = f * mmin; B = At[:r, :r] - m * np.eye(r)
        try: cf = sl.cho_factor(B, lower=True, check_finite=False)
        except np.linalg.LinAlgError: lam[f'{c}|{f}'] = None; continue
        X = sl.cho_solve(cf, At[:r, r:], check_finite=False); Sc = At[r:, r:] - m * np.eye(n - r) - At[:r, r:].T @ X; del X, cf, B
        lam[f'{c}|{f}'] = float(m + np.linalg.eigvalsh(0.5 * (Sc + Sc.T))[0]); del Sc
    del At; gc.collect()
out['Lambda'] = lam; print('Lambda', time.time() - t00, mem(), flush=True)
CST = dict(n_chol=0, n_raise=0, n_frob=0, max_mu_over_est=0.0)
def chol_ok(X):
    try: sl.cho_factor(X, lower=True, check_finite=False, overwrite_a=True); CST['n_chol'] += 1; return True
    except np.linalg.LinAlgError: return False
def cert(X):
    fro = float(np.linalg.norm(X)); p, q = X.shape
    if p == q:
        est = float(abs(ssl.eigsh(X, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0])); G = None
    else:
        est = float(ssl.svds(X, k=1, tol=1e-10, return_singular_vectors=False)[0]); G = X.T @ X if q <= p else X @ X.T
    mu = est * (1 + 1e-3) + 1e-300
    for _ in range(8):
        if G is None: ok = chol_ok(mu * np.eye(p) - X) and chol_ok(mu * np.eye(p) + X)
        else: ok = chol_ok(mu * mu * np.eye(G.shape[0]) - G)
        if ok: break
        mu *= 1.01; CST['n_raise'] += 1
    else: CST['n_frob'] += 1; return fro, est
    CST['max_mu_over_est'] = max(CST['max_mu_over_est'], mu / est if est > 0 else 1.0); return min(fro, mu), est
def blk(X): return dict(PP=cert(X[:r, :r]), PQ=cert(X[:r, r:]), QQ=cert(X[r:, r:]))
def ldF(D_, nm): X = ld(f'{D_}/{nm}.bin'); return 0.5 * (X + X.T)
maj = {}
for fk, FD in FDS.items():
    RA = {}
    for k in range(1, KMAX + 1):
        A_ = E.T @ ldF(FD, f'A{k}') @ E; B_ = E.T @ ldF(FD, f'B{k}') @ E; c_, s_ = math.cos(2 * k * DC), math.sin(2 * k * DC)
        Ar = c_ * A_ + s_ * B_; Br = -s_ * A_ + c_ * B_; del A_, B_; Ar = 0.5 * (Ar + Ar.T); Br = 0.5 * (Br + Br.T)
        RA[k] = (blk(Ar), blk(Br)); del Ar, Br; gc.collect()
    mj = {}
    for b in ('PP', 'PQ', 'QQ'):
        for idx, nm in ((0, 'cert'), (1, 'lanczos_est')):
            mj[f'{b}|{nm}'] = sum((2 * k) ** 2 * min(math.hypot(RA[k][0][b][idx], RA[k][1][b][idx]), RA[k][0][b][idx] + RA[k][1][b][idx] * math.sin(min(2 * k * H, PI / 2))) for k in RA)
    maj[fk] = mj; print('maj', fk, json.dumps(mj), time.time() - t00, mem(), flush=True)
out['psi_majorant'] = maj; out['cholesky_stats'] = CST
MP = {b: max(maj[fk][f'{b}|cert'] for fk in maj) for b in ('PP', 'PQ', 'QQ')}; out['psi_majorant_used'] = MP
st = {}
if MODE == 'cell':
    SD = {'d00|t1=0 (psi-indep)': (f'{S0}/G_00.bin', f'{S1}/G_20.bin', f'{S0}/G_10.bin')}
    for j in (JA, JB):
        SD[f'd00|t1=s,j={j}'] = (gt('01', j), gt('21', j), gt('11', j)); SD[f'd11|t0=0,j={j}'] = (f'{S0}/G_00.bin', gt('02', j), gt('01', j))
    for j in (JA, JB): SD[f'd11|t0=s,j={j}'] = (f'{S0}/G_10.bin', gt('12', j), gt('11', j))
    SD['A116ref|d11 t0=s j=0'] = (f'{S0}/G_10.bin', f'{S1}/G_12.bin', f'{S0}/G_11.bin')
    for nm, (pa, pb, pc) in SD.items():
        X = (ld(pa) + ld(pb) - 2 * ld(pc)) / s0 ** 2; X = E.T @ (0.5 * (X + X.T)) @ E; X = 0.5 * (X + X.T)
        bb = blk(X); st[nm] = {b: bb[b][0] for b in bb}; del X; gc.collect(); print(nm, st[nm], flush=True)
out['standins_t0t1_numeric'] = st
def sk(pre, b): return max([v[b] for k_, v in st.items() if k_.startswith(pre)] or [0.0])
def sur(m, Lam, e): return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
def E_(sp, s1=s0, d11pre='d11', t0w=T0W): return {b: (t0w * s0) ** 2 / 8 * sk('d00', b) + s1 * s1 / 8 * sk(d11pre, b) + sp * sp / 8 * MP[b] for b in ('PP', 'PQ', 'QQ')}
def skA116(b): return max([v[b] for k_, v in st.items() if k_.startswith('d11|t0=0') or k_.startswith('A116ref')])
res = {}
for f in FR:
    ls = [lam[f'{c}|{f}'] for c in C]
    if any(x is None for x in ls): res[str(f)] = 'P-block not > m'; continue
    m = f * mmin; Lam = m + (1 - 1e-3) * min(x - m for x in ls); e = E_(SP); lo, hi = 0.0, 4.0
    for _ in range(100):
        mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if sur(m, Lam, E_(mid)) > 0 else (lo, mid)
    eA = {b: (T0W * s0) ** 2 / 8 * sk('d00', b) + s0 * s0 / 8 * (0 * sk('d00', b) + skA116(b)) + SP * SP / 8 * MP[b] for b in ('PP', 'PQ', 'QQ')}
    res[str(f)] = dict(m=m, Lam=Lam, E=e, surplus=sur(m, Lam, e), s_psi_threshold=lo, surplus_A116_d11_model=sur(m, Lam, eA),
                       whatif_half_spsi=sur(m, Lam, E_(SP / 2)), whatif_half_s1=sur(m, Lam, E_(SP, s0 / 2)), whatif_half_both=sur(m, Lam, E_(SP / 2, s0 / 2)),
                       whatif_scale={str(k): sur(m, Lam, E_(k * SP, k * s0, t0w=k * T0W)) for k in (1.25, 1.5, 2.0)}, whatif_2t0=sur(m, Lam, E_(SP, t0w=2 * T0W)), whatif_2t1=sur(m, Lam, E_(SP, 2 * s0)), whatif_2psi=sur(m, Lam, E_(2 * SP)))
out['res'] = res; ok = {k: v for k, v in res.items() if isinstance(v, dict)}
if ok:
    best = max(ok, key=lambda k: ok[k]['surplus']); out['best'] = best; out['best_surplus'] = ok[best]['surplus']; m = ok[best]['m']; Lam = ok[best]['Lam']; Pr = E[:, :r]; ver = {}
    for c in C:
        Mx = Ac(c); Mx -= Lam * np.eye(n); Mx += (Lam - m) * (Pr @ Pr.T); ver[c] = float(np.linalg.eigvalsh(Mx)[0]); del Mx; gc.collect()
    out['lmi_verify_min_eig'] = ver; print('best', best, ok[best], ver, flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, os.environ['OUTJ']), 'w'), indent=1); print('DONE', flush=True)
