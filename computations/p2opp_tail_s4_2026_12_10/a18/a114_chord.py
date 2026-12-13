"""A114 (a114_chord.py): 1D psi-chord [pi/2 + DA, pi/2 + DB] at (3pi/4, pi/64) in the gauge-transported frame (A112 Bilinear/Trilinear Schur-Decoupled Chord Lemma, 1D case),
generalising a113_cell.py MODE=chordp to arbitrary interval width.  Env: GA, LA, GB, LB (corner Gt and witness files), DA, DB (offsets d = psi - pi/2), FD (Fourier dir, default a113/F01), OUTJ.
Corners A_c = Gt(d_c) + sym(L_c); common P = span{w < Lc} of the corner average; exact Schur-complement Lambda per corner; LMI A_c - m P - Lambda Q >= 0 re-verified by full eigvalsh (rigorous* float64).
psi-curvature majorant on [DA, DB] from the EXACT Fourier expansion Gt(pi/2 + d) = A_0 + sum_{k<=8} (A_k cos 2kd + B_k sin 2kd) (exact: Gt has period pi and trig degree <= 16 in d
[G' degree 4, U'(d) degree <= 6 on spin <= 1 features, twice], so 32 samples have no aliasing), blockwise min(global CS, local rotated, Taylor) as a113_cell.py; block norms by Lanczos
(eigsh/svds, tol 1e-10) AND by Frobenius (an upper bound for the spectral norm: fully rigorous* without Lanczos convergence).  Surplus = m - E_PP - E_PQ^2/(Lambda - m - E_QQ), E = s^2/8 * M.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; PI = math.pi; t00 = time.time(); KMAX = 8
DA, DB = float(eval(os.environ['DA'], {'pi': PI})), float(eval(os.environ['DB'], {'pi': PI})); SP = DB - DA; DC = 0.5 * (DA + DB); H = 0.5 * SP
FD = os.environ.get('FD', '/tmp/ym35/a113/F01'); S = '/tmp/ym35/a114'; TAG = os.environ['OUTJ'].replace('.json', '')
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def nrm(M):
    if M.shape[0] == M.shape[1]: return float(abs(ssl.eigsh(M, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    return float(ssl.svds(M, k=1, tol=1e-10, return_singular_vectors=False)[0])
C = {'a': (os.environ['GA'], os.environ['LA']), 'b': (os.environ['GB'], os.environ['LB'])}
out = dict(corners=C, d_interval=[DA, DB], psi_interval=[PI / 2 + DA, PI / 2 + DB], s_psi=SP, FD=FD)
def Ac(c): L = ld(C[c][1]); A = ld(C[c][0]) + 0.5 * (L + L.T); del L; return A
lm = {}
for c in C:
    A = Ac(c); lm[c] = float(sl.eigh(A, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0]); del A; gc.collect()
out['corner_lmin'] = lm; mmin = min(lm.values()); print('corner lmin', lm, time.time() - t00, flush=True)
Ab = 0.5 * (Ac('a') + Ac('b')); w, E = sl.eigh(Ab, check_finite=False); del Ab; gc.collect()
LCS = [5e-5, 2e-4]; FR = [0.8, 0.9, 0.95]; R = {str(lc): int(np.sum(w < lc)) for lc in LCS}; out['rank'] = R; lam = {}
for c in C:
    At = E.T @ (Ac(c) @ E); gc.collect()
    for lc in LCS:
        r = R[str(lc)]
        for f in FR:
            m = f * mmin; B = At[:r, :r] - m * np.eye(r)
            try: cf = sl.cho_factor(B, lower=True, check_finite=False)
            except np.linalg.LinAlgError: lam[f'{c}|{lc}|{f}'] = None; continue
            X = sl.cho_solve(cf, At[:r, r:], check_finite=False); Sc = At[r:, r:] - m * np.eye(n - r) - At[:r, r:].T @ X; del X, cf, B
            lam[f'{c}|{lc}|{f}'] = float(m + np.linalg.eigvalsh(0.5 * (Sc + Sc.T))[0]); del Sc
    del At; gc.collect()
out['Lambda'] = lam; print('Lambda', lam, time.time() - t00, mem(), flush=True)
def bl(H_, fro=False):
    f_ = (lambda X: float(np.linalg.norm(X))) if fro else nrm; o = {'full': f_(H_)}
    for lc in LCS:
        r = R[str(lc)]; o[str(lc)] = dict(PP=f_(H_[:r, :r]), PQ=f_(H_[:r, r:]), QQ=f_(H_[r:, r:]))
    return o
def keys():
    for lc in LCS:
        for b in ('PP', 'PQ', 'QQ'): yield (str(lc), b)
def get(o, key): return o['full'] if key == 'full' else o[key[0]][key[1]]
def ldF(nm): X = ld(f'{FD}/{nm}.bin'); return 0.5 * (X + X.T)
TA = {False: {}, True: {}}; rot = {False: {}, True: {}}; D2c = np.zeros((n, n))
for k in range(1, KMAX + 1):
    A_ = E.T @ ldF(f'A{k}') @ E; A_ = 0.5 * (A_ + A_.T); B_ = E.T @ ldF(f'B{k}') @ E; B_ = 0.5 * (B_ + B_.T); c_, s_ = math.cos(2 * k * DC), math.sin(2 * k * DC)
    D2c -= (2 * k) ** 2 * (c_ * A_ + s_ * B_)
    for fro in (False, True):
        TA[fro][f'A{k}'] = bl(A_, fro); TA[fro][f'B{k}'] = bl(B_, fro); rot[fro][f'A{k}'] = bl(c_ * A_ + s_ * B_, fro); rot[fro][f'B{k}'] = bl(-s_ * A_ + c_ * B_, fro)
    del A_, B_; gc.collect()
d2c = {False: bl(D2c), True: bl(D2c, True)}; del D2c; gc.collect(); print('fourier blocks', time.time() - t00, mem(), flush=True)
maj = {False: {}, True: {}}
for fro in (False, True):
    for key in ['full'] + list(keys()):
        a = {k: get(TA[fro][f'A{k}'], key) for k in range(1, KMAX + 1)}; b = {k: get(TA[fro][f'B{k}'], key) for k in range(1, KMAX + 1)}
        g_cs = sum((2 * k) ** 2 * math.hypot(a[k], b[k]) for k in a)
        ar = {k: get(rot[fro][f'A{k}'], key) for k in a}; br = {k: get(rot[fro][f'B{k}'], key) for k in a}
        l_rot = sum((2 * k) ** 2 * min(math.hypot(ar[k], br[k]), ar[k] + br[k] * math.sin(min(2 * k * H, PI / 2))) for k in a)
        l_tay = get(d2c[fro], key) + H * sum((2 * k) ** 3 * math.hypot(a[k], b[k]) for k in a)
        maj[fro]['|'.join(key) if key != 'full' else 'full'] = dict(global_CS=g_cs, local_rot=l_rot, local_taylor=l_tay, use=min(g_cs, l_rot, l_tay))
out['psi_curv_majorant_lanczos'] = maj[False]; out['psi_curv_majorant_frobenius'] = maj[True]
print('maj', json.dumps({k: v['use'] for k, v in maj[False].items()}), flush=True)
def sur(m, Lam, e): return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
res = {}
for fro in (False, True):
    for lc in LCS:
        for f in FR:
            ls = [lam[f'{c}|{lc}|{f}'] for c in C]
            if any(x is None for x in ls): res[f'{"fro" if fro else "lan"}|{lc}|{f}'] = 'P-block not > m'; continue
            m = f * mmin; Lam = m + (1 - 1e-3) * min(x - m for x in ls)
            E_ = lambda sp: {b: sp * sp / 8 * (maj[fro]['full']['use'] if b == 'full' else maj[fro][f'{lc}|{b}']['use']) for b in ('PP', 'PQ', 'QQ', 'full')}
            e = E_(SP); lo, hi = 0.0, 4.0
            for _ in range(100):
                mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if sur(m, Lam, E_(mid)) > 0 else (lo, mid)
            res[f'{"fro" if fro else "lan"}|{lc}|{f}'] = dict(m=m, Lam=Lam, E=e, surplus=sur(m, Lam, e), weyl_surplus=m - e['full'], s_psi_threshold=lo)
out['res'] = res
ok = {k: v for k, v in res.items() if isinstance(v, dict) and k.startswith('lan')}
okf = {k: v for k, v in res.items() if isinstance(v, dict) and k.startswith('fro')}
if ok:
    best = max(ok, key=lambda k: ok[k]['surplus']); out['best'] = best; out['best_surplus'] = ok[best]['surplus']; out['best_threshold'] = ok[best]['s_psi_threshold']
    if okf: bf = max(okf, key=lambda k: okf[k]['surplus']); out['best_fro'] = bf; out['best_fro_surplus'] = okf[bf]['surplus']
    lc = best.split('|')[1]; r = R[lc]; m = ok[best]['m']; Lam = ok[best]['Lam']; Pr = E[:, :r]; ver = {}
    for c in C:
        Mx = Ac(c); Mx -= Lam * np.eye(n); Mx += (Lam - m) * (Pr @ Pr.T); ver[c] = float(np.linalg.eigvalsh(Mx)[0]); del Mx; gc.collect()
    out['lmi_verify_min_eig'] = ver; print('best', best, ok[best], ver, flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, os.environ['OUTJ']), 'w'), indent=1); print('DONE', flush=True)
