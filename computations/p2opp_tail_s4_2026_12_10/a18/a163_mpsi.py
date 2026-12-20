"""A163 (a163_mpsi.py): true bulk Cholesky-certified Fourier psi-majorant M_psi at bulk point PT (env; FD = Fourier dir of the transported family),
in the eigenbasis of A = G'(centre; psi=pi/2) + L_centre (ADMM witness), low block P = eig < LC = 5e-5, exactly as a162_cell.py / a162_bulkcurv.py.
Layer majorant (a162_cell formula), layer [pi/2+DA, pi/2+DB], DC centre, H = SP/2:
  M_b = sum_k (2k)^2 min(hypot(|Ar_k|_b, |Br_k|_b), |Ar_k|_b + |Br_k|_b sin(min(2kH, pi/2)))
Layers: the 5 C1 layers (0,1),(1,2),(2,4),(4,6),(8) in units pi/16, plus coarser psi layers of width pi/4: (0,4),(4,8) and full (0,8).
Then bulk macro-cell widths W (a162_bulkcurv model: surplus = m - E_PP - E_PQ^2/(Lam-m-E_QQ), E_b = W^2/8 (|D00|_b + |D11|_b) + SP^2/8 M_b)
with the FD curvature from a162_bulkcurv_{PT}.json, compared with the C2-edge stand-in.  NUMERIC stand-in model; U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; PI = math.pi; t00 = time.time(); s0 = PI / 64; KMAX = 8
PT = os.environ['PT']; FD = os.environ['FD']; S2 = '/tmp/ym35/a162'
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
G = ld(f'{S2}/G/{PT}_ppi_2.bin'); L = ld(f'{S2}/bulk_{PT}_pi_2/L.bin'); A = 0.5 * (G + G.T) + 0.5 * (L + L.T); del G, L
w, E = sl.eigh(A); del A; LC = 5e-5; r = int(np.sum(w < LC))
out = dict(PT=PT, FD=FD, lmin_A=float(w[0]), rank=r, LC=LC)
cur = json.load(open(os.path.join(HERE, f'a162_bulkcurv_{PT}.json')))
CST = dict(n_chol=0, n_raise=0, n_frob=0, max_mu_over_est=0.0)
def chol_ok(X):
    try: sl.cho_factor(X, lower=True, check_finite=False, overwrite_a=True); CST['n_chol'] += 1; return True
    except np.linalg.LinAlgError: return False
def cert(X):
    fro = float(np.linalg.norm(X)); p, q = X.shape
    if p == q:
        est = float(abs(ssl.eigsh(X, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0])); Gm = None
    else:
        est = float(ssl.svds(X, k=1, tol=1e-10, return_singular_vectors=False)[0]); Gm = X.T @ X if q <= p else X @ X.T
    mu = est * (1 + 1e-3) + 1e-300
    for _ in range(8):
        if Gm is None: ok = chol_ok(mu * np.eye(p) - X) and chol_ok(mu * np.eye(p) + X)
        else: ok = chol_ok(mu * mu * np.eye(Gm.shape[0]) - Gm)
        if ok: break
        mu *= 1.01; CST['n_raise'] += 1
    else: CST['n_frob'] += 1; return fro, est
    CST['max_mu_over_est'] = max(CST['max_mu_over_est'], mu / est if est > 0 else 1.0); return min(fro, mu), est
def blk(X): return dict(PP=cert(X[:r, :r]), PQ=cert(X[:r, r:]), QQ=cert(X[r:, r:]))
def ldF(nm): X = ld(f'{FD}/{nm}.bin'); return 0.5 * (X + X.T)
def CO(k): return (E.T @ ldF(f'A{k}') @ E, E.T @ ldF(f'B{k}') @ E)   # 1 GiB AS: rotate per layer, do not keep all coefficients
LAYERS = [(0, 1), (1, 2), (2, 4), (4, 6), (6, 8), (0, 2), (2, 6), (0, 4), (4, 8), (0, 8)]
maj = {}; coefb = None
for JA, JB in LAYERS:
    DA, DB = JA * PI / 16, JB * PI / 16; SP = DB - DA; DC = 0.5 * (DA + DB); H = 0.5 * SP; RA = {}
    for k in range(1, KMAX + 1):
        A_, B_ = CO(k); c_, s_ = math.cos(2 * k * DC), math.sin(2 * k * DC)
        Ar = c_ * A_ + s_ * B_; Br = -s_ * A_ + c_ * B_; Ar = 0.5 * (Ar + Ar.T); Br = 0.5 * (Br + Br.T)
        RA[k] = (blk(Ar), blk(Br)); del Ar, Br
    if coefb is None or (JA, JB) == (0, 1):
        pass
    mj = {}
    for b in ('PP', 'PQ', 'QQ'):
        for idx, nm in ((0, 'cert'), (1, 'lanczos_est')):
            mj[f'{b}|{nm}'] = sum((2 * k) ** 2 * min(math.hypot(RA[k][0][b][idx], RA[k][1][b][idx]), RA[k][0][b][idx] + RA[k][1][b][idx] * math.sin(min(2 * k * H, PI / 2))) for k in RA)
    mj['per_k_cert'] = {k: {b: [RA[k][0][b][0], RA[k][1][b][0]] for b in ('PP', 'PQ', 'QQ')} for k in RA}
    maj[f'{JA}{JB}'] = dict(psi_interval=[PI / 2 + DA, PI / 2 + DB], s_psi=SP, **mj)
    print('maj', JA, JB, {b: mj[f'{b}|cert'] for b in ('PP', 'PQ', 'QQ')}, round(time.time() - t00, 1), mem(), flush=True)
out['psi_majorant_layers'] = maj; out['cholesky_stats'] = CST
cb = {}
for k in range(1, KMAX + 1):
    A_, B_ = CO(k); cb[k] = dict(A=blk(0.5 * (A_ + A_.T)), B=blk(0.5 * (B_ + B_.T)))
out['coef_block_norms_cert_unrotated'] = {k: {nm: {b: v[b][0] for b in ('PP', 'PQ', 'QQ')} for nm, v in zip(('A', 'B'), (cb[k]['A'], cb[k]['B']))} for k in cb}
Mc2 = cur['Mpsi_C2edge_max']; out['Mpsi_C2edge_max'] = Mc2
m, Lam = cur['m'], cur['Lam']; D00, D11 = cur['D00'], cur['D11']
def sur(Wx, M, sp):
    e = {b: Wx * Wx / 8 * (D00[b] + D11[b]) + sp * sp / 8 * M.get(b, 0.0) for b in ('PP', 'PQ', 'QQ')}
    return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
def hmax(f, lo=0.0, hi=3.0):
    if f(lo) <= 0: return 0.0
    if f(hi) > 0: return hi
    for _ in range(80):
        mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return lo
res = {}
for key, v in maj.items():
    M = {b: v[f'{b}|cert'] for b in ('PP', 'PQ', 'QQ')}; sp = v['s_psi']
    W = hmax(lambda x: sur(x, M, sp)); W2 = hmax(lambda x: sur(x, Mc2, sp))
    res[key] = dict(s_psi=sp, M=M, W_true=W, W_true_over_s0=W / s0, W_C2standin=W2, W_C2standin_over_s0=W2 / s0,
                    **{f'surplus_true_{q}s0': sur(q * s0, M, sp) for q in (1, 2, 3, 4)},
                    **{f'surplus_C2standin_{q}s0': sur(q * s0, Mc2, sp) for q in (1, 2, 3, 4)})
out['macro'] = res
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, os.environ.get('OUTJ', f'a163_mpsi_{PT}.json')), 'w'), indent=1)
for k, v in res.items(): print(k, 'sp=%.4f' % v['s_psi'], 'M', {b: '%.3e' % x for b, x in v['M'].items()}, 'W_true/s0 %.3f W_C2/s0 %.3f' % (v['W_true_over_s0'], v['W_C2standin_over_s0']), ' '.join('s%ds0=%.3e' % (q, v[f'surplus_true_{q}s0']) for q in (1, 2, 3, 4)))
print('DONE', flush=True)
