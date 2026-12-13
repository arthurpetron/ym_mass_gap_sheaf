"""A116 shared helpers (a116_lib.py): paths of the A110-A116 caches, A115 Cholesky SPD operator-norm certificate, common P/Q basis.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; PI = math.pi; t00 = time.time(); s0 = PI / 64
S0, S1, S2, S3, S4, S5, S6 = ['/tmp/ym35/a1%d' % k for k in (10, 11, 12, 13, 14, 15, 16)]
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def dstr(j): return f'{j * PI / 16:+.6f}'
def gt(tag, j):
    if j == 0: return {'01': f'{S0}/G_01.bin', '11': f'{S0}/G_11.bin', '21': f'{S3}/G21.bin', '02': f'{S1}/G_02.bin'}[tag]
    if j == 1: return f'{S2}/Gt01_{dstr(1)}.bin' if tag == '01' else f'{S3}/Gt{tag}_{dstr(1)}.bin'
    if tag == '01' and j % 2 == 0: return f'{S4}/Gt01_{dstr(j)}.bin'
    return f'{S5}/Gt{tag}_{dstr(j)}.bin'
def wit(tag, j):
    if tag == '01': return {0: f'{S0}/n01/L.bin', 1: f'{S2}/np/L.bin'}.get(j, f'{S4}/n{j}/L.bin' if j % 2 == 0 else f'{S5}/l{j}/L.bin')
    return {0: f'{S0}/n11/L.bin', 1: f'{S3}/n11p/L.bin'}.get(j, f'{S5}/m{j}/L.bin')
N10 = os.environ.get('N10', f'{S5}/n10s/L.bin')
def Acp(gp, wp): L = ld(wp); A = ld(gp) + 0.5 * (L + L.T); del L; return A
CST = dict(n_chol=0, n_raise=0, n_frob=0, max_mu_over_est=0.0)
def chol_ok(X):
    try: sl.cho_factor(X, lower=True, check_finite=False, overwrite_a=True); CST['n_chol'] += 1; return True
    except np.linalg.LinAlgError: return False
def cert(X):
    """A115 Cholesky SPD lemma: returns (min(Frobenius, certified mu), Lanczos estimate)."""
    fro = float(np.linalg.norm(X)); p, q = X.shape
    if p == q: est = float(abs(ssl.eigsh(X, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0])); G = None
    else: est = float(ssl.svds(X, k=1, tol=1e-10, return_singular_vectors=False)[0]); G = X.T @ X if q <= p else X @ X.T
    mu = est * (1 + 1e-3) + 1e-300
    for _ in range(8):
        if G is None: ok = chol_ok(mu * np.eye(p) - X) and chol_ok(mu * np.eye(p) + X)
        else: ok = chol_ok(mu * mu * np.eye(G.shape[0]) - G)
        if ok: break
        mu *= 1.01; CST['n_raise'] += 1
    else: CST['n_frob'] += 1; return fro, est
    CST['max_mu_over_est'] = max(CST['max_mu_over_est'], mu / est if est > 0 else 1.0); return min(fro, mu), est
def blk(X, r): return {b: cert(Y)[0] for b, Y in (('PP', X[:r, :r]), ('PQ', X[:r, r:]), ('QQ', X[r:, r:]))}
def proj(X, E): X = E.T @ (0.5 * (X + X.T)) @ E; return 0.5 * (X + X.T)
def basis(C, LC=5e-5):
    Ab = np.zeros((n, n)); wt = sum(v[2] for v in C.values())
    for c in C: Ab += (C[c][2] / wt) * Acp(*C[c][:2]); gc.collect()
    w, E = sl.eigh(Ab, check_finite=False); del Ab; gc.collect(); return E, int(np.sum(w < LC))
def fd(a, b, c): return (ld(a) + ld(b) - 2 * ld(c)) / s0 ** 2
def finish(out, name):
    ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cholesky_stats=CST, cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
    json.dump(out, open(os.path.join(HERE, name), 'w'), indent=1); print('DONE', flush=True)
