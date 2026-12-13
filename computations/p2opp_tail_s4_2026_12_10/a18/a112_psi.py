"""A112 (a112_psi.py): exact psi-structure of G'(t0, t1, psi) at (3pi/4, pi/64) (env DATA25 = fresh build25 a112_01) and, if env DATA25B is set, at (3pi/4, pi/32) (a112_02).
G'(psi) = sym(sum_k w_k(psi) C_k), w = (1, cos m psi, sin m psi; m = 1..4) (common25.coefs).  The build records the m = 5..8 aliasing (build25_a112_01.json).
(1) consistency vs A110 G_01.bin; (2) harmonic norms; (3) psi-symmetry SPECTRAL test: a conjugation G'(sigma psi) = U G'(psi) U* (U unitary) forces equal spectra,
    so max|eig(G'(sigma psi0)) - eig(G'(psi0))| > 1e-13 rules out EVERY unitary/orthogonal/signed-permutation symmetry for that sigma;
(4) exact d_psi G', d_psi^2 G' (term-by-term differentiation of the trig polynomial) at psi in {0, pi/4, pi/2, 3pi/4, pi, 3pi/2} and on the grid j pi/8, blocks in the P/Q basis of
    A01 = G_01 + L01 (A110 witness, psi = pi/2), P = span{eig(A01) < Lc}, Lc in {5e-5, 2e-4};
(5) GLOBAL majorant sup_psi ||(d_psi^2 G')_B|| <= sum_m m^2 sqrt(||(Cc_m)_B||^2 + ||(Cs_m)_B||^2)  (Cauchy-Schwarz; rigorous* float64 modulo Lanczos norm convergence);
(6) 1D psi-chord predictions at the A01 witness (m = f lmin, Lambda from the exact Schur complement of A01) for s_psi in {pi/8, pi/16, pi/32, pi/64}.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; t00 = time.time(); PI = math.pi
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def ldC(D, k): C = np.fromfile(os.path.join(D, f'C{k}.bin'), dtype=np.float64).reshape(n, n); return 0.5 * (C + C.T)
def nrm(M):
    if M.shape[0] == M.shape[1]: return float(abs(ssl.eigsh(M, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    return float(ssl.svds(M, k=1, tol=1e-10, return_singular_vectors=False)[0])
def coefs(p): return [1.0] + [math.cos(m * p) for m in range(1, 5)] + [math.sin(m * p) for m in range(1, 5)]
def d1c(p): return [0.0] + [-m * math.sin(m * p) for m in range(1, 5)] + [m * math.cos(m * p) for m in range(1, 5)]
def d2c(p): return [0.0] + [-m * m * math.cos(m * p) for m in range(1, 5)] + [-m * m * math.sin(m * p) for m in range(1, 5)]
def comb(D, w):
    F = np.zeros((n, n))
    for k in range(9):
        if w[k] != 0.0: F += w[k] * ldC(D, k); gc.collect()
    return F
def blocks(H, R):
    o = dict(full=nrm(H))
    for lc, r in R.items(): o[lc] = dict(PP=nrm(H[:r, :r]), PQ=nrm(H[:r, r:]), QQ=nrm(H[r:, r:]))
    return o
LCS = ['5e-05', '0.0002']
def analyse(D, Gpath, Lpath, tag, full=True):
    o = {}; L = ld(Lpath); L = 0.5 * (L + L.T)
    G = comb(D, coefs(PI / 2)); o['consistency_maxabs_vs_G'] = float(np.abs(G - ld(Gpath)).max())
    A = G + L; del G, L; gc.collect(); w, E = sl.eigh(A, check_finite=False); del A; gc.collect()
    lmin = float(w[0]); R = {lc: int(np.sum(w < float(lc))) for lc in LCS}; o.update(lmin_A=lmin, rank=R)
    # Schur complement Lambda at f * lmin (P-block of A is diag(w[:r]) in this basis)
    lamb = {}
    for lc, r in R.items():
        for f in (0.8, 0.9, 0.95): lamb[f'{lc}|{f}'] = float(w[r])  # A diagonal in its own eigenbasis: P/Q decoupled exactly, Lambda = w[r]
    o['Lambda_exact_eigbasis'] = lamb; o['w_low'] = [float(x) for x in w[:4]]
    o['harm_op'] = {}; Bh = {}
    for k in range(1, 9):
        C = ldC(D, k); H = E.T @ C @ E; del C; gc.collect(); Bh[k] = blocks(H, R) if full else dict(full=nrm(H)); del H; gc.collect()
        o['harm_op'][k] = Bh[k]; print(tag, 'harm', k, json.dumps(Bh[k]), flush=True)
    C = ldC(D, 0); o['C0_op'] = nrm(C); del C; gc.collect()
    def maj(key):
        if key == 'full': return sum(m * m * math.hypot(Bh[m]['full'], Bh[m + 4]['full']) for m in range(1, 5))
        lc, b = key; return sum(m * m * math.hypot(Bh[m][lc][b], Bh[m + 4][lc][b]) for m in range(1, 5))
    o['d2_global_majorant'] = dict(full=maj('full'))
    if full:
        for lc in LCS: o['d2_global_majorant'][lc] = {b: maj((lc, b)) for b in ('PP', 'PQ', 'QQ')}
    o['d1_global_majorant_full'] = sum(m * math.hypot(Bh[m]['full'], Bh[m + 4]['full']) for m in range(1, 5))
    # d1, d2 at named psi; d2 on grid j pi/8
    o['d2_at'] = {}; o['d1_at'] = {}
    pts = [0.0, PI / 4, PI / 2, 3 * PI / 4, PI, 3 * PI / 2] if full else [PI / 2]
    for p in pts:
        H = E.T @ comb(D, d2c(p)) @ E; gc.collect(); o['d2_at'][f'{p:.6f}'] = blocks(H, R) if full else dict(full=nrm(H)); del H; gc.collect()
        print(tag, 'd2', p, json.dumps(o['d2_at'][f'{p:.6f}']), flush=True)
    for p in ([PI / 2] if True else []):
        H = E.T @ comb(D, d1c(p)) @ E; gc.collect(); o['d1_at'][f'{p:.6f}'] = blocks(H, R) if full else dict(full=nrm(H)); del H; gc.collect()
    if full:
        grid = {}
        for j in range(16):
            p = j * PI / 8; H = E.T @ comb(D, d2c(p)) @ E; gc.collect(); grid[j] = blocks(H, R); del H; gc.collect()
        o['d2_grid_pi8'] = grid; print(tag, 'grid done', time.time() - t00, mem(), flush=True)
    return o, w, E, R
out = dict(point01=[3 * PI / 4, PI / 64])
D1 = os.environ['DATA25']
o1, w, E, R = analyse(D1, '/tmp/ym35/a110/G_01.bin', '/tmp/ym35/a110/n01/L.bin', '01'); out['at_01'] = o1; del E; gc.collect()
# spectral symmetry test
SIG = {'-psi': lambda p: -p, 'pi-psi': lambda p: PI - p, 'psi+pi': lambda p: p + PI, 'psi+pi/2': lambda p: p + PI / 2, 'pi/2-psi': lambda p: PI / 2 - p, '-psi+pi/2... (=pi/2-psi) dup skip': None}
sym = {}
for p0 in (0.37, 1.234):
    e0 = np.linalg.eigvalsh(comb(D1, coefs(p0))); gc.collect(); sc = float(np.abs(e0).max())
    for nm, f in SIG.items():
        if f is None: continue
        e1 = np.linalg.eigvalsh(comb(D1, coefs(f(p0)))); gc.collect()
        sym[f'{nm}@{p0}'] = dict(max_abs_spec_diff=float(np.abs(e1 - e0).max()), rel=float(np.abs(e1 - e0).max() / sc), neg_spec_diff=float(np.abs(np.sort(-e1) - e0).max()))
        print('sym', nm, p0, sym[f'{nm}@{p0}'], flush=True)
out['spectral_symmetry'] = sym
# 1D chord predictions at the A01 witness
lm = o1['lmin_A']; pred = {}
for lc in LCS:
    r = o1['rank'][lc]; Lam = o1['Lambda_exact_eigbasis'][f'{lc}|0.9']
    for f in (0.8, 0.9, 0.95):
        m = f * lm; Mj = o1['d2_global_majorant'][lc]; Mf = o1['d2_global_majorant']['full']
        def sur(s):
            e = {b: s * s / 8 * Mj[b] for b in Mj}
            return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
        lo, hi = 1e-6, 2.0
        for _ in range(100):
            mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if sur(mid) > 0 else (lo, mid)
        pred[f'{lc}|{f}'] = dict(m=m, Lam=Lam, s_Schur=lo, s_Weyl=math.sqrt(8 * m / Mf), surplus={nm: sur(sv) for nm, sv in (('pi/8', PI / 8), ('pi/16', PI / 16), ('pi/32', PI / 32), ('pi/64', PI / 64))})
out['chord_pred_global_majorant'] = pred; print('pred', json.dumps(pred), flush=True)
if os.environ.get('DATA25B'):
    o2, w2, E2, R2 = analyse(os.environ['DATA25B'], '/tmp/ym35/a111/G_02.bin', '/tmp/ym35/a111/n02/L.bin', '02'); del E2; gc.collect(); out['at_02'] = o2
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, 'a112_psi.json'), 'w'), indent=1); print('DONE', flush=True)
