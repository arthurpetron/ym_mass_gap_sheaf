"""A110 (a110_cell.py): live test of the 2D Bilinear Schur-Decoupled Chord Lemma (A110 sec. 1, proved) on the cell C = [3pi/4, 3pi/4 + s] x [0, s], s = pi/64
(full K-real G'(psi = pi/2), n = 2744, S = 2, c0 = 0.715; psi = pi/2 ONLY off t1 = 0).
Corners A_ab = G'(t_ab) + L_ab (a110_node.py witnesses; scratch /tmp/ym35/a110).  Common P = span{E_i : w_i < Lc} of Abar = (1/4) sum A_ab (full eigh).
For m = f * min_ab lmin(A_ab): exact max Lambda_ab with A_ab >= m P + Lambda Q is m + lmin(Schur complement of A_ab - m I in the E basis) (needs P-block > m);
Lambda = m + (1 - 1e-3) min_ab (Lambda_ab - m); the LMI A_ab - m P - Lambda Q >= 0 is RE-VERIFIED in the original basis by full eigvalsh (rigorous* float64).
Curvature E_B = (s^2/8)(||(d00 G')_B|| + ||(d11 G')_B||), B in {PP, PQ, QQ}, with NUMERIC stand-ins: the A109 FD Hessians at E0 (h = 0.02, /tmp/ym35/a109/G_{c,xp,xm,yp,ym}.bin) in the common P.
Surplus = m - E_PP - E_PQ^2/(Lambda - m - E_QQ).  Also s_Schur (largest s with surplus >= 0 at these (m, Lambda, blocks); conjectural model for other cells), bilinear Weyl side, corner counts on Delta_2D.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); S = '/tmp/ym35/a110'; S9 = '/tmp/ym35/a109'; n = 2744; s = math.pi / 64; h = 0.02; t00 = time.time()
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def nrm(M):
    if M.shape[0] == M.shape[1]: return float(abs(ssl.eigsh(M, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    return float(ssl.svds(M, k=1, tol=1e-10, return_singular_vectors=False)[0])
C = ['00', '10', '01', '11']; out = dict(cell=[[3 * math.pi / 4, 3 * math.pi / 4 + s], [0, s]], s=s, model="full K-real G'(psi=pi/2), n=2744")
def Ac(c): L = ld(f'{S}/n{c}/L.bin'); A = ld(f'{S}/G_{c}.bin') + 0.5 * (L + L.T); del L; return A
lm = {}
for c in C: lm[c] = json.load(open(os.path.join(HERE, f'a110_node_{c}.json')))['recheck']['lmin_full']
out['corner_lmin'] = lm; mmin = min(lm.values()); print('corner lmin', lm, flush=True)
Ab = np.zeros((n, n))
for c in C: Ab += 0.25 * Ac(c); gc.collect()
w, E = sl.eigh(Ab, check_finite=False); del Ab; gc.collect(); out['Abar_low3'] = [float(x) for x in w[:3]]
LCS = [5e-5, 2e-4, 1e-3]; FR = [0.5, 0.7, 0.8, 0.9, 0.95]; R = {str(lc): int(np.sum(w < lc)) for lc in LCS}; out['rank'] = R
lam = {}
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
    del At; gc.collect(); print('corner', c, 'done', time.time() - t00, mem(), flush=True)
out['Lambda_ab'] = lam
Gc = ld(f'{S9}/G_c.bin'); H0 = (ld(f'{S9}/G_xp.bin') + ld(f'{S9}/G_xm.bin') - 2 * Gc) / h ** 2; H0 = E.T @ (0.5 * (H0 + H0.T)) @ E; gc.collect()
H1 = (ld(f'{S9}/G_yp.bin') + ld(f'{S9}/G_ym.bin') - 2 * Gc) / h ** 2; del Gc; H1 = E.T @ (0.5 * (H1 + H1.T)) @ E; gc.collect()
blk = {}
for lc in LCS:
    r = R[str(lc)]; blk[str(lc)] = {k: dict(PP=nrm(H[:r, :r]), PQ=nrm(H[:r, r:]), QQ=nrm(H[r:, r:]), full=nrm(H)) for k, H in (('d00', H0), ('d11', H1))}
out['blocks'] = blk; del H0, H1; gc.collect(); print('blocks', json.dumps(blk), flush=True)
def sur(m, Lam, e): return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
def bis(fn, lo=1e-6, hi=2.0):
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if fn(mid): lo = mid
        else: hi = mid
    return lo
res = {}
for lc in LCS:
    b = blk[str(lc)]; sb = {k: b['d00'][k] + b['d11'][k] for k in ('PP', 'PQ', 'QQ', 'full')}
    for f in FR:
        ls = [lam[f'{c}|{lc}|{f}'] for c in C]
        if any(x is None for x in ls): res[f'{lc}|{f}'] = 'P-block not > m at some corner'; continue
        m = f * mmin; Lam = m + (1 - 1e-3) * min(x - m for x in ls); e = {k: s * s / 8 * v for k, v in sb.items()}
        sS = bis(lambda t: sur(m, Lam, {k: t * t / 8 * v for k, v in sb.items()}) > 0); sW = bis(lambda t: t * t / 8 * sb['full'] <= m)
        res[f'{lc}|{f}'] = dict(m=m, Lam=Lam, E=e, surplus=sur(m, Lam, e), weyl_surplus=m - e['full'], s_Schur=sS, s_Weyl_bilin=sW, N_Schur=2 * math.pi / sS, N_Weyl_bilin=2 * math.pi / sW)
out['cell'] = res; print(json.dumps(res)[:3000], flush=True)
ok = {k: v for k, v in res.items() if isinstance(v, dict)}; best = max(ok, key=lambda k: ok[k]['surplus']); out['best'] = best
lc, f = best.split('|'); r = R[lc]; m = ok[best]['m']; Lam = ok[best]['Lam']; Pr = E[:, :r]; ver = {}
for c in C:
    M = Ac(c); M -= Lam * np.eye(n); M += (Lam - m) * (Pr @ Pr.T); ver[c] = float(np.linalg.eigvalsh(M)[0]); del M; gc.collect()
out['lmi_verify_min_eig'] = ver; print('verify', best, ver, flush=True)
def cnt(M): return sum(M - 2 * j + 1 for j in range(0, M // 2 + 1))
out['corners_Delta2D'] = {str(M): cnt(M) for M in (64, 128, 144, 160, 192)}
sS = ok[best]['s_Schur']; Ms = 2 * math.ceil(math.pi / sS / 2); out['corners_at_s_Schur'] = dict(M=Ms, corners=cnt(Ms))
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, 'a110_cell.json'), 'w'), indent=1); print('DONE', out['corners_at_s_Schur'], flush=True)
