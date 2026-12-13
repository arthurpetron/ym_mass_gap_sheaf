"""A109 (a109_schur.py): 2D Schur-decoupled Hessian blocks at E0 = (3pi/4, 0) (S = 2, c0 = 0.715, psi = pi/2, K-real n = 2744 FULL G' model of mkG40, no block truncation).
Inputs (scratch /tmp/ym35/a109, NOT committed): G_c = G'(E0) rebuilt (texb22 -> build25 -> mkG40), witness L = a109_node.py ascent (/tmp/ym35/a109/node/L.bin),
G' at the stencil points E0 + (+-h, 0), (0, +-h), (h, h), h = 0.02, and at (3pi/4, pi/32), (3pi/4, pi/16).
(1) A = G_c + L, full eigh -> lmin (rigorous* float64), P = span{w < Lc}, Q = I - P.  Single node: A >= m P + Lambda Q holds EXACTLY with Lambda = w_r (first Q eigenvalue).
(2) FD Hessians H0 = d00, H1 = d11 (central, O(h^2)), H01 = (G(h,h) - G(h,0) - G(0,h) + G)/h^2 (forward, O(h)); NUMERIC stand-ins for G''(E0).
    Block norms ||P H P||, ||P H Q||, ||Q H Q||, ||H|| (eigsh / svds, k = 1).  Directional H(th) = c^2 H0 + 2cs H01 + s^2 H1, th = 0, 4, ..., 176 deg.
(3) 1D cross-check vs A44 (cell pi/16, c8 = h^2/8 along t0): shrink = E_Weyl / E_Schur.  2D cell side s (chord convention of A108, E_XY = (s^2/4) max_th ||X H(th) Y||, L3 ignored):
    Weyl s_W: (s^2/4) max_th ||H(th)|| = m;  Schur s_S: m = E_PP + E_PQ^2 / (Lambda - m - E_QQ).  The 2D Schur chord lemma is CONJECTURAL (only the 1D theorem is proved, A43).
(4) Transfer off t1 = 0: lmin(G'(3pi/4, t1) + L_E0) (full eigvalsh, psi = pi/2 only) at t1 = -h, h, pi/32, pi/16.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, sys, json, time, resource, gc
HERE = os.path.dirname(os.path.abspath(__file__)); S = '/tmp/ym35/a109'; n = 2744; h = 0.02; t00 = time.time(); out = dict(model='full K-real G\'(psi=pi/2), n=2744, S=2, c0=0.715', h=h)
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def nrm(M):
    if min(M.shape) < 40: return float(np.linalg.norm(M, 2))
    if M.shape[0] == M.shape[1]: return float(abs(ssl.eigsh(M, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    return float(ssl.svds(M, k=1, tol=1e-10, return_singular_vectors=False)[0])
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
Gc = ld(f'{S}/G_c.bin'); L = ld(f'{S}/node/L.bin'); L = 0.5 * (L + L.T); A = Gc + L; del L
w, E = sl.eigh(A, check_finite=False); del A; gc.collect(); lmin = float(w[0]); out['lmin_E0'] = lmin; out['low6'] = [float(x) for x in w[:6]]; out['ref_A41'] = 2.4671821186960608e-06
print('lmin', lmin, 'mem', mem(), flush=True)
def rot(H): return E.T @ (H @ E)
H0 = (ld(f'{S}/G_xp.bin') + ld(f'{S}/G_xm.bin') - 2 * Gc) / h ** 2; H0 = rot(0.5 * (H0 + H0.T)); gc.collect()
Gyp = ld(f'{S}/G_yp.bin'); Gym = ld(f'{S}/G_ym.bin'); out['t1_parity_fro_rel'] = float(np.linalg.norm(Gyp - Gym) / np.linalg.norm(Gyp - Gc)); g1 = (Gyp - Gym) / (2 * h); out['g1_op'] = float(np.max(np.abs(np.linalg.eigvalsh(g1)))); del g1
H1 = (Gyp + Gym - 2 * Gc) / h ** 2; del Gym; H1 = rot(0.5 * (H1 + H1.T)); gc.collect()
H01 = (ld(f'{S}/G_dp.bin') - ld(f'{S}/G_xp.bin') - Gyp + Gc) / h ** 2; del Gyp; H01 = rot(0.5 * (H01 + H01.T)); gc.collect(); print('rot done', time.time() - t00, 'mem', mem(), flush=True)
HS = dict(d00=H0, d11=H1, d01=H01); LCS = [5e-5, 2e-4, 1e-3]; blk = {}
for lc in LCS:
    r = int(np.sum(w < lc)); row = dict(rank=r, Lam=float(w[r]))
    for k, H in HS.items(): row[k] = dict(PP=nrm(H[:r, :r]), PQ=nrm(H[:r, r:]), QQ=nrm(H[r:, r:]), full=nrm(H))
    blk[str(lc)] = row; print(lc, json.dumps(row), flush=True)
out['blocks'] = blk
def surplus(m, Lam, ePP, ePQ, eQQ): return m - ePP - ePQ ** 2 / (Lam - m - eQQ) if Lam - m - eQQ > 0 else -1.0
FR = [0.9, 0.95, 0.98]
# 1D cross-check along t0 (cell pi/16, c8)
c8 = (np.pi / 16) ** 2 / 8; x1 = {}
for lc in LCS:
    b = blk[str(lc)]; d = b['d00']
    for f in FR:
        m = f * lmin; eS = c8 * d['PP'] + (c8 * d['PQ']) ** 2 / max(b['Lam'] - m - c8 * d['QQ'], 1e-300) if b['Lam'] - m - c8 * d['QQ'] > 0 else float('inf')
        x1[f'{lc}|{f}'] = dict(m=m, E_Weyl=c8 * d['full'], E_Schur=eS, shrink=c8 * d['full'] / eS, surplus=m - eS)
out['x1_t0_pi16'] = x1
# directional scan
th = np.arange(0, 180, 4); dirn = {}
for lc in LCS:
    r = blk[str(lc)]['rank']; rows = []
    for k in th:
        t = np.radians(k); c, s_ = np.cos(t), np.sin(t); Ht = c * c * H0 + 2 * c * s_ * H01 + s_ * s_ * H1
        rows.append([nrm(Ht[:r, :r]), nrm(Ht[:r, r:]), nrm(Ht[r:, r:]), nrm(Ht)]); del Ht
    R = np.array(rows); dirn[str(lc)] = dict(PP=R[:, 0].tolist(), PQ=R[:, 1].tolist(), QQ=R[:, 2].tolist(), full=R[:, 3].tolist(), max=R.max(0).tolist(), argmax=R.argmax(0).tolist())
    print(lc, 'max PP PQ QQ full', R.max(0), R.argmax(0), time.time() - t00, flush=True)
out['dir'] = dirn; out['theta_deg'] = th.tolist()
def bis(fn, lo=1e-6, hi=2.0):
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if fn(mid): lo = mid
        else: hi = mid
    return lo
cell = {}
for lc in LCS:
    b = blk[str(lc)]; mx = dirn[str(lc)]['max']; Lam = b['Lam']
    for f in FR:
        m = f * lmin; sW = bis(lambda s: s * s / 4 * mx[3] <= m); sS = bis(lambda s: surplus(m, Lam, s * s / 4 * mx[0], s * s / 4 * mx[1], s * s / 4 * mx[2]) > 0)
        # per-theta (direction-matched) Schur: worst over theta of the matched blocks
        D_ = dirn[str(lc)]; sSt = min(bis(lambda s, k=k: surplus(m, Lam, s * s / 4 * D_['PP'][k], s * s / 4 * D_['PQ'][k], s * s / 4 * D_['QQ'][k]) > 0) for k in range(len(th)))
        cell[f'{lc}|{f}'] = dict(m=m, Lam=Lam, s_Weyl=sW, s_Schur=sS, s_Schur_matched_theta=sSt, side_ratio=sS / sW, area_ratio=(sS / sW) ** 2, N_Weyl=2 * np.pi / sW, N_Schur=2 * np.pi / sS)
out['cell2d'] = cell; best = max(cell.items(), key=lambda kv: kv[1]['s_Schur']); out['cell2d_best'] = dict(key=best[0], **best[1]); print('best cell', best, flush=True)
del H0, H1, H01, E; gc.collect()
L = ld(f'{S}/node/L.bin'); L = 0.5 * (L + L.T); tr = {}
for nm, t1 in (('ym', -h), ('yp', h), ('q32', np.pi / 32), ('q16', np.pi / 16)):
    p = f'{S}/G_{nm}.bin'
    if not os.path.exists(p): tr[nm] = 'missing'; continue
    G = ld(p); e = sl.eigh(G + L, eigvals_only=True, subset_by_index=[0, 4], check_finite=False); del G
    tr[nm] = dict(t1=t1, lmin=float(e[0]), low5=[float(x) for x in e]); print('transfer', nm, t1, e[0], flush=True)
out['transfer'] = tr
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, 'a109_schur.json'), 'w'), indent=1); print('DONE')
