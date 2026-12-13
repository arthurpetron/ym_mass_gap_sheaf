"""A111 (a111_cell.py, env CELL = 1 | 2): 2D Bilinear Schur cell test (A110 lemma, proved) with a WIDER curvature stand-in set.
CELL = 2: C2 = [3pi/4, 3pi/4 + pi/64] x [pi/64, pi/32]: corners (0,s), (s,s) from A110 (/tmp/ym35/a110), (0,2s), (s,2s) new (/tmp/ym35/a111, warm-started from below).
CELL = 1: C1 = [3pi/4, 3pi/4 + pi/64] x [0, pi/64] (A110 corners) re-evaluated with the wider stand-in set (curvature cross-check).
Common P = span{w < Lc} of the 4-corner average; exact Schur-complement Lambda_ab; LMI A_ab - m P - Lambda Q >= 0 re-verified by full eigvalsh (rigorous* float64).
Curvature stand-ins (NUMERIC), blocks in the cell's common P, E_B = (s^2/8)(max_st ||(d00)_B|| + max_st ||(d11)_B||):
 d00: E0 central FD h = 0.02 (A109); (s, 0) second difference of G(0,0), G(s,0), G(2s,0) (step s).
 d11: E0 central FD h = 0.02 (A109); (0, s) from G(0,0), G(0,s), G(0,2s); (s, s) from G(s,0), G(s,s), G(s,2s) (step s).
(t0 offsets from 3pi/4; step-s differences average d^2 over [x - s, x + s] with a triangular weight.)  psi = pi/2 only.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); S0 = '/tmp/ym35/a110'; S1 = '/tmp/ym35/a111'; S9 = '/tmp/ym35/a109'; n = 2744; s = math.pi / 64; h = 0.02; t00 = time.time(); CELL = int(os.environ['CELL'])
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def nrm(M):
    if M.shape[0] == M.shape[1]: return float(abs(ssl.eigsh(M, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    return float(ssl.svds(M, k=1, tol=1e-10, return_singular_vectors=False)[0])
GP = {'00': f'{S0}/G_00.bin', '10': f'{S0}/G_10.bin', '01': f'{S0}/G_01.bin', '11': f'{S0}/G_11.bin', '02': f'{S1}/G_02.bin', '12': f'{S1}/G_12.bin', '20': f'{S1}/G_20.bin'}
LP = {'00': (f'{S0}/n00/L.bin', 'a110_node_00.json'), '10': (f'{S0}/n10/L.bin', 'a110_node_10.json'), '01': (f'{S0}/n01/L.bin', 'a110_node_01.json'), '11': (f'{S0}/n11/L.bin', 'a110_node_11.json'),
      '02': (f'{S1}/n02/L.bin', 'a111_node_02.json'), '12': (f'{S1}/n12/L.bin', 'a111_node_12.json')}
C = ['00', '10', '01', '11'] if CELL == 1 else ['01', '11', '02', '12']
out = dict(CELL=CELL, corners=C, s=s, cell=[[3 * math.pi / 4, 3 * math.pi / 4 + s], [0, s] if CELL == 1 else [s, 2 * s]])
def Ac(c): L = ld(LP[c][0]); A = ld(GP[c]) + 0.5 * (L + L.T); del L; return A
lm = {c: json.load(open(os.path.join(HERE, LP[c][1])))['recheck']['lmin_full'] for c in C}; out['corner_lmin'] = lm; mmin = min(lm.values()); print('corner lmin', lm, flush=True)
Ab = np.zeros((n, n))
for c in C: Ab += 0.25 * Ac(c); gc.collect()
w, E = sl.eigh(Ab, check_finite=False); del Ab; gc.collect(); out['Abar_low3'] = [float(x) for x in w[:3]]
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
out['Lambda_ab'] = lam; print('Lambda done', time.time() - t00, mem(), flush=True)
ST = {'d00@E0(h=0.02)': ('d00', S9 + '/G_xp.bin', S9 + '/G_c.bin', S9 + '/G_xm.bin', h), 'd00@(s,0)(step s)': ('d00', GP['00'], GP['10'], GP['20'], s),
      'd11@E0(h=0.02)': ('d11', S9 + '/G_yp.bin', S9 + '/G_c.bin', S9 + '/G_ym.bin', h), 'd11@(0,s)(step s)': ('d11', GP['00'], GP['01'], GP['02'], s), 'd11@(s,s)(step s)': ('d11', GP['10'], GP['11'], GP['12'], s)}
st = {}
for nm, (d, pa, pc, pb, hh) in ST.items():
    H = (ld(pa) + ld(pb) - 2 * ld(pc)) / hh ** 2; H = E.T @ (0.5 * (H + H.T)) @ E; gc.collect(); st[nm] = {}
    for lc in LCS:
        r = R[str(lc)]; st[nm][str(lc)] = dict(PP=nrm(H[:r, :r]), PQ=nrm(H[:r, r:]), QQ=nrm(H[r:, r:]), full=nrm(H))
    del H; gc.collect(); print(nm, json.dumps(st[nm]), flush=True)
out['standins'] = st
def sur(m, Lam, e): return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
def bis(fn, lo=1e-6, hi=2.0):
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if fn(mid): lo = mid
        else: hi = mid
    return lo
res = {}
for lc in LCS:
    K = ('PP', 'PQ', 'QQ', 'full')
    sb_e0 = {k: st['d00@E0(h=0.02)'][str(lc)][k] + st['d11@E0(h=0.02)'][str(lc)][k] for k in K}
    sb_mx = {k: max(st[x][str(lc)][k] for x in st if x.startswith('d00')) + max(st[x][str(lc)][k] for x in st if x.startswith('d11')) for k in K}
    for f in FR:
        ls = [lam[f'{c}|{lc}|{f}'] for c in C]
        if any(x is None for x in ls): res[f'{lc}|{f}'] = 'P-block not > m at some corner'; continue
        m = f * mmin; Lam = m + (1 - 1e-3) * min(x - m for x in ls); row = dict(m=m, Lam=Lam)
        for tag, sb in (('E0only', sb_e0), ('max_standins', sb_mx)):
            e = {k: s * s / 8 * v for k, v in sb.items()}
            row[tag] = dict(E=e, surplus=sur(m, Lam, e), weyl_surplus=m - e['full'], s_Schur=bis(lambda t: sur(m, Lam, {k: t * t / 8 * v for k, v in sb.items()}) > 0), m_needed=e['PP'] + e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else None)
        res[f'{lc}|{f}'] = row
out['cell_res'] = res; print(json.dumps(res)[:2500], flush=True)
ok = {k: v for k, v in res.items() if isinstance(v, dict)}
if ok:
    best = max(ok, key=lambda k: ok[k]['max_standins']['surplus']); out['best'] = best; lc, f = best.split('|'); r = R[lc]; m = ok[best]['m']; Lam = ok[best]['Lam']; Pr = E[:, :r]; ver = {}
    for c in C:
        M = Ac(c); M -= Lam * np.eye(n); M += (Lam - m) * (Pr @ Pr.T); ver[c] = float(np.linalg.eigvalsh(M)[0]); del M; gc.collect()
    out['lmi_verify_min_eig'] = ver; print('verify', best, ver, flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, f'a111_cell{CELL}.json'), 'w'), indent=1); print('DONE', flush=True)
