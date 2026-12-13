"""A112 (a112_chord.py, env SP = psi step label e.g. 'pi/32', SIGN = '+' | '-'): first live 1D psi-chord at (3pi/4, pi/64) in the GAUGE-TRANSPORTED frame (A112 sec. 1 lemma, s0 = s1 = 0).
Interval [pi/2, pi/2 + s] (SIGN +) or [pi/2 - s, pi/2] (SIGN -).  Corners: Gt(pi/2) = G_01 (A110) with L01 (/tmp/ym35/a110/n01/L.bin) and Gt(pi/2 +- s) (/tmp/ym35/a112/Gt01_*.bin) with the
A112 ascent witness L~ (/tmp/ym35/a112/np<SIGN>/L.bin).  Common P = span{w < Lc} of the 2-corner average; exact Schur-complement Lambda per corner; LMI A_j - m P - Lambda Q >= 0 re-verified
by full eigvalsh (rigorous* float64).  Curvature stand-ins (NUMERIC): FD d_psi^2 Gt with step s at pi/2 (pi/2 +- s, pi/2) and, if saved, at the far end pi/2 +- s (pi/2, pi/2 +- s, pi/2 +- 2s);
plus step pi/64 at pi/2.  E_B = (s^2/8) max_standins ||(d2)_B||.  Untransported comparison: the same with G'(psi) curvature is in a112_psi.json.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); S = '/tmp/ym35/a112'; n = 2744; PI = math.pi; t00 = time.time()
SPs = {'pi/16': PI / 16, 'pi/32': PI / 32, 'pi/64': PI / 64}; SP = os.environ['SP']; s = SPs[SP]; sg = 1.0 if os.environ['SIGN'] == '+' else -1.0
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def nrm(M):
    if M.shape[0] == M.shape[1]: return float(abs(ssl.eigsh(M, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    return float(ssl.svds(M, k=1, tol=1e-10, return_singular_vectors=False)[0])
def gt(dl): return '/tmp/ym35/a110/G_01.bin' if abs(dl) < 1e-14 else f'{S}/Gt01_{dl:+.6f}.bin'
tagn = 'p' if sg > 0 else 'm'
C = {'0': (gt(0.0), '/tmp/ym35/a110/n01/L.bin', ('a110_node_01.json',)), 'e': (gt(sg * s), f'{S}/n{tagn}/L.bin', (f'a112_node_{tagn}.json',))}
out = dict(SP=SP, SIGN=os.environ['SIGN'], interval=sorted([PI / 2, PI / 2 + sg * s]), point=[3 * PI / 4, PI / 64], frame='gauge-transported Gt')
def Ac(c): L = ld(C[c][1]); A = ld(C[c][0]) + 0.5 * (L + L.T); del L; return A
lm = {c: json.load(open(os.path.join(HERE, C[c][2][0])))['recheck']['lmin_full'] for c in C}; out['corner_lmin'] = lm; mmin = min(lm.values()); print('corner lmin', lm, flush=True)
if mmin <= 0: out['verdict'] = 'endpoint witness not positive'; json.dump(out, open(os.path.join(HERE, f'a112_chord_{tagn}.json'), 'w'), indent=1); raise SystemExit
Ab = 0.5 * (Ac('0') + Ac('e')); w, E = sl.eigh(Ab, check_finite=False); del Ab; gc.collect()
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
out['Lambda'] = lam
ST = {f'd2@pi/2 step {SP}': (gt(s), gt(0.0), gt(-s), s), 'd2@pi/2 step pi/64': (gt(PI / 64), gt(0.0), gt(-PI / 64), PI / 64)}
if os.path.exists(gt(2 * sg * s)): ST[f'd2@far end step {SP}'] = (gt(0.0), gt(sg * s), gt(2 * sg * s), s)
st = {}
for nm, (pa, pc, pb, hh) in ST.items():
    if not all(os.path.exists(x) for x in (pa, pc, pb)): continue
    H = (ld(pa) + ld(pb) - 2 * ld(pc)) / hh ** 2; H = E.T @ (0.5 * (H + H.T)) @ E; gc.collect(); st[nm] = {}
    for lc in LCS:
        r = R[str(lc)]; st[nm][str(lc)] = dict(PP=nrm(H[:r, :r]), PQ=nrm(H[:r, r:]), QQ=nrm(H[r:, r:]), full=nrm(H))
    del H; gc.collect(); print(nm, json.dumps(st[nm]), flush=True)
out['standins'] = st
def sur(m, Lam, e): return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
res = {}
for lc in LCS:
    sb = {k: max(st[x][str(lc)][k] for x in st) for k in ('PP', 'PQ', 'QQ', 'full')}
    for f in FR:
        ls = [lam[f'{c}|{lc}|{f}'] for c in C]
        if any(x is None for x in ls): res[f'{lc}|{f}'] = 'P-block not > m'; continue
        m = f * mmin; Lam = m + (1 - 1e-3) * min(x - m for x in ls); e = {k: s * s / 8 * v for k, v in sb.items()}
        lo, hi = 1e-6, 2.0
        for _ in range(100):
            mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if sur(m, Lam, {k: mid * mid / 8 * v for k, v in sb.items()}) > 0 else (lo, mid)
        res[f'{lc}|{f}'] = dict(m=m, Lam=Lam, E=e, surplus=sur(m, Lam, e), weyl_surplus=m - e['full'], s_Schur=lo, s_Weyl=math.sqrt(8 * m / sb['full']))
out['res'] = res; print(json.dumps(res)[:2000], flush=True)
ok = {k: v for k, v in res.items() if isinstance(v, dict)}
if ok:
    best = max(ok, key=lambda k: ok[k]['surplus']); out['best'] = best; lc, f = best.split('|'); r = R[lc]; m = ok[best]['m']; Lam = ok[best]['Lam']; Pr = E[:, :r]; ver = {}
    for c in C:
        M = Ac(c); M -= Lam * np.eye(n); M += (Lam - m) * (Pr @ Pr.T); ver[c] = float(np.linalg.eigvalsh(M)[0]); del M; gc.collect()
    out['lmi_verify_min_eig'] = ver; print('verify', best, ver, flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, f'a112_chord_{tagn}.json'), 'w'), indent=1); print('DONE', flush=True)
