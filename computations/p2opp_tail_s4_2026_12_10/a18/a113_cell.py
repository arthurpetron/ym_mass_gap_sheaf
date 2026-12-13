"""A113 (a113_cell.py, env MODE = cell | chordp | chordm): Schur cell tests in the GAUGE-TRANSPORTED frame with a rigorous* (float64) Fourier psi-curvature majorant.
MODE = cell: FIRST 3D (t0, t1, psi) cell B1 = [3pi/4, 3pi/4 + pi/64] x [0, pi/64] x [pi/2, pi/2 + pi/16] (A112 Trilinear Schur-Decoupled Chord Lemma, gauge-transported corollary).
  8 corners, 6 distinct: t1 = 0 corners are psi-independent in the transported frame (Thm J; checked in a113_prep.json), so (t0, 0, pi/2 + pi/16) reuses G(t0, 0, pi/2) and its witness.
MODE = chordp / chordm: A112 1D psi-chords [pi/2, pi/2 + pi/16] / [pi/2 - pi/16, pi/2] at (3pi/4, pi/64), re-evaluated with the rigorous psi-curvature.
Common P = span{w < Lc} of the weighted corner average; exact Schur-complement Lambda per corner; LMI A_c - m P - Lambda Q >= 0 re-verified by full eigvalsh (rigorous* float64).
psi-curvature (rigorous* float64 on the fibre (3pi/4, pi/64), modulo Lanczos norm convergence): Gt(pi/2 + d) = A_0 + sum_{k<=8} (A_k cos 2kd + B_k sin 2kd) (a113_prep.json; alias tail checked),
  so d_psi^2 Gt = -sum (2k)^2 (A_k cos 2kd + B_k sin 2kd), and with ||C cos x + S sin x|| <= ||C|| |cos x| + ||S|| |sin x| <= sqrt(||C||^2 + ||S||^2) (applied blockwise; proved):
  global  M_B <= sum (2k)^2 hypot(||(A_k)_B||, ||(B_k)_B||);
  local on [dc - h, dc + h]: rotate A'_k = A_k cos 2k dc + B_k sin 2k dc, B'_k = -A_k sin 2k dc + B_k cos 2k dc: M_B <= sum (2k)^2 min(hypot, ||A'_B|| + ||B'_B|| sin(min(2kh, pi/2)));
  Taylor: M_B <= ||(d^2 Gt(dc))_B|| + h sum (2k)^3 hypot(||(A_k)_B||, ||(B_k)_B||).   Use the min of the three.
t0/t1 curvature (cell only): NUMERIC second-difference stand-ins (step pi/64) in the transported frame, blocks in the cell's P.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; PI = math.pi; t00 = time.time(); s = PI / 64; SPSI = PI / 16
S = '/tmp/ym35/a113'; S0 = '/tmp/ym35/a110'; S1 = '/tmp/ym35/a111'; S2 = '/tmp/ym35/a112'; FD = f'{S}/F01'; KMAX = 8; MODE = os.environ['MODE']
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def nrm(M):
    if M.shape[0] == M.shape[1]: return float(abs(ssl.eigsh(M, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    return float(ssl.svds(M, k=1, tol=1e-10, return_singular_vectors=False)[0])
p16 = f'{PI / 16:+.6f}'; m16 = f'{-PI / 16:+.6f}'
if MODE == 'cell':
    C = {'000': (f'{S0}/G_00.bin', f'{S0}/n00/L.bin', 2.0), '100': (f'{S0}/G_10.bin', f'{S0}/n10/L.bin', 2.0),
         '010': (f'{S0}/G_01.bin', f'{S0}/n01/L.bin', 1.0), '011': (f'{S2}/Gt01_{p16}.bin', f'{S2}/np/L.bin', 1.0),
         '110': (f'{S0}/G_11.bin', f'{S0}/n11/L.bin', 1.0), '111': (f'{S}/Gt11_{p16}.bin', f'{S}/n11p/L.bin', 1.0)}
    DC = PI / 32
elif MODE == 'chordp':
    C = {'0': (f'{S0}/G_01.bin', f'{S0}/n01/L.bin', 1.0), 'e': (f'{S2}/Gt01_{p16}.bin', f'{S2}/np/L.bin', 1.0)}; DC = PI / 32
else:
    C = {'0': (f'{S0}/G_01.bin', f'{S0}/n01/L.bin', 1.0), 'e': (f'{S2}/Gt01_{m16}.bin', f'{S2}/nm/L.bin', 1.0)}; DC = -PI / 32
H = PI / 32; out = dict(MODE=MODE, corners={k: v[:2] for k, v in C.items()}, psi_interval_offset=[DC - H, DC + H])
def Ac(c): L = ld(C[c][1]); A = ld(C[c][0]) + 0.5 * (L + L.T); del L; return A
lm = {}
for c in C:
    A = Ac(c); lm[c] = float(sl.eigh(A, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0]); del A; gc.collect()
out['corner_lmin'] = lm; mmin = min(lm.values()); print('corner lmin', lm, time.time() - t00, flush=True)
Ab = np.zeros((n, n)); wt = sum(v[2] for v in C.values())
for c in C: Ab += (C[c][2] / wt) * Ac(c); gc.collect()
w, E = sl.eigh(Ab, check_finite=False); del Ab; gc.collect()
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
out['Lambda'] = lam; print('Lambda done', time.time() - t00, mem(), flush=True)
def bl(H_):
    o = {'full': nrm(H_)}
    for lc in LCS:
        r = R[str(lc)]; o[str(lc)] = dict(PP=nrm(H_[:r, :r]), PQ=nrm(H_[:r, r:]), QQ=nrm(H_[r:, r:]))
    return o
def keys():
    for lc in LCS:
        for b in ('PP', 'PQ', 'QQ'): yield (str(lc), b)
def get(o, key): return o['full'] if key == 'full' else o[key[0]][key[1]]
# --- psi Fourier block norms in E-basis
def ldF(nm): X = ld(f'{FD}/{nm}.bin'); return 0.5 * (X + X.T)
TA = {}
for k in range(1, KMAX + 1):
    for ab in 'AB':
        X = E.T @ ldF(f'{ab}{k}') @ E; X = 0.5 * (X + X.T); X.tofile(f'{S}/T_{MODE}_{ab}{k}.bin'); TA[f'{ab}{k}'] = bl(X); del X; gc.collect()
print('fourier blocks done', time.time() - t00, mem(), flush=True)
rot = {}; D2c = np.zeros((n, n))
for k in range(1, KMAX + 1):
    A_ = ld(f'{S}/T_{MODE}_A{k}.bin'); B_ = ld(f'{S}/T_{MODE}_B{k}.bin'); c_, s_ = math.cos(2 * k * DC), math.sin(2 * k * DC)
    D2c -= (2 * k) ** 2 * (c_ * A_ + s_ * B_)
    rot[f'A{k}'] = bl(c_ * A_ + s_ * B_); rot[f'B{k}'] = bl(-s_ * A_ + c_ * B_); del A_, B_; gc.collect()
    os.remove(f'{S}/T_{MODE}_A{k}.bin'); os.remove(f'{S}/T_{MODE}_B{k}.bin')
d2c = bl(D2c); del D2c; gc.collect()
maj = {}
for key in ['full'] + list(keys()):
    a = {k: get(TA[f'A{k}'], key) for k in range(1, KMAX + 1)}; b = {k: get(TA[f'B{k}'], key) for k in range(1, KMAX + 1)}
    g_cs = sum((2 * k) ** 2 * math.hypot(a[k], b[k]) for k in a); g_tri = sum((2 * k) ** 2 * (a[k] + b[k]) for k in a)
    ar = {k: get(rot[f'A{k}'], key) for k in a}; br = {k: get(rot[f'B{k}'], key) for k in a}
    l_rot = sum((2 * k) ** 2 * min(math.hypot(ar[k], br[k]), ar[k] + br[k] * math.sin(min(2 * k * H, PI / 2))) for k in a)
    l_tay = get(d2c, key) + H * sum((2 * k) ** 3 * math.hypot(a[k], b[k]) for k in a)
    maj['|'.join(key) if key != 'full' else 'full'] = dict(global_CS=g_cs, global_triangle=g_tri, local_rot=l_rot, local_taylor=l_tay, d2_at_center=get(d2c, key), use=min(g_cs, l_rot, l_tay))
out['psi_curv_majorant'] = maj; out['fourier_block_norms'] = TA; print('psi maj', json.dumps({k: v['use'] for k, v in maj.items()}), flush=True)
# --- t0 / t1 stand-ins (cell only, numeric)
st = {}
if MODE == 'cell':
    P = lambda x: x
    SD = {'d00|t1=0 (psi-indep)': (f'{S0}/G_00.bin', f'{S1}/G_20.bin', f'{S0}/G_10.bin'),
          'd00|t1=s,psi=pi/2': (f'{S0}/G_01.bin', f'{S}/G21.bin', f'{S0}/G_11.bin'),
          'd00|t1=s,psi=pi/2+pi/16': (f'{S2}/Gt01_{p16}.bin', f'{S}/Gt21_{p16}.bin', f'{S}/Gt11_{p16}.bin'),
          'd11|t0=0,psi=pi/2': (f'{S0}/G_00.bin', f'{S1}/G_02.bin', f'{S0}/G_01.bin'),
          'd11|t0=0,psi=pi/2+pi/16': (f'{S0}/G_00.bin', f'{S}/Gt02_{p16}.bin', f'{S2}/Gt01_{p16}.bin'),
          'd11|t0=s,psi=pi/2': (f'{S0}/G_10.bin', f'{S1}/G_12.bin', f'{S0}/G_11.bin')}
    for nm, (pa, pb, pc) in SD.items():
        X = (ld(pa) + ld(pb) - 2 * ld(pc)) / s ** 2; X = E.T @ (0.5 * (X + X.T)) @ E; st[nm] = bl(X); del X; gc.collect(); print(nm, json.dumps(st[nm]), flush=True)
out['standins_t0t1'] = st
def sur(m, Lam, e): return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
res = {}
for lc in LCS:
    sk = lambda pre, b: max([get(v, (str(lc), b)) if b != 'full' else v['full'] for k_, v in st.items() if k_.startswith(pre)] or [0.0])
    for psifac in (1.0, 2.0):
        for f in FR:
            ls = [lam[f'{c}|{lc}|{f}'] for c in C]
            if any(x is None for x in ls): res[f'{lc}|{f}|x{psifac}'] = 'P-block not > m'; continue
            m = f * mmin; Lam = m + (1 - 1e-3) * min(x - m for x in ls)
            def E_(sp):
                e = {}
                for b in ('PP', 'PQ', 'QQ', 'full'):
                    mp = maj['full']['use'] if b == 'full' else maj[f'{lc}|{b}']['use']
                    e[b] = s * s / 8 * (sk('d00', b) + sk('d11', b)) + sp * sp / 8 * psifac * mp
                return e
            e = E_(SPSI); e32 = E_(PI / 32); lo, hi = 0.0, 2.0
            for _ in range(100):
                mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if sur(m, Lam, E_(mid)) > 0 else (lo, mid)
            res[f'{lc}|{f}|x{psifac}'] = dict(m=m, Lam=Lam, E=e, surplus=sur(m, Lam, e), weyl_surplus=m - e['full'], surplus_spsi_pi32=sur(m, Lam, e32), weyl_surplus_spsi_pi32=m - e32['full'], s_psi_threshold=lo)
out['res'] = res; print(json.dumps(res)[:3000], flush=True)
ok = {k: v for k, v in res.items() if isinstance(v, dict) and k.endswith('x1.0')}
if ok:
    best = max(ok, key=lambda k: ok[k]['surplus']); out['best'] = best; lc = best.split('|')[0]; r = R[lc]; m = ok[best]['m']; Lam = ok[best]['Lam']; Pr = E[:, :r]; ver = {}
    for c in C:
        M = Ac(c); M -= Lam * np.eye(n); M += (Lam - m) * (Pr @ Pr.T); ver[c] = float(np.linalg.eigvalsh(M)[0]); del M; gc.collect()
    out['lmi_verify_min_eig'] = ver; print('verify', best, ver, flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, f'a113_{MODE}.json'), 'w'), indent=1); print('DONE', flush=True)
