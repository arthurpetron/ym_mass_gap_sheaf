"""A165 (a165_macrocell.py): 3D bulk macro-cell closure around E = (pi/2, pi/4) at W = 3 s0 = 3pi/64, 16 psi-layers (sp = pi/32).
PHASE=basis: unpack 8 corner A_{c,j}.triu.bin for layer [JA, JB], verify all 8 corner lmin by full eigvalsh, compute layer eigenbasis E_P,
             exact Schur-complement Lambda and full-eigvalsh corner LMI verification (rigorous* float64).
PHASE=close: combine basis_*.json + 4-corner Cholesky-certified Fourier M_psi (mpsi_*.json) + E FD curvature (a162_bulkcurv_E.json)
             into final 3D surplus and whatif width scaling.  U(1)-false."""
import numpy as np, scipy.linalg as sl, os, json, math, time, resource, gc

HERE = os.path.dirname(os.path.abspath(__file__))
S = os.environ.get('SDIR', '/tmp/ym35/a165')
PHASE = os.environ['PHASE']
n = 2744; PI = math.pi; s0 = PI / 64.0; SP = PI / 32.0; W_BASE = 3.0 * s0
CORNERS = ['00', '10', '01', '11']
t00 = time.time()

def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def unpack_triu(p):
    v = np.fromfile(p, dtype=np.float64)
    A = np.zeros((n, n), dtype=np.float64)
    iu = np.triu_indices(n)
    A[iu] = v
    A = A + A.T - np.diag(np.diag(A))
    return A

if PHASE == 'basis':
    JA, JB = int(os.environ['JA']), int(os.environ['JB'])
    LC = float(os.environ.get('LC', '5e-5'))
    keys = [(c, j) for c in CORNERS for j in (JA, JB)]
    lm = {}
    Ab = np.zeros((n, n), dtype=np.float64)
    for c, j in keys:
        A = unpack_triu(f'{S}/A/A_{c}_{j}.triu.bin')
        lm[f'{c}|{j}'] = float(sl.eigh(A, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0])
        Ab += 0.125 * A
        del A; gc.collect()
    mmin = min(lm.values())
    w, E = sl.eigh(Ab, check_finite=False); del Ab; gc.collect()
    r = int(np.sum(w < LC))
    Ep = np.ascontiguousarray(E[:, :r], dtype=np.float64)
    os.makedirs(f'{S}/ep', exist_ok=True)
    np.save(f'{S}/ep/EP_{JA}_{JB}.npy', Ep)
    FR = [0.75, 0.8, 0.85, 0.9, 0.95]
    lam = {}
    for c, j in keys:
        A = unpack_triu(f'{S}/A/A_{c}_{j}.triu.bin')
        At = E.T @ (A @ E); del A; gc.collect()
        for f in FR:
            m = f * mmin
            B = At[:r, :r] - m * np.eye(r)
            try: cf = sl.cho_factor(B, lower=True, check_finite=False)
            except np.linalg.LinAlgError: lam[f'{c}|{j}|{f}'] = None; continue
            X = sl.cho_solve(cf, At[:r, r:], check_finite=False)
            Sc = At[r:, r:] - m * np.eye(n - r) - At[:r, r:].T @ X
            del X, cf, B
            lam[f'{c}|{j}|{f}'] = float(m + np.linalg.eigvalsh(0.5 * (Sc + Sc.T))[0])
            del Sc
        del At; gc.collect()
    del E; gc.collect()
    lmi_ver = {}
    lam_min = {}
    for f in FR:
        vals = [lam[f'{c}|{j}|{f}'] for c, j in keys]
        if all(v is not None for v in vals):
            Lm = min(vals); lam_min[str(f)] = Lm; m = f * mmin
            ver = {}
            Pr = Ep @ Ep.T
            for c, j in keys:
                Mx = unpack_triu(f'{S}/A/A_{c}_{j}.triu.bin')
                Mx -= Lm * np.eye(n); Mx += (Lm - m) * Pr
                ver[f'{c}|{j}'] = float(np.linalg.eigvalsh(Mx)[0])
                del Mx; gc.collect()
            del Pr; gc.collect()
            lmi_ver[str(f)] = ver
    out = dict(JA=JA, JB=JB, psi_interval=[PI/2 + JA*SP, PI/2 + JB*SP], s_psi=SP,
               LC=LC, rank=r, corner_lmin=lm, mmin=mmin, Lambda=lam, Lam_min=lam_min,
               lmi_verify_min_eig=lmi_ver, wall_s=time.time()-t00,
               maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024, memavail_end_MiB=mem())
    json.dump(out, open(f'{S}/meta/basis_{JA}_{JB}.json', 'w'), indent=1)
    print(f'BASIS {JA}_{JB} mmin={mmin:.4e} r={r} Lam_min={lam_min} wall={out["wall_s"]:.1f}s', flush=True)

elif PHASE == 'close':
    layers = [tuple(map(int, x.split('_'))) for x in os.environ['LAYERS'].split(',')]
    cur = json.load(open(os.path.join(HERE, 'a162_bulkcurv_E.json')))
    D00, D11 = cur['D00'], cur['D11']
    mpsi_by_c = {c: json.load(open(f'{S}/meta/mpsi_{c}.json')) for c in CORNERS}
    def eval_sur(m, Lam, M, Wx):
        e = {b: (Wx*Wx/8.0)*(D00[b] + D11[b]) + (SP*SP/8.0)*M[b] for b in ('PP', 'PQ', 'QQ')}
        den = Lam - m - e['QQ']
        if den <= 0: return dict(surplus=-1.0, e=e, denom=den)
        return dict(surplus=m - e['PP'] - e['PQ']*e['PQ']/den, e=e, denom=den)
    def wmax(m, Lam, M):
        if eval_sur(m, Lam, M, 0.0)['surplus'] <= 0: return 0.0
        lo, hi = 0.0, 10.0 * s0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if eval_sur(m, Lam, M, mid)['surplus'] > 0: lo = mid
            else: hi = mid
        return lo
    res_layers = {}
    for JA, JB in layers:
        lk = f'{JA}_{JB}'
        bs = json.load(open(f'{S}/meta/basis_{lk}.json'))
        M_per_c = {c: {b: mpsi_by_c[c]['layers'][lk][f'{b}|cert'] for b in ('PP', 'PQ', 'QQ')} for c in CORNERS}
        M_max = {b: max(M_per_c[c][b] for c in CORNERS) for b in ('PP', 'PQ', 'QQ')}
        f_res = {}
        for f_s, Lm in bs['Lam_min'].items():
            f = float(f_s); m = f * bs['mmin']
            ev = eval_sur(m, Lm, M_max, W_BASE)
            ev['m'] = m; ev['Lam'] = Lm; ev['W_max_over_s0'] = wmax(m, Lm, M_max) / s0
            ev['whatif'] = {f'{q}s0': eval_sur(m, Lm, M_max, q * s0)['surplus'] for q in (1.0, 2.0, 2.5, 3.0, 3.5, 4.0)}
            f_res[f_s] = ev
        best_f = max(f_res, key=lambda k: f_res[k]['surplus'])
        res_layers[lk] = dict(
            psi_interval=bs['psi_interval'], s_psi=SP, rank=bs['rank'],
            corner_lmin=bs['corner_lmin'], mmin=bs['mmin'],
            M_psi_per_corner=M_per_c, M_psi_max=M_max,
            by_f=f_res, best_f=best_f, best_surplus=f_res[best_f]['surplus'],
            best_W_max_over_s0=f_res[best_f]['W_max_over_s0'],
            lmi_verify_min_eig=bs['lmi_verify_min_eig'][best_f]
        )
    out = dict(
        macro_cell=dict(center_E=[PI/2, PI/4], W=W_BASE, W_over_s0=3.0, h=1.5*s0,
                        t0_range=[61*PI/128, 67*PI/128], t1_range=[29*PI/128, 35*PI/128],
                        n_psi_layers=16, s_psi=SP),
        curvature_E_standin=dict(D00=D00, D11=D11, source='a162_bulkcurv_E.json'),
        layers=res_layers,
        min_surplus_across_tested_layers=min(v['best_surplus'] for v in res_layers.values()),
        min_W_max_over_s0=min(v['best_W_max_over_s0'] for v in res_layers.values()),
        all_tested_layers_closed=all(v['best_surplus'] > 0 and min(v['lmi_verify_min_eig'].values()) > -1e-12 for v in res_layers.values()),
    )
    outp = os.path.join(HERE, os.environ.get('OUTJ', 'a165_macrocell.json'))
    json.dump(out, open(outp, 'w'), indent=1)
    print('CLOSE DONE', json.dumps({k: dict(surplus=v['best_surplus'], Wmax=v['best_W_max_over_s0'], mmin=v['mmin']) for k, v in res_layers.items()}, indent=1), flush=True)
