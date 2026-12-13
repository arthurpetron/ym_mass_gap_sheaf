"""A138 (a138_psi_cert.py): per-layer uniform-in-psi certification of the transported (t0, t1)-Taylor coefficient blocks of G'_poly over the 3D slab C1 x [0, 2pi) -- stage 1.
Inputs (read-only): /tmp/ym35/a130/acc.bin (A130 9-psi K = 20 accumulator, layout + accessors as a136_readout.py), /tmp/ym35/a136/norms.npz (219 k x 9 modes x (Frobenius, max-abs)),
/tmp/ym35/a130/{W.bin, ev.npy}, /tmp/ym35/a122/{E.bin, E.json} (layer-1 / psi = pi/2 E basis, rank 1779), a127_dft2d_cert.json, logs/a127_cert.out (per-key A127 cR / how).
Lemma U (proved, basis- and psi-free): for every psi, every orthogonal transport U'(psi - pi/2), every orthonormal E_L and every block B in {PP, PQ, QQ},
  ||(E_L^T U' a_k(psi) U'^T E_L)_B||_op <= ||a_k(psi)||_F <= F_k := ||A0_k||_F + sum_{m=1..4} sqrt(||cos_m,k||_F^2 + ||sin_m,k||_F^2)
(compression by orthogonal projections and orthogonal conjugation do not increase the operator norm; ||.||_op <= ||.||_F; |a cos + b sin| <= sqrt(a^2 + b^2) by Cauchy-Schwarz
applied to the matrix-valued pair).  Hence every k outside a refined set S contributes at most k_j (k_j - 1) F_k / R^|k| delta^(|k|-2) to E_j, uniformly over the whole slab and every
psi-layer: no psi grid and no Bernstein step are needed for those k.
Stages (strictly serial, run under run18.sh):
  split  : F_k for all 219 k from norms.npz; weighted contributions; refined set S = {k : max_j weighted F_k contribution >= THR} (THR = 1e-7); the psi-uniform tail
           E_j^U = sum_{k not in S} (...) -> /tmp/ym35/a138/stage_split.json
  pi2    : psi = pi/2 validation in the layer-1 basis (U' = I): for k in S, H_k = E^T G'_k(pi/2) E (A136 accessor, A0 - cos2 + cos4 + sin1 - sin3), A115 Cholesky-certified PP/PQ/QQ
           (a116_lib.cert), compared with the A127 log; E_j and the A110 surplus (A127 m, Lambda) with (a) A127 log values outside S (reproduction), (b) Lemma U outside S (+ K = 20 tail,
           + 7.2e-5 aliasing per direction) -> stage_pi2.json
  bound  : for each psi-layer (A117/A128 m, Lambda, delta_L shift): the fully psi-uniform Lemma-U bound for ALL k (no refinement) and the resulting surplus or exact deficit,
           plus the cost of S under Lemma U (what the refined per-psi certification must beat) -> stage_bound.json
  summary: -> a138_psi_cert.json.   rigorous* (float64).  U(1)-false."""
import numpy as np, sys, os, json, math, time, resource, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); PI = math.pi
AD = '/tmp/ym35/a130'; OD = '/tmp/ym35/a138'; os.makedirs(OD, exist_ok=True); t00 = time.time(); n = 2744; NN = 18; R = PI / 128; delta = PI / 128; rho = PI / 24; s = PI / 64
ERR = 7.2e-5; TAIL20 = 1.9122e-6; THR = float(os.environ.get('A138_THR', '1e-7'))
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
MO = ['A0', 'cos2', 'cos4', 'sin2', 'sin4', 'cos1', 'cos3', 'sin1', 'sin3']; NEV = 5
st = json.load(open(f'{AD}/state.json')); KL = [tuple(k) for k in st['klist']]; NK = len(KL); Ld, Lpm, Lacc, npp, nmm = st['Ld'], st['Lpm'], st['Lacc'], st['n_plus'], st['n_minus']
LPP = npp * (npp + 1) // 2
def read_k(kk): return np.fromfile(f'{AD}/acc.bin', count=Lacc, offset=kk * Lacc * 8)   # read-only
def mode_seg(buf, j):
    if j < NEV: return buf[j * Ld:(j + 1) * Ld]
    o = NEV * Ld + (j - NEV) * Lpm; return buf[o:o + Lpm]
def wfac(k, j):   # E_j weight of a Taylor coefficient chat_k (a = chat / R^|k|)
    kj = k[j]; return kj * (kj - 1) * delta ** (kj - 2 + k[1 - j]) / R ** (k[0] + k[1]) if kj >= 2 else 0.0
def Fk():
    Z = np.load('/tmp/ym35/a136/norms.npz'); assert [tuple(x) for x in Z['klist']] == KL and list(Z['modes']) == MO; F = Z['fro_max'][:, :, 0]
    return F[:, 0] + np.hypot(F[:, 1], F[:, 3]) + np.hypot(F[:, 2], F[:, 4]) + np.hypot(F[:, 5], F[:, 7]) + np.hypot(F[:, 6], F[:, 8])
def surplus(e, m, L):
    den = L - m - e['QQ']; return m - e['PP'] - e['PQ'] ** 2 / den if den > 0 else -1.0
def stage_split():
    F = Fk(); rows = []
    for i, k in enumerate(KL):
        c = [wfac(k, j) * F[i] for j in (0, 1)]; rows.append(dict(k=list(k), F=float(F[i]), contrib=c))
    S = [r['k'] for r in rows if max(r['contrib']) >= THR and (r['k'][0] >= 2 or r['k'][1] >= 2)]
    EU = {j: sum(r['contrib'][j] for r in rows if r['k'] not in S) for j in (0, 1)}
    ES = {j: sum(r['contrib'][j] for r in rows if r['k'] in S) for j in (0, 1)}
    out = dict(THR=THR, S=S, nS=len(S), E_uniform_outside_S=EU, e_cost_outside_S=s * s / 8 * (EU[0] + EU[1]), E_lemmaU_on_S=ES, top=sorted(rows, key=lambda r: -max(r['contrib']))[:24])
    json.dump(out, open(f'{OD}/stage_split.json', 'w'), indent=1); log('SPLIT', json.dumps({k: v for k, v in out.items() if k != 'top'}))
def parse_a127():
    A = {}
    for l in open(os.path.join(HERE, 'logs', 'a127_cert.out')):
        if l.startswith('cert {'): j, _ = json.JSONDecoder().raw_decode(l[5:]); A[(j['n0'], j['n1'])] = j
    return A
def stage_pi2():
    from a116_lib import cert, CST
    sp = json.load(open(f'{OD}/stage_split.json')); S = [tuple(k) for k in sp['S']]; A = parse_a127(); a127 = json.load(open(os.path.join(HERE, 'a127_dft2d_cert.json')))
    r = json.load(open('/tmp/ym35/a122/E.json'))['rank']; ev = np.load(f'{AD}/ev.npy'); IP = np.where(ev > 0)[0]; IM = np.where(ev < 0)[0]; P = np.concatenate([IP, IM])
    W = np.fromfile(f'{AD}/W.bin').reshape(n, n); E = np.fromfile('/tmp/ym35/a122/E.bin').reshape(n, n); EW = np.ascontiguousarray((W.T @ E)[P]); del W, E
    wt = [1.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, -1.0]; TP = np.triu_indices(npp); TM = np.triu_indices(nmm)
    pf = f'{OD}/pi2_rows.jsonl'; done = {tuple(json.loads(l)['k']): json.loads(l) for l in open(pf)} if os.path.exists(pf) else {}
    for k in S:
        if k in done: continue
        buf = read_k(KL.index(k)); G = np.zeros((n, n))
        for j in range(NEV):
            if wt[j] == 0: continue
            seg = mode_seg(buf, j); Pb = np.zeros((npp, npp)); Pb[TP] = seg[:LPP]; Mb = np.zeros((nmm, nmm)); Mb[TM] = seg[LPP:]
            G[:npp, :npp] += wt[j] * (Pb + Pb.T - np.diag(np.diag(Pb))); G[npp:, npp:] += wt[j] * (Mb + Mb.T - np.diag(np.diag(Mb))); del Pb, Mb
        for j in range(NEV, 9):
            if wt[j] == 0: continue
            B = mode_seg(buf, j).reshape(npp, nmm); G[:npp, npp:] += wt[j] * B; G[npp:, :npp] += wt[j] * B.T
        del buf; C = EW.T @ (G @ EW); del G; C = 0.5 * (C + C.T)
        cR = {nm: cert(np.ascontiguousarray(Y))[0] for nm, Y in (('PP', C[:r, :r]), ('PQ', C[:r, r:]), ('QQ', C[r:, r:]))}; del C
        row = dict(k=list(k), cR=cR, a127_cR=A[k]['cR'] if k in A else None, a127_how=A[k]['how'] if k in A else None)
        open(pf, 'a').write(json.dumps(row) + '\n'); done[k] = row; log('pi2', json.dumps(row))
    F = Fk(); need = [(a, b) for a in range(NN) for b in range(NN) if not (a < 2 and b < 2)]
    def Ebuild(inS, outS):
        return {j: {B: ERR + sum(wfac(k, j) * inS(k, B) for k in need if k in S) + sum(wfac(k, j) * outS(k, B) for k in need if k not in S) for B in ('PP', 'PQ', 'QQ')} for j in (0, 1)}
    m0, L0 = a127['m'], a127['Lam']
    Ea = Ebuild(lambda k, B: done[k]['cR'][B], lambda k, B: A[k]['cR'][B])   # (a) reproduction: A127 log outside S, all 320 grid pairs
    Eb = Ebuild(lambda k, B: done[k]['cR'][B], lambda k, B: F[KL.index(k)] if k in KL else 0.0)   # (b) Lemma U outside S (kept K = 20 pairs) + K = 20 tail
    for j in (0, 1):
        for B in Eb[j]: Eb[j][B] += TAIL20
    ea = {B: s * s / 8 * (Ea[0][B] + Ea[1][B]) for B in ('PP', 'PQ', 'QQ')}; eb = {B: s * s / 8 * (Eb[0][B] + Eb[1][B]) for B in ('PP', 'PQ', 'QQ')}
    rel = [abs(done[k]['cR'][B] - A[k]['cR'][B]) / A[k]['cR'][B] for k in S for B in ('PP', 'PQ', 'QQ') if k in A and A[k]['cR'][B] > 0]
    out = dict(rank=r, nS=len(S), cR_max_rel_diff_vs_a127=max(rel), E_a=Ea, e_a=ea, surplus_a=surplus(ea, m0, L0), E_b=Eb, e_b=eb, surplus_b=surplus(eb, m0, L0),
               surplus_a127=a127['surplus'], e_a127=a127['e'], disc_a=surplus(ea, m0, L0) - a127['surplus'], disc_b_vs_a136=surplus(eb, m0, L0) - 2.5406e-7, cholesky=CST)
    json.dump(out, open(f'{OD}/stage_pi2.json', 'w'), indent=1); log('PI2', json.dumps(out))
LAYERS = [('L1', PI / 2, 9 * PI / 16, 5.1847e-07, 4.5931e-05, 1.2689e-9, 2.2285e-7), ('L2', 9 * PI / 16, 5 * PI / 8, 6.4808e-07, 4.7472e-05, 1.2426e-9, 3.5231e-7),
          ('L3', 5 * PI / 8, 3 * PI / 4, 8.0667e-07, 4.7409e-05, 1.1688e-9, 7.2447e-8), ('L4', 3 * PI / 4, 7 * PI / 8, 8.0667e-07, 4.7084e-05, 1.0685e-9, 7.0334e-8),
          ('L5', 7 * PI / 8, PI, 8.0667e-07, 4.5214e-05, 1.0278e-9, 7.5072e-8)]   # (name, psi_a, psi_b, m, Lambda (A116/A117 cell tables), delta_L (A128), A117 surplus)
def stage_bound():
    sp = json.load(open(f'{OD}/stage_split.json')); F = Fk(); res = {}
    Eall = {j: ERR + TAIL20 + sum(wfac(k, j) * F[i] for i, k in enumerate(KL)) for j in (0, 1)}; eall = s * s / 8 * (Eall[0] + Eall[1])
    for nm, a, b, m, L, dL, s117 in LAYERS:
        mm, LL = m - dL, L - dL; e = dict(PP=eall, PQ=eall, QQ=eall); su = surplus(e, mm, LL)
        res[nm] = dict(psi=[a, b], m_shifted=mm, Lam_shifted=LL, E_lemmaU_all_k=Eall, e_tt_lemmaU=eall, surplus_tt_only=su, status='deficit' if su <= 0 else 'closes',
                       deficit=(-(m - dL - eall) if su <= 0 else None), max_e_PP_allowed_tt_only=mm)
    out = dict(layers=res, note='Lemma U bounds every block by ||a_k(psi)||_F uniformly; it ignores the P/Q block structure, so it cannot close a layer by itself; S must be refined per psi.',
               E_S_lemmaU=sp['E_lemmaU_on_S'], E_outside_S=sp['E_uniform_outside_S'])
    json.dump(out, open(f'{OD}/stage_bound.json', 'w'), indent=1); log('BOUND', json.dumps(out)[:3000])

def stage_final():
    """Per layer: certified grid-point E_j (S by Cholesky in E_L after transport, Lemma U outside S, + K = 20 tail + 7.2e-5 aliasing), the linear-interpolation remainder
    (h^2/8) K2_j with K2_j = sum_{k in S} w_kj (||a''||_F + 4 omega ||a'||_F + 4 omega^2 ||a||_F) (Gt'' = U'(a'' + 2[Om, a'] + [Om, [Om, a]])U'^T, omega = ||Om||_op = 6, all norms
    bounded by the norms.npz Frobenius table: ||a^(p)(psi)||_F <= sum_m m^p sqrt(||cos_m||^2 + ||sin_m||^2)), and the A110 surplus with the A117 psi-curvature e-term and A117 m, Lambda
    shifted by delta_L (A128)."""
    sp = json.load(open(f'{OD}/stage_split.json')); S = [tuple(k) for k in sp['S']]; EU = sp['E_uniform_outside_S']
    Z = np.load('/tmp/ym35/a136/norms.npz'); F = Z['fro_max'][:, :, 0]
    hm = [F[:, 0], np.hypot(F[:, 5], F[:, 7]), np.hypot(F[:, 1], F[:, 3]), np.hypot(F[:, 6], F[:, 8]), np.hypot(F[:, 2], F[:, 4])]
    der = lambda p: sum((m ** p) * hm[m] for m in range(5)); om = 6.0; D2 = der(2) + 4 * om * der(1) + 4 * om * om * der(0)
    K2 = {j: float(sum(wfac(k, j) * D2[KL.index(k)] for k in S)) for j in (0, 1)}
    A117 = {(0, 1): 'a117_cell_01.json', (1, 2): 'a117_cell_12.json', (2, 4): 'a117_cell_24.json', (4, 6): 'a117_cell_46.json', (6, 8): 'a117_cell_68.json'}
    DL = {(0, 1): 1.2689e-9, (1, 2): 1.2426e-9, (2, 4): 1.1688e-9, (4, 6): 1.0685e-9, (6, 8): 1.0278e-9}; res = {}
    for (JA, JB), fj in A117.items():
        a = json.load(open(os.path.join(HERE, fj))); b = a['res'][a['best']]; sps = a['s_psi']; pm = a['psi_majorant_used']; meta = json.load(open(f'{OD}/layer_{JA}_{JB}_meta.json'))
        rows = [json.loads(l) for l in open(f'{OD}/layer_{JA}_{JB}.jsonl')]; grid = sorted(set(r['j'] for r in rows))
        Eg = {jj: {j: {B: ERR + TAIL20 + EU[str(j)] + sum(wfac(tuple(r['k']), j) * r['cR'][B] for r in rows if r['j'] == jj) for B in ('PP', 'PQ', 'QQ')} for j in (0, 1)} for jj in grid}
        Emax = {j: {B: max(Eg[jj][j][B] for jj in grid) for B in ('PP', 'PQ', 'QQ')} for j in (0, 1)}
        etg = {B: s * s / 8 * (Emax[0][B] + Emax[1][B]) for B in ('PP', 'PQ', 'QQ')}; epsi = {B: sps * sps / 8 * pm[B] for B in pm}
        mm, LL = b['m'] - DL[(JA, JB)], b['Lam'] - DL[(JA, JB)]
        def sur(extra): e = {B: etg[B] + epsi[B] + extra for B in etg}; return surplus(e, mm, LL)
        h = sps; rem_e = s * s / 8 * h * h / 8 * (K2[0] + K2[1]); s_grid = sur(0.0)
        # largest uniform spacing h* with remainder <= the grid-point surplus (PP-dominated; remainder added to every block)
        lo, hi = 0.0, h
        for _ in range(60):
            mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if sur(s * s / 8 * mid * mid / 8 * (K2[0] + K2[1])) > 0 else (lo, mid)
        res[f'{JA}_{JB}'] = dict(psi=[PI / 2 + JA * PI / 16, PI / 2 + JB * PI / 16], rank=meta['rank'], omega=meta['omega_fd'], grid_j=grid, E_grid=Eg, e_tt_gridmax=etg, e_psi_A117=epsi,
                                 m_shift=mm, Lam_shift=LL, surplus_at_grid_points_only=s_grid, interp_remainder_e_endpoints_only=rem_e, surplus_with_remainder_endpoints_only=sur(rem_e),
                                 grid_max_spacing=max(b_ - a_ for a_, b_ in zip(grid, grid[1:])) * PI / 16, h_star=lo, n_grid_needed=math.ceil(h / lo) + 1 if lo > 0 else None, A117_surplus=a['best_surplus'])
    for v in res.values():
        hg = v['grid_max_spacing']; v['interp_remainder_e_grid'] = s * s / 8 * hg * hg / 8 * (K2[0] + K2[1]); v['surplus_tt_certified_uniform'] = None
        if v['grid_j'][0] == v['grid_j'][0] and hg <= v['h_star']:
            e = {B: v['e_tt_gridmax'][B] + v['e_psi_A117'][B] + v['interp_remainder_e_grid'] for B in ('PP', 'PQ', 'QQ')}; v['surplus_tt_certified_uniform'] = surplus(e, v['m_shift'], v['Lam_shift'])
    out = dict(K2=K2, omega=6.0, layers=res); json.dump(out, open(f'{OD}/stage_final.json', 'w'), indent=1)
    for k_, v in res.items(): log('LAYER', k_, 'rank', v['rank'], 'e_tt', {B: '%.4e' % x for B, x in v['e_tt_gridmax'].items()}, 'grid_surplus %.4e' % v['surplus_at_grid_points_only'], 'rem_e %.3e' % v['interp_remainder_e_endpoints_only'], 'with_rem %.4e' % v['surplus_with_remainder_endpoints_only'], 'h* %.3e' % v['h_star'], 'ngrid', v['n_grid_needed'])
def summary():
    out = dict(addendum=138, tag='U(1)-false; rigorous* (float64)')
    for nm in ('split', 'pi2', 'final'):
        f = f'{OD}/stage_{nm}.json'
        if os.path.exists(f): out[nm] = json.load(open(f))
    f = f'{OD}/pi2_rows.jsonl'
    if os.path.exists(f): out['pi2_rows'] = [json.loads(l) for l in open(f)]
    out['layer_rows'] = {g: [json.loads(l) for l in open(f'{OD}/layer_{g}.jsonl')] for g in ('0_1', '1_2', '2_4', '4_6', '6_8') if os.path.exists(f'{OD}/layer_{g}.jsonl')}
    json.dump(out, open(os.path.join(HERE, 'a138_psi_cert.json'), 'w'), indent=1); log('SUMMARY written')

def build_G(buf, psi):
    w = dict(zip(MO, [1.0, math.cos(2 * psi), math.cos(4 * psi), math.sin(2 * psi), math.sin(4 * psi), math.cos(psi), math.cos(3 * psi), math.sin(psi), math.sin(3 * psi)]))
    TP = np.triu_indices(npp); TM = np.triu_indices(nmm); G = np.zeros((n, n))
    for j in range(NEV):
        seg = mode_seg(buf, j); Pb = np.zeros((npp, npp)); Pb[TP] = seg[:LPP]; Mb = np.zeros((nmm, nmm)); Mb[TM] = seg[LPP:]
        G[:npp, :npp] += w[MO[j]] * (Pb + Pb.T - np.diag(np.diag(Pb))); G[npp:, npp:] += w[MO[j]] * (Mb + Mb.T - np.diag(np.diag(Mb))); del Pb, Mb
    for j in range(NEV, 9):
        B = mode_seg(buf, j).reshape(npp, nmm); G[:npp, npp:] += w[MO[j]] * B; G[npp:, :npp] += w[MO[j]] * B.T
    return G
def stage_layer(JA, JB, JS):
    """Layer [pi/2 + JA pi/16, pi/2 + JB pi/16]: E_L basis exactly as a117_cell/a116_lib.basis (6 corners, LC = 5e-5); transport M = kop(u_left(dl)) (a114_lib);
    certified PP/PQ/QQ block norms of E_L^T M G'_k(psi) M^T E_L for k in S at psi = pi/2 + j pi/16, j in JS (grid points); generator norm omega of M(dl) (finite difference)."""
    import a116_lib as L6
    from a114_lib import kop, u_left
    C = {'000': (f'{L6.S0}/G_00.bin', f'{L6.S0}/n00/L.bin', 2.0), '100': (f'{L6.S0}/G_10.bin', '/tmp/ym35/a116/n10t/L.bin', 2.0)}
    for t in ('01', '11'):
        for j in (JA, JB): C[f'{t}|{j}'] = (L6.gt(t, j), L6.wit(t, j), 1.0)
    E, r = L6.basis(C); log('basis', JA, JB, 'rank', r)
    sp = json.load(open(f'{OD}/stage_split.json')); S = [tuple(k) for k in sp['S']]
    ev = np.load(f'{AD}/ev.npy'); P = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{AD}/W.bin').reshape(n, n)
    pf = f'{OD}/layer_{JA}_{JB}.jsonl'; done = set((tuple(json.loads(l)['k']), json.loads(l)['j']) for l in open(pf)) if os.path.exists(pf) else set()
    for j in JS:
        dl = j * PI / 16; M, kb = kop(u_left(dl)[0]); orth = float(np.abs(M.T @ M - np.eye(n)).max())
        EW = np.ascontiguousarray((W.T @ (M.T @ E))[P]); del M
        if j == JS[0]:
            Mp, _ = kop(u_left(dl + 1e-4)[0]); Mm, _ = kop(u_left(dl - 1e-4)[0]); Om = (Mp - Mm) / 2e-4; del Mp, Mm
            Mc, _ = kop(u_left(dl)[0]); Om = Mc.T @ Om; del Mc; omega = float(np.abs(np.linalg.eigvals(0.5 * (Om - Om.T))).max()); del Om
            open(f'{OD}/layer_{JA}_{JB}_meta.json', 'w').write(json.dumps(dict(rank=r, omega_fd=omega, K_leak=kb, orth_defect=orth)))
            log('omega', omega, 'orth', orth, 'kleak', kb)
        for k in S:
            if (k, j) in done: continue
            buf = read_k(KL.index(k)); G = build_G(buf, PI / 2 + dl); del buf; X = EW.T @ (G @ EW); del G; X = 0.5 * (X + X.T)
            cR = {nm: L6.cert(np.ascontiguousarray(Y))[0] for nm, Y in (('PP', X[:r, :r]), ('PQ', X[:r, r:]), ('QQ', X[r:, r:]))}; del X
            open(pf, 'a').write(json.dumps(dict(k=list(k), j=j, psi=PI / 2 + dl, rank=r, cR=cR)) + '\n')
        log('layer grid point done', j)
    log('layer done', JA, JB, json.dumps(L6.CST))
if sys.argv[1] == 'layer': stage_layer(int(sys.argv[2]), int(sys.argv[3]), [float(x) for x in sys.argv[4].split(',')]); sys.exit(0)

{'split': stage_split, 'pi2': stage_pi2, 'bound': stage_bound, 'final': stage_final, 'summary': summary}[sys.argv[1]]()
