"""A140 (a140_psi_term.py): the A117 psi-curvature term made uniform over the whole cell C1 x [layer] for G'_poly.  U(1)-false.  rigorous* (float64).
Setting (A130/A138/A139): on C1 = centre t* +- delta (delta = R = pi/128) the 9-psi accumulator gives Gt(t, psi) = sum_{k in KL} (u/R)^k X_k(psi) + Err, |u_j| <= delta = R, with
X_k(psi) = E_L^T M(dl) Wp G_k(psi) Wp^T M(dl)^T E_L, G_k(psi) exact degree-4 trig polynomial (9 modes).  Hence for every block B and every (t, psi) in the cell
  ||(d_psi^2 Gt)_B|| <= sum_k ||(X_k'')_B|| + ||d_psi^2 Err||.
(a) Lemma D2 (A139, proved): X_k'' = E^T M Wp (D^2 G_k) Wp^T M^T E, D = d/dpsi + ad_Om~.  For k = (0,0) the blocks of X_00''(psi) are Cholesky-certified on a psi-grid in each layer's
    own E_L basis (A115 lemma) and interpolated: Y(psi) = lam Y(a) + (1-lam) Y(b) - int g Y'', int g <= h^2/8, ||Y''_B|| <= K4op_00 := ||D^4 G_00||_op bound
    (D^2 acts on each frequency pair m separately: (A, B) -> (-m^2 A + 2m ad B + ad^2 A, -m^2 B - 2m ad A + ad^2 B); applied twice; op norms Cholesky-certified; Cauchy-Schwarz on cos/sin pairs).
(b) k = (1,0), (0,1), (1,1): block-agnostic K2op_k (A139 formula, new certificates); k in A139 dsup: the A139 K2op_k; every other k in KL: the A138 Frobenius D2_k (omega = 6).
(c) Err (aliasing + truncation, proved): Gt(z, psi) is a trig polynomial of degree <= 4 + 6 + 6 = 16 in psi (M has |Om| spectrum <= 6), so by Bernstein (Banach-valued)
    sup_psi ||d_psi^2 Gt(z, psi)|| <= 256 sup_psi ||Gt(z, psi)|| <= 256 M, M = M(pi/24) <= 1.0678e3 (A128, uniform in psi, transport-invariant).  Cauchy on the polydisc rho = pi/24:
    ||l-th Taylor coeff|| <= 256 M / rho^|l|.  Every alias l of k in KL (l = k + N j, N = 18, j != 0) and every truncated l lies outside KL and is counted once, so
    ||d_psi^2 Err|| <= 2 * 256 M * sum_{l >= 0, l not in KL} q^|l|, q = R / rho = 3/16.
The A110 3D surplus then uses e_psi_B = s_psi^2/8 * (that sup) in place of the A117 edge majorant; the (t0, t1) part is exactly A138/A139 (A139 K2op remainder) and A128's delta_L shift is kept.
Stages: dsup | layer JA JB js | final | summary."""
import numpy as np, sys, os, json, math, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); PI = math.pi
AD = '/tmp/ym35/a130'; A8 = '/tmp/ym35/a138'; A9 = '/tmp/ym35/a139'; OD = '/tmp/ym35/a140'; os.makedirs(OD, exist_ok=True); t00 = time.time(); n = 2744
R = PI / 128; RHO = PI / 24; NN = 18; MENV = 1.0678e3; s = PI / 64; ERR = 7.2e-5; TAIL20 = 1.9122e-6
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
MO = ['A0', 'cos2', 'cos4', 'sin2', 'sin4', 'cos1', 'cos3', 'sin1', 'sin3']; FR = [0, 2, 4, 2, 4, 1, 3, 1, 3]; NEV = 5; PAIRS = {1: (5, 7), 2: (1, 3), 3: (6, 8), 4: (2, 4)}
st = json.load(open(f'{AD}/state.json')); KL = [tuple(k) for k in st['klist']]; Ld, Lpm, Lacc, npp, nmm = st['Ld'], st['Lpm'], st['Lacc'], st['n_plus'], st['n_minus']; LPP = npp * (npp + 1) // 2
def read_mode(k, j):   # read-only, one segment
    kk = KL.index(k); off = kk * Lacc + (j * Ld if j < NEV else NEV * Ld + (j - NEV) * Lpm); cnt = Ld if j < NEV else Lpm
    seg = np.fromfile(f'{AD}/acc.bin', count=cnt, offset=off * 8); G = np.zeros((n, n))
    if j < NEV:
        TP = np.triu_indices(npp); TM = np.triu_indices(nmm); Pb = np.zeros((npp, npp)); Pb[TP] = seg[:LPP]; Mb = np.zeros((nmm, nmm)); Mb[TM] = seg[LPP:]
        G[:npp, :npp] = Pb + Pb.T - np.diag(np.diag(Pb)); G[npp:, npp:] = Mb + Mb.T - np.diag(np.diag(Mb))
    else:
        B = seg.reshape(npp, nmm); G[:npp, npp:] = B; G[npp:, :npp] = B.T
    return G
def cop(X):
    from a116_lib import cert
    return cert(np.ascontiguousarray(X))[0]
_Ot = [None]
def Ot():
    if _Ot[0] is None: _Ot[0] = np.fromfile(f'{A9}/Omt.bin').reshape(n, n)
    return _Ot[0]
def ad(A): T = Ot() @ A; return T + T.T
def d2pair(A, B, m):
    aA = ad(A); aB = ad(B); P = -m * m * A + 2 * m * aB + ad(aA); Q = -m * m * B - 2 * m * aA + ad(aB); return P, Q
def stage_dsup():
    pf = f'{OD}/dsup.jsonl'; done = set(tuple(json.loads(l)['k']) for l in open(pf)) if os.path.exists(pf) else set()
    for k, want4 in (((0, 0), True), ((1, 0), False), ((0, 1), False), ((1, 1), False)):
        if k in done: continue
        A0 = read_mode(k, 0); P0 = ad(ad(A0)); del A0; n2 = {'0': cop(P0)}; n4 = {}
        if want4: P40 = ad(ad(P0)); n4['0'] = cop(P40); del P40
        del P0
        for m, (ic, is_) in PAIRS.items():
            A = read_mode(k, ic); B = read_mode(k, is_); P, Q = d2pair(A, B, m); del A, B; n2[str(m)] = (cop(P), cop(Q))
            if want4: P4, Q4 = d2pair(P, Q, m); del P, Q; n4[str(m)] = (cop(P4), cop(Q4)); del P4, Q4
            else: del P, Q
            log('k', k, 'm', m, n2[str(m)], n4.get(str(m)))
        K2 = n2['0'] + sum(math.hypot(*n2[str(m)]) for m in PAIRS); K4 = (n4['0'] + sum(math.hypot(*n4[str(m)]) for m in PAIRS)) if want4 else None
        row = dict(k=list(k), n2=n2, n4=n4, K2op=K2, K4op=K4); open(pf, 'a').write(json.dumps(row) + '\n'); log('dsup', json.dumps(row))
def stage_dsup4():   # K4op (and K2op) for the three other multi-affine k
    pf = f'{OD}/dsup4.jsonl'; done = set(tuple(json.loads(l)['k']) for l in open(pf)) if os.path.exists(pf) else set()
    for k in ((1, 0), (0, 1), (1, 1)):
        if k in done: continue
        A0 = read_mode(k, 0); P0 = ad(ad(A0)); del A0; n4 = {'0': cop(ad(ad(P0)))}; del P0
        for m, (ic, is_) in PAIRS.items():
            A = read_mode(k, ic); B = read_mode(k, is_); P, Q = d2pair(A, B, m); del A, B; P4, Q4 = d2pair(P, Q, m); del P, Q; n4[str(m)] = (cop(P4), cop(Q4)); del P4, Q4
        K4 = n4['0'] + sum(math.hypot(*n4[str(m)]) for m in PAIRS); row = dict(k=list(k), n4=n4, K4op=K4); open(pf, 'a').write(json.dumps(row) + '\n'); log('dsup4', json.dumps(row))
AFF = [(0, 0), (1, 0), (0, 1), (1, 1)]; CORN = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def stage_layer4(JA, JB, JS):
    """Multi-affine grouping (proved): F(u) = Y00 + (u0/R) Y10 + (u1/R) Y01 + (u0 u1/R^2) Y11 is affine in each u_j separately, so ||F(u)_B|| (convex in each u_j)
    is maximised over |u_j| <= R at one of the 4 corners s = (+-1, +-1): F_s = sum_k s^k Y_k.  This keeps the Theorem-J cancellation between k = (0,0) and (0,1)."""
    import a116_lib as L6
    from a114_lib import kop, u_left
    C = {'000': (f'{L6.S0}/G_00.bin', f'{L6.S0}/n00/L.bin', 2.0), '100': (f'{L6.S0}/G_10.bin', '/tmp/ym35/a116/n10t/L.bin', 2.0)}
    for t in ('01', '11'):
        for j in (JA, JB): C[f'{t}|{j}'] = (L6.gt(t, j), L6.wit(t, j), 1.0)
    E, r = L6.basis(C); log('basis', JA, JB, 'rank', r)
    meta = json.load(open(f'{A8}/layer_{JA}_{JB}_meta.json')); assert r == meta['rank']
    ev = np.load(f'{AD}/ev.npy'); P = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{AD}/W.bin').reshape(n, n)
    pf = f'{OD}/aff_{JA}_{JB}.jsonl'; done = set((round(json.loads(l)['j'], 12), tuple(json.loads(l)['s'])) for l in open(pf)) if os.path.exists(pf) else set()
    for j in JS:
        dl = j * PI / 16; psi = PI / 2 + dl; M, kb = kop(u_left(dl)[0]); EW = np.ascontiguousarray((W.T @ (M.T @ E))[P]); del M
        c0 = [1.0 if f == 0 else (math.cos(f * psi) if 'cos' in MO[i] else math.sin(f * psi)) for i, f in enumerate(FR)]
        c1 = [0.0 if f == 0 else (-f * math.sin(f * psi) if 'cos' in MO[i] else f * math.cos(f * psi)) for i, f in enumerate(FR)]
        c2 = [-f * f * c0[i] for i, f in enumerate(FR)]
        for sg in CORN:
            if (round(j, 12), sg) in done: continue
            G0 = np.zeros((n, n)); G1 = np.zeros((n, n)); G2 = np.zeros((n, n))
            for k in AFF:
                w = sg[0] ** k[0] * sg[1] ** k[1]
                for i in range(9):
                    Mi = read_mode(k, i); G0 += (w * c0[i]) * Mi; G1 += (w * c1[i]) * Mi; G2 += (w * c2[i]) * Mi; del Mi
            Dg = G2 + 2 * ad(G1) + ad(ad(G0)); del G0, G1, G2
            Y = EW.T @ (Dg @ EW); del Dg; Y = 0.5 * (Y + Y.T)
            cR = {nm: L6.cert(np.ascontiguousarray(Z))[0] for nm, Z in (('PP', Y[:r, :r]), ('PQ', Y[:r, r:]), ('QQ', Y[r:, r:]))}; del Y
            open(pf, 'a').write(json.dumps(dict(j=j, psi=psi, s=list(sg), rank=r, cR=cR)) + '\n'); log('aff', JA, JB, j, sg, cR)
def stage_layer(JA, JB, JS):
    import a116_lib as L6
    from a114_lib import kop, u_left
    C = {'000': (f'{L6.S0}/G_00.bin', f'{L6.S0}/n00/L.bin', 2.0), '100': (f'{L6.S0}/G_10.bin', '/tmp/ym35/a116/n10t/L.bin', 2.0)}
    for t in ('01', '11'):
        for j in (JA, JB): C[f'{t}|{j}'] = (L6.gt(t, j), L6.wit(t, j), 1.0)
    E, r = L6.basis(C); log('basis', JA, JB, 'rank', r)
    meta = json.load(open(f'{A8}/layer_{JA}_{JB}_meta.json')); assert r == meta['rank']
    ev = np.load(f'{AD}/ev.npy'); P = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{AD}/W.bin').reshape(n, n)
    pf = f'{OD}/layer_{JA}_{JB}.jsonl'; done = set(round(json.loads(l)['j'], 12) for l in open(pf)) if os.path.exists(pf) else set()
    for j in JS:
        if round(j, 12) in done: continue
        dl = j * PI / 16; psi = PI / 2 + dl; M, kb = kop(u_left(dl)[0]); EW = np.ascontiguousarray((W.T @ (M.T @ E))[P]); del M
        c0 = [1.0 if f == 0 else (math.cos(f * psi) if 'cos' in MO[i] else math.sin(f * psi)) for i, f in enumerate(FR)]
        c1 = [0.0 if f == 0 else (-f * math.sin(f * psi) if 'cos' in MO[i] else f * math.cos(f * psi)) for i, f in enumerate(FR)]
        c2 = [-f * f * c0[i] for i, f in enumerate(FR)]
        G0 = np.zeros((n, n)); G1 = np.zeros((n, n)); G2 = np.zeros((n, n))
        for i in range(9):
            Mi = read_mode((0, 0), i); G0 += c0[i] * Mi; G1 += c1[i] * Mi; G2 += c2[i] * Mi; del Mi
        Dg = G2 + 2 * ad(G1) + ad(ad(G0)); del G0, G1, G2
        Y = EW.T @ (Dg @ EW); del Dg; Y = 0.5 * (Y + Y.T)
        cR = {nm: L6.cert(np.ascontiguousarray(Z))[0] for nm, Z in (('PP', Y[:r, :r]), ('PQ', Y[:r, r:]), ('QQ', Y[r:, r:]))}; del Y
        open(pf, 'a').write(json.dumps(dict(j=j, psi=psi, rank=r, cR=cR)) + '\n'); log('grid', JA, JB, j, cR)
def k2crude():
    Z = np.load('/tmp/ym35/a136/norms.npz'); F = Z['fro_max'][:, :, 0]
    hm = [F[:, 0], np.hypot(F[:, 5], F[:, 7]), np.hypot(F[:, 1], F[:, 3]), np.hypot(F[:, 6], F[:, 8]), np.hypot(F[:, 2], F[:, 4])]
    der = lambda p: sum((m ** p) * hm[m] for m in range(5)); om = 6.0; return der(2) + 4 * om * der(1) + 4 * om * om * der(0)
def err_psi():
    q = R / RHO; ks = set(KL); tot = 0.0
    for a in range(0, 80):
        for b in range(0, 80):
            if (a, b) not in ks: tot += q ** (a + b)
    tot += 2 * q ** 80 / (1 - q) ** 2   # crude bound for the remaining corner (negligible)
    return 2 * 256 * MENV * tot
LAY = {(0, 1): ('L1', 'a117_cell_01.json', 1.2689e-9, A8), (1, 2): ('L2', 'a117_cell_12.json', 1.2426e-9, A8),
       (2, 4): ('L3', 'a117_cell_24.json', 1.1688e-9, A9), (4, 6): ('L4', 'a117_cell_46.json', 1.0685e-9, A9), (6, 8): ('L5', 'a117_cell_68.json', 1.0278e-9, A9)}
def wfac(k, j):
    kj = k[j]; return kj * (kj - 1) * R ** (kj - 2 + k[1 - j]) / R ** (k[0] + k[1]) if kj >= 2 else 0.0
def surplus(e, m, L):
    den = L - m - e['QQ']; return m - e['PP'] - e['PQ'] ** 2 / den if den > 0 else -1.0
def stage_final():
    ds = {tuple(json.loads(l)['k']): json.loads(l) for l in open(f'{OD}/dsup.jsonl')}
    d9 = {tuple(json.loads(l)['k']): json.loads(l)['K2op'] for l in open(f'{A9}/dsup.jsonl')}
    D2 = k2crude(); d4 = {tuple(json.loads(l)['k']): json.loads(l)['K4op'] for l in open(f'{OD}/dsup4.jsonl')}; K4 = ds[(0, 0)]['K4op'] + sum(d4.values())
    rest = {}; 
    for i, k in enumerate(KL):
        if k in AFF: continue
        rest[k] = ds[k]['K2op'] if k in ds else (d9[k] if k in d9 else float(D2[i]))
    REST = float(sum(rest.values())); EPS = err_psi()
    sp = json.load(open(f'{A8}/stage_split.json')); S = [tuple(k) for k in sp['S']]; EU = sp['E_uniform_outside_S']
    K2t = {j: float(sum(wfac(k, j) * (d9[k] if k in d9 else D2[KL.index(k)]) for k in S)) for j in (0, 1)}
    res = {}
    for (JA, JB), (nm, fj, dL, src) in LAY.items():
        a = json.load(open(os.path.join(HERE, fj))); b = a['res'][a['best']]; sps = a['s_psi']; pmA = a['psi_majorant_used']; mm, LL = b['m'] - dL, b['Lam'] - dL
        gd = {}
        for l in open(f'{OD}/aff_{JA}_{JB}.jsonl'):
            o = json.loads(l); gd.setdefault(round(o['j'], 12), []).append(o['cR'])
        g = sorted(((jj, {B: max(c[B] for c in cs) for B in ('PP', 'PQ', 'QQ')}) for jj, cs in gd.items() if len(cs) == 4), key=lambda x: x[0])
        gj = [x[0] for x in g]; covered = abs(gj[0] - JA) < 1e-12 and abs(gj[-1] - JB) < 1e-12
        pm = {B: max(max(g[i][1][B], g[i + 1][1][B]) + ((g[i + 1][0] - g[i][0]) * PI / 16) ** 2 / 8 * K4 for i in range(len(g) - 1)) + REST + EPS for B in ('PP', 'PQ', 'QQ')}
        epsi = {B: sps * sps / 8 * pm[B] for B in pm}
        rows = [json.loads(l) for l in open(f'{A8}/layer_{JA}_{JB}.jsonl')]
        if os.path.exists(f'{A9}/layer_{JA}_{JB}.jsonl'): rows += [json.loads(l) for l in open(f'{A9}/layer_{JA}_{JB}.jsonl')]
        cnt = {}
        for r_ in rows: cnt.setdefault(round(r_['j'], 12), set()).add(tuple(r_['k']))
        grid = sorted(j for j, ks in cnt.items() if set(S) <= ks)
        Eg = {jj: {j: {B: ERR + TAIL20 + EU[str(j)] + sum(wfac(tuple(r_['k']), j) * r_['cR'][B] for r_ in rows if round(r_['j'], 12) == jj) for B in ('PP', 'PQ', 'QQ')} for j in (0, 1)} for jj in grid}
        def sur_int(ja, jb, ep):
            h = (jb - ja) * PI / 16; rem = h * h / 8
            e = {B: s * s / 8 * sum(max(Eg[ja][j][B], Eg[jb][j][B]) + rem * K2t[j] for j in (0, 1)) + ep[B] for B in ('PP', 'PQ', 'QQ')}; return surplus(e, mm, LL), e
        ints = []
        for ja, jb in zip(grid, grid[1:]):
            sv, e = sur_int(ja, jb, epsi); sa, _ = sur_int(ja, jb, {B: sps * sps / 8 * pmA[B] for B in pmA})
            ints.append(dict(j=[ja, jb], surplus=sv, surplus_with_A117_term=sa, e=e))
        mins = min(i['surplus'] for i in ints)
        # psi-term size that would exactly zero the worst interval (scale factor on epsi)
        lo, hi = 0.0, 2.0
        for _ in range(60):
            mid = 0.5 * (lo + hi); ok = all(sur_int(ja, jb, {B: mid * epsi[B] for B in epsi})[0] > 0 for ja, jb in zip(grid, grid[1:])); lo, hi = (mid, hi) if ok else (lo, mid)
        res[nm] = dict(psi=[PI / 2 + JA * PI / 16, PI / 2 + JB * PI / 16], s_psi=sps, psi_grid_j=gj, psi_grid_covered=covered, tt_grid_j=grid, pm_uniform=pm, pm_A117=pmA,
                       e_psi=epsi, e_psi_A117={B: sps * sps / 8 * pmA[B] for B in pmA}, min_surplus=mins, min_surplus_with_A117_term=min(i['surplus_with_A117_term'] for i in ints),
                       max_scale_on_epsi_that_closes=lo, m_shift=mm, Lam_shift=LL, intervals=ints, status='closed (rigorous*)' if (covered and mins > 0) else 'OPEN (deficit)')
    out = dict(K4op_00=K4, K2op_new={str(k): v['K2op'] for k, v in ds.items()}, REST_sum=REST, ERR_psi=EPS, K2_tt=K2t, layers=res)
    json.dump(out, open(f'{OD}/stage_final.json', 'w'), indent=1)
    for k_, v in res.items(): log('LAYER', k_, v['status'], 'min_surplus %.4e' % v['min_surplus'], 'withA117 %.4e' % v['min_surplus_with_A117_term'], 'pm', {B: '%.3e' % x for B, x in v['pm_uniform'].items()}, 'pmA117', {B: '%.3e' % x for B, x in v['pm_A117'].items()}, 'scale', round(v['max_scale_on_epsi_that_closes'], 4))
    log('K4', K4, 'REST', REST, 'ERRpsi', EPS)
def summary():
    out = dict(addendum=140, tag='U(1)-false; rigorous* (float64)')
    if os.path.exists(f'{OD}/stage_final.json'): out['final'] = json.load(open(f'{OD}/stage_final.json'))
    out['dsup'] = [json.loads(l) for l in open(f'{OD}/dsup.jsonl')] if os.path.exists(f'{OD}/dsup.jsonl') else []
    out['dsup4'] = [json.loads(l) for l in open(f'{OD}/dsup4.jsonl')] if os.path.exists(f'{OD}/dsup4.jsonl') else []
    out['aff_grid'] = {g: [json.loads(l) for l in open(f'{OD}/aff_{g}.jsonl')] for g in ('0_1', '1_2', '2_4', '4_6', '6_8') if os.path.exists(f'{OD}/aff_{g}.jsonl')}
    out['grid_k00_only'] = {g: [json.loads(l) for l in open(f'{OD}/layer_{g}.jsonl')] for g in ('0_1', '1_2', '2_4', '4_6', '6_8') if os.path.exists(f'{OD}/layer_{g}.jsonl')}
    json.dump(out, open(os.path.join(HERE, 'a140_psi_term.json'), 'w'), indent=1); log('SUMMARY written')
if __name__ == '__main__':
    if sys.argv[1] == 'layer4': stage_layer4(int(sys.argv[2]), int(sys.argv[3]), [float(x) for x in sys.argv[4].split(',')]); sys.exit(0)
    if sys.argv[1] == 'layer': stage_layer(int(sys.argv[2]), int(sys.argv[3]), [float(x) for x in sys.argv[4].split(',')]); sys.exit(0)
    {'dsup': stage_dsup, 'dsup4': stage_dsup4, 'final': stage_final, 'summary': summary}[sys.argv[1]]()
