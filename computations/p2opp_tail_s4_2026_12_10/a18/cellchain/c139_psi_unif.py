# PORTED by cellchain/port.py from ../a139_psi_unif.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A139 (a139_psi_unif.py): uniform-in-psi certification of layers L3-L5 (psi in [5pi/8, pi]) by an operator-norm (not Frobenius) bound on the second psi-derivative
of the transported blocks.  U(1)-false.  rigorous* (float64).
Setting (as A138): X_k(psi) = E_L^T M(dl) Gh_k(psi) M(dl)^T E_L, dl = psi - pi/2, Gh_k = Wp G_k Wp^T (Wp = W[:, P] orthogonal), G_k(psi) = A0 + sum_m (A_m cos m psi + B_m sin m psi), m <= 4
(exact 9-mode accumulator).  M(dl) = Q^T u(dl)^{(x)3} Q is the representation of left multiplication by e^{j dl} on spin <= 1 matrix coefficients: a one-parameter group,
M(dl) = exp(dl Om), Om skew, spectrum in i{-6..6}; hence M is a trig polynomial of degree <= 6 and Om = M'(0) is EXACTLY the 16-point DFT derivative (stage omega checks: group defect,
DFT reconstruction off-grid, skewness, integer spectrum).
Lemma D2 (proved): with D = d/dpsi + ad_Om, X_k'' = E^T M (D^2 Gh_k) M^T E, D^2 Gh = Gh'' + 2[Om, Gh'] + [Om, [Om, Gh]] = Wp (D~^2 G) Wp^T with Om~ = Wp^T Om Wp, and
  D~^2 G(psi) = P_0 + sum_m (P_m cos m psi + Q_m sin m psi),  P_0 = ad^2 A0,  P_m = -m^2 A_m + 2m ad B_m + ad^2 A_m,  Q_m = -m^2 B_m - 2m ad A_m + ad^2 B_m  (ad = [Om~, .]).
Every block of a compression by orthonormal columns has op norm <= the full op norm, so for every block B and every psi:
  ||X_k''(psi)_B||_op <= K2op_k := ||P_0||_op + sum_m sqrt(||P_m||_op^2 + ||Q_m||_op^2)    (Cauchy-Schwarz on |cP + sQ|; op norms A115-Cholesky certified).
Interpolation (proved): on [a, b], h = b - a, X(psi) = lam X(a) + (1 - lam) X(b) - int g(psi, t) X''(t) dt with g >= 0, int g dt = (psi - a)(b - psi)/2 <= h^2/8, so
  sum_k w_kj ||X_k(psi)_B|| <= max(sum_k w_kj ||X_k(a)_B||, sum_k w_kj ||X_k(b)_B||) + (h^2/8) sum_k w_kj K2op_k     (common lam; triangle inequality).
For k in S without a K2op certificate the A138 Frobenius bound D2_k (omega = 6) is kept.  Outside S: Lemma U (A138), K = 20 tail, 7.2e-5 aliasing unchanged.
Stages: omega | dsup (journaled per k) | layer JA JB js (journaled grid, as A138 stage_layer) | final | summary."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE); PI = math.pi
AD = f'{K.AD}'; A8 = f'{K.sd("a138")}'; OD = f'{K.sd("a139")}'; os.makedirs(OD, exist_ok=True); t00 = time.time(); n = 2744; NN = K.NN; R = K.R; delta = K.DELTA; s = K.S
ERR = K.ERR; TAIL20 = K.TAIL20
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
MO = ['A0', 'cos2', 'cos4', 'sin2', 'sin4', 'cos1', 'cos3', 'sin1', 'sin3']; NEV = 5; PAIRS = {1: (5, 7), 2: (1, 3), 3: (6, 8), 4: (2, 4)}
st = json.load(open(f'{AD}/state.json')); KL = [tuple(k) for k in st['klist']]; Ld, Lpm, Lacc, npp, nmm = st['Ld'], st['Lpm'], st['Lacc'], st['n_plus'], st['n_minus']; LPP = npp * (npp + 1) // 2
def read_k(kk): return np.fromfile(f'{AD}/acc.bin', count=Lacc, offset=kk * Lacc * 8)   # read-only
def mode_seg(buf, j):
    if j < NEV: return buf[j * Ld:(j + 1) * Ld]
    o = NEV * Ld + (j - NEV) * Lpm; return buf[o:o + Lpm]
def mode_mat(buf, j):
    G = np.zeros((n, n)); seg = mode_seg(buf, j)
    if j < NEV:
        TP = np.triu_indices(npp); TM = np.triu_indices(nmm); Pb = np.zeros((npp, npp)); Pb[TP] = seg[:LPP]; Mb = np.zeros((nmm, nmm)); Mb[TM] = seg[LPP:]
        G[:npp, :npp] = Pb + Pb.T - np.diag(np.diag(Pb)); G[npp:, npp:] = Mb + Mb.T - np.diag(np.diag(Mb))
    else:
        B = seg.reshape(npp, nmm); G[:npp, npp:] = B; G[npp:, :npp] = B.T
    return G
def wfac(k, j):
    kj = k[j]; return kj * (kj - 1) * delta ** (kj - 2 + k[1 - j]) / R ** (k[0] + k[1]) if kj >= 2 else 0.0
def surplus(e, m, L):
    den = L - m - e['QQ']; return m - e['PP'] - e['PQ'] ** 2 / den if den > 0 else -1.0
def stage_omega():
    from a114_lib import kop, u_left
    N = 16; Mp = np.zeros((n, n)); Mr = np.zeros((n, n)); x = 0.3; kl = 0.0; fe = 0.0
    for jj in range(N):
        dj = 2 * PI * jj / N; u, info = u_left(dj); fe = max(fe, info['fit_err']); M, kb = kop(u); kl = max(kl, kb)
        if jj == 0: dI = float(np.abs(M - np.eye(n)).max())
        Mp += (sum(2 * mu * math.sin(mu * dj) for mu in range(1, 8)) / N) * M
        Mr += ((1 + 2 * sum(math.cos(mu * (x - dj)) for mu in range(1, 8))) / N) * M; del M
    Om = Mp; del Mp
    Mx, _ = kop(u_left(x)[0]); rec = float(np.abs(Mr - Mx).max()); del Mr
    M2, _ = kop(u_left(0.2)[0]); M5, _ = kop(u_left(0.5)[0]); grp = float(np.abs(Mx @ M2 - M5).max()); del M2, M5
    Mh, _ = kop(u_left(1e-4)[0]); Ml, _ = kop(u_left(-1e-4)[0]); fd = float(np.abs((Mh - Ml) / 2e-4 - Om).max()); del Mh, Ml, Mx
    skew = float(np.abs(Om + Om.T).max()); Om = 0.5 * (Om - Om.T)
    w2 = np.linalg.eigvalsh(Om.T @ Om); sq = np.sqrt(np.clip(w2, 0, None)); intdef = float(np.abs(sq - np.round(sq)).max()); omega = float(sq.max())
    ev = np.load(f'{AD}/ev.npy'); P = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{AD}/W.bin').reshape(n, n)[:, P]
    worth = float(np.abs(W.T @ W - np.eye(n)).max()); Ot = W.T @ Om @ W; del W, Om; Ot = 0.5 * (Ot - Ot.T); Ot.tofile(f'{OD}/Omt.bin')
    out = dict(M0_minus_I=dI, fit_err=fe, K_leak=kl, dft_recon_err_at_0p3=rec, group_defect=grp, fd_vs_dft=fd, skew_defect=skew, int_spectrum_defect=intdef, omega=omega,
               spectrum=sorted(set(int(round(v)) for v in sq)), W_orth_defect=worth)
    json.dump(out, open(f'{OD}/stage_omega.json', 'w'), indent=1); log('OMEGA', json.dumps(out))
def cop(X):
    from a116_lib import cert
    return cert(np.ascontiguousarray(X))[0]
def stage_dsup():
    sp = json.load(open(f'{A8}/stage_split.json')); S = [tuple(k) for k in sp['S']]
    order = sorted(S, key=lambda k: -(wfac(k, 0) + wfac(k, 1)) * next(r['F'] for r in sp['top'] + [dict(k=list(k), F=1e-30)] if tuple(r['k']) == k))
    Ot = np.fromfile(f'{OD}/Omt.bin').reshape(n, n); pf = f'{OD}/dsup.jsonl'; done = set(tuple(json.loads(l)['k']) for l in open(pf)) if os.path.exists(pf) else set()
    lim = int(os.environ.get('A139_NK', '20'))
    def ad(A): T = Ot @ A; return T + T.T     # [Om, A] for A symmetric, Om skew
    for k in order[:lim]:
        if k in done: continue
        buf = read_k(KL.index(k)); A0 = mode_mat(buf, 0); a1 = ad(A0); a2 = ad(a1); del a1, A0; nP0 = cop(a2); del a2; nm = {}
        for m, (ic, is_) in PAIRS.items():
            A = mode_mat(buf, ic); B = mode_mat(buf, is_); aA = ad(A); aB = ad(B)
            Pm = -m * m * A + 2 * m * aB + ad(aA); del A; nPm = cop(Pm); del Pm
            Qm = -m * m * B - 2 * m * aA + ad(aB); del B, aA, aB; nQm = cop(Qm); del Qm; nm[m] = (nPm, nQm)
        del buf; K2op = nP0 + sum(math.hypot(*v) for v in nm.values())
        row = dict(k=list(k), P0=nP0, PQ=nm, K2op=K2op); open(pf, 'a').write(json.dumps(row) + '\n'); log('dsup', json.dumps(row))
def k2crude():
    Z = np.load(f'{K.sd("a136")}/norms.npz'); F = Z['fro_max'][:, :, 0]
    hm = [F[:, 0], np.hypot(F[:, 5], F[:, 7]), np.hypot(F[:, 1], F[:, 3]), np.hypot(F[:, 6], F[:, 8]), np.hypot(F[:, 2], F[:, 4])]
    der = lambda p: sum((m ** p) * hm[m] for m in range(5)); om = 6.0; return der(2) + 4 * om * der(1) + 4 * om * om * der(0)
LAY = {(l['JA'], l['JB']): (l['name'], l['cell_json'], l['delta_L']) for l in K.LAYERS if l['tt'] == 'a139'}
def stage_final():
    sp = json.load(open(f'{A8}/stage_split.json')); S = [tuple(k) for k in sp['S']]; EU = sp['E_uniform_outside_S']; D2 = k2crude()
    ds = {tuple(json.loads(l)['k']): json.loads(l) for l in open(f'{OD}/dsup.jsonl')} if os.path.exists(f'{OD}/dsup.jsonl') else {}
    K2 = {j: float(sum(wfac(k, j) * (ds[k]['K2op'] if k in ds else D2[KL.index(k)]) for k in S)) for j in (0, 1)}
    K2c = {j: float(sum(wfac(k, j) * D2[KL.index(k)] for k in S)) for j in (0, 1)}
    res = {}
    for (JA, JB), (nm, fj, dL) in LAY.items():
        a = json.load(open(os.path.join(HERE, fj))); b = a['res'][a['best']]; sps = a['s_psi']; pm = a['psi_majorant_used']; mm, LL = b['m'] - dL, b['Lam'] - dL
        rows = [json.loads(l) for l in open(f'{A8}/layer_{JA}_{JB}.jsonl')]
        if os.path.exists(f'{OD}/layer_{JA}_{JB}.jsonl'): rows += [json.loads(l) for l in open(f'{OD}/layer_{JA}_{JB}.jsonl')]
        cnt = {}
        for r in rows: cnt.setdefault(round(r['j'], 12), set()).add(tuple(r['k']))
        grid = sorted(j for j, ks in cnt.items() if set(S) <= ks)
        Eg = {jj: {j: {B: ERR + TAIL20 + EU[str(j)] + sum(wfac(tuple(r['k']), j) * r['cR'][B] for r in rows if round(r['j'], 12) == jj) for B in ('PP', 'PQ', 'QQ')} for j in (0, 1)} for jj in grid}
        epsi = {B: sps * sps / 8 * pm[B] for B in pm}
        def sur_int(ja, jb):
            h = (jb - ja) * PI / 16; rem = h * h / 8
            e = {B: s * s / 8 * sum(max(Eg[ja][j][B], Eg[jb][j][B]) + rem * K2[j] for j in (0, 1)) + epsi[B] for B in ('PP', 'PQ', 'QQ')}; return surplus(e, mm, LL), s * s / 8 * rem * (K2[0] + K2[1])
        ints = [dict(j=[ja, jb], h=(jb - ja) * PI / 16, surplus=sur_int(ja, jb)[0], rem_e=sur_int(ja, jb)[1]) for ja, jb in zip(grid, grid[1:])]
        e0 = {B: s * s / 8 * sum(max(Eg[jj][j][B] for jj in grid) for j in (0, 1)) + epsi[B] for B in ('PP', 'PQ', 'QQ')}
        lo, hi = 0.0, PI / 8
        for _ in range(60):
            mid = 0.5 * (lo + hi); e = {B: e0[B] + s * s / 8 * mid * mid / 8 * (K2[0] + K2[1]) for B in e0}; lo, hi = (mid, hi) if surplus(e, mm, LL) > 0 else (lo, mid)
        covered = grid[0] == JA and grid[-1] == JB and all(i['surplus'] > 0 for i in ints)
        res[nm] = dict(psi=[PI / 2 + JA * PI / 16, PI / 2 + JB * PI / 16], grid_j=grid, n_grid=len(grid), intervals=ints, h_star_op=lo, n_grid_needed=math.ceil((PI / 8) / lo) + 1 if lo > 0 else None,
                       surplus_uniform=min(i['surplus'] for i in ints) if covered else None, status='certified uniformly in psi' if covered else ('partial' if ints else 'endpoints only'),
                       covered_psi=[[PI / 2 + i['j'][0] * PI / 16, PI / 2 + i['j'][1] * PI / 16] for i in ints if i['surplus'] > 0], m_shift=mm, Lam_shift=LL, e_psi_A117=epsi)
    out = dict(K2_op_mixed=K2, K2_frobenius_A138=K2c, n_dsup=len(ds), layers=res); json.dump(out, open(f'{OD}/stage_final.json', 'w'), indent=1)
    for k_, v in res.items(): log('LAYER', k_, v['status'], 'ngrid', v['n_grid'], 'h*op %.4e' % v['h_star_op'], 'need', v['n_grid_needed'], 'unif', v['surplus_uniform'], 'min_int', min((i['surplus'] for i in v['intervals']), default=None))
    log('K2', K2, 'crude', K2c)
def stage_layer(JA, JB, JS):
    import a116_lib as L6
    from a114_lib import kop, u_left
    C = K.corners(JA, JB)   # cellcfg: edge corners (weight 2) + interior corners (weight 1), same insertion order as the C1 original
    E, r = L6.basis(C); log('basis', JA, JB, 'rank', r)
    meta = json.load(open(f'{A8}/layer_{JA}_{JB}_meta.json')); assert r == meta['rank']
    sp = json.load(open(f'{A8}/stage_split.json')); S = [tuple(k) for k in sp['S']]
    ev = np.load(f'{AD}/ev.npy'); P = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{AD}/W.bin').reshape(n, n)
    pf = f'{OD}/layer_{JA}_{JB}.jsonl'; done = set((tuple(json.loads(l)['k']), round(json.loads(l)['j'], 12)) for l in open(pf)) if os.path.exists(pf) else set()
    w = dict(zip(MO, [1.0] * 9))
    for j in JS:
        if all((k, round(j, 12)) in done for k in S): continue
        dl = j * PI / 16; psi = PI / 2 + dl; M, kb = kop(u_left(dl)[0]); EW = np.ascontiguousarray((W.T @ (M.T @ E))[P]); del M
        cw = [1.0, math.cos(2 * psi), math.cos(4 * psi), math.sin(2 * psi), math.sin(4 * psi), math.cos(psi), math.cos(3 * psi), math.sin(psi), math.sin(3 * psi)]
        for k in S:
            if (k, round(j, 12)) in done: continue
            buf = read_k(KL.index(k)); G = np.zeros((n, n))
            for i in range(9): G += cw[i] * mode_mat(buf, i)
            del buf; X = EW.T @ (G @ EW); del G; X = 0.5 * (X + X.T)
            cR = {nm: L6.cert(np.ascontiguousarray(Y))[0] for nm, Y in (('PP', X[:r, :r]), ('PQ', X[:r, r:]), ('QQ', X[r:, r:]))}; del X
            open(pf, 'a').write(json.dumps(dict(k=list(k), j=j, psi=psi, rank=r, cR=cR)) + '\n')
        log('layer grid point done', JA, JB, j)
    log('layer done', JA, JB, json.dumps(L6.CST))
def summary():
    out = dict(addendum=139, tag='U(1)-false; rigorous* (float64)')
    for nm in ('omega', 'final'):
        f = f'{OD}/stage_{nm}.json'
        if os.path.exists(f): out[nm] = json.load(open(f))
    if os.path.exists(f'{OD}/dsup.jsonl'): out['dsup'] = [json.loads(l) for l in open(f'{OD}/dsup.jsonl')]
    out['new_layer_rows'] = {g: [json.loads(l) for l in open(f'{OD}/layer_{g}.jsonl')] for g in ('2_4', '4_6', '6_8') if os.path.exists(f'{OD}/layer_{g}.jsonl')}
    json.dump(out, open(K.out('a139_psi_unif.json'), 'w'), indent=1); log('SUMMARY written')
if __name__ == '__main__':
    if sys.argv[1] == 'layer': stage_layer(int(sys.argv[2]), int(sys.argv[3]), [float(x) for x in sys.argv[4].split(',')]); sys.exit(0)
    {'omega': stage_omega, 'dsup': stage_dsup, 'final': stage_final, 'summary': summary}[sys.argv[1]]()
