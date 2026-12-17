# PORTED by cellchain/port.py from ../a146_arb_inputs.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A146 (a146_arb_inputs.py): arb (python-flint, prec 53) certification of the NON-corner inputs of the A140/A145 layer surpluses.  U(1)-false.
Certificates (all proved lemmas; 'rigorous (arb)' = given the regenerated binary64 matrices as exact inputs, exactly as A143/A144):
  FRO  ||X||_op <= ||X||_F, ||X||_F^2 = sum_i (X X^T)_ii enclosed by arb_mat products of 8-row strips (exact binary64 entries in, outward-rounded upper endpoint out).
  CHOL lam_min(A) >= s - ||E||_F with A - s I = L L^T + E, L the float Cholesky factor, E enclosed block-wise in arb (A built EXACTLY in arb from the binary64
       entries plus the scalar mu - s on the diagonal), ||E||_F^2 <= upper endpoint of sum_blocks w * sum_i (E_b E_b^T)_ii (w = 2 for off-diagonal blocks, E symmetric).
       Symmetric X: A = mu I -+ X (two sides), arb_ub = mu - min(lb).  Rectangular X (PQ): A = mu^2 I - X^T X with X^T X formed in arb, arb_ub = sqrt(mu^2 - lb).
  MAXABS ||A||_F <= sqrt(#entries) max|a_ij| (max|.| of binary64 data is exact).
Inputs read-only: /tmp/ym35/a130 (acc.bin, W.bin, ev.npy, state.json), a139 (Omt.bin, dsup.jsonl, layer_*.jsonl), a138 (layer_*.jsonl, stage_split.json),
a140 (dsup.jsonl, dsup4.jsonl), a144/mix -> copied to a146/mix (arb corner values), a110-a116 witness files (layer bases).  Scratch /tmp/ym35/a146.
Stages: run (driver, serial children, journal /tmp/ym35/a146/journal.jsonl, idempotent) | scan | frok K | chol K MAT | rowj JA JB J | combine [final]."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource, subprocess
from fractions import Fraction as Fr
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE); PI = math.pi
OD = f'{K.sd("a146")}'; os.makedirs(OD, exist_ok=True); JR = f'{OD}/journal.jsonl'; ER = f'{OD}/errors.jsonl'; t00 = time.time()
A8 = f'{K.sd("a138")}'; A9 = f'{K.sd("a139")}'; A0 = f'{K.sd("a140")}'
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
def upper(x): return (abs(float(x.mid())) + float(x.rad())) * (1 + 2 ** -50) + 1e-300
def lower(x): return float(x.mid()) - float(x.rad()) * (1 + 2 ** -50) - abs(float(x.mid())) * 2 ** -51 - 1e-300
def done_keys(): return set(json.loads(l)['key'] for l in open(JR)) if os.path.exists(JR) else set()
def jwrite(row):
    row.update(maxrss_MiB=rss(), memavail_MiB=mem(), at=time.strftime('%Y-%m-%dT%H:%M:%S%z'), prec=53); open(JR, 'a').write(json.dumps(row) + '\n')
S_K = [tuple(k) for k in json.load(open(f'{A8}/stage_split.json'))['S']]
AFF = [(0, 0), (1, 0), (0, 1), (1, 1)]
TIGHT_K2 = [(0, 2), (2, 0), (1, 2), (0, 3), (2, 1)]          # K2op needed at op-norm quality (budget: crude/Frobenius fails)
TIGHT_K4 = [(0, 0), (0, 1), (1, 0), (1, 1)]                 # K4op (first two dominant)
TIGHT_ROWS = [(0, 2), (2, 0)]                               # Eg rows needing op-norm quality
MID_ROWS = [(0, 3), (3, 0), (2, 1), (1, 2), (0, 4), (1, 3), (2, 2), (3, 1), (4, 0)]   # block-Frobenius (L1/L2), see row_plan
MID5 = [(0, 3), (3, 0), (2, 1), (1, 2), (0, 4)]
def row_plan(JA, JB):   # (k, how): CHOL for the op-norm-critical rows (budget), FRO for the rest of MID_ROWS; remaining S rows use arb Lemma U
    ch = TIGHT_ROWS + (MID5 if (JA, JB) in ((2, 4), (4, 6), (6, 8)) else [])
    return [(k, 'chol') for k in ch] + [(k, 'fro') for k in MID_ROWS if k not in ch]
LAYERS = [(2, 4), (4, 6), (6, 8), (0, 1), (1, 2)]; LN = {(0, 1): 'L1', (1, 2): 'L2', (2, 4): 'L3', (4, 6): 'L4', (6, 8): 'L5'}
K2MATS = ['P0'] + [f'{c}{m}' for m in (1, 2, 3, 4) for c in 'PQ']; K4MATS = ['4' + x for x in K2MATS]
# ---------------- arb kernels ----------------
def fro_ub(X):
    from flint import arb_mat, arb
    tot = arb(0)
    for r0 in range(0, X.shape[0], 8):
        Sm = arb_mat(X[r0:r0 + 8].tolist()); G = Sm * Sm.transpose()
        for i in range(G.nrows()): tot += G[i, i]
    return upper(arb(upper(tot)).sqrt())
def lam_lb_blocks(blockA, Af, scale, BS=128):
    """Af float (exactly the matrix blockA encloses, up to rounding of mu-terms); blockA(r0, r1, c0, c1, shift) -> arb_mat enclosure of (A - shift I)[r0:r1, c0:c1]."""
    from flint import arb_mat, arb
    m = Af.shape[0]; lf = float(np.linalg.eigvalsh(Af)[0]); gap = max(1e-3 * abs(lf), 1e-16 * scale); s = lf - gap; L = None; tries = 0
    while L is None:
        try: L = np.linalg.cholesky(Af - s * np.eye(m))
        except np.linalg.LinAlgError:
            gap *= 10; s = lf - gap; tries += 1
            if tries > 8: raise
    t = time.time(); fro2 = arb(0); cuts = list(range(0, m, BS)) + [m]
    for bi in range(len(cuts) - 1):
        r0, r1 = cuts[bi], cuts[bi + 1]
        for bc in range(bi + 1):
            c0, c1 = cuts[bc], cuts[bc + 1]
            Pm = arb_mat(L[r0:r1, :c1].tolist()) * arb_mat(L[c0:c1, :c1].T.tolist())
            Eb = blockA(r0, r1, c0, c1, s) - Pm; G = Eb * Eb.transpose(); acc = arb(0)
            for i in range(G.nrows()): acc += G[i, i]
            fro2 += acc if bc == bi else 2 * acc
    frof = upper(arb(upper(fro2)).sqrt()); lb = lower(arb(s) - arb(frof))
    return dict(shift_s=s, shift_gap=gap, chol_retries=tries, float_lam_min=lf, E_fro_upper=frof, arb_lam_min_lb=lb, t_arb=round(time.time() - t, 1))
def cert_sym(X, mu):
    from flint import arb_mat, arb
    ev = np.linalg.eigvalsh(X); op = float(max(-ev[0], ev[-1])); mu_use = mu if mu > op * (1 + 1e-9) else op * (1 + 1e-6); sides = {}
    for sgn, nm in ((+1, 'minus'), (-1, 'plus')):
        Af = mu_use * np.eye(X.shape[0]) - sgn * X
        def blockA(r0, r1, c0, c1, sh, X=X, sgn=sgn):
            B = arb_mat((-sgn * X[r0:r1, c0:c1]).tolist())
            if r0 == c0:
                d = arb(mu_use) - arb(sh)
                for i in range(r1 - r0): B[i, i] = B[i, i] + d
            return B
        sides[nm] = lam_lb_blocks(blockA, Af, mu_use)
    lbm = min(sides['minus']['arb_lam_min_lb'], sides['plus']['arb_lam_min_lb'])
    return dict(float_opnorm=op, mu_target=mu, mu_used=mu_use, sides=sides, arb_ub=upper(arb(mu_use) - arb(lbm)))
def cert_rect(X, mu):
    from flint import arb_mat, arb
    if X.shape[1] > X.shape[0]: X = X.T
    op = float(np.linalg.svd(X, compute_uv=False)[0]); mu_use = mu if mu > op * (1 + 1e-9) else op * (1 + 1e-6)
    Ga = arb_mat(X.T.tolist()) * arb_mat(X.tolist()); amu2 = arb(mu_use) * arb(mu_use); Af = mu_use * mu_use * np.eye(X.shape[1]) - X.T @ X
    def blockA(r0, r1, c0, c1, sh):
        B = arb_mat(r1 - r0, c1 - c0)
        for i in range(r0, r1):
            for j in range(c0, c1):
                v = -Ga[i, j]
                if i == j: v = v + amu2 - arb(sh)
                B[i - r0, j - c0] = v
        return B
    sd = lam_lb_blocks(blockA, Af, mu_use * mu_use); del Ga
    return dict(float_opnorm=op, mu_target=mu, mu_used=mu_use, sides={'gram': sd}, arb_ub=upper((amu2 - arb(sd['arb_lam_min_lb'])).sqrt()))
# ---------------- matrices ----------------
def P_():
    import c140_psi_term as P
    return P
def k2_mats(k, want4=False):
    """yields (name, matrix) for the A139 K2 family (and the A140 K4 family if want4); also the 9 raw modes (for Lemma U)."""
    P = P_()
    A0m = P.read_mode(k, 0); yield 'M0', A0m
    P0 = P.ad(P.ad(A0m)); del A0m; yield 'P0', P0
    if want4: X = P.ad(P.ad(P0)); yield '4P0', X; del X
    del P0
    for m, (ic, is_) in P.PAIRS.items():
        A = P.read_mode(k, ic); B = P.read_mode(k, is_); yield f'M{ic}', A; yield f'M{is_}', B
        Pm, Qm = P.d2pair(A, B, m); del A, B; yield f'P{m}', Pm; yield f'Q{m}', Qm
        if want4:
            P4, Q4 = P.d2pair(Pm, Qm, m); yield f'4P{m}', P4; yield f'4Q{m}', Q4; del P4, Q4
        del Pm, Qm
def mu_table():
    d9 = {tuple(json.loads(l)['k']): json.loads(l) for l in open(f'{A9}/dsup.jsonl')}
    d0 = {tuple(json.loads(l)['k']): json.loads(l) for l in open(f'{A0}/dsup.jsonl')}
    d4 = {tuple(json.loads(l)['k']): json.loads(l) for l in open(f'{A0}/dsup4.jsonl')}
    T = {}
    for k, r in d9.items():
        T[(k, 'P0')] = r['P0']
        for m, (a, b) in r['PQ'].items(): T[(k, f'P{m}')] = a; T[(k, f'Q{m}')] = b
    for k in AFF:
        n4 = d0[k]['n4'] if k == (0, 0) else d4[k]['n4']
        T[(k, '4P0')] = n4['0']
        for m in ('1', '2', '3', '4'): T[(k, f'4P{m}')] = n4[m][0]; T[(k, f'4Q{m}')] = n4[m][1]
    return T, d9, d0, d4
# ---------------- stages ----------------
def stage_scan():
    if any(json.loads(l)['key'] == 'scan' for l in open(JR)) if os.path.exists(JR) else False: return
    P = P_(); st = json.load(open(f'{P.AD}/state.json')); out = {}
    for kk, k in enumerate(P.KL):
        buf = np.fromfile(f'{P.AD}/acc.bin', count=P.Lacc, offset=kk * P.Lacc * 8); row = []
        for j in range(9):
            o = j * P.Ld if j < P.NEV else P.NEV * P.Ld + (j - P.NEV) * P.Lpm; c = P.Ld if j < P.NEV else P.Lpm
            row.append(float(np.max(np.abs(buf[o:o + c]))))
        out[str(k)] = row; del buf
    jwrite(dict(key='scan', kind='scan', maxabs=out, npp=P.npp, nmm=P.nmm, tag='exact max|entry| of the binary64 accumulator modes'))
    log('scan done')
def stage_frok(k):
    dk = done_keys(); want4 = k in AFF; keys = []
    for nm, X in k2_mats(k, want4):
        if k in AFF and not nm.startswith('4'): continue
        key = f'fro|{k[0]}_{k[1]}|{nm}'
        if key in dk: continue
        t = time.time(); ub = fro_ub(X); jwrite(dict(key=key, kind='fro', k=list(k), mat=nm, fro_ub=ub, float_fro=float(np.linalg.norm(X)), t=round(time.time() - t, 1),
                                                       tag='U(1)-false; rigorous (arb) given the regenerated binary64 matrix'))
    log('frok done', k)
def stage_chol(k, nm):
    key = f'chol|{k[0]}_{k[1]}|{nm}'
    if key in done_keys(): return
    T = mu_table()[0]
    for nm2, X in k2_mats(k, nm.startswith('4')):
        if nm2 != nm: continue
        t = time.time(); r = cert_sym(np.ascontiguousarray(X), T[(k, nm)])
        jwrite(dict(key=key, kind='chol', k=list(k), mat=nm, mu_float=T[(k, nm)], **r, pass_=bool(r['arb_ub'] <= T[(k, nm)]), t=round(time.time() - t, 1),
                    tag='U(1)-false; rigorous (arb) given the regenerated binary64 matrix'))
        log('chol', key, 'mu %.6e arb %.6e float %.6e' % (T[(k, nm)], r['arb_ub'], r['float_opnorm'])); return
def layer_rows(JA, JB):
    rows = [json.loads(l) for l in open(f'{A8}/layer_{JA}_{JB}.jsonl')]
    if os.path.exists(f'{A9}/layer_{JA}_{JB}.jsonl'): rows += [json.loads(l) for l in open(f'{A9}/layer_{JA}_{JB}.jsonl')]
    return rows
def rkey(JA, JB, j, k, B, how): return f'row|{JA}_{JB}|{float(j):.12g}|{k[0]}_{k[1]}|{B}|{how}'
def stage_rowj(JA, JB, j):
    P = P_(); import a116_lib as L6
    from a114_lib import kop, u_left
    rows = {tuple(r['k']): r for r in layer_rows(JA, JB) if abs(r['j'] - j) < 1e-12}
    todo = [(k, B, how) for k, how in row_plan(JA, JB) for B in ('PP', 'PQ', 'QQ')]
    dk = done_keys(); todo = [x for x in todo if rkey(JA, JB, j, *x) not in dk and x[0] in rows]
    if not todo: return
    n = P.n; tr = time.time()
    C = K.corners(JA, JB)   # cellcfg: edge corners (weight 2) + interior corners (weight 1), same insertion order as the C1 original
    E, r = L6.basis(C); assert r == rows[todo[0][0]]['rank'], (r, rows[todo[0][0]]['rank'])
    ev = np.load(f'{P.AD}/ev.npy'); Pm = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{P.AD}/W.bin').reshape(n, n)
    dl = j * PI / 16; psi = PI / 2 + dl; M, kb = kop(u_left(dl)[0]); EW = np.ascontiguousarray((W.T @ (M.T @ E))[Pm]); del M, W, E
    cw = [1.0, math.cos(2 * psi), math.cos(4 * psi), math.sin(2 * psi), math.sin(4 * psi), math.cos(psi), math.cos(3 * psi), math.sin(psi), math.sin(3 * psi)]
    log('basis/transport', JA, JB, j, round(time.time() - tr, 1))
    for k in sorted(set(x[0] for x in todo), key=lambda k: (k not in TIGHT_ROWS, k)):  # tight first
        G = np.zeros((n, n))
        for i in range(9): G += cw[i] * P.read_mode(k, i)
        X = EW.T @ (G @ EW); del G; X = 0.5 * (X + X.T)
        blocks = {'PP': np.ascontiguousarray(X[:r, :r]), 'PQ': np.ascontiguousarray(X[:r, r:]), 'QQ': np.ascontiguousarray(X[r:, r:])}; del X
        for kk, B, how in [x for x in todo if x[0] == k]:
            Xb = blocks[B]; mu = rows[k]['cR'][B]; t = time.time()
            if how == 'fro': res = dict(arb_ub=fro_ub(Xb), float_fro=float(np.linalg.norm(Xb)))
            else: res = cert_sym(Xb, mu) if B != 'PQ' else cert_rect(Xb, mu)
            jwrite(dict(key=rkey(JA, JB, j, k, B, how), kind='row', how=how, layer=LN[(JA, JB)], JA=JA, JB=JB, j=j, psi=psi, k=list(k), block=B, rank=r, cR_float=mu,
                        **res, pass_=bool(res['arb_ub'] <= mu) if how == 'chol' else None, t=round(time.time() - t, 1), tag='U(1)-false; rigorous (arb) given the regenerated binary64 block'))
            log('row', JA, JB, j, k, B, how, 'cR %.6e arb %.6e' % (mu, res['arb_ub']))
        del blocks
def tasks():
    """Priority order from the A146 budget: dominant dsup terms, then the thin layers' rows, then the rest."""
    T = [('scan',)]
    for k in S_K + AFF: T.append(('frok', k))
    def rowtasks(lays):
        out = []
        for JA, JB in lays:
            jfull = {}
            for r in layer_rows(JA, JB): jfull.setdefault(round(r['j'], 12), r['j'])
            for jj in sorted(jfull): out.append(('rowj', JA, JB, jfull[jj]))
        return out
    for nm in K2MATS: T.append(('chol', (0, 2), nm))
    for k in TIGHT_K4[:2]:
        for nm in K4MATS: T.append(('chol', k, nm))
    T += rowtasks([(2, 4), (4, 6), (6, 8)])
    for k in TIGHT_K2[1:]:
        for nm in K2MATS: T.append(('chol', k, nm))
    for k in TIGHT_K4[2:]:
        for nm in K4MATS: T.append(('chol', k, nm))
    T += rowtasks([(0, 1), (1, 2)])
    return T
def task_keys(t):
    if t[0] == 'scan': return ['scan']
    if t[0] == 'frok':
        k = t[1]; return [f'fro|{k[0]}_{k[1]}|{nm}' for nm in (K4MATS if k in AFF else ['M%d' % i for i in range(9)] + K2MATS)]
    if t[0] == 'chol': return [f'chol|{t[1][0]}_{t[1][1]}|{t[2]}']
    JA, JB, j = t[1:]; rk = set(tuple(r['k']) for r in layer_rows(JA, JB) if abs(r['j'] - j) < 1e-12)
    return [rkey(JA, JB, j, k, B, how) for k, how in row_plan(JA, JB) if k in rk for B in ('PP', 'PQ', 'QQ')]
def stage_run():
    T = tasks(); tot = sum(len(task_keys(t)) for t in T); log('driver: tasks', len(T), 'journal keys', tot)
    open(f'{OD}/target.json', 'w').write(json.dumps(dict(n_tasks=len(T), n_keys=tot)))
    for t in T:
        if os.path.exists(f'{OD}/combine.req'):
            os.remove(f'{OD}/combine.req'); subprocess.run([sys.executable, '-P', os.path.abspath(__file__), 'combine'], check=False)
        dk = done_keys()
        if all(x in dk for x in task_keys(t)): continue
        args = [str(a) if not isinstance(a, tuple) else f'{a[0]},{a[1]}' for a in t]
        p = subprocess.run([sys.executable, '-P', os.path.abspath(__file__)] + args)
        if p.returncode != 0: open(ER, 'a').write(json.dumps(dict(task=args, rc=p.returncode, at=time.strftime('%Y-%m-%dT%H:%M:%S%z'))) + '\n'); log('child failed', args, p.returncode)
    subprocess.run([sys.executable, '-P', os.path.abspath(__file__), 'combine', 'final'], check=False); log('driver done')
# ---------------- combine ----------------
def exact_scalars():
    from flint import arb
    K.assert_design(); P = P_(); KLs = set(P.KL); q = Fr(3, 16); Mq = Fr(10678, 10)
    sKL = sum(q ** (a + b) for (a, b) in KLs); tot = 1 / (1 - q) ** 2 - sKL
    EPSq = 512 * Mq * tot   # exact rational: 2 * 256 * M * sum_{l >= 0, l not in KL} q^|l|
    tail = {j: sum(Fr((a, b)[j] * ((a, b)[j] - 1)) * q ** (a + b) for a in range(18) for b in range(18) if a + b > 20) for j in (0, 1)}
    R = arb.pi() / 128
    def tofr(x): return arb(x.numerator) / arb(x.denominator)
    EPS = tofr(EPSq); TAIL = {j: tofr(Mq * tail[j]) / (R * R) for j in (0, 1)}
    return dict(ERR_psi=EPS, ERR_psi_float_A140=P.err_psi(), TAIL20=TAIL, TAIL20_float=P.TAIL20, M_input=float(Mq), q='3/16 = (pi/128)/(pi/24) exactly',
                ERR_psi_rational=str(EPSq.limit_denominator(10 ** 12)), note_wfac='s^2/8 * w_kj = k_j (k_j - 1) / 2 exactly since s = 2R')
def stage_combine(final=False):
    from flint import arb
    P = P_(); J = [json.loads(l) for l in open(JR)] if os.path.exists(JR) else []; jd = {x['key']: x for x in J}
    T, d9, d0, d4 = mu_table(); sc = exact_scalars(); KL = P.KL; D2f = [float(x) for x in P.k2crude()]
    # maxabs-based Lemma U / crude D2 (op-norm bounds; odd (+,-) modes: ||[[0,B],[B^T,0]]||_op = ||B||_op <= ||B||_F <= sqrt(npp nmm) max|b|)
    scan = jd.get('scan'); F_lu = {}; D2m = {}
    if scan:
        npp, nmm = scan['npp'], scan['nmm']; cnt = [npp * npp + nmm * nmm] * 5 + [npp * nmm] * 4
        for k in KL:
            mx = scan['maxabs'][str(k)]; Fm = [arb(cnt[j]).sqrt() * arb(mx[j]) for j in range(9)]
            hm = [Fm[0], (Fm[5] ** 2 + Fm[7] ** 2).sqrt(), (Fm[1] ** 2 + Fm[3] ** 2).sqrt(), (Fm[6] ** 2 + Fm[8] ** 2).sqrt(), (Fm[2] ** 2 + Fm[4] ** 2).sqrt()]
            F_lu[k] = upper(hm[0] + hm[1] + hm[2] + hm[3] + hm[4])
            der = lambda p: sum((arb(m) ** p) * hm[m] for m in range(5)); D2m[k] = upper(der(2) + 24 * der(1) + 144 * der(0))
    # Lemma U from arb Frobenius of the full modes (S only); odd modes: ||B||_F = ||full||_F / sqrt(2)
    F_luS = {}
    for k in S_K:
        fs = [jd.get(f'fro|{k[0]}_{k[1]}|M{i}') for i in range(9)]
        if all(fs):
            f = [arb(x['fro_ub']) / (arb(2).sqrt() if i >= 5 else 1) for i, x in enumerate(fs)]
            F_luS[k] = upper(f[0] + (f[1] ** 2 + f[3] ** 2).sqrt() + (f[2] ** 2 + f[4] ** 2).sqrt() + (f[5] ** 2 + f[7] ** 2).sqrt() + (f[6] ** 2 + f[8] ** 2).sqrt())
    def compute(mode):
        """mode 'arb': best arb bound per input (CHOL < FRO < Lemma-U), float only where nothing certified (flagged);
           mode 'mixed': arb CHOL values where available, otherwise the A140 float certificate (A144/A145 convention)."""
        def best_mat(k, nm):
            c = jd.get(f'chol|{k[0]}_{k[1]}|{nm}'); f = jd.get(f'fro|{k[0]}_{k[1]}|{nm}'); cand = []
            if c: cand.append((c['arb_ub'], 'chol'))
            if f and mode == 'arb': cand.append((f['fro_ub'], 'fro'))
            return min(cand) if cand else (T[(k, nm)], 'float')
        def Kop(k, fam):
            pre = '4' if fam == 4 else ''; v0, s0 = best_mat(k, pre + 'P0'); tot = arb(v0); srcs = [s0]
            for m in (1, 2, 3, 4):
                a, sa = best_mat(k, f'{pre}P{m}'); b, sb = best_mat(k, f'{pre}Q{m}'); tot += (arb(a) ** 2 + arb(b) ** 2).sqrt(); srcs += [sa, sb]
            return upper(tot), srcs
        K2 = {k: Kop(k, 2) for k in d9}; K4 = {k: Kop(k, 4) for k in AFF}
        restv = {}; restsrc = {}
        for k in KL:
            if k in AFF: continue
            if k in K2: restv[k], restsrc[k] = K2[k][0], 'K2op'
            elif k in D2m and mode == 'arb': restv[k], restsrc[k] = D2m[k], 'maxabs-crudeD2'
            else: restv[k], restsrc[k] = D2f[KL.index(k)], 'float-crudeD2'
        REST = sum(arb(v) for v in restv.values()); K4s = sum(arb(K4[k][0]) for k in AFF)
        sp = json.load(open(f'{A8}/stage_split.json'))
        EU = {j: (upper(sum(arb(k[j] * (k[j] - 1)) / (arb.pi() / 128) ** 2 * arb(F_lu[k]) for k in KL if k not in S_K and k[j] >= 2)) if (F_lu and mode == 'arb') else sp['E_uniform_outside_S'][str(j)]) for j in (0, 1)}
        s2 = (arb.pi() / 64) ** 2 / 8; ERR = arb(P.ERR); out_layers = {}
        for (JA, JB), (nm, fj, dL, src) in P.LAY.items():
            a = json.load(open(os.path.join(HERE, fj))); b = a['res'][a['best']]; sps_f = a['s_psi']
            sps = arb.pi() / 16 * round(sps_f / (PI / 16)); assert abs(float(sps.mid()) - sps_f) < 1e-15
            mm = arb(b['m']) - arb(dL); LL = arb(b['Lam']) - arb(dL)
            gd = {}
            for l in open(f'{OD}/mix/aff_{JA}_{JB}.jsonl'):
                o = json.loads(l); gd.setdefault(o['j'], []).append(o['cR'])
            g = sorted((jj, {B: max(c[B] for c in cs) for B in ('PP', 'PQ', 'QQ')}) for jj, cs in gd.items() if len(cs) == 4)
            pm = {}
            for B in ('PP', 'PQ', 'QQ'):
                pm[B] = max(upper(arb(max(g[i][1][B], g[i + 1][1][B])) + (arb(g[i + 1][0] - g[i][0]) * arb.pi() / 16) ** 2 / 8 * K4s) for i in range(len(g) - 1))
                pm[B] = upper(arb(pm[B]) + REST + sc['ERR_psi'])
            rows = layer_rows(JA, JB); grid = sorted(set(r['j'] for r in rows)); src_cnt = {}
            def rowval(r_, B):
                k = tuple(r_['k']); cand = []
                for how in (('chol', 'fro') if mode == 'arb' else ('chol',)):
                    x = jd.get(rkey(JA, JB, r_['j'], k, B, how))
                    if x: cand.append((x['arb_ub'], 'row-' + how))
                if k in F_luS and mode == 'arb': cand.append((F_luS[k], 'lemmaU-arb'))
                v = min(cand) if cand else (r_['cR'][B], 'float'); src_cnt[v[1]] = src_cnt.get(v[1], 0) + 1; return v[0]
            Eg = {}
            for jj in grid:
                Eg[jj] = {}
                for j in (0, 1):
                    Eg[jj][j] = {B: upper(s2 * (ERR + sc['TAIL20'][j] + arb(EU[j])) + sum(arb(r_['k'][j] * (r_['k'][j] - 1)) / 2 * arb(rowval(r_, B)) for r_ in rows if r_['j'] == jj and tuple(r_['k']) in S_K))
                                 for B in ('PP', 'PQ', 'QQ')}
            K2t = {j: sum(arb(k[j] * (k[j] - 1)) / 2 * arb(K2[k][0]) for k in S_K) for j in (0, 1)}   # = s^2/8 * K2_tt
            ints = []
            for ja, jb in zip(grid, grid[1:]):
                rem = (arb(jb - ja) * arb.pi() / 16 * (1 + arb(1e-12))) ** 2 / 8
                e = {B: sum(arb(max(Eg[ja][j][B], Eg[jb][j][B])) + rem * K2t[j] for j in (0, 1)) + sps * sps / 8 * arb(pm[B]) for B in ('PP', 'PQ', 'QQ')}
                den = LL - mm - e['QQ']; sv = mm - e['PP'] - e['PQ'] ** 2 / den
                ints.append(dict(j=[ja, jb], surplus_lb=lower(sv), e_ub={B: upper(e[B]) for B in e}, den_lb=lower(den)))
            w = min(ints, key=lambda x: x['surplus_lb'])
            out_layers[nm] = dict(min_surplus_lb=w['surplus_lb'], worst=w['j'], e_ub=w['e_ub'], pm_ub=pm, row_sources=src_cnt, n_row_values=sum(src_cnt.values()),
                                  all_rows_arb=('float' not in src_cnt), m_shift=float(mm.mid()), Lam_shift=float(LL.mid()), closes=w['surplus_lb'] > 0)
        nfloat = sum(1 for k in K2 for s_ in K2[k][1] if s_ == 'float') + sum(1 for k in K4 for s_ in K4[k][1] if s_ == 'float')
        return dict(K2op={str(k): dict(ub=v[0], sources=v[1], float=d9[k]['K2op']) for k, v in K2.items()}, K4op={str(k): dict(ub=v[0], sources=v[1]) for k, v in K4.items()},
                    K4_sum_ub=upper(K4s), REST_ub=upper(REST), REST_sources={s_: sum(1 for v in restsrc.values() if v == s_) for s_ in set(restsrc.values())}, EU_ub=EU,
                    n_dsup_matrices_float=nfloat, layers=out_layers)
    res = {md: compute(md) for md in ('arb', 'mixed')}
    tgt = json.load(open(f'{OD}/target.json')) if os.path.exists(f'{OD}/target.json') else {}
    out = dict(addendum=146, tag='U(1)-false', final=final, n_journal=len(J), target=tgt,
               scalars=dict(ERR_psi_exact_ub=upper(sc['ERR_psi']), ERR_psi_float_A140=sc['ERR_psi_float_A140'], TAIL20_exact_ub={j: upper(x) for j, x in sc['TAIL20'].items()},
                            TAIL20_float=sc['TAIL20_float'], M_input=sc['M_input'], q=sc['q'], note_wfac=sc['note_wfac']),
               F_lemmaU_S_arb={str(k): v for k, v in F_luS.items()}, modes=res,
               chol=[{x: jd[kk].get(x) for x in ('key', 'mu_float', 'arb_ub', 'float_opnorm', 'pass_', 't')} for kk in jd if kk.startswith('chol|')],
               rows_chol=[{x: jd[kk].get(x) for x in ('key', 'cR_float', 'arb_ub', 'float_opnorm', 'pass_', 't')} for kk in jd if kk.startswith('row|') and jd[kk].get('how') == 'chol'],
               rows_chol_fail=[kk for kk in jd if kk.startswith('row|') and jd[kk].get('how') == 'chol' and not jd[kk]['pass_']],
               inherited_float_inputs=['m, Lambda (A116/A117 corner lambda_min / LMI certificates)', 'delta_L (A128)', 'ERR = 7.2e-5 aliasing/truncation (A125, via M(pi/24))',
                                       'M(pi/24) <= Mq of exact_scalars (C1: 1.0678e3 A125/A128; replaced by the cell M_json bound in A149/A150 ports) inside ERR_psi and TAIL20', 'A142 subcell bounds (G_poly <= G_smooth transfer)', 'A123 Perron isolation'],
               generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'), maxrss_MiB=rss(), memavail_MiB=mem())
    json.dump(out, open(K.out('a146_arb_inputs.json'), 'w'), indent=1, default=str)
    log('COMBINE', json.dumps({md: {nm: (v['min_surplus_lb'], v['row_sources']) for nm, v in r['layers'].items()} for md, r in res.items()}), 'njournal', len(J))
if __name__ == '__main__':
    import flint; flint.ctx.prec = 53
    a = sys.argv[1]; tk = lambda s_: tuple(int(x) for x in s_.split(','))
    if a == 'run': stage_run()
    elif a == 'scan': stage_scan()
    elif a == 'frok': stage_frok(tk(sys.argv[2]))
    elif a == 'chol': stage_chol(tk(sys.argv[2]), sys.argv[3])
    elif a == 'rowj': stage_rowj(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]))
    elif a == 'combine': stage_combine(len(sys.argv) > 2 and sys.argv[2] == 'final')
