"""A89 Goal 1 (a89_leafsplit.py): close the last two worst V_pi0 leaves (268, 212) by RECURSIVE block-only refinement, then the 72-orbit timing on leaf 268.  U(1)-false.
Same machinery as a88_leafsplit.py (A86 centre(), leafdata(), L2 residual, L3 inner disc, NESTED L4 branch identity vs the A86 parent centre, A87 plain-Weyl lemma).
Recursion: a box (A88 kid) that fails is bisected again by the A86 rule (2 real coords -> 4 children; split coordinate pair chosen by D_an at the box centre),
down to depth DMAX.  NESTED L4 stays valid at every depth: every descendant lies inside the A86 leaf B, so the comparison is always against the A86 parent (lt_P, rho_P).
Blocks: (1,-1) then (1,1) (A88 C-T pairing lemma covers (-1,1), (-1,-1)); early exit on the first failing block (the box is then split).
72-orbit timing: the 140 smaller non-b00 blocks pair into 70 C-T orbits {b,-b}; one representative per orbit + the 2 (+-1,+-1) orbit reps = 72 block evaluations per leaf.
rigorous* (float); ||W||^2 = 4.1114 (A64) caveat applies downstream."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('OUT82', '/tmp/ym35/a89')
SRC = open(os.path.join(HERE, 'a86_split.py')).read().split('# ---- A86 SURGICAL SPLIT')[0]; exec(compile(SRC, 'a86_split_head', 'exec'))
BS = open(os.path.join(HERE, 'a87_blocks.py')).read(); BS = BS[BS.index('nb = len(keys)'):BS.index('# ---------- (i) corners')]; exec(compile(BS, 'a87_blocks_funcs', 'exec'))
b00i = b
def J(o):
    if hasattr(o, 'item'): return o.item()
    if isinstance(o, (set, tuple)): return list(o)
    return float(o)
WC = float(os.environ.get('WALLCAP1', '2400')); T72 = float(os.environ.get('WALLCAP72', '420')); DMAX = int(os.environ.get('DMAX', '3'))
kid = {tuple(int(v) for v in k): i for i, k in enumerate(keys)}; B2 = [kid[(1, -1)], kid[(1, 1)]]
ck = json.load(open('/tmp/ym35/a86/tube_ckpt.json')); Cc = json.load(open(os.path.join(HERE, 'a86_tube_certify.json')))
LV = []
for tid, t in ck['done'].items():
    for l in t['leaves']: LV.append((tid, l, t['cents'][l['c']]))
def blocks_on(z, hw, mu, blist, early=True):
    r0 = math.hypot(hw[0], hw[2]); r1 = math.hypot(hw[1], hw[3]); rows = []
    for bb in blist:
        tb = time.time(); T, Dd, AFb, ferr = build(bb, z, ders=True); C, est = norm2_cert(T); nF = {k: float(np.linalg.norm(v)) for k, v in Dd.items()}; del Dd, T
        rem = sum(w * (math.expm1(q0 * r0 + q1 * r1) - (q0 * r0 + q1 * r1) - (q0 * r0 + q1 * r1) ** 2 / 2) for q0, q1, w in AFb)
        dl = r0 * nF['d0'] + r1 * nF['d1'] + (r0 * r0 * nF['d00'] + 2 * r0 * r1 * nF['d01'] + r1 * r1 * nF['d11']) / 2 + rem
        ub = float(C + ferr + dl); rows.append(dict(key=[int(v) for v in keys[bb]], m=int(sizes[bb]), C_cert=float(C), ferr=float(ferr), Delta=float(dl), ub=ub, ub_over_mu=ub / mu if mu > 0 else float('inf'), sec=time.time() - tb))
        if early and rows[-1]['ub_over_mu'] >= 1: break
    return rows
def split4(box, n, y):
    hw = [0.5 * (bb - a) for a, bb in box]
    p0 = D_an(wts(y), n, 0.5 * math.hypot(hw[0], hw[2]), math.hypot(hw[1], hw[3])); p1 = D_an(wts(y), n, math.hypot(hw[0], hw[2]), 0.5 * math.hypot(hw[1], hw[3]))
    S = [0, 2] if p0 <= p1 else [1, 3]; out = []
    for bits in np.ndindex(2, 2):
        cb = [list(x) for x in box]
        for j, bt in zip(S, bits):
            a, bb = box[j]; mid = 0.5 * (a + bb); cb[j] = [a, mid] if bt == 0 else [mid, bb]
        out.append((cb, [int(v) for v in bits]))
    return S, out
STAT = dict(evals=0, leaves_certified=0)
def check(cb, cP, ltP, path, gi):
    zK = tuple(0.5 * (a + bb) for a, bb in cb); hK = [0.5 * (bb - a) for a, bb in cb]
    c = centre(zK, ltP); ld = leafdata(c, hK); lt = abs(complex(*c['lam'])); STAT['evals'] += 1
    x0, x1, y0, y1 = zK; w = np.exp(1j * (QQ[:, 0] * (x0 + 1j * y0) + QQ[:, 1] * (x1 + 1j * y1))); erT = 4 * (NQ + 4) * EPS * float(np.abs(w) @ AF)
    resc = c['res'] + erT + 10 * m * EPS * (c['TF'] + lt) + 1e-14; e = resc * c['rho'] / (c['s'] - resc)
    if ld is None: return dict(path=path, box=cb, z=list(zK), leafdata=False, certified=False, n=c['n'])
    r = ld['d'] * (c['rho'] + e) / c['s'] + e; mu = lt - r - 1e-5
    br = bool(abs(complex(*c['lam']) - ltP) + e < cP['rho'])
    rows = blocks_on(zK, hK, mu, B2) if br else []
    ok = bool(br and len(rows) == 2 and all(x['ub_over_mu'] < 1 for x in rows))
    k = dict(path=path, box=cb, z=list(zK), lam=c['lam'], rho=c['rho'], s=c['s'], d=ld['d'], e=e, r_in=r, mu=mu, branch_same=br, rows=rows,
             max_ub_over_mu=max([x['ub_over_mu'] for x in rows] or [float('inf')]), certified=ok, n=c['n'])
    log('BOX', gi, path, 'mu %.4f r_in %.4f branch %s ub/mu %.4f (%d blk) cert %s' % (mu, r, br, k['max_ub_over_mu'], len(rows), ok)); return k
def rec(cb, cP, ltP, path, gi, depth, acc, known=None):
    k = known if known is not None else check(cb, cP, ltP, path, gi)
    acc.append({kk: v for kk, v in k.items() if kk != 'n'})
    if k['certified']: return True
    if depth >= DMAX or time.time() - t00 > WC: log('STOP', gi, path, 'depth', depth); return False
    y = (k['z'][2], k['z'][3]); S, ch = split4(cb, k['n'], y); res = True
    for cb2, bits in ch:
        res = rec(cb2, cP, ltP, path + [bits], gi, depth + 1, acc) and res
        if not res and time.time() - t00 > WC: return False
    return res
TG = [int(v) for v in os.environ.get('TARGETS', '268,212').split(',')]
out = dict(targets=TG, DMAX=DMAX, leaves={}); t_split = time.time()
for gi in TG:
    tid, l, cP = LV[gi]; box = l['box']; ltP = complex(*cP['lam']); acc = []
    # level 1 = the A88 kids (re-derived deterministically by the same A86 rule from the A86 centre), recursion below the failing ones
    S, ch = split4(box, cP['n'], (cP['z'][2], cP['z'][3])); ok = True
    for cb, bits in ch: ok = rec(cb, cP, ltP, [bits], gi, 1, acc) and ok
    # certified cover check: leaves of the recursion tree (certified boxes) must tile B exactly
    cert = [a for a in acc if a['certified']]; vol = lambda bx: float(np.prod([bb - a for a, bb in bx])); VB = vol(box)
    out['leaves'][str(gi)] = dict(tile=tid, S=S, parent_mu=Cc['leaves'][gi]['mu'], boxes=acc, n_boxes=len(acc), n_cert_boxes=len(cert), cert_volume_frac=sum(vol(a['box']) for a in cert) / VB, certified=bool(ok),
        min_cert_margin=float(1 - max(a['max_ub_over_mu'] for a in cert)) if cert else None)
    log('LEAF', gi, tid, 'certified', ok, 'cert boxes', len(cert), 'vol frac', out['leaves'][str(gi)]['cert_volume_frac'])
    json.dump(out, open(os.path.join(HERE, 'a89_leafsplit.json'), 'w'), indent=1, default=J)
out['split_wall_s'] = time.time() - t_split; out['b00_centre_evals'] = STAT['evals']
# ---- 72-orbit timing on leaf 268 (A86 centre + box, A86 mu): 2 (+-1,+-1) reps + 70 C-T orbit reps of the 140 smaller blocks
tid, l, cP = LV[268]; hw = [0.5 * (bb - a) for a, bb in l['box']]; muP = Cc['leaves'][268]['mu'] - 1e-5
BL4 = [i for i, k in enumerate(keys) if tuple(abs(int(v)) for v in k) == (1, 1)]
reps = []
for i, k in enumerate(keys):
    k = tuple(int(v) for v in k)
    if i == b00i or i in BL4: continue
    mk = tuple(-v for v in k)
    if mk not in kid: raise SystemExit('orbit partner missing %s' % (k,))
    if k >= mk: reps.append(i)
reps = sorted(reps, key=lambda i: -sizes[i])
t1 = time.time(); rows = []
for bb in reps:
    if time.time() - t1 > T72: break
    rows += blocks_on(cP['z'], hw, muP, [bb], early=False)
tsec = sum(x['sec'] for x in rows); rem_m = [int(sizes[i]) for i in reps[len(rows):]]
fit = [(math.log(x['m']), math.log(max(x['sec'], 1e-3))) for x in rows if x['m'] >= 50]
if len(fit) >= 3 and rem_m:
    A = np.array([[1, u] for u, v in fit]); p = np.linalg.lstsq(A, np.array([v for u, v in fit]), rcond=None)[0]; est_rem = float(sum(math.exp(p[0]) * mm ** p[1] for mm in rem_m))
else: p = [0.0, 0.0]; est_rem = 0.0 if not rem_m else None
main2 = [x for a in out['leaves'].values() for bx in a['boxes'] for x in bx.get('rows', [])]; sec_main2 = float(np.mean([x['sec'] for x in main2]) * 2) if main2 else None
per_leaf = (tsec + est_rem + (sec_main2 or 0)) if est_rem is not None else None
out['orbits72'] = dict(leaf=268, tile=tid, mu=muP, n_orbit_reps_small=len(reps), n_done=len(rows), sec_done=tsec, certified_done=int(sum(x['ub_over_mu'] < 1 for x in rows)),
    max_ub_over_mu_done=max(x['ub_over_mu'] for x in rows) if rows else None, fit_logsec_vs_logm=[float(v) for v in p], est_sec_remaining=est_rem, sec_main2_reps=sec_main2,
    est_sec_per_leaf_72=per_leaf, est_hours_277_leaves=per_leaf * 277 / 3600 if per_leaf else None, sizes_reps=[int(sizes[i]) for i in reps], top_rows=sorted(rows, key=lambda x: -x['ub_over_mu'])[:8])
import resource
out['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024; out['wall_s'] = time.time() - t00
out['label'] = 'nested-L4 + plain-Weyl + C-T pairing proved; numbers rigorous* (float); timings numeric; U(1)-false; ||W||^2=4.1114 (A64)'
json.dump(out, open(os.path.join(HERE, 'a89_leafsplit.json'), 'w'), indent=1, default=J)
try: os.remove(SF)
except Exception: pass
log('DONE72', json.dumps({k: v for k, v in out['orbits72'].items() if k not in ('top_rows', 'sizes_reps')}, default=J))
