"""A88 Goal 1b (a88_leafsplit.py): (+-1,+-1) block dominance on the A87-failing V_pi0 leaves by BLOCK-ONLY refinement (the A86 tube cover is NOT modified).  U(1)-false.
For a failing leaf B (A86 centre z_P, eigenvalue lt_P, contour radius rho_P) split B by bisection in the complex coordinate chosen by the A86 rule (2 real coords -> 4 kids).
For each kid K: fresh b00 centre (A82-A86 centre(): lt_K, rho_K, certified s_K, Cholesky derivative bounds), leaf Taylor d_K < s_K (A86 leafdata), residual e_K (A83 L2),
inner disc r_K = d_K (rho_K + e_K)/s_K + e_K (L3), mu_K = |lt_K| - r_K - 1e-5 (same rounding slack as A87).
BRANCH IDENTITY (L4, nested form, proved): K is inside B, so for z_K the open disc of Gamma_P holds exactly one eigenvalue of T(z_K), the A86 Perron branch; if |lt_K - lt_P| + e_K < rho_P
then the eigenvalue of T(z_K) in Gamma_K (within e_K of lt_K) IS that branch, and by L4's open-closed argument on K the kid's branch = Perron branch on all of K, so |lam_Perron| >= mu_K on K.
Blocks: A87 plain-Weyl lemma ub_b = C_b + ferr_b + Delta_b on K vs mu_K, for b = (1,1), (1,-1) only (A88 C-T pairing lemma: (-1,-1), (-1,1) have identical bounds).
Also: 140-block plain-Weyl wall-clock on one leaf (timing, WALLCAP140).  rigorous* (float); ||W||^2 = 4.1114 (A64) caveat applies downstream."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('OUT82', '/tmp/ym35/a88')
SRC = open(os.path.join(HERE, 'a86_split.py')).read().split('# ---- A86 SURGICAL SPLIT')[0]; exec(compile(SRC, 'a86_split_head', 'exec'))
BS = open(os.path.join(HERE, 'a87_blocks.py')).read(); BS = BS[BS.index('nb = len(keys)'):BS.index('# ---------- (i) corners')]; exec(compile(BS, 'a87_blocks_funcs', 'exec'))
b00i = b
WC = float(os.environ.get('WALLCAP1', '600')); T140 = float(os.environ.get('WALLCAP140', '150'))
kid = {tuple(k): i for i, k in enumerate(keys)}; B2 = [kid[(1, 1)], kid[(1, -1)]]
ck = json.load(open('/tmp/ym35/a86/tube_ckpt.json')); Cc = json.load(open(os.path.join(HERE, 'a86_tube_certify.json')))
LV = []
for tid, t in ck['done'].items():
    for l in t['leaves']: LV.append((tid, l, t['cents'][l['c']]))
def blocks_on(z, hw, mu, blist):
    r0 = math.hypot(hw[0], hw[2]); r1 = math.hypot(hw[1], hw[3]); rows = []
    for bb in blist:
        tb = time.time(); T, Dd, AFb, ferr = build(bb, z, ders=True); C, est = norm2_cert(T); nF = {k: float(np.linalg.norm(v)) for k, v in Dd.items()}; del Dd, T
        rem = sum(w * (math.expm1(q0 * r0 + q1 * r1) - (q0 * r0 + q1 * r1) - (q0 * r0 + q1 * r1) ** 2 / 2) for q0, q1, w in AFb)
        dl = r0 * nF['d0'] + r1 * nF['d1'] + (r0 * r0 * nF['d00'] + 2 * r0 * r1 * nF['d01'] + r1 * r1 * nF['d11']) / 2 + rem
        ub = C + ferr + dl; rows.append(dict(key=[int(v) for v in keys[bb]], m=sizes[bb], C_cert=C, Delta=dl, ub=ub, ub_over_mu=ub / mu if mu > 0 else float('inf'), sec=time.time() - tb))
    return rows
TG = [int(v) for v in os.environ.get('TARGETS', '263,272,267,268,212').split(',')]
out = dict(targets=TG, leaves={}); t_split = time.time()
for gi in TG:
    if time.time() - t00 > WC: log('WALLCAP before', gi); break
    tid, l, cP = LV[gi]; box = l['box']; hw = [0.5 * (bb - a) for a, bb in l['box']]; y = (cP['z'][2], cP['z'][3])
    p0 = D_an(wts(y), cP['n'], 0.5 * math.hypot(hw[0], hw[2]), math.hypot(hw[1], hw[3])); p1 = D_an(wts(y), cP['n'], math.hypot(hw[0], hw[2]), 0.5 * math.hypot(hw[1], hw[3]))
    S = [0, 2] if p0 <= p1 else [1, 3]; ltP = complex(*cP['lam']); kids = []
    for bits in np.ndindex(2, 2):
        cb = [list(x) for x in box]
        for j, bt in zip(S, bits):
            a, bb = box[j]; mid = 0.5 * (a + bb); cb[j] = [a, mid] if bt == 0 else [mid, bb]
        zK = tuple(0.5 * (a + bb) for a, bb in cb); hK = [0.5 * (bb - a) for a, bb in cb]
        c = centre(zK, ltP); ld = leafdata(c, hK); lt = abs(complex(*c['lam']))
        x0, x1, y0, y1 = zK; w = np.exp(1j * (QQ[:, 0] * (x0 + 1j * y0) + QQ[:, 1] * (x1 + 1j * y1))); erT = 4 * (NQ + 4) * EPS * float(np.abs(w) @ AF)
        resc = c['res'] + erT + 10 * m * EPS * (c['TF'] + lt) + 1e-14; e = resc * c['rho'] / (c['s'] - resc)
        if ld is None: kids.append(dict(box=cb, accepted=False)); continue
        r = ld['d'] * (c['rho'] + e) / c['s'] + e; mu = lt - r - 1e-5
        br = abs(complex(*c['lam']) - ltP) + e < cP['rho']
        rows = blocks_on(zK, hK, mu, B2)
        k = dict(box=cb, z=list(zK), lam=c['lam'], rho=c['rho'], s=c['s'], d=ld['d'], e=e, r_in=r, mu=mu, branch_same=bool(br), rows=rows,
                 max_ub_over_mu=max(x['ub_over_mu'] for x in rows), certified=bool(br and all(x['ub_over_mu'] < 1 for x in rows)))
        kids.append(k); log('KID', gi, tid, bits, 'mu %.4f r_in %.4f branch %s ub/mu %.4f cert %s' % (mu, r, br, k['max_ub_over_mu'], k['certified']))
    out['leaves'][str(gi)] = dict(tile=tid, S=S, parent_mu=Cc['leaves'][gi]['mu'], kids=kids, certified=all(k.get('certified', False) for k in kids))
    log('LEAF', gi, tid, 'certified', out['leaves'][str(gi)]['certified'])
    json.dump(out, open(os.path.join(HERE, 'a88_leafsplit.json'), 'w'), indent=1)
out['split_wall_s'] = time.time() - t_split
# ---- 140-block timing on one worst leaf (7_0.10 leaf 268 centre and box), plain-Weyl lemma vs A86 mu
tid, l, cP = LV[268]; hw = [0.5 * (bb - a) for a, bb in l['box']]; muP = Cc['leaves'][268]['mu'] - 1e-5
BL4 = [i for i, k in enumerate(keys) if tuple(abs(v) for v in k) == (1, 1)]; others = sorted([i for i in range(len(keys)) if i != b00i and i not in BL4], key=lambda i: -sizes[i])
t1 = time.time(); rows = []
for bb in others:
    if time.time() - t1 > T140: break
    rows += blocks_on(cP['z'], hw, muP, [bb])
done_m = [x['m'] for x in rows]; tsec = sum(x['sec'] for x in rows)
rem_m = [sizes[i] for i in others[len(rows):]]
# extrapolate remaining by fitted sec ~ a m^p (on done blocks with m >= 50)
fit = [(math.log(x['m']), math.log(max(x['sec'], 1e-3))) for x in rows if x['m'] >= 50]
if len(fit) >= 3:
    A = np.array([[1, u] for u, v in fit]); p = np.linalg.lstsq(A, np.array([v for u, v in fit]), rcond=None)[0]; est_rem = sum(math.exp(p[0]) * mm ** p[1] for mm in rem_m)
else: p = [0, 0]; est_rem = None
out['blocks140'] = dict(leaf=268, tile=tid, mu=muP, n_done=len(rows), n_total=len(others), sec_done=tsec, certified_done=sum(x['ub_over_mu'] < 1 for x in rows), max_ub_over_mu_done=max(x['ub_over_mu'] for x in rows) if rows else None,
    fit_logsec_vs_logm=[float(v) for v in p], est_sec_remaining=est_rem, est_sec_per_leaf_140=(tsec + est_rem) if est_rem is not None else None, top_rows=sorted(rows, key=lambda x: -x['ub_over_mu'])[:6])
import resource
out['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024; out['wall_s'] = time.time() - t00
out['label'] = 'nested-L4 + plain-Weyl proved; numbers rigorous* (float); timings numeric; U(1)-false; ||W||^2=4.1114 (A64)'
json.dump(out, open(os.path.join(HERE, "a88_leafsplit.json"), "w"), indent=1, default=float); os.remove(SF); log('DONE140', json.dumps({k: v for k, v in out['blocks140'].items() if k != 'top_rows'}))
