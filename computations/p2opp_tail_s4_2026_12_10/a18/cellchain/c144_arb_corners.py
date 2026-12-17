# PORTED by cellchain/port.py from ../a144_arb_corners.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A144 (a144_arb_corners.py): arb upgrade of every A140 multi-affine corner certificate.  U(1)-false.
For each A140 corner record (layer [JA, JB], psi-grid point j, corner s = (+-1, +-1)) in /tmp/ym35/a140/aff_JA_JB.jsonl (read-only), the block
Y = E_L^T M(dl) Wp (D^2 G_s) Wp^T M(dl)^T E_L is regenerated exactly as a140_psi_term.stage_layer4 / a143_tasks regen (deterministic, inputs read-only:
/tmp/ym35/a130 acc.bin/W.bin/ev.npy, a110-a116 witnesses, a139 Omt.bin) and the value A140 feeds into stage_final (cR[B] = the a116_lib.cert op-norm bound,
B in PP, PQ, QQ) is re-certified in arb (python-flint, prec 53):
  PP, QQ (square, symmetric): lam_min(mu I -+ Y_B) >= s - ||E||_F, where mu I -+ Y_B - s I = L L^T + E, L = float Cholesky factor, E enclosed in arb
          (A built in arb from the binary64 entries and mu); ||E||_2 <= ||E||_F (Weyl, proved).  arb_ub = mu - min(lb_+, lb_-) >= ||Y_B||_op.
  PQ (rectangular X, r x q, q <= r): G = X^T X formed in arb (exact enclosure), lam_min(mu^2 I - G) >= s - ||E||_F likewise, arb_ub = sqrt(mu^2 - lb) >= ||X||_op.
  shift s = lam_f - max(1e-3 |lam_f|, 1e-16 scale) (lam_f = float eigvalsh), so arb_ub sits ~0.1% of the float gap above the float op norm.
Status of each journal line: rigorous (arb) for ||Y_B||_op GIVEN the regenerated binary64 Y as exact input (the regeneration itself is float64, rigorous*).
Stages: run (driver; serial child per corner; between corners, if /tmp/ym35/a144/summarize.req exists, runs summary) | corner JA JB j s0 s1 | summary."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource, subprocess
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE); PI = math.pi
OD = f'{K.sd("a144")}'; os.makedirs(OD, exist_ok=True); JR = f'{OD}/journal.jsonl'; ER = f'{OD}/errors.jsonl'; t00 = time.time()
A140 = f'{K.sd("a140")}'; ORDER = [(2, 4), (4, 6), (6, 8), (0, 1), (1, 2)]; LN = {(0, 1): 'L1', (1, 2): 'L2', (2, 4): 'L3', (4, 6): 'L4', (6, 8): 'L5'}
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
def key(JA, JB, j, s, B): return f'{JA}_{JB}|{float(j):.12g}|{s[0]}_{s[1]}|{B}'
def items():
    out = []
    for JA, JB in ORDER:
        for l in open(f'{A140}/aff_{JA}_{JB}.jsonl'):
            o = json.loads(l); out.append((JA, JB, o['j'], tuple(o['s']), o['cR'], o['rank'], o['psi']))
    return out
def done_keys():
    return set(json.loads(l)['key'] for l in open(JR)) if os.path.exists(JR) else set()
def upper(x): return (abs(float(x.mid())) + float(x.rad())) * (1 + 2 ** -50) + 1e-300
def lower(x): return float(x.mid()) - float(x.rad()) * (1 + 2 ** -50) - abs(float(x.mid())) * 2 ** -51 - 1e-300
def lam_lb(getA, Af, scale):
    """Af: float matrix; getA(i, j): arb enclosure of the exact A_ij.  Returns dict with arb lower bound on lam_min(A)."""
    from flint import arb_mat, arb
    m = Af.shape[0]; lf = float(np.linalg.eigvalsh(Af)[0]); gap = max(1e-3 * abs(lf), 1e-16 * scale); s = lf - gap; L = None; tries = 0
    while L is None:
        try: L = np.linalg.cholesky(Af - s * np.eye(m))
        except np.linalg.LinAlgError:
            gap *= 10; s = lf - gap; tries += 1
            if tries > 8: raise
    t = time.time(); LTa = arb_mat(L.T.tolist()); fro2 = arb(0); BS = 128; as_ = arb(s)
    for r0 in range(0, m, BS):
        r1 = min(m, r0 + BS); P = arb_mat(L[r0:r1].tolist()) * LTa
        for i in range(r1 - r0):
            gi = r0 + i
            for jx in range(m):
                a = getA(gi, jx)
                if jx == gi: a = a - as_
                e = a - P[i, jx]; u = abs(e); fro2 += u * u
        del P
    frof = upper(arb(upper(fro2)).sqrt()); lb = lower(arb(s) - arb(frof))
    return dict(shift_s=s, shift_gap=gap, chol_retries=tries, float_lam_min=lf, E_fro_upper=frof, arb_lam_min_lb=lb, t_arb=round(time.time() - t, 1))
def cert_block(B, X, mu):
    from flint import arb_mat, arb
    t = time.time(); res = dict(block=B, shape=list(X.shape), mu_A140=mu)
    if B in ('PP', 'QQ'):
        ev = np.linalg.eigvalsh(X); res['float_opnorm'] = float(max(-ev[0], ev[-1])); amu = arb(mu); sides = {}
        for sgn, nm in ((+1, 'minus'), (-1, 'plus')):
            Af = mu * np.eye(X.shape[0]) - sgn * X
            def getA(i, j, X=X, sgn=sgn):
                a = arb(float(-sgn * X[i, j])); return a + amu if i == j else a
            sides[nm] = lam_lb(getA, Af, mu)
        res['sides'] = sides; lbm = min(sides['minus']['arb_lam_min_lb'], sides['plus']['arb_lam_min_lb'])
        res['arb_ub'] = upper(arb(mu) - arb(lbm))
    else:
        if X.shape[1] > X.shape[0]: X = X.T
        sv = np.linalg.svd(X, compute_uv=False); res['float_opnorm'] = float(sv[0])
        t1 = time.time(); Ga = arb_mat(X.T.tolist()) * arb_mat(X.tolist()); res['t_gram_arb'] = round(time.time() - t1, 1)
        amu2 = arb(mu) * arb(mu); Af = mu * mu * np.eye(X.shape[1]) - X.T @ X
        def getA(i, j):
            g = Ga[i, j]; return amu2 - g if i == j else -g
        sd = lam_lb(getA, Af, mu * mu); res['sides'] = {'gram': sd}; del Ga
        res['arb_ub'] = upper((amu2 - arb(sd['arb_lam_min_lb'])).sqrt())
    res['ratio_arb_over_A140'] = res['arb_ub'] / mu; res['ratio_arb_over_float_opnorm'] = res['arb_ub'] / res['float_opnorm'] if res['float_opnorm'] > 0 else None
    res['pass'] = bool(res['arb_ub'] <= mu); res['excess_over_A140'] = max(0.0, res['arb_ub'] - mu); res['t_block'] = round(time.time() - t, 1)
    return res
def stage_corner(JA, JB, j, sg):
    import c140_psi_term as P, a116_lib as L6, flint
    from a114_lib import kop, u_left
    ref = [x for x in items() if x[0] == JA and x[1] == JB and abs(x[2] - j) < 1e-12 and x[3] == sg][0]; cR = ref[4]
    dk = done_keys(); todo = [B for B in ('QQ', 'PQ', 'PP') if key(JA, JB, j, sg, B) not in dk]
    if not todo: return
    n = P.n; tr = time.time()
    C = K.corners(JA, JB)   # cellcfg: edge corners (weight 2) + interior corners (weight 1), same insertion order as the C1 original
    E, r = L6.basis(C); assert r == ref[5], (r, ref[5])
    ev = np.load(f'{P.AD}/ev.npy'); Pm = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{P.AD}/W.bin').reshape(n, n)
    dl = j * PI / 16; psi = PI / 2 + dl; M, kb = kop(u_left(dl)[0]); EW = np.ascontiguousarray((W.T @ (M.T @ E))[Pm]); del M, W, E
    c0 = [1.0 if f == 0 else (math.cos(f * psi) if 'cos' in P.MO[i] else math.sin(f * psi)) for i, f in enumerate(P.FR)]
    c1 = [0.0 if f == 0 else (-f * math.sin(f * psi) if 'cos' in P.MO[i] else f * math.cos(f * psi)) for i, f in enumerate(P.FR)]
    c2 = [-f * f * c0[i] for i, f in enumerate(P.FR)]
    G0 = np.zeros((n, n)); G1 = np.zeros((n, n)); G2 = np.zeros((n, n))
    for k in P.AFF:
        w = sg[0] ** k[0] * sg[1] ** k[1]
        for i in range(9):
            Mi = P.read_mode(k, i); G0 += (w * c0[i]) * Mi; G1 += (w * c1[i]) * Mi; G2 += (w * c2[i]) * Mi; del Mi
    Dg = G2 + 2 * P.ad(G1) + P.ad(P.ad(G0)); del G0, G1, G2
    Y = EW.T @ (Dg @ EW); del Dg, EW; Y = 0.5 * (Y + Y.T)
    blocks = {'PP': np.ascontiguousarray(Y[:r, :r]), 'PQ': np.ascontiguousarray(Y[:r, r:]), 'QQ': np.ascontiguousarray(Y[r:, r:])}; del Y
    t_regen = round(time.time() - tr, 1); log('regen', JA, JB, j, sg, 'rank', r, t_regen, 's')
    for B in todo:
        X = blocks.pop(B); res = cert_block(B, X, cR[B]); del X
        row = dict(key=key(JA, JB, j, sg, B), layer=LN[(JA, JB)], JA=JA, JB=JB, j=j, psi=psi, s=list(sg), rank=r, t_regen_s=t_regen, **res,
                   flint=flint.__version__, prec=53, maxrss_MiB=rss(), memavail_MiB=mem(), at=time.strftime('%Y-%m-%dT%H:%M:%S%z'),
                   tag='U(1)-false; rigorous (arb) given the regenerated binary64 block')
        open(JR, 'a').write(json.dumps(row) + '\n'); log('cert', row['key'], 'mu %.6e arb %.6e float %.6e ratio %.6f pass %s' % (cR[B], res['arb_ub'], res['float_opnorm'], res['ratio_arb_over_A140'], res['pass']))
def stage_summary():
    import c140_psi_term as P, shutil
    J = [json.loads(l) for l in open(JR)] if os.path.exists(JR) else []; jd = {x['key']: x for x in J}; its = items(); total = 3 * len(its)
    mix = f'{OD}/mix'; base = f'{OD}/base'
    for dd, use in ((base, False), (mix, True)):
        os.makedirs(dd, exist_ok=True)
        for f in ('dsup.jsonl', 'dsup4.jsonl'): shutil.copy(f'{A140}/{f}', f'{dd}/{f}')
        for JA, JB in ORDER:
            with open(f'{dd}/aff_{JA}_{JB}.jsonl', 'w') as fo:
                for l in open(f'{A140}/aff_{JA}_{JB}.jsonl'):
                    o = json.loads(l)
                    if use:
                        for B in ('PP', 'PQ', 'QQ'):
                            kk = key(JA, JB, o['j'], o['s'], B)
                            if kk in jd: o['cR'][B] = max(jd[kk]['arb_ub'], 0.0) if jd[kk]['pass'] else jd[kk]['arb_ub']
                    fo.write(json.dumps(o) + '\n')
    out = {}
    for dd in (base, mix):
        P.OD = dd; P.stage_final(); out[dd] = json.load(open(f'{dd}/stage_final.json'))['layers']
    ref = json.load(open(f'{A140}/stage_final.json'))['layers']; lay = {}
    for (JA, JB), nm in LN.items():
        ks = [key(*x[:4], B) for x in its if (x[0], x[1]) == (JA, JB) for B in ('PP', 'PQ', 'QQ')]
        lay[nm] = dict(blocks_total=len(ks), blocks_arb=sum(k in jd for k in ks), blocks_float=sum(k not in jd for k in ks),
                       surplus_A140_float=ref[nm]['min_surplus'], surplus_rerun_all_float=out[base][nm]['min_surplus'],
                       surplus_mixed=out[mix][nm]['min_surplus'], surplus_change=out[mix][nm]['min_surplus'] - ref[nm]['min_surplus'],
                       status_mixed=out[mix][nm]['status'], inputs=('corner blocks: arb where blocks_arb, else rigorous* (float64); K4op, REST, ERR_psi, (t0,t1) Eg grid, m/Lam shifts: rigorous* (float64) as in A140'),
                       fully_arb_corners=(sum(k in jd for k in ks) == len(ks)))
    worst = max(J, key=lambda x: x['ratio_arb_over_A140']) if J else None
    S = dict(addendum=144, tag='U(1)-false', partial=len(jd) < total, n_done=len(jd), n_total=total, all_pass=all(x['pass'] for x in J),
             n_fail=sum(not x['pass'] for x in J), worst_ratio_arb_over_A140=worst['ratio_arb_over_A140'] if worst else None, worst_key=worst['key'] if worst else None,
             min_ratio_arb_over_A140=min(x['ratio_arb_over_A140'] for x in J) if J else None,
             max_ratio_arb_over_float_opnorm=max(x['ratio_arb_over_float_opnorm'] for x in J if x['ratio_arb_over_float_opnorm']) if J else None,
             max_E_fro=max(sd['E_fro_upper'] for x in J for sd in x['sides'].values()) if J else None,
             by_block={B: dict(n=sum(x['block'] == B for x in J), max_ratio=max([x['ratio_arb_over_A140'] for x in J if x['block'] == B], default=None),
                               mean_t_block_s=(sum(x['t_block'] for x in J if x['block'] == B) / max(1, sum(x['block'] == B for x in J)))) for B in ('PP', 'PQ', 'QQ')},
             max_rss_MiB=max((x['maxrss_MiB'] for x in J), default=None), min_memavail_MiB=min((x['memavail_MiB'] for x in J), default=None),
             layers=lay, journal=JR, generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'), records=J)
    json.dump(S, open(K.out('a144_arb_corners.json'), 'w'), indent=1)
    log('SUMMARY', json.dumps({k: v for k, v in S.items() if k not in ('records',)}))
def stage_run():
    its = items(); log('driver: corners', len(its))
    for JA, JB, j, sg, cR, rk, psi in its:
        if os.path.exists(f'{OD}/summarize.req'):
            os.remove(f'{OD}/summarize.req'); subprocess.run([sys.executable, '-P', os.path.abspath(__file__), 'summary'], check=False)
        dk = done_keys()
        if all(key(JA, JB, j, sg, B) in dk for B in ('PP', 'PQ', 'QQ')): continue
        p = subprocess.run([sys.executable, '-P', os.path.abspath(__file__), 'corner', str(JA), str(JB), repr(j), str(sg[0]), str(sg[1])])
        if p.returncode != 0:
            open(ER, 'a').write(json.dumps(dict(JA=JA, JB=JB, j=j, s=list(sg), rc=p.returncode, at=time.strftime('%Y-%m-%dT%H:%M:%S%z'))) + '\n'); log('child failed', JA, JB, j, sg, p.returncode)
    subprocess.run([sys.executable, '-P', os.path.abspath(__file__), 'summary'], check=False); log('driver done')
if __name__ == '__main__':
    a = sys.argv[1]
    if a == 'run': stage_run()
    elif a == 'corner': stage_corner(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), (int(sys.argv[5]), int(sys.argv[6])))
    elif a == 'summary': stage_summary()
