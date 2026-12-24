"""A170 (a170_analyze.py): direct 4-corner test of the quarter-point layers of the 24-layer M_E cover (s_psi = pi/48):
Layers 5-6 (K = 5, 6, 7; psi = 29pi/48, 5pi/8, 31pi/48) and Layers 17-18 (K = 17, 18, 19; psi = 41pi/48, 7pi/8, 43pi/48),
all 4 corners.  22 of the 24 node witnesses (plus the K = 18 polishes at corners 01, 10, 11) are the pre-restart records of the
serial A170 run (chain.log lost in the box restart that cleared /tmp/ym35); they are embedded below verbatim and, where the
surviving logs/a170_admm_*.out still hold the run, cross-checked against the log's BEST line.  Corner 11 K = 18 was re-solved
after the restart (cold start, 64 it, + 32 it polish) and corner 11 K = 17, 19 were stepped from the polished K = 18 (+ 16 it polish);
their res.json metadata is read from /tmp/ym35/a170/meta.  Corner 00 comparison with A166 (J = 4 = K 6, J = 12 = K 18).  U(1)-false.
Corner LB/UB: rigorous* (float64) for each stored ADMM witness.  Schur closure / thresholds / cover model: numeric stand-in
(A165 Layer 0 Lambda(f), Layer 0 or A163 worst-layer M_psi, A162 FD curvature at E held fixed), not a certificate.
usage: META=/tmp/ym35/a170/meta OUTJ=a170_summary.json python3 -P a170_analyze.py"""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
META = os.environ.get('META', '/tmp/ym35/a170/meta')
OUTJ = os.path.join(HERE, os.environ.get('OUTJ', 'a170_summary.json'))
PI = math.pi; s0 = PI / 64.0
def J(p): return json.load(open(p))
def wit(p, src):  # psi field of res.json is the unused default; psi comes from GPATH

    d = J(p); b = d['best']
    return dict(source=src, file=p, psi=d['psi'], LB=b['LB'], UB=b['UB'], LB_it=b['LB_it'], UB_it=b['UB_it'],
                iters=d['iters'], rho0=d['rho0'], warm=d['warm'], warmZ=d.get('warmZ'),
                checks=[dict(it=c['it'], LB=c['LB'], UB=c['UB']) for c in d['checks']])

# ---------------- Schur model (A165 Layer 0 formula, as in a166/a167/a168_analyze.py) ----------------
mc = J(os.path.join(HERE, 'a165_macrocell.json')); L0 = mc['layers']['0_1']
D00 = mc['curvature_E_standin']['D00']; D11 = mc['curvature_E_standin']['D11']
M0 = L0['M_psi_max']; Mw = {b: max(J(os.path.join(HERE, 'a163_mpsi_E.json'))['psi_majorant_layers'][k][f'{b}|cert']
                                  for k in ('01', '12', '24', '46', '68')) for b in ('PP', 'PQ', 'QQ')}
Lam = {f: L0['by_f'][f]['Lam'] for f in L0['by_f']}
FS = sorted(Lam, key=float)
def detail(mmin, f, M, Wx, sp):
    Lm = Lam[f]; f = float(f); m = f * mmin
    edge = {b: Wx * Wx / 8.0 * (D00[b] + D11[b]) for b in ('PP', 'PQ', 'QQ')}
    psi = {b: sp * sp / 8.0 * M[b] for b in ('PP', 'PQ', 'QQ')}
    e = {b: edge[b] + psi[b] for b in edge}
    def loss(ee):
        den = Lm - m - ee['QQ']
        return None if den <= 0 else ee['PP'] + ee['PQ'] ** 2 / den
    tot = loss(e); redge = loss(edge); rpsi = loss(psi)
    cross_e = e['PQ'] ** 2 / (Lm - m - e['QQ'])
    return dict(f=f, m=m, Lam=Lm, W_over_s0=Wx / s0, s_psi=sp, e=e, e_edge_only=edge, e_psi_only=psi, denom=Lm - m - e['QQ'],
                schur_cross_PQ2_over_denom=cross_e, R_edge=redge, R_psi=rpsi, interaction=tot - redge - rpsi,
                R_total=tot, net_surplus=m - tot)
def surplus(mmin, f, M, Wx, sp): return detail(mmin, f, M, Wx, sp)['net_surplus']
def best(mmin, M, Wx, sp):
    vals = {f: surplus(mmin, f, M, Wx, sp) for f in FS}
    fb = max(vals, key=vals.get); return fb, vals[fb], vals
def wmax(mmin, M, sp):
    fb0, s_, _ = best(mmin, M, 0.0, sp)
    if s_ <= 0: return 0.0, fb0
    lo, hi = 0.0, 10.0 * s0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if best(mmin, M, mid, sp)[1] > 0: lo = mid
        else: hi = mid
    return lo, best(mmin, M, lo, sp)[0]
def closure(mmin, M, sp, Wt=3.0):
    out = {}
    f = '0.9'
    d = detail(mmin, f, M, Wt * s0, sp)
    lo, hi = 0.0, 10.0 * s0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if surplus(mmin, f, M, mid, sp) > 0: lo = mid
        else: hi = mid
    d['W_max_over_s0_at_f0.90'] = lo / s0
    out['f0.90'] = d
    fb, sb, vals = best(mmin, M, Wt * s0, sp)
    d = detail(mmin, fb, M, Wt * s0, sp); wm, fwm = wmax(mmin, M, sp)
    d['W_max_over_s0_optimised_f'] = wm / s0; d['f_at_Wmax'] = float(fwm); d['surplus_by_f'] = vals
    out['f_opt'] = d
    return out
def threshold(M, sp, Wt):
    lo, hi = 0.0, 1e-5
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if best(mid, M, Wt * s0, sp)[1] > 0: hi = mid
        else: lo = mid
    return hi
SP24 = PI / 48.0
thr = {f'W{Wt}_N24_{lab}': threshold(M, SP24, Wt) for Wt in (3.0, 1.5) for lab, M in (('L0Mpsi', M0), ('worstMpsi', Mw))}
def both(mmin): return dict(LB_min=mmin, L0Mpsi=closure(mmin, M0, SP24), worstMpsi=closure(mmin, Mw, SP24))

# ---------------- A170 witnesses ----------------
import re
CORNERS = ('00', '01', '10', '11')
KS = (5, 6, 7, 17, 18, 19)
PSILAB = {5: '29pi/48', 6: '5pi/8', 7: '31pi/48', 17: '41pi/48', 18: '7pi/8', 19: '43pi/48'}
def psiK(K): return PI / 2 + K * (PI / 48.0)
import json
PRE = {
'00': {'TA': -0.07363107781851075, 'TB': -0.859029241215959,
 'K5': {"LB": 3.5771091178725227e-06, "UB": 9.313592576513553e-06, "LB_it": 15, "PVL": 8.290133090382541e-19, "UB_it": 15, "Zperp": 3.9197846253013122e-16, "d": 4.082243793170172e-05},
 'K6': {"LB": 3.363460176525573e-06, "UB": 9.450591211232991e-06, "LB_it": 63, "PVL": 9.283472268909815e-19, "UB_it": 59, "Zperp": 3.4400826304074257e-16, "d": 4.18909142411714e-05},
 'K7': {"LB": 3.4725710644653867e-06, "UB": 1.4104969467330247e-05, "LB_it": 7, "PVL": 6.961430707475829e-19, "UB_it": 15, "Zperp": 3.5030703046738166e-16, "d": 5.974718067939883e-05},
 'K17': {"LB": 2.761607452150883e-06, "UB": 2.1017584087389155e-05, "LB_it": 7, "PVL": 5.456370442376681e-19, "UB_it": 15, "Zperp": 1.1986441705595797e-16, "d": 8.789461356977509e-05},
 'K18': {"LB": 2.60575419518719e-06, "UB": 2.396329344098004e-05, "LB_it": 63, "PVL": 1.0478923427030541e-18, "UB_it": 63, "Zperp": 9.33612911091282e-17, "d": 5.6947447954494226e-05},
 'K19': {"LB": 2.627650608760797e-06, "UB": 2.2617265032427913e-05, "LB_it": 7, "PVL": 5.545137668411712e-19, "UB_it": 15, "Zperp": 1.0919474661186912e-16, "d": 0.0001093355901644286}},
'01': {'TA': -0.07363107781851075, 'TB': -0.7117670855789375,
 'K5': {"LB": 3.4103485589591203e-06, "UB": 1.2934519926331013e-05, "LB_it": 3, "PVL": 5.925004521025321e-19, "UB_it": 15, "Zperp": 3.905006563687697e-16, "d": 8.361515466499613e-05},
 'K6': {"LB": 3.733122152334441e-06, "UB": 1.476634574473343e-05, "LB_it": 7, "PVL": 7.0044671135340385e-19, "UB_it": 23, "Zperp": 3.0156972281221265e-16, "d": 6.389398737586846e-05},
 'K7': {"LB": 3.6837051804340927e-06, "UB": 2.395925071474861e-05, "LB_it": 11, "PVL": 7.318700391191379e-19, "UB_it": 15, "Zperp": 2.603362952072833e-16, "d": 0.00011400710272791703},
 'K17': {"LB": 2.7085571168534455e-06, "UB": 1.826285732281478e-05, "LB_it": 3, "PVL": 5.269295828421405e-19, "UB_it": 15, "Zperp": 1.6489412896159214e-16, "d": 0.00010242526090587691},
 'K18': {"LB": 2.241514905598585e-06, "UB": 2.3795472168434653e-05, "LB_it": 23, "PVL": 6.521863287314894e-19, "UB_it": 23, "Zperp": 9.426271140886652e-17, "d": 7.47963274262897e-05},
 'K18p1': {"LB": 2.5647679420035325e-06, "UB": 1.948916186956747e-05, "LB_it": 15, "PVL": 6.389265564916502e-19, "UB_it": 15, "Zperp": 1.113608717368411e-16, "d": 5.357296025052479e-05},
 'K19': {"LB": 2.6078157836261878e-06, "UB": 1.9194268747440442e-05, "LB_it": 7, "PVL": 5.53947564325083e-19, "UB_it": 15, "Zperp": 1.5000356724847266e-16, "d": 0.00011278655987856658}},
'10': {'TA': +0.07363107781851075, 'TB': -0.859029241215959,
 'K5': {"LB": 3.814886891832045e-06, "UB": 7.3140636559254275e-06, "LB_it": 15, "PVL": 8.342814253004492e-19, "UB_it": 11, "Zperp": 4.387712105597836e-16, "d": 2.1454772141672017e-05},
 'K6': {"LB": 3.6400705837906127e-06, "UB": 1.011156946482406e-05, "LB_it": 23, "PVL": 9.788320160021832e-19, "UB_it": 23, "Zperp": 4.1395876175962727e-16, "d": 4.7949112781940794e-05},
 'K7': {"LB": 3.614492770188024e-06, "UB": 1.0611375160707158e-05, "LB_it": 3, "PVL": 6.358382999718935e-19, "UB_it": 15, "Zperp": 4.369503137154223e-16, "d": 4.820738509433503e-05},
 'K17': {"LB": 2.8949985841524437e-06, "UB": 1.3508631062137383e-05, "LB_it": 3, "PVL": 5.805158416235721e-19, "UB_it": 15, "Zperp": 3.181679170460372e-16, "d": 6.352022621645148e-05},
 'K18': {"LB": 2.4895451423600493e-06, "UB": 1.5766077243580585e-05, "LB_it": 7, "PVL": 5.688751597912346e-19, "UB_it": 23, "Zperp": 1.9512107904764844e-16, "d": 7.599496252442306e-05},
 'K18p1': {"LB": 2.597174276270596e-06, "UB": 1.2193811830389678e-05, "LB_it": 3, "PVL": 5.602931586681276e-19, "UB_it": 15, "Zperp": 2.685307413015459e-16, "d": 4.2742695408910535e-05},
 'K19': {"LB": 2.7378996229648054e-06, "UB": 1.216117995405021e-05, "LB_it": 3, "PVL": 6.111417344911528e-19, "UB_it": 15, "Zperp": 3.3525595426968785e-16, "d": 6.0878028522298905e-05}},
'11': {'TA': +0.07363107781851075, 'TB': -0.7117670855789375,
 'K5': {"LB": 3.323193610873497e-06, "UB": 1.3665219728565743e-05, "LB_it": 3, "PVL": 5.874935394014398e-19, "UB_it": 11, "Zperp": 3.2564793295605706e-16, "d": 8.192059288159248e-05},
 'K6': {"LB": 3.5927986893331947e-06, "UB": 1.678583183814999e-05, "LB_it": 11, "PVL": 7.807120268359812e-19, "UB_it": 23, "Zperp": 2.589920726247621e-16, "d": 9.133326176180781e-05},
 'K7': {"LB": 3.6774093829727226e-06, "UB": 2.0182637354125847e-05, "LB_it": 7, "PVL": 6.478836797781607e-19, "UB_it": 15, "Zperp": 2.7164464989800557e-16, "d": 9.914057688760105e-05},
 'K18': {"LB": 2.3918921837871863e-06, "UB": 2.3823959263060792e-05, "LB_it": 23, "PVL": 6.636780841931211e-19, "UB_it": 23, "Zperp": 1.0459841470672951e-16, "d": 8.567472917250312e-05},
 'K18p1': {"LB": 2.515611110851074e-06, "UB": 1.8169760502301374e-05, "LB_it": 7, "PVL": 5.60999082486693e-19, "UB_it": 15, "Zperp": 1.420170468297551e-16, "d": 5.553756567758333e-05}},
}
def log_checks(p):
    if not os.path.exists(p): return None, None
    t = open(p).read()
    ch = [json.loads(l[4:]) for l in t.splitlines() if l.startswith('CHK ')]
    m = re.findall(r'^BEST (.*)$', t, re.M)
    # drop duplicated final check
    out = []
    for c in ch:
        if out and out[-1]['it'] == c['it'] and out[-1]['LB'] == c['LB']: continue
        out.append(dict(it=c['it'], LB=c['LB'], UB=c['UB']))
    return out, (json.loads(m[0]) if m else None)

wit_nodes = {}   # (corner, K) -> list of witnesses
logcheck = {}
for c in CORNERS:
    for K in KS:
        ws = []
        for suf in (f'K{K}', f'K{K}p1'):
            if suf not in PRE[c]: continue
            b = PRE[c][suf]
            ch, lb = log_checks(os.path.join(HERE, 'logs', f'a170_admm_{c}_{suf}.out'))
            logcheck[f'{c}_{suf}'] = (None if lb is None else lb == b)
            ws.append(dict(source=f'A170 pre-restart admm_{c}_{suf}', psi=psiK(K), **b, checks=ch if lb == b else None))
        wit_nodes[(c, K)] = ws
# post-restart corner 11 runs
POST = {'K18': 'A170 post-restart admm_11_K18 (cold start, 64 it)',
        'K18p1': 'A170 post-restart admm_11_K18p1 (32 more it continued from K18)',
        'K17': 'A170 post-restart admm_11_K17 (16 it from polished K18p1)',
        'K17p1': 'A170 post-restart admm_11_K17p1 (16 more it continued from K17)',
        'K19': 'A170 post-restart admm_11_K19 (16 it from polished K18p1)',
        'K19p1': 'A170 post-restart admm_11_K19p1 (16 more it continued from K19)'}
for suf, src in POST.items():
    d = J(os.path.join(META, f'admm_11_{suf}.json')); b = d['best']; K = int(suf[1:3])
    ch = []
    for x in d['checks']:
        if ch and ch[-1]['it'] == x['it'] and ch[-1]['LB'] == x['LB']: continue
        ch.append(dict(it=x['it'], LB=x['LB'], UB=x['UB']))
    wit_nodes[('11', K)].append(dict(source=src, file=os.path.join(META, f'admm_11_{suf}.json'), psi=psiK(K), **b,
                                     iters=d['iters'], warm=d['warm'], warmZ=d.get('warmZ'), checks=ch))

nodes = {}
for (c, K), ws in wit_nodes.items():
    bw = max(ws, key=lambda w: w['LB'])
    nodes[f'{c}|{K}'] = dict(corner=c, K=K, psi=PSILAB[K], witnesses=ws, best_LB=bw['LB'], best_source=bw['source'])

# ---------------- layers ----------------
LAYERS = {5: (5, 6), 6: (6, 7), 17: (17, 18), 18: (18, 19)}
a166 = J(os.path.join(HERE, 'a166_summary.json'))['corner00_profile']['rows']
A166K = {6: 4, 18: 12}
layers = {}
for Lj, (Ka, Kb) in LAYERS.items():
    vals = {f'{c}|{K}': nodes[f'{c}|{K}']['best_LB'] for c in CORNERS for K in (Ka, Kb)}
    mmin = min(vals.values()); at = min(vals, key=vals.get)
    c00 = min(vals[f'00|{Ka}'], vals[f'00|{Kb}'])
    L = dict(psi_interval=[psiK(Lj), psiK(Lj + 1)], nodes_K=[Ka, Kb], values=vals, LB_min=mmin, LB_min_at=at,
             corner00_min=c00, ratio_4corner_min_over_corner00_min=mmin / c00,
             per_corner_min={c: min(vals[f'{c}|{Ka}'], vals[f'{c}|{Kb}']) for c in CORNERS},
             all_positive=all(v > 0 for v in vals.values()), closure_W3s0=both(mmin))
    L['closes_W3s0'] = all(L['closure_W3s0'][m]['f_opt']['net_surplus'] > 0 for m in ('L0Mpsi', 'worstMpsi'))
    for K, Jx in A166K.items():
        if K in (Ka, Kb):
            e = a166[Jx]
            L['A166_corner00_comparison'] = dict(K=K, J=Jx, A166_LB=e['LB'], A170_corner00_LB=nodes[f'00|{K}']['best_LB'],
                                                 A170_over_A166=nodes[f'00|{K}']['best_LB'] / e['LB'])
    layers[str(Lj)] = L

# pre-restart-only corner 11 K=18 value, for reference
pre11_18 = max(PRE['11']['K18']['LB'], PRE['11']['K18p1']['LB'])

# ---------------- 24-layer cover model ----------------
a169 = J(os.path.join(HERE, 'a169_summary.json'))
prof = a166; LBs = [e['LB'] for e in prof]
def lb_at(x):
    if x >= 16: return LBs[16]
    k = int(math.floor(x)); t = x - k
    return LBs[k] * (1 - t) + LBs[k + 1] * t
pinned = {0: (a169['layer0']['LB_min'], a169['ratios']['layer0']),
          11: (a169['layer11']['best']['LB_min'], a169['ratios']['layer11_4corner']),
          23: (a169['layer23_A168_LB_min'], a169['ratios']['layer23_A168'])}
for Lj in LAYERS:
    pinned[Lj] = (layers[str(Lj)]['LB_min'], layers[str(Lj)]['ratio_4corner_min_over_corner00_min'])
anchors = sorted(pinned)
def r_piecewise(j):
    for a, b in zip(anchors, anchors[1:]):
        if a <= j <= b:
            ra, rb = pinned[a][1], pinned[b][1]
            return ra + (rb - ra) * (j - a) / (b - a)
    raise ValueError(j)
r0 = pinned[0][1]; r23 = pinned[23][1]; r11 = pinned[11][1]
def r_lin(j): return r0 + (r23 - r0) * j / 23.0
def r_l011(j): return r0 + (r11 - r0) * j / 11.0 if j <= 11 else r11 + (r23 - r11) * (j - 11) / 12.0
def layer_table(rfun, M):
    N = 24; sp = SP24; rows_ = []
    for j in range(N):
        xa, xb = 16.0 * j / N, 16.0 * (j + 1) / N
        pts = [xa, xb] + [float(k) for k in range(17) if xa < k < xb]
        c00 = min(lb_at(x) for x in pts)
        rr = rfun(j); mmin = c00 * rr
        direct = j in pinned
        if direct: mmin = pinned[j][0]
        wm, fwm = wmax(mmin, M, sp); fb, s3, _ = best(mmin, M, 3.0 * s0, sp)
        rows_.append(dict(layer=j, corner00_min_LB_on_layer=c00, ratio=rr, mmin=mmin, direct=direct, W_max_over_s0=wm / s0,
                          f_at_Wmax=float(fwm), surplus_W3s0=s3, best_f_W3s0=float(fb)))
    return dict(M_psi='Layer0_A165' if M is M0 else 'A163_E_worst_layer', layers=rows_,
                min_W_max_over_s0=min(r['W_max_over_s0'] for r in rows_),
                min_W_max_layer=min(rows_, key=lambda r: r['W_max_over_s0'])['layer'],
                min_surplus_W3s0=min(r['surplus_W3s0'] for r in rows_),
                failing_layers=[r['layer'] for r in rows_ if r['W_max_over_s0'] < 3.0])
models = {}
for mode, rf in (('piecewise_measured_anchors', r_piecewise), ('lin_L0_L23', r_lin), ('lin_L0_L11_L23', r_l011)):
    for lab, M in (('L0Mpsi', M0), ('worstMpsi', Mw)):
        models[f'{mode}_{lab}'] = dict(mode=mode, **layer_table(rf, M))
# check reproduction of A169 cover model on its pinned set
repro = {}
for mode in ('lin_L0_L23', 'lin_L0_L11_L23'):
    for lab in ('L0Mpsi', 'worstMpsi'):
        k = f'{mode}_{lab}'
        repro[k] = max(abs(a['W_max_over_s0'] - b['W_max_over_s0']) for a, b in zip(models[k]['layers'], a169['models'][k]['layers']) if a['layer'] not in LAYERS)

out = dict(tag='U(1)-false',
    rigor=dict(corner_LB_UB='rigorous* (float64): lambda_min(Gprime + L) / dual bound of stored ADMM witness, unenclosed LAPACK',
               schur_and_model='numeric stand-in: A165 Layer 0 Lambda(f), Layer 0 corner-max or A163 E worst-layer M_psi, A162 FD curvature at E'),
    thresholds_LB_min=thr, nodes=nodes, layers=layers,
    corner11_K18_pre_restart_best=pre11_18,
    pre_restart_log_crosscheck=logcheck,
    pinned_layers={str(k): dict(LB_min=v[0], ratio=v[1]) for k, v in pinned.items()},
    model_inputs=dict(Lambda_by_f=Lam, M_psi_Layer0_cornermax=M0, M_psi_A163_E_worst=Mw, D00=D00, D11=D11),
    a169_model_reproduction_max_abs_diff_Wmax=repro, models=models)
json.dump(out, open(OUTJ, 'w'), indent=1)

print('thresholds', {k: '%.4e' % v for k, v in thr.items()})
for c in CORNERS:
    for K in KS:
        nd = nodes[f'{c}|{K}']
        for w in nd['witnesses']:
            print('  ', c, K, w['source'], 'LB %.6e UB %.4e LB_it %s' % (w['LB'], w['UB'], w['LB_it']),
                  '' if not w['checks'] else [(x['it'], '%.3e' % x['LB']) for x in w['checks']])
for Lj, L in layers.items():
    print('Layer', Lj, 'LB_min %.6e at %s; c00 %.6e; ratio %.6f; closes %s' % (L['LB_min'], L['LB_min_at'], L['corner00_min'], L['ratio_4corner_min_over_corner00_min'], L['closes_W3s0']), L['per_corner_min'], L.get('A166_corner00_comparison'))
    for Mv in ('L0Mpsi', 'worstMpsi'):
        for fl in ('f0.90', 'f_opt'):
            d = L['closure_W3s0'][Mv][fl]
            print('    ', Mv, fl, 'f %.2f m %.4e Lam %.4e R_edge %.4e R_psi %.4e cross %.4e inter %.4e R %.4e surplus %+.4e Wmax_opt %.4f Wmax_f09 %.4f' % (
                d['f'], d['m'], d['Lam'], d['R_edge'], d['R_psi'], d['schur_cross_PQ2_over_denom'], d['interaction'], d['R_total'], d['net_surplus'],
                d.get('W_max_over_s0_optimised_f', float('nan')), d.get('W_max_over_s0_at_f0.90', float('nan'))))
print('logcheck', logcheck)
print('repro', repro)
for k, m in models.items():
    print(k, 'minWmax=%.4f (layer %d) minSurplus=%+.3e fails=%s' % (m['min_W_max_over_s0'], m['min_W_max_layer'], m['min_surplus_W3s0'], m['failing_layers']))
    print('   Wmax:', ' '.join('%.3f' % r['W_max_over_s0'] for r in m['layers']))
    print('   mmin:', ' '.join('%.3e' % r['mmin'] for r in m['layers']))
    print('   ratio:', ' '.join('%.3f' % r['ratio'] for r in m['layers']))
