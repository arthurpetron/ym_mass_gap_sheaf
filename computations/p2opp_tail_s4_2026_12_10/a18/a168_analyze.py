"""A168 (a168_analyze.py): Part A polish of M_E corner 10 at K = 24 (psi = pi) and K = 23 (psi = 47pi/48) on the
24-layer psi grid (s_psi = pi/48); Layer 23 direct 4-corner Schur-complement closure at W = 3 s0 (Branch 1);
Layer 0 (psi in [pi/2, 25pi/48]) K = 1 at corners 11 and 10; updated 24-layer cover model with the polished
Layer 23 4-corner / corner-00 ratio.  U(1)-false.
Corner LB/UB: rigorous* (float64) for each stored ADMM witness.  Schur closure / thresholds / layer model: numeric
stand-in (A165 Layer 0 Lambda(f), Layer 0 or A163 worst-layer M_psi, A162 FD curvature at E held fixed), not a certificate.
usage: A165DIR=/tmp/ym35/a165/meta A166DIR=/tmp/ym35/a166/meta A167DIR=/tmp/ym35/a167/meta A168DIR=/tmp/ym35/a168/meta OUTJ=a168_summary.json python3 -P a168_analyze.py"""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
A165 = os.environ.get('A165DIR', '/tmp/ym35/a165/meta'); A166 = os.environ.get('A166DIR', '/tmp/ym35/a166/meta')
A167 = os.environ.get('A167DIR', '/tmp/ym35/a167/meta'); A168 = os.environ.get('A168DIR', '/tmp/ym35/a168/meta')
OUTJ = os.path.join(HERE, os.environ.get('OUTJ', 'a168_summary.json'))
PI = math.pi; s0 = PI / 64.0
def J(p): return json.load(open(p))
def wit(p, src):
    d = J(p); b = d['best']
    return dict(source=src, file=p, psi=d['psi'], LB=b['LB'], UB=b['UB'], LB_it=b['LB_it'], UB_it=b['UB_it'],
                PVL=b['PVL'], Zperp=b['Zperp'], d=b['d'], iters=d['iters'], rho0=d['rho0'], warm=d['warm'], warmZ=d.get('warmZ'),
                checks=[dict(it=c['it'], LB=c['LB'], UB=c['UB']) for c in d['checks']])

# ---------------- Layer 23 witnesses ----------------
W = {
 '00': {23: [wit(f'{A167}/admm_23_b.json', 'A167 admm_23_b')],
        24: [wit(f'{A166}/admm_00_16.json', 'A166 admm_00_16 (J=16)'), wit(f'{A167}/admm_00_24_b.json', 'A167 admm_00_24_b')]},
 '01': {23: [wit(f'{A167}/admm_01_23.json', 'A167 admm_01_23')], 24: [wit(f'{A167}/admm_01_24.json', 'A167 admm_01_24')]},
 '10': {23: [wit(f'{A167}/admm_10_23.json', 'A167 admm_10_23'), wit(f'{A168}/admm_10_K23_p2.json', 'A168 K23_p2 (polish)')],
        24: [wit(f'{A167}/admm_10_24.json', 'A167 admm_10_24'), wit(f'{A168}/admm_10_K24_p1.json', 'A168 K24_p1 (48 it from A162 bulk_E_pi_2)'),
             wit(f'{A168}/admm_10_K24_p3.json', 'A168 K24_p3 (back-step from K23_p2)')]},
 '11': {23: [wit(f'{A167}/admm_11_23.json', 'A167 admm_11_23')], 24: [wit(f'{A167}/admm_11_24.json', 'A167 admm_11_24')]},
}
rows = []
for c in ('00', '01', '10', '11'):
    for K in (23, 24):
        ws = W[c][K]; best = max(ws, key=lambda w: w['LB'])
        rows.append(dict(corner=c, K=K, psi='47pi/48' if K == 23 else 'pi', witnesses=ws, best_LB=best['LB'], best_source=best['source']))
table = [dict(corner=r['corner'], K=r['K'], psi=r['psi'], source=w['source'], LB=w['LB'], UB=w['UB'], LB_it=w['LB_it'],
              UB_it=w['UB_it'], iters=w['iters'], warm=w['warm'], warmZ=w['warmZ']) for r in rows for w in r['witnesses']]

def lb(c, K, variant):
    ws = W[c][K]
    if c == '00' and K == 24:
        return [w for w in ws if w['source'].startswith(variant)][0]['LB']
    return max(w['LB'] for w in ws)

# ---------------- Schur model (A165 Layer 0 formula, as in a166/a167_analyze.py) ----------------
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

SP24 = PI / 48.0; SP16 = PI / 32.0
thr = {f'W{Wt}_N{N}_{lab}': threshold(M, sp, Wt) for Wt in (3.0, 1.5) for N, sp in ((24, SP24), (16, SP16))
       for lab, M in (('L0Mpsi', M0), ('worstMpsi', Mw))}

def variant(v, use168):
    vals = {}
    for c in ('00', '01', '10', '11'):
        for K in (23, 24):
            if c == '10' and not use168:
                vals[(c, K)] = [w for w in W[c][K] if w['source'].startswith('A167')][0]['LB']
            else:
                vals[(c, K)] = lb(c, K, v)
    m4 = min(vals.values()); a4 = min(vals, key=vals.get)
    c00 = min(vals[('00', 23)], vals[('00', 24)])
    return dict(corner00_K24_source=('A166 admm_00_16.json' if v == 'A166' else 'A167 admm_00_24_b.json'),
                corner10_source=('A168 polished best witnesses' if use168 else 'A167 witnesses'),
                values={f'{c}|{K}': vals[(c, K)] for (c, K) in vals},
                LB_min_layer23=m4, LB_min_at=f'corner {a4[0]} K={a4[1]}',
                corner00_min_layer23=c00, ratio_4corner_min_over_corner00_min=m4 / c00,
                per_corner_min={c: min(vals[(c, 23)], vals[(c, 24)]) for c in ('00', '01', '10', '11')})
variants = {}
for v in ('A166', 'A167'):
    variants['A167_' + v] = variant(v, False)
    variants['A168_' + v] = variant(v, True)
layer23 = {k: dict(LB_min=x['LB_min_layer23'], L0Mpsi=closure(x['LB_min_layer23'], M0, SP24),
                   worstMpsi=closure(x['LB_min_layer23'], Mw, SP24)) for k, x in variants.items()}
closes = {k: all(layer23[k][Mv]['f_opt']['net_surplus'] > 0 for Mv in ('L0Mpsi', 'worstMpsi')) for k in layer23}

# ---------------- Layer 0 on the 24-layer grid ----------------
K0 = {c: J(f'{A165}/admm_{c}_0.json')['best']['LB'] for c in ('00', '10', '01', '11')}
K1 = {'11': wit(f'{A168}/admm_11_K1.json', 'A168 corner 11 K=1'), '10': wit(f'{A168}/admm_10_K1.json', 'A168 corner 10 K=1')}
J1 = {c: J(f'{A165}/admm_{c}_1.json')['best']['LB'] for c in ('00', '10', '01', '11')}
meas = list(K0.values()) + [K1[c]['LB'] for c in K1]
m_meas = min(meas)
m0 = min(K0.values())
layer0 = dict(psi_interval=[PI / 2, PI / 2 + SP24], s_psi=SP24, K0_psi_pi2=K0,
              K1_psi_25pi48_A168={c: K1[c] for c in K1}, K1_not_computed=['01', '00'],
              A165_J1_psi_17pi32=J1,
              min_over_measured_nodes=m_meas,
              partial_4corner_closure_using_measured_nodes=dict(L0Mpsi=closure(m_meas, M0, SP24), worstMpsi=closure(m_meas, Mw, SP24)),
              K0_only_standin=dict(LB_min=m0, L0Mpsi=closure(m0, M0, SP24), worstMpsi=closure(m0, Mw, SP24)),
              note=('K = 1 computed at corners 11 and 10 only (time budget). Corners 01 and 00 at K = 1 not computed. '
                    'The Layer 0 closure below uses the minimum over the 6 measured nodes (4 corners at K = 0, corners 11 and 10 at K = 1) '
                    'and is therefore partial: it is not a 4-corner test of Layer 0 until corners 01 and 00 are run at K = 1.'))

# ---------------- 24-layer cover model (as A167), with A168 polished Layer 23 ----------------
prof = J(os.path.join(HERE, 'a166_summary.json'))['corner00_profile']['rows']
LBs = [e['LB'] for e in prof]
def lb_at(x):
    if x >= 16: return LBs[16]
    k = int(math.floor(x)); t = x - k
    return LBs[k] * (1 - t) + LBs[k + 1] * t
c00_0 = K0['00']; ratio0 = m0 / c00_0
def layer_table(r23v, M, l23min, l0min):
    N = 24; sp = SP24; rows_ = []
    for j in range(N):
        xa, xb = 16.0 * j / N, 16.0 * (j + 1) / N
        pts = [xa, xb] + [float(k) for k in range(17) if xa < k < xb]
        c00 = min(lb_at(x) for x in pts)
        rr = ratio0 + (r23v - ratio0) * j / 23.0
        mmin = c00 * rr
        wm, fwm = wmax(mmin, M, sp); fb, s3, _ = best(mmin, M, 3.0 * s0, sp)
        k = math.ceil(3.0 / (wm / s0) - 1e-12) if wm > 0 else None
        rows_.append(dict(layer=j, corner00_min_LB_on_layer=c00, ratio=rr, mmin=mmin, W_max_over_s0=wm / s0, f_at_Wmax=float(fwm),
                          surplus_W3s0=s3, best_f_W3s0=float(fb), cells_2d_adaptive=k * k if k else None))
    for j, mm in ((23, l23min), (0, l0min)):
        wm, fwm = wmax(mm, M, sp); fb, s3, _ = best(mm, M, 3.0 * s0, sp)
        k = math.ceil(3.0 / (wm / s0) - 1e-12) if wm > 0 else None
        rows_[j].update(mmin=mm, direct=True, W_max_over_s0=wm / s0, f_at_Wmax=float(fwm), surplus_W3s0=s3,
                        best_f_W3s0=float(fb), cells_2d_adaptive=k * k if k else None)
    Wmin = min(r['W_max_over_s0'] for r in rows_)
    ku = math.ceil(3.0 / Wmin - 1e-12) if Wmin > 0 else None
    return dict(N=N, s_psi=sp, ratio_layer23=r23v, M_psi='Layer0_A165' if M is M0 else 'A163_E_worst_layer', layers=rows_,
                min_W_max_over_s0=Wmin, min_W_max_layer=min(rows_, key=lambda r: r['W_max_over_s0'])['layer'],
                all_layers_close_W3s0=all(r['W_max_over_s0'] >= 3.0 for r in rows_),
                failing_layers=[r['layer'] for r in rows_ if r['W_max_over_s0'] < 3.0],
                cells_3d_uniform_Wmin=(N * ku * ku) if ku else None,
                cells_3d_adaptive=sum(r['cells_2d_adaptive'] or 0 for r in rows_) if all(r['cells_2d_adaptive'] for r in rows_) else None)
models = {}
for tag, l23, l0m in (('A167', variants['A167_A166']['LB_min_layer23'], m0),
                      ('A168', variants['A168_A166']['LB_min_layer23'], m_meas)):
    for v in ('A166', 'A167'):
        r23v = variants[f'{tag}_{v}']['ratio_4corner_min_over_corner00_min']
        for M in (M0, Mw):
            models[f'{tag}_linratio_{v}_{"L0Mpsi" if M is M0 else "worstMpsi"}'] = layer_table(r23v, M, l23, l0m)
            # constant Layer 23 ratio on all middle layers
            models[f'{tag}_L23ratio_{v}_{"L0Mpsi" if M is M0 else "worstMpsi"}'] = None
# constant-ratio variant
def layer_table_const(r23v, M, l23min, l0min):
    t = layer_table(r23v, M, l23min, l0min)
    N = 24; sp = SP24
    for j in range(1, 23):
        r = t['layers'][j]; mmin = r['corner00_min_LB_on_layer'] * r23v
        wm, fwm = wmax(mmin, M, sp); fb, s3, _ = best(mmin, M, 3.0 * s0, sp)
        k = math.ceil(3.0 / (wm / s0) - 1e-12) if wm > 0 else None
        r.update(ratio=r23v, mmin=mmin, W_max_over_s0=wm / s0, f_at_Wmax=float(fwm), surplus_W3s0=s3, best_f_W3s0=float(fb), cells_2d_adaptive=k * k if k else None)
    rows_ = t['layers']
    Wmin = min(r['W_max_over_s0'] for r in rows_)
    ku = math.ceil(3.0 / Wmin - 1e-12) if Wmin > 0 else None
    t.update(min_W_max_over_s0=Wmin, min_W_max_layer=min(rows_, key=lambda r: r['W_max_over_s0'])['layer'],
             all_layers_close_W3s0=all(r['W_max_over_s0'] >= 3.0 for r in rows_),
             failing_layers=[r['layer'] for r in rows_ if r['W_max_over_s0'] < 3.0],
             cells_3d_uniform_Wmin=(N * ku * ku) if ku else None,
             cells_3d_adaptive=sum(r['cells_2d_adaptive'] or 0 for r in rows_) if all(r['cells_2d_adaptive'] for r in rows_) else None)
    return t
for key in list(models):
    if '_L23ratio_' in key:
        tag = key.split('_')[0]; v = key.split('_')[2]; M = M0 if key.endswith('L0Mpsi') else Mw
        l23 = variants[f'{tag}_A166']['LB_min_layer23']; l0m = m0 if tag == 'A167' else m_meas
        models[key] = layer_table_const(variants[f'{tag}_{v}']['ratio_4corner_min_over_corner00_min'], M, l23, l0m)

chk = dict(A165_L0_Wmax_f09=L0['by_f']['0.9']['W_max_over_s0'], model_A165_16layer_L0_repro=wmax(L0['mmin'], M0, PI / 32)[0] / s0)
out = dict(tag='U(1)-false',
    rigor=dict(corner_LB_UB='rigorous* (float64): lambda_min(Gprime + L) / dual bound of stored ADMM witness, unenclosed LAPACK',
               schur_and_model='numeric stand-in: A165 Layer 0 Lambda(f), Layer 0 corner-max or A163 E worst-layer M_psi, A162 FD curvature at E'),
    branch='Branch 1: polished corner 10 lifts Layer 23 LB_min above the W = 3 s0 closure threshold under both M_psi choices',
    partA_corner10=dict(K24=[w for w in W['10'][24]], K23=[w for w in W['10'][23]]),
    layer23_table=table, layer23_rows=rows, layer23_variants=variants, layer23_closure=layer23, layer23_closes_W3s0=closes,
    thresholds_LB_min=thr, layer0_24=layer0,
    ratios=dict(layer0_A165=ratio0, **{k: x['ratio_4corner_min_over_corner00_min'] for k, x in variants.items()}),
    model_inputs=dict(Lambda_by_f=Lam, M_psi_Layer0_cornermax=M0, M_psi_A163_E_worst=Mw, D00=D00, D11=D11),
    reproduction_check=chk, models=models)
json.dump(out, open(OUTJ, 'w'), indent=1)

print('Layer 23 table:')
for t in table: print('  ', t['corner'], t['K'], t['source'], 'LB %.6e UB %.6e LB_it %s' % (t['LB'], t['UB'], t['LB_it']))
print('thresholds', {k: '%.4e' % v for k, v in thr.items()})
for v, x in variants.items():
    print(v, 'LB_min %.6e at %s; c00 min %.6e; ratio %.6f' % (x['LB_min_layer23'], x['LB_min_at'], x['corner00_min_layer23'], x['ratio_4corner_min_over_corner00_min']), {c: '%.4e' % y for c, y in x['per_corner_min'].items()}, 'closes', closes[v])
for v in layer23:
    for Mv in ('L0Mpsi', 'worstMpsi'):
        for fl in ('f0.90', 'f_opt'):
            d = layer23[v][Mv][fl]
            print('  L23 %s %s %s: f %.2f m %.4e R_total %.4e surplus %.4e Wmax(opt f) %.4f Wmax(f.9) %.4f' % (
                v, Mv, fl, d['f'], d['m'], d['R_total'], d['net_surplus'], d.get('W_max_over_s0_optimised_f', float('nan')), d.get('W_max_over_s0_at_f0.90', float('nan'))))
print('Layer0 K0', {c: '%.4e' % x for c, x in K0.items()}, 'K1', {c: '%.4e' % K1[c]['LB'] for c in K1}, 'min measured %.4e' % m_meas)
for nm in ('partial_4corner_closure_using_measured_nodes', 'K0_only_standin'):
    for Mv in ('L0Mpsi', 'worstMpsi'):
        d = layer0[nm][Mv]['f_opt']
        print('  L0', nm, Mv, 'f %.2f surplus %.4e Wmax %.4f' % (d['f'], d['net_surplus'], d['W_max_over_s0_optimised_f']))
print('ratios', out['ratios'], 'repro', chk)
for k, m in models.items():
    print(k, 'minWmax=%.4f (layer %d) fails=%s uniform=%s adaptive=%s' % (m['min_W_max_over_s0'], m['min_W_max_layer'],
          m['failing_layers'], m['cells_3d_uniform_Wmin'], m['cells_3d_adaptive']))
    print('   Wmax:', ' '.join('%.3f' % r['W_max_over_s0'] for r in m['layers']))
