"""A167 (a167_analyze.py): E bulk macro-cell M_E on 24 psi layers (s_psi = pi/48). Direct 4-corner test of the
tightest layer, Layer 23 (psi in [47pi/48, pi], nodes K = 23, 24), and the Layer 0 (psi in [pi/2, 25pi/48]) status;
Schur-complement closure at W = 3 s0 with the A165 Layer 0 formula; updated 24-layer cover model using the measured
Layer 23 4-corner / corner-00 ratio.  U(1)-false.
Corner LB/UB: rigorous* (float64) for each stored ADMM witness.  Schur closure / layer model: numeric stand-in
(A165 Layer 0 Lambda(f), Layer 0 or A163 worst-layer M_psi, A162 FD curvature at E held fixed), not a certificate.
usage: A165DIR=/tmp/ym35/a165/meta A166DIR=/tmp/ym35/a166/meta A167DIR=/tmp/ym35/a167/meta OUTJ=a167_summary.json python3 -P a167_analyze.py"""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
A165 = os.environ.get('A165DIR', '/tmp/ym35/a165/meta'); A166 = os.environ.get('A166DIR', '/tmp/ym35/a166/meta')
A167 = os.environ.get('A167DIR', '/tmp/ym35/a167/meta')
OUTJ = os.path.join(HERE, os.environ.get('OUTJ', 'a167_summary.json'))
PI = math.pi; s0 = PI / 64.0
def J(p): return json.load(open(p))
def wit(p, src):
    d = J(p); b = d['best']
    return dict(source=src, file=p, psi=d['psi'], LB=b['LB'], UB=b['UB'], LB_it=b['LB_it'], UB_it=b['UB_it'],
                PVL=b['PVL'], Zperp=b['Zperp'], d=b['d'], iters=d['iters'], rho0=d['rho0'], warm=d['warm'], warmZ=d.get('warmZ'))

# ---------------- Layer 23 witnesses ----------------
W = {
 '00': {23: [wit(f'{A167}/admm_23_b.json', 'A167 admm_23_b')],
        24: [wit(f'{A166}/admm_00_16.json', 'A166 admm_00_16 (J=16)'), wit(f'{A167}/admm_00_24_b.json', 'A167 admm_00_24_b')]},
 '01': {23: [wit(f'{A167}/admm_01_23.json', 'A167 admm_01_23')], 24: [wit(f'{A167}/admm_01_24.json', 'A167 admm_01_24')]},
 '10': {23: [wit(f'{A167}/admm_10_23.json', 'A167 admm_10_23')], 24: [wit(f'{A167}/admm_10_24.json', 'A167 admm_10_24')]},
 '11': {23: [wit(f'{A167}/admm_11_23.json', 'A167 admm_11_23')], 24: [wit(f'{A167}/admm_11_24.json', 'A167 admm_11_24')]},
}
rows = []
for c in ('00', '01', '10', '11'):
    for K in (23, 24):
        ws = W[c][K]; best = max(ws, key=lambda w: w['LB'])
        rows.append(dict(corner=c, K=K, psi='47pi/48' if K == 23 else 'pi', witnesses=ws, best_LB=best['LB'], best_source=best['source']))
table = [dict(corner=r['corner'], K=r['K'], psi=r['psi'], source=w['source'], LB=w['LB'], UB=w['UB'], LB_it=w['LB_it'],
              UB_it=w['UB_it'], iters=w['iters'], warm=w['warm']) for r in rows for w in r['witnesses']]

def lb(c, K, variant):
    ws = W[c][K]
    if c == '00' and K == 24:
        return [w for w in ws if w['source'].startswith(variant)][0]['LB']
    return max(w['LB'] for w in ws)

variants = {}
for v in ('A166', 'A167'):
    vals = {(c, K): lb(c, K, v) for c in ('00', '01', '10', '11') for K in (23, 24)}
    m4 = min(vals.values()); a4 = min(vals, key=vals.get)
    c00 = min(vals[('00', 23)], vals[('00', 24)])
    variants[v] = dict(corner00_K24_source=('A166 admm_00_16.json' if v == 'A166' else 'A167 admm_00_24_b.json'),
                       values={f'{c}|{K}': vals[(c, K)] for (c, K) in vals},
                       LB_min_layer23=m4, LB_min_at=f'corner {a4[0]} K={a4[1]}',
                       corner00_min_layer23=c00, ratio_4corner_min_over_corner00_min=m4 / c00,
                       per_corner_min={c: min(vals[(c, 23)], vals[(c, 24)]) for c in ('00', '01', '10', '11')})
all_pos = all(w['LB'] > 0 for r in rows for w in r['witnesses'])

# ---------------- Schur model (A165 Layer 0 formula, as in a166_analyze.py) ----------------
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

def closure(mmin, M, sp):
    out = {}
    for lab, f in (('f0.90', '0.9'),):
        d = detail(mmin, f, M, 3.0 * s0, sp)
        wm, fwm = wmax(mmin, M, sp)
        d['W_max_over_s0_optimised_f'] = wm / s0
        # W_max at fixed f = 0.90
        lo, hi = 0.0, 10.0 * s0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if surplus(mmin, f, M, mid, sp) > 0: lo = mid
            else: hi = mid
        d['W_max_over_s0_at_f0.90'] = lo / s0
        out[lab] = d
    fb, sb, vals = best(mmin, M, 3.0 * s0, sp)
    d = detail(mmin, fb, M, 3.0 * s0, sp); wm, fwm = wmax(mmin, M, sp)
    d['W_max_over_s0_optimised_f'] = wm / s0; d['f_at_Wmax'] = float(fwm); d['surplus_by_f'] = vals
    out['f_opt'] = d
    return out

SP24 = PI / 48.0
layer23 = {}
for v in variants:
    mmin = variants[v]['LB_min_layer23']
    layer23[v] = dict(LB_min=mmin, L0Mpsi=closure(mmin, M0, SP24), worstMpsi=closure(mmin, Mw, SP24))
# corner-00-only view of Layer 23 for comparison with the A166 model
layer23_corner00 = {v: dict(mmin=variants[v]['corner00_min_layer23'],
                            L0Mpsi=closure(variants[v]['corner00_min_layer23'], M0, SP24),
                            worstMpsi=closure(variants[v]['corner00_min_layer23'], Mw, SP24)) for v in variants}

# ---------------- Layer 0 on the 24-layer grid ----------------
l0c = L0['corner_lmin']
K0 = {c: dict(LB=J(f'{A165}/admm_{c}_0.json')['best']['LB'], packed_lmin=l0c[f'{c}|0']) for c in ('00', '10', '01', '11')}
J1 = {c: dict(LB=J(f'{A165}/admm_{c}_1.json')['best']['LB'], packed_lmin=l0c[f'{c}|1']) for c in ('00', '10', '01', '11')}
m0 = min(x['packed_lmin'] for x in K0.values())
c00_0 = K0['00']['packed_lmin']
ratio0 = m0 / c00_0
layer0 = dict(psi_interval=[PI / 2, PI / 2 + SP24], s_psi=SP24,
    K0_psi_pi2_certified=K0, K0_4corner_min=m0, K0_4corner_min_at=min(K0, key=lambda c: K0[c]['packed_lmin']),
    K1_psi_25pi48_computed=False,
    A165_J1_psi_17pi32_outside_layer0_24=J1,
    note=('Directly certified (A165): all 4 corners at K = 0 (psi = pi/2). K = 1 (psi = 25pi/48, upper edge of 24-layer Layer 0) '
          'was not computed at any corner; A165 J = 1 is psi = 17pi/32, the upper edge of the wider 16-layer Layer 0 and inside '
          '24-layer Layer 1. Node minimum over the certified K = 0 values is used as the Layer 0 LB_min stand-in.'),
    L0Mpsi=closure(m0, M0, SP24), worstMpsi=closure(m0, Mw, SP24),
    A165_16layer_Layer0=dict(s_psi=PI / 32, LB_min=L0['mmin'], surplus_f09=L0['by_f']['0.9']['surplus'], W_max_over_s0=L0['by_f']['0.9']['W_max_over_s0']))

# ---------------- 24-layer cover model ----------------
prof = J(os.path.join(HERE, 'a166_summary.json'))['corner00_profile']['rows']
LBs = [e['LB'] for e in prof]
def lb_at(x):
    if x >= 16: return LBs[16]
    k = int(math.floor(x)); t = x - k
    return LBs[k] * (1 - t) + LBs[k + 1] * t
r23 = {v: variants[v]['ratio_4corner_min_over_corner00_min'] for v in variants}
def ratio_lin(j, r23v):  # linear in layer index from Layer 0 (ratio0) to Layer 23 (r23v)
    return ratio0 + (r23v - ratio0) * j / 23.0
def layer_table(proxy, M):
    N = 24; sp = SP24; rows_ = []
    for j in range(N):
        xa, xb = 16.0 * j / N, 16.0 * (j + 1) / N
        pts = [xa, xb] + [float(k) for k in range(17) if xa < k < xb]
        c00 = min(lb_at(x) for x in pts)
        if proxy == 'corner00': rr = 1.0
        elif proxy == 'layer0_ratio': rr = ratio0
        elif proxy.startswith('L23ratio_'): rr = r23[proxy.split('_')[1]]
        elif proxy.startswith('linratio_'): rr = ratio_lin(j, r23[proxy.split('_')[1]])
        mmin = c00 * rr
        direct = None
        if j == 23 and proxy != 'corner00':
            pass
        wm, fwm = wmax(mmin, M, sp); fb, s3, _ = best(mmin, M, 3.0 * s0, sp)
        k = math.ceil(3.0 / (wm / s0) - 1e-12) if wm > 0 else None
        rows_.append(dict(layer=j, corner00_min_LB_on_layer=c00, ratio=rr, mmin=mmin, W_max_over_s0=wm / s0, f_at_Wmax=float(fwm),
                          surplus_W3s0=s3, best_f_W3s0=float(fb), cells_2d_adaptive=k * k if k else None))
    # Layer 23: substitute the directly measured 4-corner min (only for proxies other than corner00)
    if proxy != 'corner00':
        v = proxy.split('_')[1] if proxy.startswith(('L23ratio_', 'linratio_')) else 'A166'
        mmin = variants[v]['LB_min_layer23']
        wm, fwm = wmax(mmin, M, sp); fb, s3, _ = best(mmin, M, 3.0 * s0, sp)
        k = math.ceil(3.0 / (wm / s0) - 1e-12) if wm > 0 else None
        rows_[23].update(mmin=mmin, direct_4corner=True, W_max_over_s0=wm / s0, f_at_Wmax=float(fwm), surplus_W3s0=s3,
                         best_f_W3s0=float(fb), cells_2d_adaptive=k * k if k else None)
    # Layer 0: substitute the directly certified K = 0 4-corner min (node stand-in)
    if proxy != 'corner00':
        wm, fwm = wmax(m0, M, sp); fb, s3, _ = best(m0, M, 3.0 * s0, sp)
        k = math.ceil(3.0 / (wm / s0) - 1e-12) if wm > 0 else None
        rows_[0].update(mmin=m0, direct_4corner_K0_only=True, W_max_over_s0=wm / s0, f_at_Wmax=float(fwm), surplus_W3s0=s3,
                        best_f_W3s0=float(fb), cells_2d_adaptive=k * k if k else None)
    Wmin = min(r['W_max_over_s0'] for r in rows_)
    ku = math.ceil(3.0 / Wmin - 1e-12) if Wmin > 0 else None
    return dict(N=N, s_psi=sp, proxy=proxy, M_psi='Layer0_A165' if M is M0 else 'A163_E_worst_layer', layers=rows_,
                min_W_max_over_s0=Wmin, min_W_max_layer=min(rows_, key=lambda r: r['W_max_over_s0'])['layer'],
                all_layers_close_W3s0=all(r['W_max_over_s0'] >= 3.0 for r in rows_),
                n_layers_fail_W3s0=sum(r['W_max_over_s0'] < 3.0 for r in rows_),
                failing_layers=[r['layer'] for r in rows_ if r['W_max_over_s0'] < 3.0],
                cells_3d_uniform_Wmin=(N * ku * ku) if ku else None,
                cells_3d_adaptive=sum(r['cells_2d_adaptive'] or 0 for r in rows_) if all(r['cells_2d_adaptive'] for r in rows_) else None,
                adaptive_undefined_layers=[r['layer'] for r in rows_ if not r['cells_2d_adaptive']],
                cells_3d_if_W3s0=N)
models = {}
for proxy in ('corner00', 'layer0_ratio', 'L23ratio_A166', 'L23ratio_A167', 'linratio_A166', 'linratio_A167'):
    for M in (M0, Mw):
        models[f'N24_{proxy}_{"L0Mpsi" if M is M0 else "worstMpsi"}'] = layer_table(proxy, M)
chk = dict(A165_L0_Wmax_f09=L0['by_f']['0.9']['W_max_over_s0'],
           model_A165_16layer_L0_repro=wmax(L0['mmin'], M0, PI / 32)[0] / s0)

out = dict(tag='U(1)-false',
    rigor=dict(corner_LB_UB='rigorous* (float64): lambda_min(Gprime + L) / dual bound of stored ADMM witness, unenclosed LAPACK',
               schur_and_model='numeric stand-in: A165 Layer 0 Lambda(f), Layer 0 corner-max or A163 E worst-layer M_psi, A162 FD curvature at E'),
    layer23_table=table, layer23_rows=rows, layer23_variants=variants, layer23_all_witnesses_positive=all_pos,
    layer23_closure=layer23, layer23_corner00_only=layer23_corner00,
    ratios=dict(layer0_A165=ratio0, layer0_4corner_min=m0, layer0_corner00_min=c00_0,
                layer23_A166variant=r23['A166'], layer23_A167variant=r23['A167']),
    layer0_24=layer0, model_inputs=dict(Lambda_by_f=Lam, M_psi_Layer0_cornermax=M0, M_psi_A163_E_worst=Mw, D00=D00, D11=D11),
    reproduction_check=chk, models=models)
json.dump(out, open(OUTJ, 'w'), indent=1)

print('Layer 23 table:')
for t in table: print('  ', t['corner'], t['K'], t['source'], 'LB %.6e UB %.6e' % (t['LB'], t['UB']))
for v, x in variants.items():
    print(v, 'LB_min %.6e at %s; c00 min %.6e; ratio %.6f' % (x['LB_min_layer23'], x['LB_min_at'], x['corner00_min_layer23'], x['ratio_4corner_min_over_corner00_min']), x['per_corner_min'])
def show(tag, cl):
    for Mv in ('L0Mpsi', 'worstMpsi'):
        for fl in ('f0.90', 'f_opt'):
            d = cl[Mv][fl]
            print('  %s %s %s: f %.2f m %.4e Lam %.4e R_edge %.4e R_psi %.4e cross %.4e inter %.4e R_total %.4e surplus %.4e Wmax(opt f) %.4f Wmax(f.9) %.4f' % (
                tag, Mv, fl, d['f'], d['m'], d['Lam'], d['R_edge'], d['R_psi'], d['schur_cross_PQ2_over_denom'], d['interaction'], d['R_total'],
                d['net_surplus'], d['W_max_over_s0_optimised_f'], d.get('W_max_over_s0_at_f0.90', float('nan'))))
            print('      e PP/PQ/QQ', ' '.join('%.4e' % d['e'][b] for b in ('PP', 'PQ', 'QQ')), 'denom %.4e' % d['denom'])
for v in layer23: show('L23 ' + v, layer23[v])
for v in layer23_corner00: show('L23 c00only ' + v, layer23_corner00[v])
show('L0-24', layer0)
print('ratio0', ratio0, 'repro', chk)
for k, m in models.items():
    print(k, 'minWmax=%.4f (layer %d) closeW3=%s fails=%s uniform=%s adaptive=%s undef=%s' % (m['min_W_max_over_s0'], m['min_W_max_layer'],
          m['all_layers_close_W3s0'], m['failing_layers'], m['cells_3d_uniform_Wmin'], m['cells_3d_adaptive'], m['adaptive_undefined_layers']))
    print('   Wmax:', ' '.join('%.3f' % r['W_max_over_s0'] for r in m['layers']))
    print('   surp:', ' '.join('%.2e' % r['surplus_W3s0'] for r in m['layers']))
    print('   ratio:', ' '.join('%.3f' % r['ratio'] for r in m['layers']), ' cells:', [r['cells_2d_adaptive'] for r in m['layers']])
