"""A169 (a169_analyze.py): Part A direct 4-corner Layer 0 (psi in [pi/2, 25pi/48], K = 0, 1) of M_E on the 24-layer psi grid
(s_psi = pi/48): K = 0 from A165 (all 4 corners), K = 1 from A168 (corners 11, 10) and A169 (corners 01, 00).
Part B Layer 11 (psi in [35pi/48, 3pi/4], K = 11, 12) at all 4 corners (01, 00 in the first pass; 10, 11 in the continuation);
corner 00 K = 12 from A166 (J = 8).  U(1)-false.
Corner LB/UB: rigorous* (float64) for each stored ADMM witness.  Schur closure / thresholds / cover model: numeric
stand-in (A165 Layer 0 Lambda(f), Layer 0 or A163 worst-layer M_psi, A162 FD curvature at E held fixed), not a certificate.
usage: A165DIR=/tmp/ym35/a165/meta A166DIR=/tmp/ym35/a166/meta A168DIR=/tmp/ym35/a168/meta A169DIR=/tmp/ym35/a169/meta OUTJ=a169_summary.json python3 -P a169_analyze.py"""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
A165 = os.environ.get('A165DIR', '/tmp/ym35/a165/meta'); A166 = os.environ.get('A166DIR', '/tmp/ym35/a166/meta')
A168 = os.environ.get('A168DIR', '/tmp/ym35/a168/meta'); A169 = os.environ.get('A169DIR', '/tmp/ym35/a169/meta')
OUTJ = os.path.join(HERE, os.environ.get('OUTJ', 'a169_summary.json'))
PI = math.pi; s0 = PI / 64.0
def J(p): return json.load(open(p))
def wit(p, src):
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

# ---------------- Part A: Layer 0 ----------------
K0 = {c: wit(f'{A165}/admm_{c}_0.json', f'A165 admm_{c}_0') for c in ('00', '01', '10', '11')}
K1 = {'11': wit(f'{A168}/admm_11_K1.json', 'A168 admm_11_K1'), '10': wit(f'{A168}/admm_10_K1.json', 'A168 admm_10_K1'),
      '01': wit(f'{A169}/admm_01_K1.json', 'A169 admm_01_K1'), '00': wit(f'{A169}/admm_00_K1.json', 'A169 admm_00_K1')}
l0vals = {f'{c}|0': K0[c]['LB'] for c in K0}; l0vals.update({f'{c}|1': K1[c]['LB'] for c in K1})
l0min = min(l0vals.values()); l0at = min(l0vals, key=l0vals.get)
c00_l0 = min(l0vals['00|0'], l0vals['00|1'])
layer0 = dict(psi_interval=[PI / 2, PI / 2 + SP24], s_psi=SP24, K0=K0, K1=K1, values=l0vals,
              LB_min=l0min, LB_min_at=l0at, corner00_min=c00_l0, ratio_4corner_min_over_corner00_min=l0min / c00_l0,
              per_corner_min={c: min(l0vals[f'{c}|0'], l0vals[f'{c}|1']) for c in ('00', '01', '10', '11')},
              closure_W3s0=both(l0min))
layer0['closes_W3s0'] = all(layer0['closure_W3s0'][m]['f_opt']['net_surplus'] > 0 for m in ('L0Mpsi', 'worstMpsi'))

# ---------------- Part B: Layer 11 ----------------
L11 = {
 '01': {12: [wit(f'{A169}/admm_01_K12.json', 'A169 admm_01_K12 (32 it from A162 bulk_E_pi_2; not converged)'),
             wit(f'{A169}/admm_01_K12c.json', 'A169 admm_01_K12c (32 more it continued from K12)')],
        11: [wit(f'{A169}/admm_01_K11.json', 'A169 admm_01_K11 (from unconverged K12)'),
             wit(f'{A169}/admm_01_K11p.json', 'A169 admm_01_K11p (from continued K12c)')]},
 '00': {12: [wit(f'{A166}/admm_00_8.json', 'A166 admm_00_8 (J = 8, psi = 3pi/4)')],
        11: [wit(f'{A169}/admm_00_K11.json', 'A169 admm_00_K11 (warm from 01 K11p)')]},
 '10': {12: [wit(f'{A169}/admm_10_K12.json', 'A169 continuation admm_10_K12 (64 it from A162 bulk_E_pi_2)')],
        11: [wit(f'{A169}/admm_10_K11.json', 'A169 continuation admm_10_K11 (from 10 K12)')]},
 '11': {12: [wit(f'{A169}/admm_11_K12.json', 'A169 continuation admm_11_K12 (16 it warm from 10 K12)'),
             wit(f'{A169}/admm_11_K12c.json', 'A169 continuation admm_11_K12c (8 more it continued)')],
        11: [wit(f'{A169}/admm_11_K11.json', 'A169 continuation admm_11_K11 (from 11 K12c)')]},
}
rows11 = []
for c in ('01', '00', '10', '11'):
    for K in (11, 12):
        ws = L11[c][K]; b = max(ws, key=lambda w: w['LB'])
        rows11.append(dict(corner=c, K=K, psi='35pi/48' if K == 11 else '3pi/4', witnesses=ws, best_LB=b['LB'], best_source=b['source']))
vals11 = {f"{r['corner']}|{r['K']}": r['best_LB'] for r in rows11}
m11 = min(vals11.values()); at11 = min(vals11, key=vals11.get)
c00_11 = min(vals11['00|11'], vals11['00|12'])
# variants: best witnesses, and "first pass" corner 01 (unconverged K12 / K11 warm from it)
first = {'01|12': L11['01'][12][0]['LB'], '01|11': L11['01'][11][0]['LB'], '00|12': vals11['00|12'], '00|11': vals11['00|11']}
layer11 = dict(psi_interval=[PI / 2 + 11 * SP24, PI / 2 + 12 * SP24], s_psi=SP24, rows=rows11, values_best=vals11,
               corners_completed=['01', '00', '10', '11'], corners_not_run=[],
               best=dict(LB_min=m11, LB_min_at=at11, corner00_min=c00_11,
                         ratio_measured_min_over_corner00_min=m11 / c00_11,
                         closure_W3s0_measured_nodes=both(m11)),
               first_pass=dict(values=first, LB_min=min(first.values()), closure_W3s0_measured_nodes=both(min(first.values()))),
               per_corner_min={c: min(vals11[f'{c}|11'], vals11[f'{c}|12']) for c in ('00', '01', '10', '11')},
               note=('All 4 corners measured on Layer 11 at K = 11 and K = 12 (direct 4-corner test). first_pass keeps the '
                     'superseded unconverged corner 01 first-pass values together with corner 00, as reported before the continuation.'))
b11 = layer11['best']
b11['closes_W3s0_measured_nodes'] = all(b11['closure_W3s0_measured_nodes'][m]['f_opt']['net_surplus'] > 0 for m in ('L0Mpsi', 'worstMpsi'))

# ---------------- 24-layer cover model (A168 form), with measured Layers 0, 11 and 23 ----------------
prof = J(os.path.join(HERE, 'a166_summary.json'))['corner00_profile']['rows']
LBs = [e['LB'] for e in prof]
def lb_at(x):
    if x >= 16: return LBs[16]
    k = int(math.floor(x)); t = x - k
    return LBs[k] * (1 - t) + LBs[k + 1] * t
a168s = J(os.path.join(HERE, 'a168_summary.json'))
l23min = a168s['layer23_variants']['A168_A166']['LB_min_layer23']
r23 = a168s['layer23_variants']['A168_A166']['ratio_4corner_min_over_corner00_min']
r0 = layer0['ratio_4corner_min_over_corner00_min']
r11 = b11['ratio_measured_min_over_corner00_min']
def ratio_at(j, mode):
    if mode == 'lin_L0_L23': return r0 + (r23 - r0) * j / 23.0
    if mode == 'lin_L0_L11_L23':
        return r0 + (r11 - r0) * j / 11.0 if j <= 11 else r11 + (r23 - r11) * (j - 11) / 12.0
    raise ValueError(mode)
def layer_table(mode, M):
    N = 24; sp = SP24; rows_ = []
    for j in range(N):
        xa, xb = 16.0 * j / N, 16.0 * (j + 1) / N
        pts = [xa, xb] + [float(k) for k in range(17) if xa < k < xb]
        c00 = min(lb_at(x) for x in pts)
        rr = ratio_at(j, mode); mmin = c00 * rr
        direct = False
        if j == 23: mmin = l23min; direct = True
        if j == 0: mmin = l0min; direct = True
        if j == 11: mmin = m11; direct = True
        wm, fwm = wmax(mmin, M, sp); fb, s3, _ = best(mmin, M, 3.0 * s0, sp)
        rows_.append(dict(layer=j, corner00_min_LB_on_layer=c00, ratio=rr, mmin=mmin, direct=direct, W_max_over_s0=wm / s0,
                          f_at_Wmax=float(fwm), surplus_W3s0=s3, best_f_W3s0=float(fb)))
    return dict(mode=mode, M_psi='Layer0_A165' if M is M0 else 'A163_E_worst_layer', layers=rows_,
                min_W_max_over_s0=min(r['W_max_over_s0'] for r in rows_),
                min_W_max_layer=min(rows_, key=lambda r: r['W_max_over_s0'])['layer'],
                failing_layers=[r['layer'] for r in rows_ if r['W_max_over_s0'] < 3.0])
models = {f'{mode}_{lab}': layer_table(mode, M) for mode in ('lin_L0_L23', 'lin_L0_L11_L23')
          for lab, M in (('L0Mpsi', M0), ('worstMpsi', Mw))}
chk = dict(A165_L0_Wmax_f09=L0['by_f']['0.9']['W_max_over_s0'], model_A165_16layer_L0_repro=wmax(L0['mmin'], M0, PI / 32)[0] / s0)

out = dict(tag='U(1)-false',
    rigor=dict(corner_LB_UB='rigorous* (float64): lambda_min(Gprime + L) / dual bound of stored ADMM witness, unenclosed LAPACK',
               schur_and_model='numeric stand-in: A165 Layer 0 Lambda(f), Layer 0 corner-max or A163 E worst-layer M_psi, A162 FD curvature at E'),
    thresholds_LB_min=thr, layer0=layer0, layer11=layer11,
    ratios=dict(layer0=r0, layer11_4corner=r11, layer23_A168=r23),
    layer23_A168_LB_min=l23min,
    model_inputs=dict(Lambda_by_f=Lam, M_psi_Layer0_cornermax=M0, M_psi_A163_E_worst=Mw, D00=D00, D11=D11),
    reproduction_check=chk, models=models)
json.dump(out, open(OUTJ, 'w'), indent=1)

print('thresholds', {k: '%.4e' % v for k, v in thr.items()})
print('Layer 0:')
for c in ('00', '01', '10', '11'):
    print('  ', c, 'K0 %.6e (%s)' % (K0[c]['LB'], K0[c]['source']), 'K1 %.6e UB %.4e (%s, it %d, LB_it %s)' % (K1[c]['LB'], K1[c]['UB'], K1[c]['source'], K1[c]['iters'], K1[c]['LB_it']))
print('  LB_min %.6e at %s; c00 min %.6e; ratio %.6f; closes %s' % (l0min, l0at, c00_l0, layer0['ratio_4corner_min_over_corner00_min'], layer0['closes_W3s0']))
for Mv in ('L0Mpsi', 'worstMpsi'):
    for fl in ('f0.90', 'f_opt'):
        d = layer0['closure_W3s0'][Mv][fl]
        print('   L0', Mv, fl, 'f %.2f m %.4e Lam %.4e R_edge %.4e R_psi %.4e cross %.4e inter %.4e R %.4e surplus %.4e Wmax_opt %.4f Wmax_f09 %.4f' % (
            d['f'], d['m'], d['Lam'], d['R_edge'], d['R_psi'], d['schur_cross_PQ2_over_denom'], d['interaction'], d['R_total'], d['net_surplus'],
            d.get('W_max_over_s0_optimised_f', float('nan')), d.get('W_max_over_s0_at_f0.90', float('nan'))))
print('Layer 11:')
for r in rows11:
    for w in r['witnesses']:
        print('  ', r['corner'], r['K'], w['source'], 'it', w['iters'], 'LB %.6e UB %.4e LB_it %s' % (w['LB'], w['UB'], w['LB_it']),
              [(c['it'], '%.3e' % c['LB']) for c in w['checks']])
print('  best LB_min %.6e at %s; c00 min %.6e; ratio %.6f; closes(measured) %s' % (m11, at11, c00_11, b11['ratio_measured_min_over_corner00_min'], b11['closes_W3s0_measured_nodes']))
for nm, cc in (('best', b11['closure_W3s0_measured_nodes']), ('first_pass', layer11['first_pass']['closure_W3s0_measured_nodes'])):
    for Mv in ('L0Mpsi', 'worstMpsi'):
        for fl in ('f0.90', 'f_opt'):
            d = cc[Mv][fl]
            print('   L11', nm, Mv, fl, 'f %.2f m %.4e Lam %.4e R_edge %.4e R_psi %.4e cross %.4e inter %.4e R %.4e surplus %.4e Wmax_opt %.4f Wmax_f09 %.4f' % (
                d['f'], d['m'], d['Lam'], d['R_edge'], d['R_psi'], d['schur_cross_PQ2_over_denom'], d['interaction'], d['R_total'], d['net_surplus'],
                d.get('W_max_over_s0_optimised_f', float('nan')), d.get('W_max_over_s0_at_f0.90', float('nan'))))
print('first pass min %.6e' % layer11['first_pass']['LB_min'])
print('ratios', out['ratios'], 'repro', chk)
for k, m in models.items():
    print(k, 'minWmax=%.4f (layer %d) fails=%s' % (m['min_W_max_over_s0'], m['min_W_max_layer'], m['failing_layers']))
    print('   Wmax:', ' '.join('%.3f' % r['W_max_over_s0'] for r in m['layers']))
    print('   mmin:', ' '.join('%.3e' % r['mmin'] for r in m['layers']))
