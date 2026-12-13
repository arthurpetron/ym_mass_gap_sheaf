"""A107 final (a107_final.py): (1) coherent 25-block all-145 Hessian intervals at s4 and E0 (A106 pipeline); (2) exact L_inf square-tile Taylor bound on [-Delta, Delta]^2,  Q_inf = Delta^2/2 (H00 + 2 H01 + H11), C_inf = Delta^3/6 (D000 + 3 D001 + 3 D011 + D111) at Delta = pi/N, vs the A97/A106 disk rule h^2/4 (c_H + L3 h/2) <= 4e-7 and vs the A70/A97 chord lemma with h = cell SIDE (N >= 2 pi / h).  U(1)-false.  rigorous* (float64) intervals; tile / N_min numeric in L3 (L3 = componentwise max of the all-145 D upper bounds at E0 (A102) and r4 (A104), as in A105/A106)."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f))); CF = 0.27959; P = math.pi; TG = 4e-7; EDGE = 7.041e-7
a106 = L('a106_final.json'); a105 = L('a105_final.json'); d104 = L('a104_final2.json')
DE0 = d104['D_all145_E0_A102']; D4 = {c: d104['all145_interval'][c][1] for c in ('D000', 'D001', 'D011', 'D111')}; DG = {c: max(DE0[c], D4[c]) for c in DE0}
pts = {}
for t, f in (('s4', 'a105_y_s4.json'), ('E0', 'a100_y_E0.json')):
    y7 = L(f'a107_y_{t}.json'); y5 = L(f); sh = y5['rest132']['F_by_shell']; p = dict(x=y7['x'], x_over_pi=[v / P for v in y7['x']])
    F4 = {c: math.sqrt(sum(w[c] ** 2 for s, w in sh.items() if int(s) >= 4)) for c in ('Y0', 'Y1', 'Y01')}; F3 = {c: sh['3'][c] for c in F4}
    sh3 = {c: math.sqrt(sum(v[c] ** 2 for v in y7['blocks'].values() if max(abs(v['key'][0]), abs(v['key'][1])) == 3)) for c in F4}; p['F_ge4'] = F4; p['F_shell3_old'] = F3; p['F_shell3_new'] = sh3
    for c in ('Y0', 'Y1', 'Y01'):
        rows = L(f'a107_cop_{t}_{c}_B25.json')['shell_rows']; c13, c25 = rows[0]['c_op'], rows[1]['c_op']
        old = a105['points'][t][c]; c13_old = old['c13'] if 'c13' in old else None
        tail = CF * F4[c]; p[c] = dict(c13=c13, c13_old=c13_old, c25=c25, shift=c25 - c13, CF_F3=CF * F3[c], shift_ok=abs(c25 - c13) <= CF * F3[c], tail=tail, lo=c25 - tail, hi=c25 + tail, old_lo=old['lo'], old_hi=old['hi'], width=2 * tail)
    pts[t] = p
for t in ('r4', 's1', 's2'): pts[t] = dict(x=a106['points'][t]['x'], x_over_pi=a106['points'][t]['x_over_pi'], **{c: a106['points'][t][c] for c in ('Y0', 'Y1', 'Y01')})
Down = {'E0': DE0, 'r4': D4}
def hsol(c, l):
    a, b = 1e-6, 1.0
    for _ in range(100):
        h = 0.5 * (a + b)
        if h * h / 4 * (c + l * h / 2) <= TG: a = h
        else: b = h
    return a
def cH(v, k): th = math.radians(k); u0, u1 = math.cos(th), math.sin(th); return u0 ** 2 * v['Y0']['hi'] + u1 ** 2 * v['Y1']['hi'] + 2 * u0 * u1 * v['Y01']['hi']
def L3(Dd, k): th = math.radians(k); u0, u1 = math.cos(th), math.sin(th); return u0 ** 3 * Dd['D000'] + 3 * u0 ** 2 * u1 * Dd['D001'] + 3 * u0 * u1 ** 2 * Dd['D011'] + u1 ** 3 * Dd['D111']
def disk(v, Dd):
    w = None
    for k in range(91):
        c, l = cH(v, k), L3(Dd, k); h = hsol(c, l)
        if w is None or h < w['h']: w = dict(theta=k, cH=c, L3=l, h=h, h_L3zero=hsol(c, 0.0))
    return w
def Qinf(v, d): return 0.5 * d * d * (v['Y0']['hi'] + 2 * v['Y01']['hi'] + v['Y1']['hi'])
def Cinf(Dd, d): return d ** 3 / 6 * (Dd['D000'] + 3 * Dd['D001'] + 3 * Dd['D011'] + Dd['D111'])
def solve(f):
    a, b = 1e-6, 0.1
    for _ in range(200):
        m = 0.5 * (a + b)
        if f(m) <= TG: a = m
        else: b = m
    return a
D304 = P / 304; R304 = math.sqrt(2) * P / 304; S304 = 2 * P / 304; out = dict(Delta304=D304, R304=R304, side304=S304, L3_global=DG, points={})
for t, v in pts.items():
    p = dict(x_over_pi=v['x_over_pi']); p['d1sq_iv'] = [v['Y1']['lo'], v['Y1']['hi']]; p['H_hi'] = [v['Y0']['hi'], v['Y1']['hi'], v['Y01']['hi']]
    p['cH45'] = cH(v, 45); p['cH_worst'] = max((cH(v, k), k) for k in range(91))
    for name, Dd in (('glob', DG),) + ((('own', Down[t]),) if t in Down else ()):
        q = {}; dk = disk(v, Dd); q['disk_rule'] = dk; q['N_disk_A106'] = math.ceil(R304 / R304 * math.sqrt(2) * P / dk['h']); q['N_disk_A106_real'] = math.sqrt(2) * P / dk['h']
        q['N_chord_side'] = math.ceil(2 * P / dk['h']); q['N_chord_side_real'] = 2 * P / dk['h']
        q['Q_inf_304'] = Qinf(v, D304); q['C_inf_304'] = Cinf(Dd, D304); q['tot_inf_304'] = q['Q_inf_304'] + q['C_inf_304']; q['tot_over_budget'] = q['tot_inf_304'] / TG
        q['Delta_max'] = solve(lambda d: Qinf(v, d) + Cinf(Dd, d)); q['N_min_inf_real'] = P / q['Delta_max']; q['N_min_inf'] = math.ceil(P / q['Delta_max'])
        # old disk rule evaluated on the Taylor-disk r = sqrt2 Delta: (r^2/4) cH(theta*) + L3 r^3/8
        r = math.sqrt(2) * D304; q['old_disk_chord_at_R304'] = r * r / 4 * (dk['cH'] + dk['L3'] * r / 2); q['old_disk_chord_over_budget'] = q['old_disk_chord_at_R304'] / TG
        # Taylor on the L2 disk radius r: 1/2 r^2 cH(theta*) + L3 r^3/6
        q['Q_disk_taylor_R304'] = 0.5 * r * r * dk['cH'] + dk['L3'] * r ** 3 / 6; q['disk_taylor_over_budget'] = q['Q_disk_taylor_R304'] / TG
        q['L_inf_vs_disk_ratio'] = (q['Q_inf_304'] + q['C_inf_304']) / q['Q_disk_taylor_R304']
        # budget as fraction of the certified t1=0 edge lambda_min 7.041e-7
        q['budget_over_edge'] = TG / EDGE; p[name] = q
    out['points'][t] = p
out['order_by_Nmin_inf'] = sorted(out['points'], key=lambda t: -out['points'][t]['glob']['N_min_inf_real']); out['order_by_d1sq_hi'] = sorted(pts, key=lambda t: -pts[t]['Y1']['hi'])
json.dump(out, open(os.path.join(HERE, 'a107_final.json'), 'w'), indent=1)
print('Delta304 %.6f R304 %.6f side304 %.6f budget/edge %.3f' % (D304, R304, S304, TG / EDGE))
for t in ('s4', 'E0'):
    v = pts[t]; print(t, [round(a, 5) for a in v['x_over_pi']], 'F_ge4', {c: '%.2e' % v['F_ge4'][c] for c in v['F_ge4']}, 'F3 old/new', {c: ('%.4e' % v['F_shell3_old'][c], '%.4e' % v['F_shell3_new'][c]) for c in v['F_ge4']})
    for c in ('Y0', 'Y1', 'Y01'):
        q = v[c]; print('  ', c, 'c13 %.6e (old %s) c25 %.6e shift %+.3e CF*F3 %.3e ok %s tail %.2e iv [%.6e, %.6e] old [%.5e, %.5e]' % (q['c13'], q['c13_old'], q['c25'], q['shift'], q['CF_F3'], q['shift_ok'], q['tail'], q['lo'], q['hi'], q['old_lo'], q['old_hi']))
print('d1^2 ranking (hi):', [(t, '%.6e' % pts[t]['Y1']['hi'], '%.6e' % pts[t]['Y1']['lo']) for t in out['order_by_d1sq_hi']])
for t, p in out['points'].items():
    for name in ('glob', 'own'):
        if name not in p: continue
        q = p[name]; print(t, name, 'cH45 %.4e worst %.4e@%d' % (p['cH45'], p['cH_worst'][0], p['cH_worst'][1]), 'disk h %.6f th %d | N_A106 %.2f->%d | N_chord(side) %.2f->%d | Qinf %.3e Cinf %.3e tot %.3e (%.2fx budget) Dmax %.6f Nmin_inf %.2f->%d | Qdisk %.3e ratio inf/disk %.3f' % (q['disk_rule']['h'], q['disk_rule']['theta'], q['N_disk_A106_real'], q['N_disk_A106'], q['N_chord_side_real'], q['N_chord_side'], q['Q_inf_304'], q['C_inf_304'], q['tot_inf_304'], q['tot_over_budget'], q['Delta_max'], q['N_min_inf_real'], q['N_min_inf'], q['Q_disk_taylor_R304'], q['L_inf_vs_disk_ratio']))
