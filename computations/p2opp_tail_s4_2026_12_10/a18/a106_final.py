"""A106 final (a106_final.py): coherent 25-block (|b|_inf <= 3) all-145 Hessian intervals c25 +- C_F,rest ||Y_{|b|_inf>=4}||_F (rigorous* float64, U(1)-false) at the A105 ridge leaders r4, s1, s2, compared with A105 (13-block + 132-block tail); worst-directional c_H(hi), tile h (same rule h^2/4 (c_H + L3 h/2) <= 4e-7, same global L3 = max(E0, r4) as A105: numeric), and the N = 304 test h >= r_304 = sqrt(2) pi / 304."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f))); CF = 0.27959; P = math.pi; TG = 4e-7; R304 = math.sqrt(2) * P / 304
src105 = dict(r4='a104_y_r4.json', s1='a105_y_s1.json', s2='a105_y_s2.json'); old = L('a105_final.json'); out = dict(points={}, R304=R304)
d104 = L('a104_final2.json'); DE0 = d104['D_all145_E0_A102']; D4 = {c: d104['all145_interval'][c][1] for c in ('D000', 'D001', 'D011', 'D111')}; DG = {c: max(DE0[c], D4[c]) for c in DE0}
def hsol(c, l):
    a, b = 1e-6, 1.0
    for _ in range(100):
        h = 0.5 * (a + b)
        if h * h / 4 * (c + l * h / 2) <= TG: a = h
        else: b = h
    return a
def worst(v, D=DG):
    w = None
    for k in range(0, 91):
        th = math.radians(k); u0, u1 = math.cos(th), math.sin(th); c = u0 ** 2 * v['Y0']['hi'] + u1 ** 2 * v['Y1']['hi'] + 2 * u0 * u1 * v['Y01']['hi']
        l = u0 ** 3 * D['D000'] + 3 * u0 ** 2 * u1 * D['D001'] + 3 * u0 * u1 ** 2 * D['D011'] + u1 ** 3 * D['D111']; h = hsol(c, l)
        if w is None or h < w['h_tile']: w = dict(theta_deg=k, cH=c, L3=l, h_tile=h, h_L3zero=hsol(c, 0.0), third_share=(h / 2 * l) / (c + h / 2 * l))
    return w
def cHw(v):
    return max((math.cos(math.radians(k)) ** 2 * v['Y0']['hi'] + math.sin(math.radians(k)) ** 2 * v['Y1']['hi'] + 2 * math.cos(math.radians(k)) * math.sin(math.radians(k)) * v['Y01']['hi'], k) for k in range(91))
for t, f in src105.items():
    y6 = L(f'a106_y_{t}.json'); y5 = L(f); sh = y5['rest132']['F_by_shell']; p = dict(x=y6['x'], x_over_pi=[v / P for v in y6['x']])
    F4 = {c: math.sqrt(sum(w[c] ** 2 for s, w in sh.items() if int(s) >= 4)) for c in ('Y0', 'Y1', 'Y01')}; F3 = {c: sh['3'][c] for c in F4}
    p['F_ge4'] = F4; p['F_shell3_A105'] = F3; p['F_shell3_A106_computed'] = None
    blocks = y6['blocks']; sh3 = {c: math.sqrt(sum(v[c] ** 2 for v in blocks.values() if max(abs(v['key'][0]), abs(v['key'][1])) == 3)) for c in F4}; p['F_shell3_A106_computed'] = sh3
    for c in ('Y0', 'Y1', 'Y01'):
        rows = L(f'a106_cop_{t}_{c}_B25.json')['shell_rows']; c13 = rows[0]['c_op']; c25 = rows[1]['c_op']; c13_105 = L(('a104' if t == 'r4' else 'a105') + f'_cop_{t}_{c}_B13.json')['shell_rows'][-1]['c_op']
        tail = CF * F4[c]; old_iv = old['points'][t][c]
        p[c] = dict(c13_A106=c13, c13_A105=c13_105, c13_rel_diff=abs(c13 - c13_105) / c13_105, c25=c25, F_ge4=F4[c], tail=tail, lo=c25 - tail, hi=c25 + tail, shell3_shift=c25 - c13, CF_F3=CF * F3[c], shift_within_CF_F3=abs(c25 - c13) <= CF * F3[c],
                    A105_lo=old_iv['lo'], A105_hi=old_iv['hi'], hi_change_rel=(c25 + tail) / old_iv['hi'] - 1, width=2 * tail, A105_width=old_iv['hi'] - old_iv['lo'], cF_25=rows[1]['cF'])
    p['cH_worst_hi'], p['cH_worst_theta_deg'] = cHw(p); p['cH_A105'] = old['points'][t]['cH_worst_hi']; p['cH_rel_change'] = p['cH_worst_hi'] / p['cH_A105'] - 1
    p['tile'] = worst(p); p['tile_A105'] = old['points'][t]['tile_Lglob']; p['h_ge_R304'] = p['tile']['h_tile'] >= R304; p['N_min_real'] = math.sqrt(2) * P / p['tile']['h_tile']; p['N_min_int'] = math.ceil(p['N_min_real'])
    out['points'][t] = p
# merged landscape: replace r4, s1, s2 by A106 tight values, rest A105 (13-block + tail)
land = {}
for t, v in old['points'].items():
    if t in out['points']: land[t] = dict(cH=out['points'][t]['cH_worst_hi'], h=out['points'][t]['tile']['h_tile'], src='A106 25-block')
    else: land[t] = dict(cH=v['cH_worst_hi'], h=v['tile_Lglob']['h_tile'], src='A105 13-block')
out['landscape'] = land; out['rank_h'] = sorted(land, key=lambda t: land[t]['h']); out['h_min_landscape'] = min(l['h'] for l in land.values()); out['h_min_point'] = out['rank_h'][0]
out['N_min_landscape_real'] = math.sqrt(2) * P / out['h_min_landscape']; out['N_min_landscape_int'] = math.ceil(out['N_min_landscape_real'])
# required cH for h = R304 at worst-theta L3 (global L3), per point: allowed cH(theta) = 4 TG / R304^2 - L3(theta) R304 / 2
allowed = min(4 * TG / R304 ** 2 - (math.cos(math.radians(k)) ** 3 * DG['D000'] + 3 * math.cos(math.radians(k)) ** 2 * math.sin(math.radians(k)) * DG['D001'] + 3 * math.cos(math.radians(k)) * math.sin(math.radians(k)) ** 2 * DG['D011'] + math.sin(math.radians(k)) ** 3 * DG['D111']) * R304 / 2 for k in (54,))
out['allowed_cH_at_theta54_for_R304'] = allowed; out['L3_global'] = DG
json.dump(out, open(os.path.join(HERE, 'a106_final.json'), 'w'), indent=1)
print('R304 %.6f' % R304, 'allowed cH(54deg) for h=R304: %.4e' % allowed)
for t, p in out['points'].items():
    print(t, [round(a, 5) for a in p['x_over_pi']], 'F_ge4', {c: '%.2e' % p['F_ge4'][c] for c in p['F_ge4']}, 'F3 A105 vs A106', {c: ('%.4e' % p['F_shell3_A105'][c], '%.4e' % p['F_shell3_A106_computed'][c]) for c in p['F_ge4']})
    for c in ('Y0', 'Y1', 'Y01'):
        q = p[c]; print('  ', c, 'c13 %.5e (A105 %.5e, rel %.1e) c25 %.5e shift %+.3e (CF*F3 %.3e ok %s) tail %.2e iv [%.5e, %.5e] A105 hi %.5e (%+.2f%%) width %.2e vs %.2e' % (q['c13_A106'], q['c13_A105'], q['c13_rel_diff'], q['c25'], q['shell3_shift'], q['CF_F3'], q['shift_within_CF_F3'], q['tail'], q['lo'], q['hi'], q['A105_hi'], 100 * q['hi_change_rel'], q['width'], q['A105_width']))
    print('  cH %.5e @%d (A105 %.5e, %+.2f%%) tile h %.6f (A105 %.6f) L3 %.4e share %.3f  h>=R304 %s  Nmin %.2f -> %d' % (p['cH_worst_hi'], p['cH_worst_theta_deg'], p['cH_A105'], 100 * p['cH_rel_change'], p['tile']['h_tile'], p['tile_A105']['h_tile'], p['tile']['L3'], p['tile']['third_share'], p['h_ge_R304'], p['N_min_real'], p['N_min_int']))
print('landscape h ranked:', [(t, round(out['landscape'][t]['h'], 6), out['landscape'][t]['src'][:4], '%.4e' % out['landscape'][t]['cH']) for t in out['rank_h']])
print('h_min', out['h_min_landscape'], out['h_min_point'], 'N_min real %.3f int %d' % (out['N_min_landscape_real'], out['N_min_landscape_int']))
