"""A101 step 2+3 combine (a101_final.py): certified all-145 intervals for the d0^2,d1^2,d0d1 Hessian c_op at (7pi/8,0),(pi/2,0),E0 (13-block c_op +- C_F,rest * ||Y_rest132||_F, C_F,rest = 0.27959, A98/A99 certified rigorous* float64),
and the Taylor tile radius at E0 from the measured 5-block third derivatives (A97 form h^2/4 (c_H(u) + L3(u) h/2) <= 4e-7).  U(1)-false."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f)))
CF = 0.27959; out = dict(label='rigorous* (float64) intervals (step 2); numeric 5-block third-derivative scale (step 3); U(1)-false', CF_rest=CF)
c13 = {}; rest = {}
for tag, ytag in (('E0', 'E0'), ('7pi8', 'edge_7pi8'), ('pi2', 'edge_pi2')):
    c13[tag] = {c: L(f'a100_cop_{ytag}_{c}.json')['shell_rows'][-1]['c_op'] for c in ('Y0', 'Y1', 'Y01')}
    r = L('a100_y_E0.json' if tag == 'E0' else f'a101_y_{ytag}.json')['rest132']; assert abs(r['CF_rest'] - CF) < 1e-12
    rest[tag] = {c: CF * r['F_ge3'][c] for c in ('Y0', 'Y1', 'Y01')}; rest[tag]['F_ge3'] = r['F_ge3']
iv = {t: {c: dict(c13=c13[t][c], rest=rest[t][c], lo=c13[t][c] - rest[t][c], hi=c13[t][c] + rest[t][c]) for c in ('Y0', 'Y1', 'Y01')} for t in c13}
out['step2_intervals'] = iv; out['rest132_F'] = {t: rest[t]['F_ge3'] for t in rest}
out['E0_d1sq_lo_gt_7pi8_hi'] = iv['E0']['Y1']['lo'] > iv['7pi8']['Y1']['hi']; out['margin_E0lo_minus_7pi8hi'] = iv['E0']['Y1']['lo'] - iv['7pi8']['Y1']['hi']
out['E0_d1sq_lo_gt_pi2_hi'] = iv['E0']['Y1']['lo'] > iv['pi2']['Y1']['hi']; out['margin_E0lo_minus_pi2hi'] = iv['E0']['Y1']['lo'] - iv['pi2']['Y1']['hi']
out['max_all_components'] = {t: max(iv[t][c]['hi'] for c in iv[t]) for t in iv}; out['E0_lo_vs_other_points_max_hi_all_components'] = iv['E0']['Y1']['lo'] - max(max(iv[t][c]['hi'] for c in iv[t]) for t in ('7pi8', 'pi2'))
D = {c: L(f'a101_cop_E0_{c}.json')['shell_rows'][0]['c_op'] for c in ('D000', 'D001', 'D011', 'D111')}; out['third_deriv_cop_5block_E0'] = D
d3 = L('a101_d3.json'); out['third_deriv_F5'] = d3['F5']; out['b00_conv_h_vs_2h'] = d3['b00_conv']; out['fd_h'] = d3['h']
out['ratio_cop_over_F5'] = {c: D[c] / d3['F5'][c] for c in D}
cH = {c: iv['E0'][c]['hi'] for c in ('Y0', 'Y1', 'Y01')}; TG = 4e-7; tab = []
def hsol(c, l):
    lo, hi = 1e-6, 1.0
    for _ in range(100):
        h = 0.5 * (lo + hi)
        if h * h / 4 * (c + l * h / 2) <= TG: lo = h
        else: hi = h
    return lo
worst = None
for k in range(0, 91, 5):
    th = math.radians(k); u0, u1 = math.cos(th), math.sin(th)
    c = u0 ** 2 * cH['Y0'] + u1 ** 2 * cH['Y1'] + 2 * u0 * u1 * cH['Y01']; l = u0 ** 3 * D['D000'] + 3 * u0 ** 2 * u1 * D['D001'] + 3 * u0 * u1 ** 2 * D['D011'] + u1 ** 3 * D['D111']
    h = hsol(c, l); h0 = hsol(c, 0.0); tab.append(dict(theta_deg=k, cH_upper=c, L3_upper=l, h_tile=h, h_if_L3_zero=h0, third_term_share=(h / 2 * l) / (c + h / 2 * l)))
    if worst is None or h < worst['h_tile']: worst = tab[-1]
out['tile_E0'] = tab; out['tile_E0_worst'] = worst
t97 = L('a97_tile.json')['tile']['E0']; out['A97_E0_tile_hsub_certCF'] = t97['hsub_A97_certCF']; out['tile_target'] = TG
# crude conservative: |delta|_1 style L3 = sum of all four c_op
Lsum = D['D000'] + 3 * D['D001'] + 3 * D['D011'] + D['D111']; cmax = cH['Y0'] + cH['Y1'] + 2 * cH['Y01']; out['h_crude_sumnorm'] = hsol(cmax, Lsum)
json.dump(out, open(os.path.join(HERE, 'a101_final.json'), 'w'), indent=1); print(json.dumps({k: out[k] for k in out if k not in ('tile_E0', 'step2_intervals', 'b00_conv_h_vs_2h')}, indent=1)); print(json.dumps(iv, indent=0)); print(json.dumps(tab[::3]))

