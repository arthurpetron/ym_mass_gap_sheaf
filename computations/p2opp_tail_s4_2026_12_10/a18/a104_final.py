"""A104 final (a104_final.py): all-145 certified Hessian intervals (coherent 13-block c_op +- C_F,rest ||Y_rest132||_F, C_F,rest = 0.27959; rigorous* float64) at 4 probes r2..r5 and the 10-probe all-145 ranking incl. E0 (A101) and p* (A103);
worst directional c_H(theta) = max_theta [u0^2 d0^2_hi + u1^2 d1^2_hi + 2 u0u1 d0d1_hi] per point.  U(1)-false."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f))); CF = 0.27959
P = math.pi; pts = dict(r2=(13 * P / 16, P / 8), r3=(3 * P / 4, P / 8), r4=(7 * P / 8, P / 16), r5=(13 * P / 16, 0.0))
five = {'r2': 6.831e-3, 'r3': 6.790e-3, 'r4': 6.723e-3, 'r5': 6.102e-3}
iv = {}
for t, x in pts.items():
    y = L(f'a104_y_{t}.json'); assert abs(y['rest132']['CF_rest'] - CF) < 1e-12; iv[t] = dict(x=list(x), x_over_pi=[v / P for v in x], five_block_max=five[t], F13=y['F_computed_blocks'], F_by_shell={s: v for s, v in y['rest132']['F_by_shell'].items()}, l0=y['l0'], wall_s=y['wall_s'], maxrss_MiB=y['maxrss_MiB'])
    for c in ('Y0', 'Y1', 'Y01'):
        c13 = L(f'a104_cop_{t}_{c}_B13.json')['shell_rows'][-1]['c_op']; F = y['rest132']['F_ge3'][c]; tl = CF * F
        iv[t][c] = dict(c13=c13, F_ge3=F, tail=tl, lo=c13 - tl, hi=c13 + tl)
e = L('a101_final.json')['step2_intervals']['E0']; iv['E0'] = dict(x=[3 * P / 4, 0.0], x_over_pi=[0.75, 0.0], five_block_max=5.716e-3, **{c: e[c] for c in ('Y0', 'Y1', 'Y01')})
p = L('a103_final.json'); iv['pstar'] = dict(x=p['pstar']['x'], x_over_pi=p['pstar']['x_over_pi'], five_block_max=p['pstar']['max5'], **{c: p['intervals'][c] for c in ('Y0', 'Y1', 'Y01')})
def cHworst(v):
    best = (-1, None)
    for k in range(0, 91):
        th = math.radians(k); u0, u1 = math.cos(th), math.sin(th); c = u0 ** 2 * v['Y0']['hi'] + u1 ** 2 * v['Y1']['hi'] + 2 * u0 * u1 * v['Y01']['hi']
        if c > best[0]: best = (c, k)
    return best
for t, v in iv.items(): v['cH_worst_hi'], v['cH_worst_theta_deg'] = cHworst(v); v['max_comp_hi'] = max(v[c]['hi'] for c in ('Y0', 'Y1', 'Y01')); v['d1sq_mid'] = 0.5 * (v['Y1']['lo'] + v['Y1']['hi'])
E = iv['E0']
for t, v in iv.items():
    v['d1sq_lo_gt_E0_hi'] = v['Y1']['lo'] > E['Y1']['hi']; v['d1sq_hi_gt_E0_hi'] = v['Y1']['hi'] > E['Y1']['hi']; v['d1sq_hi_gt_E0_lo'] = v['Y1']['hi'] > E['Y1']['lo']; v['cH_worst_hi_gt_E0'] = v['cH_worst_hi'] > E['cH_worst_hi']
rank = sorted(iv, key=lambda t: -iv[t]['Y1']['hi']); out = dict(U1='U(1)-false', label='rigorous* (float64)', CF_rest=CF, points=iv, rank_by_d1sq_hi=rank, rank_by_cH_worst=sorted(iv, key=lambda t: -iv[t]['cH_worst_hi']))
json.dump(out, open(os.path.join(HERE, 'a104_final.json'), 'w'), indent=1)
for t in rank:
    v = iv[t]; print(t, [round(a, 4) for a in v['x_over_pi']], '5blk %.3e' % v['five_block_max'], 'd0^2 [%.4e,%.4e] d1^2 [%.4e,%.4e] d0d1 [%.4e,%.4e]' % (v['Y0']['lo'], v['Y0']['hi'], v['Y1']['lo'], v['Y1']['hi'], v['Y01']['lo'], v['Y01']['hi']), 'cH %.4e@%d' % (v['cH_worst_hi'], v['cH_worst_theta_deg']), 'lo>E0hi', v['d1sq_lo_gt_E0_hi'], 'hi>E0hi', v['d1sq_hi_gt_E0_hi'], 'cH>E0', v['cH_worst_hi_gt_E0'])
for t in pts: print(t, 'tail F by shell d1^2', {s: '%.2e' % w['Y1'] for s, w in iv[t]['F_by_shell'].items()}, 'F13', iv[t]['F13'])
