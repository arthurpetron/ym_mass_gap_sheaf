"""A105 final (a105_final.py): all-145 certified Hessian intervals (13-block c_op +- C_F,rest ||Y_rest132||_F, rigorous* float64) at 5 neighbours of r4 = (7pi/8, pi/16) and the merged certified landscape (A100/A101/A103/A104/A105);
worst-directional c_H(theta) = max_theta [u0^2 d0^2_hi + u1^2 d1^2_hi + 2 u0 u1 d0d1_hi] (1-degree grid); tile rule h^2/4 (c_H + L3 h/2) <= 4e-7 with L3 = componentwise max of the all-145 third-derivative upper bounds measured at E0 (A102) and r4 (A104)
(numeric: L3 not re-measured at the new points).  U(1)-false."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f))); CF = 0.27959; P = math.pi; TG = 4e-7
pts = dict(s1=(7 * P / 8, P / 32), s2=(15 * P / 16, P / 16), s3=(7 * P / 8, 3 * P / 32), s4=(13 * P / 16, P / 32), s5=(15 * P / 16, 0.0))
iv = {}
for t, x in pts.items():
    y = L(f'a105_y_{t}.json'); assert abs(y['rest132']['CF_rest'] - CF) < 1e-12
    iv[t] = dict(x=list(x), x_over_pi=[v / P for v in x], F13=y['F_computed_blocks'], F_by_shell=y['rest132']['F_by_shell'], wall_s=y['wall_s'], maxrss_MiB=y['maxrss_MiB'])
    for c in ('Y0', 'Y1', 'Y01'):
        c13 = L(f'a105_cop_{t}_{c}_B13.json')['shell_rows'][-1]['c_op']; F = y['rest132']['F_ge3'][c]; tl = CF * F; iv[t][c] = dict(c13=c13, F_ge3=F, tail=tl, lo=c13 - tl, hi=c13 + tl)
old = L('a104_final.json')['points']; names = dict(E0='E0 (3pi/4,0)', pstar='p* (13pi/16,pi/16)', r2='(13pi/16,pi/8)', r3='(3pi/4,pi/8)', r4='(7pi/8,pi/16)', r5='(13pi/16,0)')
a101 = L('a101_final.json')['step2_intervals']
for t, v in old.items(): iv[t] = dict(x=v['x'], x_over_pi=v['x_over_pi'], **{c: v[c] for c in ('Y0', 'Y1', 'Y01')})
for t, x in (('7pi8', (7 * P / 8, 0.0)), ('pi2', (P / 2, 0.0))): iv[t] = dict(x=list(x), x_over_pi=[x[0] / P, 0.0], **{c: a101[t][c] for c in ('Y0', 'Y1', 'Y01')})
def cHworst(v):
    best = (-1, None)
    for k in range(0, 91):
        th = math.radians(k); u0, u1 = math.cos(th), math.sin(th); c = u0 ** 2 * v['Y0']['hi'] + u1 ** 2 * v['Y1']['hi'] + 2 * u0 * u1 * v['Y01']['hi']
        if c > best[0]: best = (c, k)
    return best
for t, v in iv.items(): v['cH_worst_hi'], v['cH_worst_theta_deg'] = cHworst(v); v['d1sq_hi'] = v['Y1']['hi']
ref = iv['r4']['cH_worst_hi']
for t, v in iv.items(): v['cH_vs_r4_rel'] = v['cH_worst_hi'] / ref - 1
d104 = L('a104_final2.json'); DE0 = d104['D_all145_E0_A102']; D4 = {c: d104['all145_interval'][c][1] for c in ('D000', 'D001', 'D011', 'D111')}; DG = {c: max(DE0[c], D4[c]) for c in DE0}
def hsol(c, l):
    a, b = 1e-6, 1.0
    for _ in range(100):
        h = 0.5 * (a + b)
        if h * h / 4 * (c + l * h / 2) <= TG: a = h
        else: b = h
    return a
def tile(v, D):
    worst = None
    for k in range(0, 91):
        th = math.radians(k); u0, u1 = math.cos(th), math.sin(th); c = u0 ** 2 * v['Y0']['hi'] + u1 ** 2 * v['Y1']['hi'] + 2 * u0 * u1 * v['Y01']['hi']
        l = u0 ** 3 * D['D000'] + 3 * u0 ** 2 * u1 * D['D001'] + 3 * u0 * u1 ** 2 * D['D011'] + u1 ** 3 * D['D111']; h = hsol(c, l)
        if worst is None or h < worst['h_tile']: worst = dict(theta_deg=k, cH=c, L3=l, h_tile=h, h_L3zero=hsol(c, 0.0), third_share=(h / 2 * l) / (c + h / 2 * l))
    return worst
for t, v in iv.items(): v['tile_Lglob'] = tile(v, DG)
rank = sorted(iv, key=lambda t: -iv[t]['cH_worst_hi']); out = dict(U1='U(1)-false', label='rigorous* (float64) intervals; numeric tile (L3 = max over E0, r4 measurements)', CF_rest=CF, L3_global_max_E0_r4=DG, threshold_1pct=ref * 1.01, points=iv, rank_by_cH_worst=rank, rank_by_d1sq_hi=sorted(iv, key=lambda t: -iv[t]['d1sq_hi']))
json.dump(out, open(os.path.join(HERE, 'a105_final.json'), 'w'), indent=1)
for t in rank:
    v = iv[t]; print(t, [round(a, 5) for a in v['x_over_pi']], 'd0^2 [%.4e,%.4e] d1^2 [%.4e,%.4e] d0d1 [%.4e,%.4e]' % (v['Y0']['lo'], v['Y0']['hi'], v['Y1']['lo'], v['Y1']['hi'], v['Y01']['lo'], v['Y01']['hi']), 'cH %.4e@%d (%+.2f%% vs r4)' % (v['cH_worst_hi'], v['cH_worst_theta_deg'], 100 * v['cH_vs_r4_rel']), 'h %.5f' % v['tile_Lglob']['h_tile'])
print('threshold 1%%: %.4e' % (ref * 1.01), 'L3 glob', DG)
for t in pts: print(t, 'F_ge3', {c: '%.3e' % iv[t][c]['F_ge3'] for c in ('Y0', 'Y1', 'Y01')}, '13c', {c: '%.4e' % iv[t][c]['c13'] for c in ('Y0', 'Y1', 'Y01')}, 'F by shell d1^2', {s: '%.1e' % w['Y1'] for s, w in sorted(iv[t]['F_by_shell'].items())})
