"""A104 final 2 (a104_final2.py): third-derivative scale and local tile radius at r4 = (7pi/8, pi/16), the point with the largest worst-directional all-145 c_H (A104 step 1).  all-145 D upper = 13-block c_op + C_F,rest ||d^3 Z_{|b|inf>=3}||_F (A102 recipe, FD h = 0.05);
tile rule h^2/4 (c_H(u) + L3(u) h/2) <= 4e-7 with c_H = all-145 Hessian upper bounds at r4 (a104_final.json), L3(u) = triangle-inequality directional sum.  Also: the same rule at r5, p*, E0 with the E0 L3 (A102) for comparison.  U(1)-false; rigorous* (float64) FD-level, numeric in the h->0 limit."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f))); CF = 0.27959; TG = 4e-7
CO = ['D000', 'D001', 'D011', 'D111', 'D111_2h', 'D111_R']; d3 = L('a104_d3.json'); F = d3['rest132']['F_ge3']
c13 = {c: L(f'a104_cop_r4d3_{c}_B13.json')['shell_rows'][-1]['c_op'] for c in CO}; tail = {c: CF * F[c] for c in CO}; hi = {c: c13[c] + tail[c] for c in CO}; lo = {c: c13[c] - tail[c] for c in CO}
pts = L('a104_final.json')['points']; e102 = L('a102_final.json')['third_all145_interval_hlevel']; DE0 = {c: e102[c][1] for c in ('D000', 'D001', 'D011', 'D111')}
def hsol(c, l):
    a, b = 1e-6, 1.0
    for _ in range(100):
        h = 0.5 * (a + b)
        if h * h / 4 * (c + l * h / 2) <= TG: a = h
        else: b = h
    return a
def tile(cH, D):
    tab = []; worst = None
    for k in range(0, 91, 1):
        th = math.radians(k); u0, u1 = math.cos(th), math.sin(th)
        c = u0 ** 2 * cH['Y0'] + u1 ** 2 * cH['Y1'] + 2 * u0 * u1 * cH['Y01']; l = u0 ** 3 * D['D000'] + 3 * u0 ** 2 * u1 * D['D001'] + 3 * u0 * u1 ** 2 * D['D011'] + u1 ** 3 * D['D111']
        h = hsol(c, l); r = dict(theta_deg=k, cH=c, L3=l, h_tile=h, h_L3zero=hsol(c, 0.0), third_share=(h / 2 * l) / (c + h / 2 * l)); tab.append(r)
        if worst is None or h < worst['h_tile']: worst = r
    return worst, tab
def cHof(t): return {c: (pts[t][c]['hi'] if c in pts[t] else None) for c in ('Y0', 'Y1', 'Y01')}
Dh = {c: hi[c] for c in ('D000', 'D001', 'D011', 'D111')}; Dr = dict(Dh); Dr['D111'] = hi['D111_R'] + abs(c13['D111_R'] - c13['D111'])
out = dict(U1='U(1)-false', label='rigorous* (float64) FD-level', point=d3['point'], CF_rest=CF, c13=c13, F_ge3_d3=F, tail=tail, all145_interval={c: [lo[c], hi[c]] for c in CO}, F13_d3=d3['F13'],
           D111_FD_check=dict(rel_h_vs_R=(c13['D111_R'] - c13['D111']) / c13['D111_R'], rel_2h_vs_h=(c13['D111'] - c13['D111_2h']) / c13['D111']), D_all145_E0_A102=DE0)
w, tab = tile(cHof('r4'), Dh); out['tile_r4_own_L3'] = w; wr, _ = tile(cHof('r4'), Dr); out['tile_r4_own_L3_richardson'] = wr; out['tile_r4_L3zero'] = w['h_L3zero']
out['tile_with_E0_L3'] = {t: tile(cHof(t), DE0)[0] for t in ('E0', 'pstar', 'r4', 'r5')}; out['tile_r4_table_10deg'] = tab[::10]
json.dump(out, open(os.path.join(HERE, 'a104_final2.json'), 'w'), indent=1)
print('D c13', c13); print('tail', tail); print('all145 hi', hi); print('E0 A102 D', DE0, 'ratio r4/E0', {c: hi[c] / DE0[c] for c in DE0})
print('D111 check', out['D111_FD_check']); print('r4 tile own L3', w); print('richardson', wr['h_tile'])
for t, v in out['tile_with_E0_L3'].items(): print('E0-L3 tile', t, v['h_tile'], v['theta_deg'], v['cH'])
