"""A103 final (a103_final.py): at the winning peak p* (a103_pick.py): certified all-145 Hessian intervals (13-block c_op +- C_F,rest ||Y_rest132||_F, C_F,rest = 0.27959) and the local tile radius h from h^2/4 (c_H + L3 h/2) <= 4e-7,
with L3 = A102 all-145 third-derivative upper bounds AT E0 (a102_final.json; NOT re-measured at p*, numeric scale assumption).  U(1)-false; rigorous* (float64) intervals, numeric L3."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f))); CF = 0.27959; TG = 4e-7
rank = L('a103_rank.json'); ps = rank[0]; y = L('a103_y_pstar.json'); assert abs(y['rest132']['CF_rest'] - CF) < 1e-12
iv = {}
for c in ('Y0', 'Y1', 'Y01'):
    c13 = L(f'a103_cop_pstar_{c}_B13.json')['shell_rows'][-1]['c_op']; F = y['rest132']['F_ge3'][c]; t = CF * F
    iv[c] = dict(c13=c13, F_ge3=F, tail=t, lo=c13 - t, hi=c13 + t)
a102 = L('a102_final.json'); D = {c: v[1] for c, v in a102['third_all145_interval_hlevel'].items() if c in ('D000', 'D001', 'D011', 'D111')}
cH = {c: iv[c]['hi'] for c in iv}
def hsol(c, l):
    lo, hi = 1e-6, 1.0
    for _ in range(100):
        h = 0.5 * (lo + hi)
        if h * h / 4 * (c + l * h / 2) <= TG: lo = h
        else: hi = h
    return lo
tab = []; worst = None
for k in range(0, 91, 5):
    th = math.radians(k); u0, u1 = math.cos(th), math.sin(th)
    c = u0 ** 2 * cH['Y0'] + u1 ** 2 * cH['Y1'] + 2 * u0 * u1 * cH['Y01']; l = u0 ** 3 * D['D000'] + 3 * u0 ** 2 * u1 * D['D001'] + 3 * u0 * u1 ** 2 * D['D011'] + u1 ** 3 * D['D111']
    h = hsol(c, l); tab.append(dict(theta_deg=k, cH=c, L3=l, h_tile=h, h_L3zero=hsol(c, 0.0), third_share=(h / 2 * l) / (c + h / 2 * l)))
    if worst is None or h < worst['h_tile']: worst = tab[-1]
Lsum = D['D000'] + 3 * D['D001'] + 3 * D['D011'] + D['D111']; cmax = cH['Y0'] + cH['Y1'] + 2 * cH['Y01']
# compare to the 2nd-ranked probe
out = dict(U1='U(1)-false', label='rigorous* (float64) intervals; numeric L3 (E0 scale)', pstar=dict(tag=ps['tag'], x=ps['x'], x_over_pi=[v / math.pi for v in ps['x']], max5=ps['v']), intervals=iv, max_hi=max(v['hi'] for v in iv.values()), max_lo=max(v['lo'] for v in iv.values()),
           L3_E0_all145_hi=D, tile_worst=worst, tile_table=tab, h_crude_sumnorm=hsol(cmax, Lsum), A102_E0_tile_all145=0.01499, ranking=[dict(tag=r['tag'], x_over_pi=[v / math.pi for v in r['x']], max5=r['v']) for r in rank])
json.dump(out, open(os.path.join(HERE, 'a103_final.json'), 'w'), indent=1)
print(json.dumps({k: out[k] for k in ('pstar', 'intervals', 'max_hi', 'max_lo', 'L3_E0_all145_hi', 'tile_worst', 'h_crude_sumnorm')}, indent=1))
for r in out['ranking']: print(r['tag'], [round(v, 4) for v in r['x_over_pi']], '%.4e' % r['max5'])
