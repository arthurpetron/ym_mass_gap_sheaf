"""A102 final (a102_final.py): (1) all-145 third-derivative operator bounds at E0 and the all-145 local tile radius; (2) sorted peak table of the 5-block (and 13-block where available) Hessian max(d0^2, d1^2, d0d1) over Delta_2D from A99/A100/A101/A102 probes.  U(1)-false.
Tile rule (A97/A101): h^2/4 (c_H(u) + L3(u) h/2) <= 4e-7 with c_H = all-145 upper Hessian bound at E0 (A101: c13 + C_F,rest ||Y_rest132||_F), L3(u) = sum_k binom * c_op(D_k) (triangle inequality over the direction u = (cos th, sin th))."""
import json, math, os, glob
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f))); CF = 0.27959; TG = 4e-7
a101 = L('a101_final.json'); d3 = L('a102_d3.json'); out = dict(U1='U(1)-false', label='rigorous* (float64) FD-level operators; numeric where stated', CF_rest=CF)
CO = ['D000', 'D001', 'D011', 'D111', 'D111_2h', 'D111_R']
c13 = {c: L(f'a102_cop_E0_{c}_B13.json')['shell_rows'][-1]['c_op'] for c in CO}; tail = {c: CF * d3['rest132']['F_ge3'][c] for c in CO}
Fe = d3['rest132']['F_ge3']; hi = {c: c13[c] + tail[c] for c in CO}; lo = {c: c13[c] - tail[c] for c in CO}
out['third_c13'] = c13; out['third_tail132_Frobenius'] = Fe; out['third_tail132_cop_bound'] = tail; out['third_all145_interval_hlevel'] = {c: [lo[c], hi[c]] for c in CO}
out['D111_FD_check'] = dict(c13_h=c13['D111'], c13_2h=c13['D111_2h'], c13_R=c13['D111_R'], rel_h_vs_R=(c13['D111_R'] - c13['D111']) / c13['D111_R'], rel_2h_vs_h=(c13['D111'] - c13['D111_2h']) / c13['D111'], richardson_err_est_h=(c13['D111_2h'] - c13['D111']) / 3)
D5 = a101['third_deriv_cop_5block_E0']; out['A101_5block_D'] = D5; out['ratio_13_over_5'] = {c: c13[c] / D5[c] for c in D5}
cH = {c: a101['step2_intervals']['E0'][c]['hi'] for c in ('Y0', 'Y1', 'Y01')}; out['cH_all145_upper_E0'] = cH
def hsol(c, l):
    lo_, hi_ = 1e-6, 1.0
    for _ in range(100):
        h = 0.5 * (lo_ + hi_)
        if h * h / 4 * (c + l * h / 2) <= TG: lo_ = h
        else: hi_ = h
    return lo_
def tile(D, cHs, name):
    tab = []; worst = None
    for k in range(0, 91, 5):
        th = math.radians(k); u0, u1 = math.cos(th), math.sin(th)
        c = u0 ** 2 * cHs['Y0'] + u1 ** 2 * cHs['Y1'] + 2 * u0 * u1 * cHs['Y01']; l = u0 ** 3 * D['D000'] + 3 * u0 ** 2 * u1 * D['D001'] + 3 * u0 * u1 ** 2 * D['D011'] + u1 ** 3 * D['D111']
        h = hsol(c, l); tab.append(dict(theta_deg=k, cH=c, L3=l, h_tile=h, h_L3zero=hsol(c, 0.0), third_share=(h / 2 * l) / (c + h / 2 * l)))
        if worst is None or h < worst['h_tile']: worst = tab[-1]
    Lsum = D['D000'] + 3 * D['D001'] + 3 * D['D011'] + D['D111']; cmax = cHs['Y0'] + cHs['Y1'] + 2 * cHs['Y01']
    return dict(name=name, D=D, worst=worst, table=tab, h_crude_sumnorm=hsol(cmax, Lsum), Lsum=Lsum)
Dh = {c: hi[c] for c in ('D000', 'D001', 'D011', 'D111')}
DR = dict(Dh); DR['D111'] = hi['D111_R'] + abs(c13['D111_R'] - c13['D111'])   # Richardson value + |R - h| as a conservative O(h^4)-level margin
D5c = dict(D5)
out['tile_all145_hlevel'] = tile(Dh, cH, 'all-145 upper (13-block c_op + C_F,rest tail), h=0.05 FD'); out['tile_all145_richardson'] = tile(DR, cH, 'all-145 upper, D111 Richardson + |R-h| margin')
out['tile_5block_A101'] = tile(D5c, cH, '5-block D (A101) with all-145 cH'); out['A101_tile_5block_reported'] = 0.0151
# peak table ------------------------------------------------------------------
pts = {}
def add(tag, x, lab, comp, val, nb):
    p = pts.setdefault(tag, dict(x=x, comps={}, c13={}, src=set())); p['src'].add(lab)
    (p['comps'] if nb == 5 else p['c13'])[comp] = val
P = math.pi
def xof(tag):
    for f in (f'a99_y_{tag}.json', f'a100_y_{tag}.json', f'a101_y_{tag}.json'):
        if os.path.exists(os.path.join(HERE, f)): return L(f)['x'] if 'x' in L(f) else None
for f in sorted(glob.glob(os.path.join(HERE, 'a99_cop_*_Y*.json'))):
    d = L(os.path.basename(f)); nm = os.path.basename(f)[len('a99_cop_'):-5]; tag, comp = nm.rsplit('_', 1)
    for r in d['shell_rows']:
        if r['nblocks'] == 5: add(tag, xof(tag), 'A99', comp, r['c_op'], 5)
for f in sorted(glob.glob(os.path.join(HERE, 'a100_cop_*_Y*.json'))):
    d = L(os.path.basename(f)); tag = d['tag']; comp = d['comp']
    for r in d['shell_rows']:
        add(tag, xof(tag), 'A100', comp, r['c_op'], r['nblocks'])
for f in sorted(glob.glob(os.path.join(HERE, 'a102_cop_*_Y*_B5.json'))):
    d = L(os.path.basename(f)); tag = d['tag']; comp = d['comp']; h = L(f'a102_hess_{tag}.json')
    for r in d['shell_rows']: add(tag, h['x'], 'A102', comp, r['c_op'], 5)
# A99 summary values for comps whose per-component json is not in the repo listing (max over comps, 5-block)
A99max = {'E0': 5.716e-3, 'Vpi0': 3.722e-3, 'mid': 2.980e-3, 'Ea': 1.899e-3, 'dm': 1.496e-3, 'I1': 1.316e-3, 'V00': 8.383e-4}
rows = []
for tag, p in pts.items():
    m5 = max(p['comps'].values()) if p['comps'] else None; m13 = max(p['c13'].values()) if p['c13'] else None
    arg = max(p['comps'], key=p['comps'].get) if p['comps'] else None
    rows.append(dict(tag=tag, x=p['x'], max5=m5, argmax5=arg, comps5=p['comps'], max13=m13, comps13=p['c13'], A99_reported_max5=A99max.get(tag), src=sorted(p['src'])))
rows.sort(key=lambda r: -(max(r['max5'] or 0, r['A99_reported_max5'] or 0)))
out['peak_table'] = rows
out['sup_5block'] = rows[0]['tag'], max(rows[0]['max5'] or 0, rows[0]['A99_reported_max5'] or 0)
json.dump(out, open(os.path.join(HERE, 'a102_final.json'), 'w'), indent=1, default=lambda o: list(o) if isinstance(o, set) else str(o))
print(json.dumps({k: out[k] for k in ('third_c13', 'third_tail132_cop_bound', 'third_all145_interval_hlevel', 'D111_FD_check', 'ratio_13_over_5', 'sup_5block')}, indent=1, default=str))
for k in ('tile_all145_hlevel', 'tile_all145_richardson', 'tile_5block_A101'):
    t = out[k]; print(k, 'worst', json.dumps(t['worst']), 'crude', t['h_crude_sumnorm'], 'Lsum', t['Lsum'])
print('A101 reported 5-block h = 0.0151')
for r in rows: print(r['tag'], [round(v, 4) if v else v for v in (r['x'] or [None, None])], r['max5'], r['argmax5'], r['max13'], r['A99_reported_max5'], r['src'])
