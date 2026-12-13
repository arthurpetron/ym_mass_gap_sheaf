"""A103 pick (a103_pick.py): winner p* = argmax over all probes (A99-A102 table + 6 new A103 probes) of the 5-block max(d0^2,d1^2,d0d1) c_op.  Prints 'XA XB name'.  U(1)-false, numeric (5-block FD h=0.02 / 0.01)."""
import json, os, math
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f)))
rows = [dict(tag=r['tag'], x=r['x'], v=max(r['max5'] or 0, r['A99_reported_max5'] or 0), src='A99-A102') for r in L('a102_final.json')['peak_table']]
for t in ('q1', 'q2', 'q3', 'q4', 'q5', 'q6'):
    h = L(f'a103_hess_{t}.json'); c = {k: L(f'a103_cop_{t}_{k}_B5.json')['shell_rows'][-1]['c_op'] for k in ('Y0', 'Y1', 'Y01')}
    rows.append(dict(tag=t, x=h['x'], v=max(c.values()), comps=c, src='A103'))
rows.sort(key=lambda r: -r['v']); json.dump(rows, open(os.path.join(HERE, 'a103_rank.json'), 'w'), indent=1)
w = rows[0]; print(repr(w['x'][0]), repr(w['x'][1]), w['tag'])
