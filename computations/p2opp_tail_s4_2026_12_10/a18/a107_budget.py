"""A107 (a107_budget.py): sensitivity of the L_inf square-tile N_min to the chord/Taylor budget: budgets 4e-7 (A97 design), 7.041e-7 (the full certified t1 = 0 edge lambda_min, Edge Theorem A53; NO margin left for EIG, 2 eta_2D), plus the factor-2 relation Q_inf = 2 x (old disk rule at r = sqrt2 Delta, theta = 45).  Reads a107_final.json.  U(1)-false, numeric."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); F = json.load(open(os.path.join(HERE, 'a107_final.json'))); P = math.pi; DG = F['L3_global']; out = {}
def Q(H, d): return 0.5 * d * d * (H[0] + 2 * H[2] + H[1]) + d ** 3 / 6 * (DG['D000'] + 3 * DG['D001'] + 3 * DG['D011'] + DG['D111'])
def solve(H, B):
    a, b = 1e-6, 0.1
    for _ in range(200):
        m = 0.5 * (a + b)
        if Q(H, m) <= B: a = m
        else: b = m
    return a
for B in (4e-7, 5e-7, 7.041e-7):
    for t, p in F['points'].items():
        d = solve(p['H_hi'], B); out[f'{t}@{B:.3e}'] = dict(Delta_max=d, N_real=P / d, N=math.ceil(P / d))
for k, v in out.items(): print(k, 'Dmax %.6f N %.2f -> %d' % (v['Delta_max'], v['N_real'], v['N']))
# factor 2: old disk rule (r^2/4) c_H(45) vs Q_inf quadratic part at r = sqrt2 Delta
for t, p in F['points'].items():
    d = P / 304; r = math.sqrt(2) * d; H = p['H_hi']; q = 0.5 * d * d * (H[0] + 2 * H[2] + H[1]); old = r * r / 4 * p['cH45']; print(t, 'Q_inf quad %.4e  old rule at r=R304,45deg %.4e  ratio %.3f' % (q, old, q / old))
json.dump(out, open(os.path.join(HERE, 'a107_budget.json'), 'w'), indent=1)
