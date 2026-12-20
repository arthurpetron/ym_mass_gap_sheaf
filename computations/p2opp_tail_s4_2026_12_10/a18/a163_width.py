"""A163 (a163_width.py): predicted bulk macro-cell widths with the TRUE bulk M_psi (a163_mpsi_{E,C}.json) vs the C2-edge stand-in, and the
psi half-layer width needed. Model as a162_bulkcurv: surplus = m - E_PP - E_PQ^2/(Lam - m - E_QQ),
E_b = W^2/8 (|D00|_b + |D11|_b) + sp^2/8 M_b  (square cell of full width W; sp = psi layer width). Numeric stand-in; U(1)-false."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); PI = math.pi; s0 = PI / 64
out = {}
for P in 'EC':
    d = json.load(open(f'{HERE}/a163_mpsi_{P}.json')); cur = json.load(open(f'{HERE}/a162_bulkcurv_{P}.json'))
    m, Lam, D00, D11 = cur['m'], cur['Lam'], cur['D00'], cur['D11']; Mc2 = cur['Mpsi_C2edge_max']
    def sur(W, sp, M):
        e = {b: W * W / 8 * (D00[b] + D11[b]) + sp * sp / 8 * M.get(b, 0.0) for b in ('PP', 'PQ', 'QQ')}
        return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
    def root(f, lo, hi):
        if f(lo) <= 0: return 0.0
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if f(mid) > 0: lo = mid
            else: hi = mid
        return lo
    R = dict(m=m, Lam=Lam, Mpsi_C2edge_max=Mc2)
    for key in ('01', '12', '24', '46', '68'):
        lay = d['psi_majorant_layers'][key]; M = {b: lay[f'{b}|cert'] for b in ('PP', 'PQ', 'QQ')}; sp = lay['s_psi']
        R[key] = dict(s_psi=sp, M_true=M, ratio_true_over_C2={b: M[b] / Mc2[b] for b in M},
                      W_true=root(lambda W: sur(W, sp, M), 0, 3), W_C2standin=root(lambda W: sur(W, sp, Mc2), 0, 3),
                      sp_max_true_at_W0=root(lambda s: sur(0, s, M), 0, 3), sp_max_C2_at_W0=root(lambda s: sur(0, s, Mc2), 0, 3),
                      surplus_W0_true=sur(0, sp, M), surplus_W0_C2=sur(0, sp, Mc2),
                      **{f'surplus_true_{q}s0': sur(q * s0, sp, M) for q in (0.5, 1, 2, 3, 4)})
        R[key]['W_true_over_s0'] = R[key]['W_true'] / s0; R[key]['W_C2standin_over_s0'] = R[key]['W_C2standin'] / s0
        R[key]['sp_max_true_over_pi16'] = R[key]['sp_max_true_at_W0'] / (PI / 16)
    # uniform psi split: smallest number of equal psi layers over [pi/2, pi] (length pi/2) such that sp <= sp_max at W = 0
    spm = min(R[k]['sp_max_true_at_W0'] for k in ('01', '12', '24', '46', '68'))
    R['psi_split'] = dict(sp_max_true_min_over_layers=spm, n_equal_layers_min=math.ceil((PI / 2) / spm) if spm > 0 else None)
    out[P] = R
json.dump(out, open(f'{HERE}/a163_width.json', 'w'), indent=1)
for P in out:
    print('==', P, 'm', out[P]['m'])
    for k in ('01', '12', '24', '46', '68'):
        v = out[P][k]
        print(k, 'ratio', {b: round(x, 2) for b, x in v['ratio_true_over_C2'].items()}, 'W_true/s0 %.3f W_C2/s0 %.3f' % (v['W_true_over_s0'], v['W_C2standin_over_s0']),
              'surW0 true %.3e C2 %.3e' % (v['surplus_W0_true'], v['surplus_W0_C2']), 'sp_max_true %.4f = %.3f*(pi/16)' % (v['sp_max_true_at_W0'], v['sp_max_true_over_pi16']),
              'sp_max_C2 %.4f' % v['sp_max_C2_at_W0'], 'sur true 0.5s0 %.3e' % v['surplus_true_0.5s0'])
    print(out[P]['psi_split'])
