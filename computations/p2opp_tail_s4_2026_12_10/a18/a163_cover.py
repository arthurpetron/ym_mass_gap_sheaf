"""A163 (a163_cover.py): revised Delta* x psi cover budget with the TRUE bulk M_psi at C and E (worst of the 5 C1 psi layers, componentwise max),
vs the C2-edge stand-in used in A162. Model as a162_bulkcurv (square cell full width W, sp = psi layer width). Area(Delta*) = pi^2/4, psi length pi/2.
For each psi split N (equal layers sp = (pi/2)/N): W_P(N) = largest square width with surplus >= 0 at P; cover = N * area / W^2 using
W = min(W_C, W_E) (conservative) and the median-like... (here only C and E sampled). Numeric stand-in; U(1)-false."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); PI = math.pi; s0 = PI / 64; AREA = PI ** 2 / 4
cur = {P: json.load(open(f'{HERE}/a162_bulkcurv_{P}.json')) for P in 'ACE'}
mc2 = cur['A']['Mpsi_C2edge_max']
Mt = {}
for P in 'EC':
    d = json.load(open(f'{HERE}/a163_mpsi_{P}.json'))
    Mt[P] = {b: max(d['psi_majorant_layers'][k][f'{b}|cert'] for k in ('01', '12', '24', '46', '68')) for b in ('PP', 'PQ', 'QQ')}
def sur(P, W, sp, M):
    c = cur[P]; m, Lam = c['m'], c['Lam']; D00, D11 = c['D00'], c['D11']
    e = {b: W * W / 8 * (D00[b] + D11[b]) + sp * sp / 8 * M.get(b, 0.0) for b in ('PP', 'PQ', 'QQ')}
    return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
def Wmax(P, sp, M):
    lo, hi = 0.0, 3.0
    if sur(P, 0, sp, M) <= 0: return 0.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        lo, hi = (mid, hi) if sur(P, mid, sp, M) > 0 else (lo, mid)
    return lo
out = dict(area=AREA, s0=s0, baseline_uniform_C1=dict(cells_2d=AREA / s0 ** 2, layers=5, total=AREA / s0 ** 2 * 5), M_true_worst_layer=Mt, M_C2edge=mc2, rows=[])
for N in (4, 5, 8, 10, 12, 14, 16, 20, 24, 32):
    sp = (PI / 2) / N; row = dict(N=N, sp=sp)
    for tag, MM in (('C2standin', {P: mc2 for P in 'ACE'}), ('true', {'C': Mt['C'], 'E': Mt['E'], 'A': mc2})):
        W = {P: Wmax(P, sp, MM[P]) for P in MM}
        row[tag] = dict(W_over_s0={P: W[P] / s0 for P in W}, note_A='A uses C2-edge stand-in (true M_psi at A not computed)')
        Wc = min(W['C'], W['E']); row[tag]['W_min_CE_over_s0'] = Wc / s0
        row[tag]['cover_min_CE'] = N * AREA / Wc ** 2 if Wc > 0 else None
        Wa = min(W.values()); row[tag]['W_min_ACE_over_s0'] = Wa / s0
        row[tag]['cover_min_ACE'] = N * AREA / Wa ** 2 if Wa > 0 else None
    out['rows'].append(row)
json.dump(out, open(f'{HERE}/a163_cover.json', 'w'), indent=1)
print('baseline', out['baseline_uniform_C1'])
for r in out['rows']:
    s = f"N={r['N']:2d} sp={r['sp']:.4f}"
    for tag in ('C2standin', 'true'):
        x = r[tag]; s += f" | {tag}: W/s0 C={x['W_over_s0']['C']:.2f} E={x['W_over_s0']['E']:.2f} A={x['W_over_s0']['A']:.2f} coverCE={x['cover_min_CE'] and round(x['cover_min_CE'])} coverACE={x['cover_min_ACE'] and round(x['cover_min_ACE'])}"
    print(s)
