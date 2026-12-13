"""A108 (a108_final.py): (1) exact itemisation of the t1 = 0 edge interval certificate I_12 = [3pi/4, 13pi/16] (surplus 7.041e-7) from the committed pc49_c12.json / schur44_g16.json (+ I_10..I_15 surpluses, edge node lambda_min table) and the A71/A74/A75 2D overhead constants quoted from the audit;
(2) per-point chord-lemma cell side s(B) (rule (s^2/4)(c_H(theta) + L3(theta) s/2) <= B, s = cell SIDE, N = 2 pi / s) and L_inf half-side Delta(B) (Q_inf + C_inf = B, N = pi / Delta) at E0, s4, r4, s1, s2 for a list of budgets B;
(3) exact lattice corner counts on Delta_2D = {0 <= t1 <= t0, t0 + t1 <= pi} (area pi^2/4) for a uniform grid spacing pi/M (N = 2M) versus a two-zone adaptive grid (ridge band t1 <= pi/8 at spacing pi/M_R, rest at pi/M_C; both multiples of 8 so t1 = pi/8 is a grid line; the interface row is counted in both zones, hanging nodes not removed).
No new matrix computation: pure arithmetic on committed JSON.  U(1)-false.  Budgets are scenarios EXCEPT where marked certified (edge node lambda_min values are recorded float64 full-eigvalsh values, Theorem J psi-independent on t1 = 0)."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(HERE, f))); P = math.pi; out = {}
c8 = (P / 16) ** 2 / 8
# ---- (1) itemisation of I_12
pc = L('pc49_c12.json'); sc = [iv for iv in L('schur44_g16.json')['intervals'] if iv['i'] == 12][0]; b = sc['best']
node = min(sc['m_a'], sc['m_b']); m = pc['m']; eta2 = 2 * pc['eta']; sup = pc['sup']['PP']
ppc = {k: c8 * sup[k] for k in sup if isinstance(sup[k], (int, float))}
pq_term = pc['E_PQ'] ** 2 / pc['Lam_minus_m_minus_EQQ']; chk = m - eta2 - pc['E_Schur']
item = dict(c8=c8, node_lmin_E0=node, m=m, m_over_node=m / node, backoff=node - m, two_eta=eta2, E_PP=pc['E_PP'], E_PP_parts_c8x=ppc, E_PP_parts_sum=sum(v for k, v in ppc.items() if k in ('exact_part', 'frob_part', 'alias', 'tail')), sup_PP_parts=sup,
            E_PQ=pc['E_PQ'], E_QQ=pc['E_QQ'], Lam=pc['Lam'], Lam_minus_m_minus_EQQ=pc['Lam_minus_m_minus_EQQ'], PQ_term=pq_term, PQ_term_from_Eschur=pc['E_Schur'] - pc['E_PP'], E_Schur=pc['E_Schur'], surplus=pc['surplus'],
            residual_m_minus_2eta_minus_ESchur_minus_surplus=chk - pc['surplus'], E_Weyl=sc['E_Weyl'], weyl_surplus=sc['weyl_surplus'], shrink=b['shrink'], sum_check=node - (node - m) - eta2 - pc['E_PP'] - pq_term)
item['fractions_of_node'] = {k: v / node for k, v in dict(backoff=node - m, two_eta=eta2, E_PP=pc['E_PP'], PQ_term=pq_term, surplus=pc['surplus']).items()}
out['item_I12'] = item
edge = {}
for j, f in ((10, 'pc49_c10.json'), (11, 'pc49_c11.json'), (12, 'pc49_c12.json'), (13, 'pc53_c13.json'), (14, 'pc53_c14.json'), (15, 'pc53_c15.json')):
    d = L(f); edge[j] = dict(I=[j * P / 16, (j + 1) * P / 16], surplus=d['surplus'], m=d['m'], E_Schur=d['E_Schur'])
out['edge_intervals'] = edge
p44 = L('prep44.json'); p43 = L('prep43.json'); nodes = {}
for j in range(10, 17):
    if j % 2 == 0: nodes[j] = (p44['nodes8'].get(str(j // 2)) or p43['nodes8'][str(j // 2)])['lmin_full']
    else: nodes[j] = p44['nodes16'][str(j)]['lmin_full']
out['edge_nodes_lmin_full'] = {str(j): dict(t0=j * P / 16, lmin=v) for j, v in nodes.items()}
EIG = 4e-15; ETA2D = 3.533e-9; ETAJ = eta2
out['overheads'] = dict(EIG=EIG, two_eta_2D=ETA2D, two_eta_edge_I12=ETAJ)
# ---- (2) per-point sides
F = L('a107_final.json'); DG = F['L3_global']
def pt(t): return F['points'][t]['H_hi']
def cH(H, k): th = math.radians(k); u0, u1 = math.cos(th), math.sin(th); return u0 ** 2 * H[0] + u1 ** 2 * H[1] + 2 * u0 * u1 * H[2]
def L3(k): th = math.radians(k); u0, u1 = math.cos(th), math.sin(th); return u0 ** 3 * DG['D000'] + 3 * u0 ** 2 * u1 * DG['D001'] + 3 * u0 * u1 ** 2 * DG['D011'] + u1 ** 3 * DG['D111']
def bis(f, hi=1.0):
    a, bb = 1e-7, hi
    for _ in range(200):
        mm = 0.5 * (a + bb)
        if f(mm): a = mm
        else: bb = mm
    return a
def s_chord(H, B):
    best = None
    for k in range(91):
        c, l = cH(H, k), L3(k); s = bis(lambda s: s * s / 4 * (c + l * s / 2) <= B)
        if best is None or s < best[0]: best = (s, k)
    return best
def d_inf(H, B):
    l3 = DG['D000'] + 3 * DG['D001'] + 3 * DG['D011'] + DG['D111']
    return bis(lambda d: 0.5 * d * d * (H[0] + 2 * H[2] + H[1]) + d ** 3 / 6 * l3 <= B)
node_E0 = nodes[12]; px = dict(E0=nodes[12], s4=nodes[13], r4=nodes[14], s1=nodes[14], s2=nodes[15])
BUD = {'B_4e-7': 4e-7, 'B_edge_resid_7.041e-7': pc['surplus'], 'B_1e-6_assumed': 1e-6 - EIG - ETA2D, 'B_de_corner_1.4429e-6': 1.4429e-6 - EIG - ETA2D, 'B_E0_node_2.4672e-6': node_E0 - EIG - ETAJ}
tab = {}
for t in ('E0', 's4', 'r4', 's1', 's2'):
    H = pt(t); row = {}
    for bn, B in BUD.items():
        s, k = s_chord(H, B); d = d_inf(H, B); row[bn] = dict(B=B, s=s, theta=k, N_chord=2 * P / s, Delta=d, N_inf=P / d)
    B = px[t] - EIG - ETAJ; s, k = s_chord(H, B); d = d_inf(H, B); row['B_edge_node_proxy'] = dict(B=B, s=s, theta=k, N_chord=2 * P / s, Delta=d, N_inf=P / d, edge_node=px[t]); tab[t] = row
out['per_point'] = tab
# ---- (3) lattice counts
def cnt(M, j0, j1): return sum(M - 2 * j + 1 for j in range(j0, min(j1, M // 2) + 1))
def up8(x): return int(8 * math.ceil(x / 8))
HR = pt('r4'); area = P * P / 4; cz = {}
SC = dict(shrink=b['shrink']); res = {}
for bn, B in list(BUD.items()) + [('B_edge_node_proxy(max over 5)', None)]:
    if B is None: continue
    sR, kR = s_chord(HR, B); l3m = max(L3(k) for k in range(91))
    for cf_name, cf in (('c_far=3.0e-3', 3.0e-3), ('c_far=4.3775e-3 (measured (pi/2,0))', 4.3775e-3), ('c_far=5.4059e-3 (measured r2)', 5.4059e-3)):
        sC = bis(lambda s: s * s / 4 * (cf + l3m * s / 2) <= B)
        MU = up8(P / sR); MR = up8(P / sR); MC = up8(P / sC)
        uni = cnt(MU, 0, MU // 2); ad = cnt(MR, 0, MR // 8) + cnt(MC, MC // 8, MC // 2)
        res[f'{bn}|{cf_name}'] = dict(B=B, sR=sR, sC=sC, M_uniform=MU, N_uniform=2 * MU, M_R=MR, M_C=MC, N_R=2 * MR, N_C=2 * MC, corners_uniform=uni, corners_adaptive=ad, ratio=ad / uni, area_cells_uniform=area / sR ** 2)
    # conjectural 2D Schur-chord shrink applied to c_H (ridge) and c_far=4.3775e-3
    Bc = B; sR2 = s_chord([h / SC['shrink'] for h in HR], B)[0]; sC2 = bis(lambda s: s * s / 4 * (4.3775e-3 / SC['shrink'] + l3m / SC['shrink'] * s / 2) <= B)
    MU2 = up8(P / sR2); MC2 = up8(P / sC2); res[f'{bn}|schur-shrink-{SC["shrink"]:.2f}x (conjectural)'] = dict(B=B, sR=sR2, sC=sC2, M_uniform=MU2, corners_uniform=cnt(MU2, 0, MU2 // 2), M_R=MU2, M_C=MC2, corners_adaptive=cnt(MU2, 0, MU2 // 8) + cnt(MC2, MC2 // 8, MC2 // 2))
out['pricing'] = res; out['area'] = area; out['L3_global'] = DG; json.dump(out, open(os.path.join(HERE, 'a108_final.json'), 'w'), indent=1)
it = out['item_I12']; print('c8 %.6e' % c8); [print(k, it[k]) for k in ('node_lmin_E0', 'm', 'm_over_node', 'backoff', 'two_eta', 'E_PP', 'E_PP_parts_c8x', 'E_PP_parts_sum', 'sup_PP_parts', 'E_PQ', 'E_QQ', 'Lam', 'Lam_minus_m_minus_EQQ', 'PQ_term', 'PQ_term_from_Eschur', 'E_Schur', 'surplus', 'residual_m_minus_2eta_minus_ESchur_minus_surplus', 'E_Weyl', 'weyl_surplus', 'shrink', 'sum_check', 'fractions_of_node')]
print('edge intervals', {j: ('%.4e' % v['surplus'], '%.4e' % v['m']) for j, v in edge.items()}); print('edge nodes', {j: '%.5e' % v for j, v in nodes.items()})
for t, row in tab.items():
    for bn, v in row.items(): print(t, bn, 'B %.4e s %.5f@%d N_chord %.1f | Delta %.6f N_inf %.1f' % (v['B'], v['s'], v['theta'], v['N_chord'], v['Delta'], v['N_inf']))
for k, v in res.items(): print(k, 'B %.3e sR %.5f sC %.5f N_uni %d N_R %s N_C %s corners uni %d adapt %d ratio %.3f' % (v['B'], v['sR'], v['sC'], 2 * v['M_uniform'], 2 * v['M_R'], 2 * v['M_C'], v['corners_uniform'], v['corners_adaptive'], v['corners_adaptive'] / v['corners_uniform']))
