"""A52/A53: combine the two half-interval Cauchy-FFT sup bounds of I_j = I_{j,-} u I_{j,+} (pc49.py run with tag c<j>m / c<j>p, interval index j, d = pi/64)
into the I_j Schur-Complement Decoupled Chord check.  For X,Y in {P,Q}:  sup_{I_j} ||X G''_poly Y|| = max(sup_{I_{j,-}}, sup_{I_{j,+}}) <= max(total_-, total_+)
(each total = exact Cauchy part + Frobenius remainder + Alias + Tail on that half's own disc).  Then exactly the A43/A48 inequality on I_j (c8 = h^2/8, h = pi/16,
endpoint LMIs / Schur pair (P, Q) / m / Lam / eta_j unchanged):  surplus = m - 2 eta_j - E_PP - E_PQ^2 / (Lam - m - E_QQ).  rigorous* (float).  usage: pc53_sub.py j -> pc53_c<j>.json"""
import json, math, sys
H = '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18'; j = int(sys.argv[1])
A = [json.load(open(H + '/pc49_c%d%s.json' % (j, sd))) for sd in 'mp']
for o in A: assert o['interval'] == j and abs(o['d'] - math.pi / 64) < 1e-15 and o['r'] < o['R'] and o['D00'] < o['gap_half'] and o['perron_max_dist'] < o['gap_half']
assert abs(A[0]['s'] - ((2 * j + 1) * math.pi / 32 - math.pi / 64)) < 1e-12 and abs(A[1]['s'] - ((2 * j + 1) * math.pi / 32 + math.pi / 64)) < 1e-12
for k in ('m', 'Lam', 'eta', 'A44_cond_surplus'): assert A[0][k] == A[1][k], k
h = math.pi / 16; c8 = h * h / 8; m_, Lam, eta = A[0]['m'], A[0]['Lam'], A[0]['eta']
sup = {k: max(A[0]['sup'][k]['total'], A[1]['sup'][k]['total']) for k in ('PP', 'PQ', 'QQ')}
EPP, EPQ, EQQ = (c8 * sup[k] for k in ('PP', 'PQ', 'QQ')); gap = Lam - m_ - EQQ; assert gap > 0
ES = EPP + EPQ ** 2 / gap; surplus = m_ - 2 * eta - ES
out = dict(interval=j, I=A[0]['I'], halves=[dict(tag=o['tag'], s=o['s'], R=o['R'], N=o['N'], NL_used=o['NL_used'], M_R=o['M_R'], alias=o['alias'], tail=o['tail'], D00=o['D00'], gap_half=o['gap_half'],
           perron_max_res=o['perron_max_res'], sup={k: o['sup'][k]['total'] for k in ('PP', 'PQ', 'QQ')}, G2_mid=o['G2_mid'], checks=o['checks']) for o in A],
           sup=sup, m=m_, Lam=Lam, eta=eta, E_PP=EPP, E_PQ=EPQ, E_QQ=EQQ, E_Schur=ES, surplus=surplus, passes=surplus > 0, A44_cond_surplus=A[0]['A44_cond_surplus'], FD_standin=A[0]['FD_standin'])
json.dump(out, open(H + '/pc53_c%d.json' % j, 'w'), indent=1); print(json.dumps({k: out[k] for k in ('interval', 'sup', 'E_Schur', 'surplus', 'passes', 'A44_cond_surplus')}))
