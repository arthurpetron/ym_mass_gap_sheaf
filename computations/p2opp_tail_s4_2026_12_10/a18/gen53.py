"""A53: complete 16/16 ledger of the t1 = 0 edge [0, pi] x {0} (unconditional Schur-Complement Decoupled Chord Theorem with exact Cauchy-FFT D2G'_poly sups + 2 eta_j).
Reads pc49_c<j>.json (j = 0..12), pc49_c<j>{m,p}.json + pc53_c<j>.json (j = 13..15), a48_psd.json, schur43_g16.json / schur44_g16.json.  -> ledger53.json.  Pure JSON bookkeeping, no heavy compute."""
import json, math, os
H = '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18'; L = lambda f: json.load(open(os.path.join(H, f)))
h = math.pi / 16; c8 = h * h / 8; rows = []; subs = []
cond = L('schur43_g16.json')['summary']['surplus'] + L('schur44_g16.json')['summary']['surplus']
psd = L('a48_psd.json'); assert psd['eps'] == 0.03 and all(str(j) in psd['per_interval'] for j in range(16))
def chk(o):
    c = o['checks']; s = o['sup']
    return dict(Pi1_sym=c['Pi1_sym'], Pi1_idem=c['Pi1_idem'], Q_orth=c['Q_orth'], D00=o['D00'], g2=o['gap_half'], D00_ok=o['D00'] < o['gap_half'], perron_res=o['perron_max_res'], perron_dist=o['perron_max_dist'],
                perron_ok=o['perron_max_dist'] < o['gap_half'], alias=o['alias'], tail=o['tail'], AT=o['alias'] + o['tail'], c8AT=c8 * (o['alias'] + o['tail']), tail_direct_rel=abs(o['tail'] - o['tail_direct']) / max(o['tail'], 1e-300),
                herm_max=max(v['herm_term'] for v in o['coef'].values()), lmin_end=o['verify_lmin_endpoints'], sup={k: s[k]['total'] for k in s}, N=o['N'], R=o['R'], s=o['s'], NL=o['NL_used'], M_R=o['M_R'], rss=o['maxrss_MiB'])
for j in range(16):
    if j < 13:
        o = L('pc49_c%d.json' % j); assert o['interval'] == j; c = chk(o); ok = c['D00_ok'] and c['perron_ok'] and o['passes'] and o['surplus'] > 0
        rows.append(dict(j=j, I=o['I'], mode='single', N=o['N'], R=o['R'], sup=c['sup'], E_PP=o['E_PP'], E_PQ=o['E_PQ'], E_QQ=o['E_QQ'], E_Schur=o['E_Schur'], m=o['m'], Lam=o['Lam'], two_eta=2 * o['eta'], surplus=o['surplus'], cond=cond[j], lmin_end=o['verify_lmin_endpoints'], checks_ok=ok, worst=c))
    else:
        A = [L('pc49_c%d%s.json' % (j, sd)) for sd in 'mp']; P = L('pc53_c%d.json' % j); cs = [chk(o) for o in A]
        for sd, o, c in zip('mp', A, cs): subs.append(dict(tag='c%d%s' % (j, sd), surplus_halfonly=o['surplus'], **c))
        # independent recomputation of the combined surplus
        sup = {k: max(c['sup'][k] for c in cs) for k in ('PP', 'PQ', 'QQ')}; m_, Lam, eta = P['m'], P['Lam'], P['eta']
        EPP, EPQ, EQQ = (c8 * sup[k] for k in ('PP', 'PQ', 'QQ')); ES = EPP + EPQ ** 2 / (Lam - m_ - EQQ); s_ = m_ - 2 * eta - ES
        assert abs(s_ - P['surplus']) < 1e-18 and Lam - m_ - EQQ > 0
        ok = all(c['D00_ok'] and c['perron_ok'] for c in cs) and P['passes'] and s_ > 0 and all(A[0][k] == A[1][k] for k in ('m', 'Lam', 'eta', 'verify_lmin_endpoints'))
        rows.append(dict(j=j, I=P['I'], mode='2 sub-discs', N=[o['N'] for o in A], R=[o['R'] for o in A], sup=sup, E_PP=EPP, E_PQ=EPQ, E_QQ=EQQ, E_Schur=ES, m=m_, Lam=Lam, two_eta=2 * eta, surplus=s_, cond=cond[j], lmin_end=A[0]['verify_lmin_endpoints'], checks_ok=ok, worst=None))
assert all(abs(rows[j]['I'][0] - j * h) < 1e-12 and abs(rows[j]['I'][1] - (j + 1) * h) < 1e-12 for j in range(16))
lm = [x for r in rows for x in r['lmin_end']]
jmin = min(range(16), key=lambda j: rows[j]['surplus'])
allc = [chk(L('pc49_c%d.json' % j)) for j in range(13)] + subs
out = dict(rows=rows, subdiscs=subs, n_pass=sum(r['checks_ok'] and r['surplus'] > 0 for r in rows), n_endpoint_lmis=len(lm), min_endpoint_lmin=min(lm),
           min_surplus=rows[jmin]['surplus'], argmin=jmin, max_two_eta=max(r['two_eta'] for r in rows), A48=dict(eps=psd['eps'], cholesky_certs=psd['cholesky_certs'], n_blocks=psd['n_blocks']),
           worst_checks=dict(Pi1_idem=max(c['Pi1_idem'] for c in allc), Q_orth=max(c['Q_orth'] for c in allc), herm=max(c['herm_max'] for c in allc), perron_res=max(c['perron_res'] for c in allc),
                             D00_margin_min=min(c['g2'] - c['D00'] for c in allc), max_c8AT=max(c['c8AT'] for c in allc), tail_rel=max(c['tail_direct_rel'] for c in allc)))
json.dump(out, open(os.path.join(H, 'ledger53.json'), 'w'), indent=1)
for r in rows: print('I_%d %s N=%s R=%s E_PP/PQ/QQ=%.3e/%.3e/%.3e ES=%.3e 2eta=%.2e surplus=%.4e cond=%.4e ratio=%.3f ok=%s' % (r['j'], r['mode'], r['N'], r['R'], r['E_PP'], r['E_PQ'], r['E_QQ'], r['E_Schur'], r['two_eta'], r['surplus'], r['cond'], r['surplus'] / r['cond'], r['checks_ok']))
for c in subs: print(c['tag'], 's=%.5f N=%d R=%.4f M_R=%.1f NL=%d AT=%.3e c8AT=%.2e D00=%.4f/g2=%.4f pres=%.1e pdist=%.3f idem=%.1e Q=%.1e herm=%.1e sup PP/PQ/QQ=%.3e/%.3e/%.3e half_surplus=%.4e rss=%.0f' % (c['s'], c['N'], c['R'], c['M_R'], c['NL'], c['AT'], c['c8AT'], c['D00'], c['g2'], c['perron_res'], c['perron_dist'], c['Pi1_idem'], c['Q_orth'], c['herm_max'], c['sup']['PP'], c['sup']['PQ'], c['sup']['QQ'], c['surplus_halfonly'], c['rss']))
print({k: out[k] for k in ('n_pass', 'n_endpoint_lmis', 'min_endpoint_lmin', 'min_surplus', 'argmin', 'max_two_eta', 'worst_checks')})
