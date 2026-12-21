"""A165 (a165_summary.py): assemble the Addendum 165 summary/certificate from the Layer-0 basis, corner psi-majorants,
close output and corner ADMM results (copied from /tmp/ym35/a165/meta into a18/ as a165_*.json).  Aggregation only.
Reports LB_min, the loss decomposition R_edge / R_psi / R_total at the best back-off, net surplus, and the corner-00
psi profile J = 0, 1, 3, 5, 6, 9 plus the J = 9 extended run.  U(1)-false."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
S = os.environ.get('SDIR', '/tmp/ym35/a165/meta')
PI = math.pi; s0 = PI / 64.0; SP = PI / 32.0
CORNERS = ['00', '10', '01', '11']
def J(p): return json.load(open(p))
basis = J(f'{S}/basis_0_1.json')
mpsi = {c: J(f'{S}/mpsi_{c}.json') for c in CORNERS}
close = J(os.path.join(HERE, 'a165_macrocell.json'))
L = close['layers']['0_1']
D00 = close['curvature_E_standin']['D00']; D11 = close['curvature_E_standin']['D11']
M = L['M_psi_max']
bf = L['best_f']; v = L['by_f'][bf]; m = v['m']; Lam = v['Lam']

def ev(Wx, ue, up):
    e = {b: ((Wx * Wx / 8.0) * (D00[b] + D11[b]) if ue else 0.0) + ((SP * SP / 8.0) * M[b] if up else 0.0)
         for b in ('PP', 'PQ', 'QQ')}
    den = Lam - m - e['QQ']
    s = m - e['PP'] - e['PQ'] * e['PQ'] / den
    return dict(e=e, schur_PQ2_over_den=e['PQ'] * e['PQ'] / den, denom=den, surplus=s, loss=m - s)

W = 3.0 * s0
full = ev(W, True, True); edge = ev(W, True, False); psi = ev(0.0, False, True)
Wmax = v['W_max_over_s0']

corners_xy = {
    '00': dict(t0='pi/2 - 3pi/128 = 61pi/128', t1='pi/4 - 3pi/128 = 29pi/128'),
    '10': dict(t0='pi/2 + 3pi/128 = 67pi/128', t1='pi/4 - 3pi/128 = 29pi/128'),
    '01': dict(t0='pi/2 - 3pi/128 = 61pi/128', t1='pi/4 + 3pi/128 = 35pi/128'),
    '11': dict(t0='pi/2 + 3pi/128 = 67pi/128', t1='pi/4 + 3pi/128 = 35pi/128'),
}
for c in CORNERS:
    corners_xy[c]['twist_offset_build25'] = J(os.path.join(HERE, f'build25_a165_{c}.json'))['twist_offset']
    corners_xy[c]['t0'] += ' = %.17g' % (PI/2 + (1 if c[0] == '1' else -1) * 1.5 * s0)
    corners_xy[c]['t1'] += ' = %.17g' % (PI/4 + (1 if c[1] == '1' else -1) * 1.5 * s0)

prof = []
for j in (0, 1, 3, 5, 6, 9):
    d = J(f'{S}/admm_00_{j}.json'); b = d['best']
    prof.append(dict(J=j, psi=d['psi'], psi_exact=f'pi/2 + {j}pi/32', LB=b['LB'], UB=b['UB'], LB_it=b['LB_it'],
                     iters=d['iters'], stopped_early=d.get('stopped_early'), warm=d['warm'],
                     packed_eigvalsh_lmin=(J(f'{S}/m_00_{j}.json')['lmin'] if j in (0, 1) else None),
                     checks=[dict(it=c['it'], LB=c['LB'], UB=c['UB']) for c in d['checks']]))
d = J(f'{S}/admm_00_9_ext.json'); b = d['best']
ext = dict(J=9, psi=d['psi'], LB=b['LB'], UB=b['UB'], LB_it=b['LB_it'], iters=d['iters'], warm=d['warm'],
           checks=[dict(it=c['it'], LB=c['LB'], UB=c['UB']) for c in d['checks']])

layer0_corners = {}
for c in CORNERS:
    for j in (0, 1):
        dd = J(f'{S}/admm_{c}_{j}.json')
        layer0_corners[f'{c}|{j}'] = dict(admm_LB=dd['best']['LB'], admm_UB=dd['best']['UB'], iters=dd['iters'],
                                         packed_eigvalsh_lmin=J(f'{S}/m_{c}_{j}.json')['lmin'],
                                         basis_eigvalsh_lmin=basis['corner_lmin'][f'{c}|{j}'])

out = dict(
    tag='U(1)-false',
    rigor=dict(corner_LB='rigorous* (float64): lambda_min(G\' + L) of stored ADMM witness by full eigvalsh, unenclosed LAPACK',
               corner_LMI='rigorous* (float64): Schur-complement Lambda + full-eigvalsh verification',
               M_psi='Cholesky-certified block norms of the 32-sample Fourier expansion (float64 Cholesky)',
               curvature='numeric: FD central second differences at E from a162_bulkcurv_E.json (stand-in, not a bound)',
               surplus='numeric stand-in model (A162 lineage); not rigorous in the arb sense'),
    macro_cell=close['macro_cell'],
    corners=corners_xy,
    layer0=dict(
        psi_interval=basis['psi_interval'], psi_interval_exact='[pi/2, pi/2 + pi/32] = [pi/2, 17pi/32]',
        rank=basis['rank'], LC=basis['LC'],
        corners=layer0_corners,
        LB_min=basis['mmin'], LB_min_argmin=min(basis['corner_lmin'], key=basis['corner_lmin'].get),
        best_backoff_f=float(bf), m=m, Lambda=Lam,
        Lam_min_by_f=basis['Lam_min'],
        lmi_verify_min_eig_best_f=L['lmi_verify_min_eig'],
        M_psi_per_corner=L['M_psi_per_corner'], M_psi_max=M,
        mpsi_cholesky_stats={c: mpsi[c]['cholesky_stats'] for c in CORNERS},
        at_W_3s0=dict(full=full, edge_only=edge, psi_only=psi,
                      R_edge=edge['loss'], R_psi=psi['loss'], R_total=full['loss'],
                      interaction=full['loss'] - edge['loss'] - psi['loss'],
                      net_surplus=full['surplus']),
        surplus_by_f={f: dict(surplus=x['surplus'], m=x['m'], Lam=x['Lam'], W_max_over_s0=x['W_max_over_s0'],
                              whatif=x['whatif']) for f, x in L['by_f'].items()},
        W_max_over_s0=Wmax, W_max=Wmax * s0,
        layer0_closed_at_W_3s0=bool(full['surplus'] > 0),
        all_tested_layers_closed=close['all_tested_layers_closed'],
    ),
    corner00_psi_profile=prof,
    corner00_J9_extended=ext,
)
json.dump(out, open(os.path.join(HERE, os.environ.get('OUTJ', 'a165_summary.json')), 'w'), indent=1)
print('SUMMARY', json.dumps(dict(LB_min=basis['mmin'], R_edge=edge['loss'], R_psi=psi['loss'], R_total=full['loss'],
      surplus=full['surplus'], Wmax=Wmax, closed=full['surplus'] > 0)))
