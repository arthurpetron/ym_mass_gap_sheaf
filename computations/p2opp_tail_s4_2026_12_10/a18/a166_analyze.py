"""A166 (a166_analyze.py): corner 00 psi profile J = 0..16 over psi in [pi/2, pi] (A165 J = 0, 1 + A166 smooth-stepped
rho = 2e-3 runs J = 2..16), and a layer-by-layer width / cover model for the E bulk macro-cell M_E on 16, 24 and 32
psi layers using the A165 Layer 0 Schur-complement formula.  U(1)-false.
Corner LB/UB: rigorous* (float64) for each stored ADMM witness.  Layer model: numeric stand-in (Layer 0 Lambda and M_psi
held fixed across psi; other 3 corners not computed for layers 1..15), not a certificate.
usage: A165DIR=/tmp/ym35/a165/meta A166DIR=/tmp/ym35/a166/meta OUTJ=a166_summary.json python3 -P a166_analyze.py"""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
A165 = os.environ.get('A165DIR', '/tmp/ym35/a165/meta'); A166 = os.environ.get('A166DIR', '/tmp/ym35/a166/meta')
OUTJ = os.path.join(HERE, os.environ.get('OUTJ', 'a166_summary.json'))
PI = math.pi; s0 = PI / 64.0
def J(p): return json.load(open(p))

# ---------- profile ----------
prof = []
for j in range(17):
    src, p = ('A165', f'{A165}/admm_00_{j}.json') if j in (0, 1) else ('A166', f'{A166}/admm_00_{j}.json')
    d = J(p); b = d['best']
    e = dict(J=j, psi=d['psi'], psi_exact=f'pi/2 + {j}pi/32', source=src, LB=b['LB'], UB=b['UB'], LB_it=b['LB_it'],
             UB_it=b['UB_it'], PVL=b['PVL'], Zperp=b['Zperp'], d=b['d'], iters=d['iters'], rho0=d['rho0'],
             warm=d['warm'], warmZ=d.get('warmZ'))
    if src == 'A165':
        e['packed_eigvalsh_lmin'] = J(f'{A165}/m_00_{j}.json')['lmin']
    prof.append(e)
a165_old = {j: J(f'{A165}/admm_00_{j}.json')['best'] for j in (3, 5, 6, 9)}
a165_old['9_ext'] = J(f'{A165}/admm_00_9_ext.json')['best']
LBs = [e['LB'] for e in prof]
imin = min(range(17), key=lambda j: LBs[j]); imax = max(range(17), key=lambda j: LBs[j])
profile = dict(rows=prof, min_LB=LBs[imin], min_LB_at_J=imin, max_LB=LBs[imax], max_LB_at_J=imax,
               all_positive=all(x > 0 for x in LBs), min_UB=min(e['UB'] for e in prof),
               A165_superseded={str(k): dict(LB=v['LB'], UB=v['UB']) for k, v in a165_old.items()})

# ---------- Layer 0 model data (A165) ----------
mc = J(os.path.join(HERE, 'a165_macrocell.json')); L0 = mc['layers']['0_1']
D00 = mc['curvature_E_standin']['D00']; D11 = mc['curvature_E_standin']['D11']
M0 = L0['M_psi_max']; Mw = {b: max(J(os.path.join(HERE, 'a163_mpsi_E.json'))['psi_majorant_layers'][k][f'{b}|cert']
                                  for k in ('01', '12', '24', '46', '68')) for b in ('PP', 'PQ', 'QQ')}
Lam = {f: L0['by_f'][f]['Lam'] for f in L0['by_f']}
FS = sorted(Lam, key=float)
c00_L0 = min(L0['corner_lmin']['00|0'], L0['corner_lmin']['00|1'])
ratio = L0['mmin'] / c00_L0   # 4-corner min / corner-00 min in Layer 0

def surplus(mmin, f, M, Wx, sp):
    Lm = Lam[f]; f = float(f); m = f * mmin
    e = {b: Wx * Wx / 8.0 * (D00[b] + D11[b]) + sp * sp / 8.0 * M[b] for b in ('PP', 'PQ', 'QQ')}
    den = Lm - m - e['QQ']
    if den <= 0: return -1.0
    return m - e['PP'] - e['PQ'] ** 2 / den
def best(mmin, M, Wx, sp):
    vals = {f: surplus(mmin, f, M, Wx, sp) for f in FS}
    fb = max(vals, key=vals.get); return fb, vals[fb], vals
def wmax(mmin, M, sp):
    fb0, s0_, _ = best(mmin, M, 0.0, sp)
    if s0_ <= 0: return 0.0, fb0
    lo, hi = 0.0, 10.0 * s0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if best(mmin, M, mid, sp)[1] > 0: lo = mid
        else: hi = mid
    return lo, best(mmin, M, lo, sp)[0]

def lb_at(x):  # linear interpolation of corner-00 LB in psi-index units x = (psi - pi/2)/(pi/32)
    if x >= 16: return LBs[16]
    k = int(math.floor(x)); t = x - k
    return LBs[k] * (1 - t) + LBs[k + 1] * t

WS = (2.5, 2.75, 2.8, 2.9, 3.0)
def layer_table(N, proxy, M):
    sp = (PI / 2) / N; rows = []
    for j in range(N):
        xa, xb = 16.0 * j / N, 16.0 * (j + 1) / N
        # min over the layer of the piecewise-linear interpolant = min at endpoints and enclosed nodes
        pts = [xa, xb] + [float(k) for k in range(17) if xa < k < xb]
        c00 = min(lb_at(x) for x in pts)
        mmin = c00 if proxy == 'corner00' else c00 * ratio
        wm, fwm = wmax(mmin, M, sp)
        fb, s3, vals = best(mmin, M, 3.0 * s0, sp)
        row = dict(layer=j, psi_interval=[PI/2 + xa*PI/32, PI/2 + xb*PI/32], corner00_min_LB_on_layer=c00, mmin=mmin,
                   W_max_over_s0=wm / s0, f_at_Wmax=float(fwm), surplus_W3s0=s3, best_f_W3s0=float(fb),
                   surplus_by_W={f'{w}s0': best(mmin, M, w * s0, sp)[1] for w in WS})
        # 2D cells to tile the M_E face (3 s0 x 3 s0) in this layer
        k = math.ceil(3.0 / (wm / s0) - 1e-12) if wm > 0 else None
        row['cells_2d_adaptive'] = k * k if k else None
        rows.append(row)
    Wmin = min(r['W_max_over_s0'] for r in rows)
    ku = math.ceil(3.0 / Wmin - 1e-12) if Wmin > 0 else None
    return dict(N=N, s_psi=sp, proxy=proxy, M_psi='Layer0_A165' if M is M0 else 'A163_E_worst_layer',
                layers=rows, min_W_max_over_s0=Wmin, min_W_max_layer=min(rows, key=lambda r: r['W_max_over_s0'])['layer'],
                all_layers_close_W3s0=all(r['W_max_over_s0'] >= 3.0 for r in rows),
                n_layers_fail_W3s0=sum(r['W_max_over_s0'] < 3.0 for r in rows),
                cells_3d_uniform_Wmin=(N * ku * ku) if ku else None,
                cells_3d_adaptive=sum(r['cells_2d_adaptive'] or 0 for r in rows) if all(r['cells_2d_adaptive'] for r in rows) else None,
                cells_3d_if_W3s0=N)

models = {}
for N in (16, 24, 32):
    for proxy in ('corner00', 'layer0_ratio'):
        for M in (M0, Mw):
            key = f'N{N}_{proxy}_{"L0Mpsi" if M is M0 else "worstMpsi"}'
            models[key] = layer_table(N, proxy, M)
# reproduction check of A165 Layer 0
chk = dict(A165_L0_Wmax_f09=L0['by_f']['0.9']['W_max_over_s0'], model_L0_Wmax_ratio_proxy=models['N16_layer0_ratio_L0Mpsi']['layers'][0]['W_max_over_s0'],
           A165_L0_surplus_f09_W3=L0['by_f']['0.9']['surplus'])

out = dict(tag='U(1)-false',
    rigor=dict(corner_LB_UB='rigorous* (float64): lambda_min(G\' + L) / dual bound of stored ADMM witness, unenclosed LAPACK',
               layer_model='numeric stand-in: A165 Layer 0 Lambda(f), M_psi and FD curvature held fixed; layer mmin from corner 00 only'),
    corner00_profile=profile,
    model_inputs=dict(Lambda_by_f=Lam, M_psi_Layer0_cornermax=M0, M_psi_A163_E_worst=Mw, D00=D00, D11=D11,
                      layer0_4corner_min=L0['mmin'], layer0_corner00_min=c00_L0, layer0_ratio=ratio, f_grid=[float(f) for f in FS]),
    reproduction_check=chk, models=models)
json.dump(out, open(OUTJ, 'w'), indent=1)
print('profile min LB %.6e at J=%d; max LB %.6e at J=%d' % (profile['min_LB'], imin, profile['max_LB'], imax))
for e in prof: print(e['J'], e['source'], '%.6e %.6e' % (e['LB'], e['UB']))
print('repro', chk, 'ratio', ratio)
for k, m in models.items():
    print(k, 'minWmax=%.4f (layer %d) closeW3=%s fails=%d cells uniform=%s adaptive=%s' % (m['min_W_max_over_s0'], m['min_W_max_layer'],
          m['all_layers_close_W3s0'], m['n_layers_fail_W3s0'], m['cells_3d_uniform_Wmin'], m['cells_3d_adaptive']))
    print('   Wmax/layer:', ' '.join('%.3f' % r['W_max_over_s0'] for r in m['layers']))
