"""A162 (a162_bulk_survey.py): Part 2 bulk interior survey summary.  NUMERIC (float64) stand-in model; U(1)-false.
Collects the 6 bulk interior Delta* points A..F at psi = pi/2 (and psi = 0 re-runs/continuations at A, E) from the ADMM res.json files
(/tmp/ym35/a162/bulk_*), the FD curvature a162_bulkcurv_{A,C,E}.json, and derives:
  - ||D^2 G'|| (full operator norm of the central second difference, step h = pi/64) in t0 and t1, plus the P/PQ/Q block norms;
  - local macro-cell FULL widths W = h_square (a162_bulkcurv uses E = W^2/8 |D^2|, the a162_cell.py convention where s0 = pi/64 is the full
    C1 side) and half-widths W/2; one-direction widths h0_only, h1_only;
  - Delta* x psi cover-cell budgets: area(Delta*) = pi^2/4, psi fundamental length pi/2, for the baseline C1 cell (s0 x s0 x psi layers
    pi/16, pi/16, pi/8, pi/8, pi/8), for macro-cells at the conservative (min over A, C, E) and median bulk widths, and the ridge-strip share.
Writes a162_bulk_survey.json."""
import json, os, math
HERE = os.path.dirname(os.path.abspath(__file__)); S = '/tmp/ym35/a162'; PI = math.pi; s0 = PI / 64
PTS = {'A': ('3pi/4', 'pi/16', 3 * PI / 4, PI / 16), 'B': ('5pi/8', 'pi/16', 5 * PI / 8, PI / 16), 'C': ('5pi/8', 'pi/8', 5 * PI / 8, PI / 8),
       'D': ('pi/2', 'pi/8', PI / 2, PI / 8), 'E': ('pi/2', 'pi/4', PI / 2, PI / 4), 'F': ('3pi/8', 'pi/4', 3 * PI / 8, PI / 4)}
def J(p): return json.load(open(p))
out = dict(tag="U(1)-false; numeric stand-in model (float64); ADMM LB = lambda_min(G' + L) by full eigvalsh, rigorous* float64 for the stored witness",
           points={}, psi0={}, curvature={}, cover={})
for p, (a, b, t0, t1) in PTS.items():
    assert 0 <= t1 <= t0 and t0 + t1 <= PI + 1e-12, p
    d = J(f'{S}/bulk_{p}_pi_2/res.json'); bb = d['best']
    out['points'][p] = dict(t0=a, t1=b, t0_val=t0, t1_val=t1, psi='pi/2', LB=bb['LB'], UB=bb['UB'], d=bb['d'], PVL=bb['PVL'], Zperp=bb['Zperp'],
                            LB_it=bb['LB_it'], iters=d['iters'], warm=d['warm'], LB_le_UB=bb['LB'] <= bb['UB'], maxrss_MiB=d['maxrss_MiB'])
for p in ('A', 'E'):
    r = {}
    for nm, dd in (('rerun_330s', f'bulk_{p}_0'), ('cont_WARMZ_900s', f'bulk_{p}_0_c1'), ('cont2_WARMZ_900s', f'bulk_{p}_0_c2')):
        f = f'{S}/{dd}/res.json'
        if os.path.exists(f):
            d = J(f); bb = d['best']
            r[nm] = dict(psi=d['psi'], LB=bb['LB'], UB=bb['UB'], d=bb['d'], PVL=bb['PVL'], Zperp=bb['Zperp'], iters=d['iters'], warm=d['warm'], warmZ=d.get('warmZ'),
                         checks=[(c['it'], c['LB'], c['UB']) for c in d.get('checks', [])])
    out['psi0'][p] = r
cur = {p: J(os.path.join(HERE, f'a162_bulkcurv_{p}.json')) for p in ('A', 'C', 'E')}
for p, c in cur.items():
    out['curvature'][p] = dict(lmin_A=c['lmin_A'], rank=c['rank'], m=c['m'], Lam=c['Lam'],
        D2_t0=c['D00'], D2_t1=c['D11'], lmin_with_centre_witness_at_t0_pm_h=c['lmin_shift_0'], lmin_with_centre_witness_at_t1_pm_h=c['lmin_shift_1'],
        macro={k: dict(v, half_width_square=v['h_square'] / 2, full_width_over_s0=v['h_square'] / s0) for k, v in c['macro'].items()})
out['curvature_Mpsi_C2edge_max'] = cur['A']['Mpsi_C2edge_max']
# cover budgets
AREA = PI ** 2 / 4; PSIL = PI / 2
base_psi = [PI / 16, PI / 16, PI / 8, PI / 8, PI / 8]
base_layers = PSIL / (sum(base_psi) / len(base_psi))  # = 5 C1 psi layers over the psi length pi/2 (the 5 widths sum to pi/2)
base_cells_2d = AREA / s0 ** 2
cov = dict(area_Delta_star=AREA, psi_length=PSIL, s0=s0, baseline_C1_size=dict(cells_2d=base_cells_2d, psi_layers=base_layers, total=base_cells_2d * base_layers,
           note='uniform C1-size cells (side s0 = pi/64) over Delta*; A155 quotes 10^3-10^4 cells (A108 budget) incl. corner/psi factors'))
for scen in ('t0t1_only_no_psi', 'psi_layer_pi/16_MC2', 'psi_layer_pi/8_MC2'):
    hs = {p: cur[p]['macro'][scen]['h_square'] for p in cur}
    Wmin = min(hs.values()); Wmed = sorted(hs.values())[1]
    nl = {'t0t1_only_no_psi': 1.0, 'psi_layer_pi/16_MC2': 8.0, 'psi_layer_pi/8_MC2': 4.0}[scen]
    cov[scen] = dict(h_square=hs, W_min=Wmin, W_median=Wmed, psi_layers=nl,
                     cells_2d_conservative=AREA / Wmin ** 2, cells_2d_median=AREA / Wmed ** 2,
                     total_conservative=AREA / Wmin ** 2 * nl, total_median=AREA / Wmed ** 2 * nl,
                     psi_layers_note='psi = 1 slice only (no psi layering)' if nl == 1 else f'psi layers of width {scen.split("_")[2]}')
# ridge strip share: t1 <= pi/16 inside Delta* : integral over t0 in [pi/16, pi - pi/16] of min(pi/16, t0) dt0
strip = PI / 16 * (PI - PI / 8) + 0.5 * (PI / 16) ** 2
cov['ridge_strip_t1_le_pi16'] = dict(area=strip, share_of_Delta_star=strip / AREA)
out['cover'] = cov
for p in out['psi0']:
    rr = out['psi0'][p]
    last = [k for k in ('cont2_WARMZ_900s', 'cont_WARMZ_900s', 'rerun_330s') if k in rr]
    if last:
        out['psi0'][p]['final_run'] = last[0]; out['psi0'][p]['final_LB'] = rr[last[0]]['LB']; out['psi0'][p]['final_UB'] = rr[last[0]]['UB']
        out['psi0'][p]['final_positive'] = rr[last[0]]['LB'] > 0
json.dump(out, open(os.path.join(HERE, 'a162_bulk_survey.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'psi0'}, indent=1))
for p in out['psi0']:
    for nm, r in out['psi0'][p].items():
        if isinstance(r, dict): print(p, nm, r['LB'], r['UB'], r['iters'])
    print(p, 'final', out['psi0'][p]['final_run'], out['psi0'][p]['final_LB'], out['psi0'][p]['final_UB'], out['psi0'][p]['final_positive'])
