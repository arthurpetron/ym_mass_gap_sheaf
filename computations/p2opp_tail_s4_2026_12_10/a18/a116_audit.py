"""A116 audit generator (a116_audit.py): reads a116_*.json, prints the Addendum 116 markdown.  U(1)-false."""
import json, os, math
H = os.path.dirname(os.path.abspath(__file__)); L = lambda f: json.load(open(os.path.join(H, f))) if os.path.exists(os.path.join(H, f)) else None
o = []; P = o.append
nd = L('a116_node_10t.json')
P('\n## Addendum 116 (2026-12-13 PT) -- strengthened (3pi/4+pi/64, 0) witness widens the 3D-slab layers 3-5 margins ~2.6x; t0/t1 curvature at ALL FOUR corners of C1 (psi = pi/2) with Cholesky-certified block norms; sup over C1 still NUMERIC (G\' is not a finite trig polynomial in the twist) [U(1)-false throughout]\n')
P('**0. Structural finding (proved by inspection of the code path, U(1)-false).** The A102-A107 "25-block / 120-block" decomposition is a block-key decomposition (KM.BLK keys b) of the kernel-mode operator Z, whose Hessians were 7-pt FD stencils at single points (compressed R1^3 basis); it contains NO exact (t0, t1)-Fourier coefficients of G\'. The twist enters build25/texb22 through Kern(..., cut = 1e-7) (kernel eigen-cut + tau), so G\'(t0, t1, pi/2) is not a finite trig polynomial in (t0, t1) (unlike psi: degree 4 in G\', 12 in G~). A sup bound over a cell therefore needs an a-priori higher-derivative bound; the A102 all-145 third-derivative operator norms (e.g. ||d1^3|| <= 2.67e-2 at E0) used as full-norm Lipschitz constants give a curvature variation ~8e-4 over half a cell, >2x the PP block itself, so they cannot close C1. The requested "zero numeric input" C1 is NOT achieved in A116; what is rigorous* is listed below.\n')
if nd: r = nd['recheck']; P(f'**1. Witness n10t at (3pi/4 + pi/64, 0) (a110_node.py, 300 s, warm A115 n10s 7.999e-7): lambda_min = {r["lmin_full"]:.4e} (full eigvalsh, rigorous* (float64)); ||P_V L||_F = {r["L_PV_fro"]:.1e}; ||L||_op = {r["L_op"]:.3e}; {nd["accepted"]} accepted steps.** Smaller gain than hoped (+6.2%), but it lifts m on every layer where this corner was the binding minimum.\n')
P('**2. The five stacked 3D slab cells re-evaluated with n10t (a115_cell.py unchanged, N10 = n10t; a116_cell_*.json; corner LMIs re-verified by full eigvalsh, rigorous* (float64); psi-curvature Cholesky-certified majorants; t0/t1 curvature NUMERIC stand-ins as A115).**\n')
P('| layer psi | rank P | m | Lambda | Schur surplus A116 | A115 | headroom m/(m-surplus) | min LMI eig | Frobenius fallbacks |'); P('|---|---|---|---|---|---|---|---|---|')
for c in ('01', '12', '24', '46', '68'):
    d = L(f'a116_cell_{c}.json'); a = L(f'a115_cell_{c}.json')
    if not d: continue
    rr = d['res'][d['best']]; P('| [%.4f, %.4f] | %d | %.4e | %.4e | **%+.4e** | %+.4e | %.3f | %.2e | %d |' % (d['psi_interval'][0], d['psi_interval'][1], d['rank'], rr['m'], rr['Lam'], rr['surplus'], a['best_surplus'], rr['m'] / (rr['m'] - rr['surplus']), min(d['lmi_verify_min_eig'].values()), d['cholesky_stats']['n_frob']))
P('\nLayers 1-2 are unchanged (their binding corner is (3pi/4 + pi/64, pi/64; psi), not n10t). Layers 3-5 (binding corner was n10s) gain x2.5-2.7 in surplus; their margin moves from ~3-4% to ~10% of m. The whole slab [3pi/4, +pi/64] x [0, pi/64] x [0, 2pi) stays closed (t0/t1 curvature numeric).\n')
c1 = L('a116_c1.json')
if c1:
    P('**3. C1 = [3pi/4, 3pi/4 + pi/64] x [0, pi/64] at psi = pi/2 with t0/t1 curvature sampled at all four corners (a116_c1.py; 4 new builds G(3pi/4 - pi/64, 0), G(3pi/4 - pi/64, pi/64), G(3pi/4, -pi/64), G(3pi/4 + pi/64, -pi/64); centred second differences step pi/64; every PP/PQ/QQ norm Cholesky-certified (A115 lemma), rigorous* (float64) for the FD matrices).** corner lmin ' + ', '.join(f'{k} {v:.4e}' for k, v in c1['corner_lmin'].items()) + f'; common P rank {c1["rank"]}.\n')
    P('| sample | d0^2 PP | PQ | QQ | d1^2 PP | PQ | QQ |'); P('|---|---|---|---|---|---|---|')
    for c in ('00', '10', '01', '11'):
        a = c1['fd_samples_cert'][f'd00|{c}']; b = c1['fd_samples_cert'][f'd11|{c}']; P(f'| corner {c} | {a["PP"]:.3e} | {a["PQ"]:.3e} | {a["QQ"]:.3e} | {b["PP"]:.3e} | {b["PQ"]:.3e} | {b["QQ"]:.3e} |')
    P('\nAdjacent-corner differences (certified): ' + '; '.join(f'{k}: PP {v["PP"]:.2e}' for k, v in c1['adjacent_differences_cert'].items()) + '.\n')
    for k, v in c1['res'].items():
        if isinstance(v, dict): P(f'- {v["model"]}, f = {k.split("|")[1]}: m = {v["m"]:.4e}, Lambda = {v["Lam"]:.4e}, E = PP {v["E"]["PP"]:.3e} / PQ {v["E"]["PQ"]:.3e} / QQ {v["E"]["QQ"]:.3e}, **surplus {v["surplus"]:+.4e}** (headroom {v["headroom"]:.3f}).')
    if 'lmi_verify_min_eig' in c1: P('- LMI A_c - m P - Lambda Q >= 0 re-verified by full eigvalsh at all 4 corners: min eig ' + ', '.join(f'{x:.2e}' for x in c1['lmi_verify_min_eig'].values()) + ' (rigorous* (float64)).')
    P('\nStatus: corner LMIs and every curvature block norm are rigorous* (float64); the passage from 4 corner FD samples to sup over C1 (and the O(s^2) FD truncation) is NUMERIC. C1 is closed with all-four-corner certified curvature samples, not yet with zero numeric inputs.\n')
pv = L('a116_psivar.json')
if pv:
    P('**4. psi-variation of transported t0/t1 curvature on [pi/2, pi] (a116_psivar.py; NUMERIC FD, block norms Cholesky-certified in each psi\'s 4-corner P/Q basis).**\n'); P('| psi | rank | d1^2 PP | PQ | QQ | d0^2 PP | PQ | QQ |'); P('|---|---|---|---|---|---|---|---|')
    for j, v in pv['psi'].items(): P(f'| {v["psi"]:.4f} | {v["rank"]} | {v["d11"]["PP"]:.3e} | {v["d11"]["PQ"]:.3e} | {v["d11"]["QQ"]:.3e} | {v["d00"]["PP"]:.3e} | {v["d00"]["PQ"]:.3e} | {v["d00"]["QQ"]:.3e} |')
    P('\nmax/min over psi relative to psi = pi/2: ' + '; '.join(f'{k[:-26]} x{pv[k]:.2f}' for k in pv if k.endswith('_ratio_max_over_psi_pi2')) + '.\n')
else: P('**4. psi-variation of t0/t1 curvature: not completed in this addendum (import-path fix applied; script a116_psivar.py committed, rerun in A117).**\n')
P('**5. Recommendation for A117.** (i) A rigorous sup over C1 needs an a-priori P/Q-block bound on d^3/d^4 G\' in the twist: derive it from the kernel side (Kato/Davis-Kahan perturbation of the eigen-cut projector with the explicit spectral gap at cut = 1e-7, or replace the hard cut by a smooth spectral filter so that G\' becomes analytic with explicit Cauchy bounds on a complex tube - the A77 complex-strip machinery). (ii) Until then, halve the cell (s = pi/128) using the existing FD corner samples to cut the curvature term 4x. (iii) Climb n10t further / climb the binding layer-1-2 corners (3pi/4 + pi/64, pi/64; psi) to widen layers 1-2.\n')
print('\n'.join(o))
