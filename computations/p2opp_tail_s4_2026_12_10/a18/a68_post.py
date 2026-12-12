"""A68 post-processing (pure arithmetic on JSON; rigorous* (float), U(1)-false).
(1) Mixed derivative at p1 (polarisation + triangle inequality ONLY):  d0 d1 = (1/2)(D_+^2 - d0^2 - d1^2),  D_+ = d0 + d1  =>
    ||d0 d1 f(p1)|| <= (1/2)||D_+^2 f(p1)|| + (1/2)||d0^2 f(p1)|| + (1/2)||d1^2 f(p1)|| = (1/2) S2_diag(0) + S2_e0(0),
    using ||d1^2 f(p1)|| = ||d0^2 f(p1)|| (t0<->t1, A56 W_X signed permutation: d1^2 f(p1) = W d0^2 f(p1) W^T; equal in NORM, not claimed equal as matrices).
(2) Widened 2D neighbourhood of p1 (all psi): 2nd-order Taylor at p1 with centre bounds + 3rd-order Cauchy remainder on the l_inf polydisc of radius R2 = 0.9 R_loc_2D
    (A66: R_loc_2D(p1, l_inf) = 0.0910, sup ||f|| <= M_R^2D = 241.1, crude A49 1(d) bound):  ||c_ab|| <= M/R2^(a+b)  =>
    l_inf box |D_i| <= d: R3 <= M sum_{k>=3} (k+1) x^k = M x^3 (4-3x)/(1-x)^2,  x = d/R2;   l_1 ball |D0|+|D1| <= d: R3 <= M sum_{k>=3} x^k = M x^3/(1-x).
    ||f(p1+D) - f(p1)|| <= (|D0|+|D1|) S1 + (1/2)(D0^2+D1^2) S2 + |D0 D1| M11 + R3.   Transfer: lambda_min >= m_fib(p1) - 2 eta_2D - that.
(3) Diagonal segment [p1, p1 + 0.04(1,1)] at psi = pi/2: chord lemma along z (t = p1 + z(1,1)); d^2/dz^2 = D_+^2, sup over the segment <= S2_diag(0.04) (disc about p1).
(4) Slab [p1, p1 + 0.04 e0] x [0, pi/2]: for each psi, L(t0, psi) = linear interpolation in t0 of the certified fiber families (P_V t-independent -> V-perp);
    chord in t0 uniform in psi: (h^2/8) S2_e0(.) + 2 eta_2D; endpoint fiber bounds (a60_fiber.py, all psi) minus eigvalsh allowance n eps ||.|| (<= 4e-15)."""
import json, math, os, sys, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__)); sys.argv = sys.argv[:1]
sp = importlib.util.spec_from_file_location('nb', os.path.join(HERE, 'a67_nbhd.py')); nb = importlib.util.module_from_spec(sp); sp.loader.exec_module(nb)
J = lambda f: json.load(open(f)); T = '/tmp/ym35/a68'; eta2 = nb.eta2; EIG = 4.0e-15
c0 = nb.J('a66_cauchy_p1.json'); S = nb.mk(c0); out = dict(tag='U(1)-false', label='rigorous* (float)', two_eta_2D=eta2, eig_allowance=EIG)
fp1 = nb.J('a60_fiber_p1_7node.json')['fiber_LB']
if os.path.exists(os.path.join(HERE, 'a68_cauchy_p1diag.json')):
    cd = nb.J('a68_cauchy_p1diag.json'); Sd = nb.mk(cd)
    dsups = {str(d): {f'S{k}': Sd(k, d) for k in (1, 2, 3, 4)} for d in (0.0, 0.01, 0.02, 0.03, 0.04, 0.05, 0.06) if d < cd['R']}
    S1, S2 = S(1, 0.0), S(2, 0.0); M11 = 0.5 * Sd(2, 0.0) + S2; M = c0['MZ_2D']['M_R']; R2 = c0['R2']; spare = fp1 - eta2
    R3i = lambda d: M * (d / R2) ** 3 * (4 - 3 * d / R2) / (1 - d / R2) ** 2; R3l = lambda d: M * (d / R2) ** 3 / (1 - d / R2)
    Ei = lambda d: 2 * d * S1 + d * d * S2 + d * d * M11 + R3i(d); El = lambda d: d * S1 + 0.5 * d * d * S2 + d * d / 4 * M11 + R3l(d)
    di = nb.bis(lambda d: Ei(d) < spare, 0, 0.08); dl = nb.bis(lambda d: El(d) < spare, 0, 0.08)
    out['diag_cauchy'] = dict(dir=cd['dir'], param=cd['param'], SMAX=cd['SMAX'], Rloc_diag=cd['Rloc_dir'], R=cd['R'], r=cd['r'], M_R=cd['M_R'], g00=cd['g00'], sups=dsups, sanity=cd['sanity'],
                              perron_max_dist=cd['perron_max_dist'], wall_s=cd['wall_s'], maxrss_MiB=cd['maxrss_MiB'])
    out['mixed'] = dict(S2_diag_center=Sd(2, 0.0), S2_e0_center=S2, M11_bound=M11, formula='(1/2) S2_diag(0) + S2_e0(0)')
    out['nbhd_p1'] = dict(spare=spare, S1=S1, S2=S2, M11=M11, M_R2D=M, R2=R2, delta_linf=di, delta_l1=dl, budget_linf=dict(first=2 * di * S1, second=di * di * (S2 + M11), R3=R3i(di)),
                          budget_l1=dict(first=dl * S1, second=0.5 * dl * dl * S2 + dl * dl / 4 * M11, R3=R3l(dl)), A66_linf=2.9051524311249514e-06, A66_l1=5.810100305756612e-06)
    # diagonal segment
    if os.path.exists(f'{T}/rchk_de.json') and 0.04 < cd['R']:
        a = J('/tmp/ym35/a59/p1_4/recheck.json'); rec = {}
        for nm, f in (('end_Lp1', 'rchk_de_Lp1'), ('end_admm', 'rchk_de'), ('mid_Lmid', 'rchk_dm'), ('mid_Lp1', 'rchk_dm_Lp1')):
            if os.path.exists(f'{T}/{f}.json'): x = J(f'{T}/{f}.json'); rec[nm] = dict(lmin=x['lmin'], PVL=x['PV_L_fro_oldroute'], eig_err=x['eig_err_bound'])
        ch = 0.04 ** 2 / 8 * Sd(2, 0.04)
        if os.path.exists(f'{T}/a_de/res.json'): ad = J(f'{T}/a_de/res.json'); rec['admm'] = dict(iters=ad['iters'], wall_s=ad['wall_s'], best=ad['best'])
        lb_admm = min(a['lmin'] - a['eig_err_bound'], rec['end_admm']['lmin'] - rec['end_admm']['eig_err']) - ch - eta2
        lb_const = min(a['lmin'], rec['end_Lp1']['lmin']) - EIG - ch - eta2
        rec.update(S2_diag_004=Sd(2, 0.04), chord=ch, seg_LB_linear_Lp1_to_Ladmm=lb_admm, seg_LB_constant_Lp1=lb_const,
                   certified=max(lb_admm, lb_const) > 0 and max(v['PVL'] for v in rec.values() if isinstance(v, dict) and 'PVL' in v) < 1e-17)
        out['diag_segment_psi_pi2'] = rec
# slab
fib = {}
for k, f in (('m_R8_p1witnesses_unchanged', f'{T}/fib_m/fiber.json'), ('e_R8_p1witnesses_unchanged', f'{T}/fib_e/fiber.json'), ('m_R8', f'{T}/fibb_m/fiber.json'), ('e_R8', f'{T}/fibb_e/fiber.json'), ('p1_R16', f'{T}/fib16_p1/fiber.json'), ('m_R16', f'{T}/fib16_m/fiber.json'), ('e_R16', f'{T}/fib16_e/fiber.json')):
    if os.path.exists(f): x = J(f); fib[k] = dict(fiber_LB=x['fiber_LB'], ncells_pos=x['ncells_pos'], ncells=x['ncells'], chord_psi=x['chord_pl'], sup_d2psi=x['sup_d2_G_bound'], min_grid=min(x['lmin_pl']))
fib['p1_R8_A60'] = dict(fiber_LB=fp1)
out['fibers'] = fib
def slab(tag):
    fp = fib.get('p1_' + tag, fib['p1_R8_A60'])['fiber_LB'] if tag == 'R16' else fp1
    if ('m_' + tag) not in fib or ('e_' + tag) not in fib: return None
    fm, fe = fib['m_' + tag]['fiber_LB'], fib['e_' + tag]['fiber_LB']
    c1 = 0.02 ** 2 / 8 * S(2, 0.02); c2 = 0.02 ** 2 / 8 * S(2, 0.04); c0_ = 0.04 ** 2 / 8 * S(2, 0.04)
    two = dict(sub1=min(fp, fm) - EIG - c1 - eta2, sub2=min(fm, fe) - EIG - c2 - eta2, chord1=c1, chord2=c2)
    two['slab_LB'] = min(two['sub1'], two['sub2'])
    one = dict(chord=c0_, slab_LB=min(fp, fe) - EIG - c0_ - eta2)
    return dict(fiber_p1=fp, fiber_m=fm, fiber_e=fe, two_subsegments=two, single_h004=one)
out['slab'] = {t: slab(t) for t in ('R8', 'R16')}
json.dump(out, open(os.path.join(HERE, 'a68_post.json'), 'w'), indent=1); print(json.dumps(out, indent=0)[:6000])
