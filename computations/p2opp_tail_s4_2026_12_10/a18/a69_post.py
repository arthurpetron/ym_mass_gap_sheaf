"""A69 post-processing (pure arithmetic on JSON; rigorous* (float), U(1)-false).
(1) Fibers (a60_fiber.py, R = 8 / 16) at p1, m = p1+0.02e0, e = p1+0.04e0, dm = p1+0.02(1,1).
(2) Slab [p1, p1+0.04 e0] x [0, pi/2]: for each psi, L(t0, psi) = linear t0-interpolation of the certified fiber families (P_V t-independent -> V-perp);
    chord uniform in psi: (h^2/8) S2_e0(.) (A66 disc sups about p1, disc radius covering the subsegment) + 2 eta_2D (A64) + eigvalsh allowance 4e-15.
(3) p1 2D neighbourhood with the R=16 p1 fiber minimum (same arithmetic as a68_post.py section 2)."""
import json, math, os, sys, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__)); sys.argv = sys.argv[:1]
sp = importlib.util.spec_from_file_location('nb', os.path.join(HERE, 'a67_nbhd.py')); nb = importlib.util.module_from_spec(sp); sp.loader.exec_module(nb)
J = lambda f: json.load(open(f)); T = '/tmp/ym35/a69'; eta2 = nb.eta2; EIG = 4.0e-15
c0 = nb.J('a66_cauchy_p1.json'); S = nb.mk(c0); out = dict(tag='U(1)-false', label='rigorous* (float)', two_eta_2D=eta2, eig_allowance=EIG)
fib = dict(p1_R8=dict(fiber_LB=nb.J('a60_fiber_p1_7node.json')['fiber_LB'], src='A60'), m_R8=dict(fiber_LB=J('/tmp/ym35/a68/fibb_m/fiber.json')['fiber_LB'], src='A68'))
for k in ('e_R8', 'e_R16', 'p1_R16', 'm_R16', 'dm_R16_mwit', 'dm_R16', 'dm_R8'):
    f = f'{T}/fib_{k}/fiber.json'
    if os.path.exists(f):
        x = J(f); fib[k] = dict(fiber_LB=x['fiber_LB'], ncells_pos=x['ncells_pos'], ncells=x['ncells'], chord_psi=x['chord_pl'], sup_d2psi=x['sup_d2_G_bound'],
                                min_grid=min(x['lmin_pl']), fail_cells=x['fail_cells'], nodes=[(nd['psi_over_pi'], nd['L']) for nd in x['nodes']], wall_s=x['wall_s'], maxrss_MiB=x['maxrss_MiB'])
out['fibers'] = fib
rech = {}
for d in sorted(os.listdir(T)):
    f = f'{T}/{d}/recheck.json'
    if d.startswith('n_') and os.path.exists(f):
        x = J(f); r = dict(lmin=x['lmin'], PVL=x['PV_L_fro_oldroute'], eig_err=x['eig_err_bound'])
        if os.path.exists(f'{T}/{d}/res.json'): a = J(f'{T}/{d}/res.json'); r.update(iters=a.get('iters'), wall_s=a.get('wall_s'))
        rech[d] = r
out['node_rechecks'] = rech
def slab(tag):
    g = lambda p: fib.get(f'{p}_{tag}', {}).get('fiber_LB')
    fp, fm, fe = g('p1'), g('m'), g('e')
    if None in (fp, fm, fe): return None
    c1 = 0.02 ** 2 / 8 * S(2, 0.02); c2 = 0.02 ** 2 / 8 * S(2, 0.04); c0_ = 0.04 ** 2 / 8 * S(2, 0.04)
    two = dict(sub1=min(fp, fm) - EIG - c1 - eta2, sub2=min(fm, fe) - EIG - c2 - eta2, chord1=c1, chord2=c2, S2_002=S(2, 0.02), S2_004=S(2, 0.04))
    two['slab_LB'] = min(two['sub1'], two['sub2'])
    return dict(fiber_p1=fp, fiber_m=fm, fiber_e=fe, two_subsegments=two, single_h004=dict(chord=c0_, slab_LB=min(fp, fe) - EIG - c0_ - eta2))
out['slab'] = {t: slab(t) for t in ('R8', 'R16')}
if 'p1_R16' in fib:
    cd = nb.J('a68_cauchy_p1diag.json'); Sd = nb.mk(cd); S1, S2 = S(1, 0.0), S(2, 0.0); M11 = 0.5 * Sd(2, 0.0) + S2; M = c0['MZ_2D']['M_R']; R2 = c0['R2']
    R3i = lambda d: M * (d / R2) ** 3 * (4 - 3 * d / R2) / (1 - d / R2) ** 2; R3l = lambda d: M * (d / R2) ** 3 / (1 - d / R2)
    Ei = lambda d: 2 * d * S1 + d * d * S2 + d * d * M11 + R3i(d); El = lambda d: d * S1 + 0.5 * d * d * S2 + d * d / 4 * M11 + R3l(d)
    sp_ = fib['p1_R16']['fiber_LB'] - eta2
    out['nbhd_p1_R16'] = dict(spare=sp_, delta_linf=nb.bis(lambda d: Ei(d) < sp_, 0, 0.08), delta_l1=nb.bis(lambda d: El(d) < sp_, 0, 0.08), A68_linf=5.00e-5, A68_l1=8.13e-5)
json.dump(out, open(os.path.join(HERE, 'a69_post.json'), 'w'), indent=1)
print(json.dumps({k: out[k] for k in ('slab', 'node_rechecks')}, indent=0)[:5000]); print(json.dumps(out.get('nbhd_p1_R16')))
for k, v in fib.items(): print(k, {a: v.get(a) for a in ('fiber_LB', 'ncells_pos', 'ncells', 'chord_psi', 'fail_cells')})
