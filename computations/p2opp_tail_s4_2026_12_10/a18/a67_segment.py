"""A67 Goal 2: certified interior t-segment [p1, p1 + h e0] at psi = pi/2 (U(1)-false, rigorous* (float)).
Multiplier L(t) = (1-s) L_a + s L_b on t = p1 + s h e0 (L_a = A59 p1 witness, L_b = A67 endpoint ADMM witness; P_V t-independent -> admissible).
G'_smooth(t) + L(t) = (1-s)[G'_s(a)+L_a] + s[G'_s(b)+L_b] + chord(t),  chord = [f(t) - (1-s) f(a) - s f(b)] + [e(t) - (1-s) e(a) - s e(b)],
f = G'_poly (+ the t-independent -tau/n I shift of the disk build, A66 sanity), ||e|| <= eta_2D (A64)  =>  ||chord|| <= (h^2/8) sup_{seg} ||d_0^2 f|| + 2 eta_2D.
The segment lies in |z| <= h about p1, so the line sup is S_2(h) from the A66 Cauchy-FFT at p1 (a67_nbhd.py arithmetic), NOT S_2(h/2).
Endpoint lambda_min: independent rechecks (old A57 P_V route + LAPACK eigvalsh), minus the eigvalsh float allowance n eps ||.||."""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.argv = sys.argv[:1]
import importlib.util; sp = importlib.util.spec_from_file_location('nb', os.path.join(HERE, 'a67_nbhd.py')); nb = importlib.util.module_from_spec(sp); sp.loader.exec_module(nb)
S = nb.mk(nb.J('a66_cauchy_p1.json')); eta2 = nb.eta2; T = '/tmp/ym35/a67'
J = lambda f: json.load(open(f)); a = J('/tmp/ym35/a59/p1_4/recheck.json'); out = dict(tag='U(1)-false', label='rigorous* (float)', psi=a['psi'], two_eta_2D=eta2, segments={})
for h in ('0.04', '0.08'):
    fb = f'{T}/rchk_e{h}.json'
    if not os.path.exists(fb): continue
    b = J(fb); ad = J(f'{T}/a_e{h}/res.json'); rec = dict(h=float(h))
    for nm, f in (('end_Lp1', f'{T}/rchk_e{h}_Lp1.json'), ('mid_Lmid', f'{T}/rchk_m{h}.json'), ('mid_Lp1', f'{T}/rchk_m{h}_Lp1.json')):
        if os.path.exists(f): x = J(f); rec[nm] = dict(lmin=x['lmin'], PVL=x['PV_L_fro_oldroute'], eig_err=x['eig_err_bound'])
    la = a['lmin'] - a['eig_err_bound']; lb = b['lmin'] - b['eig_err_bound']; M2 = S(2, float(h)); ch = float(h) ** 2 / 8 * M2
    rec.update(lmin_p1=a['lmin'], lmin_end=b['lmin'], PVL_p1=a['PV_L_fro_oldroute'], PVL_end=b['PV_L_fro_oldroute'], eig_err=[a['eig_err_bound'], b['eig_err_bound']],
               admm=dict(iters=ad['iters'], wall_s=ad['wall_s'], best=ad['best'], stopped_early=ad.get('stopped_early')), S2_h=M2, chord=ch,
               seg_lower_bound=min(la, lb) - ch - eta2)
    rec['certified'] = rec['seg_lower_bound'] > 0 and max(rec['PVL_p1'], rec['PVL_end']) < 1e-17
    out['segments'][h] = rec; print(h, json.dumps(rec))
json.dump(out, open(os.path.join(HERE, 'a67_segment.json'), 'w'), indent=1)
