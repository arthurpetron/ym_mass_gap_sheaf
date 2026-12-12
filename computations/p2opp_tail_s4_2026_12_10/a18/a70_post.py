"""A70 post-processing (pure arithmetic on JSON; U(1)-false).
(1) m' = (pi/4, pi/4+0.02) R=16 fiber (a60_fiber.py on the fresh A70 build with U_X-conjugated m witnesses) vs the A69 m R=16 fiber, gridpoint by gridpoint.
(2) Square Q = [pi/4, pi/4+0.02]^2 (psi = pi/2) and cube Q x [0, pi/2]: bilinear-interpolation lemma
    lambda_min >= min_corners - EIG - 2 eta_2D - (h^2/8)(sup_Q||d0^2 G'_poly|| + sup_Q||d1^2 G'_poly||) = ... - (h^2/4) S  (S := sup_Q ||d0^2 G'_poly||, W_X symmetry).
    S is NOT yet certified (2D Cauchy-FFT not run): this script reports the threshold S* such that S < S* certifies Q / the cube."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); J = lambda f: json.load(open(f))
eta2 = J(os.path.join(HERE, 'a64_eta2d.json'))['two_eta_2D']; EIG = 4.0e-15; h = 0.02
fm = J('/tmp/ym35/a69/fib_m_R16/fiber.json'); fmp = J('/tmp/ym35/a70/fib_mp_R16/fiber.json')
fp1 = J('/tmp/ym35/a69/fib_p1_R16/fiber.json'); fdm = J('/tmp/ym35/a69/fib_dm_R16_mwit/fiber.json')
dl = [abs(a - b) for a, b in zip(fm['lmin_pl'], fmp['lmin_pl'])]
out = dict(tag='U(1)-false', two_eta_2D=eta2, eig_allowance=EIG, h=h,
           mp_fiber=dict(fiber_LB=fmp['fiber_LB'], ncells_pos=fmp['ncells_pos'], ncells=fmp['ncells'], chord_psi=fmp['chord_pl'], sup_d2psi=fmp['sup_d2_G_bound'],
                         max_grid_diff_vs_m=max(dl), m_fiber_LB=fm['fiber_LB'], m_sup_d2psi=fm['sup_d2_G_bound'], wall_s=fmp['wall_s'], maxrss_MiB=fmp['maxrss_MiB']))
corn = dict(p1=fp1, m=fm, mp=fmp, dm=fdm)
pi2 = {k: v['lmin_pl'][-1] for k, v in corn.items()}; fib = {k: v['fiber_LB'] for k, v in corn.items()}
for nm, c in (('square_psi_pi2', pi2), ('cube_all_psi', fib)):
    mn = min(c.values()); spare = mn - EIG - eta2
    out[nm] = dict(corners=c, min_corner=mn, spare=spare, S_threshold=spare / (h * h / 4), status='conditional on sup_Q||d0^2 G_poly|| < S_threshold (not yet certified)')
json.dump(out, open(os.path.join(HERE, 'a70_post.json'), 'w'), indent=1); print(json.dumps(out, indent=0))
