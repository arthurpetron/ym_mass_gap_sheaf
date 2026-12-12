"""A74 post-processing (pure arithmetic on JSON; rigorous* (float), U(1)-false).
Macro-square Q4 = [pi/4, pi/4+0.04]^2 (h = 0.04) and macro-cube Q4 x [0, pi/2] via the A70 bilinear-interpolation lemma:
  lambda_min(G'(t, psi)) >= min_corners LB - EIG - 2 eta_2D - (h^2/8)(sup||d0^2 G'_poly|| + sup||d1^2 G'_poly||),  sup||d1^2|| = sup||d0^2|| = S by W_X
  (proved A73; direct check on the actual (2,0)<->(0,2), (2,1)<->(1,2) coefficients in a74_cauchy2d_dm.json), S from the dm-centred 2D Cauchy-FFT (sup over all psi,
  polydisc |x0|,|x1| <= 0.02 about dm = (pi/4+0.02, pi/4+0.02), which is exactly Q4).
Corners: p1 = (pi/4,pi/4) [A73 R16 fiber], e = (pi/4+0.04, pi/4) [A69 R16 fiber], e' = (pi/4, pi/4+0.04) = W_X(e) [same fiber value, W_X proved A73],
de = (pi/4+0.04, pi/4+0.04) [A73 follow-up R16 fiber].  The psi = pi/2 square uses the same fiber minima (conservative: fiber LB <= value at psi = pi/2)."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); J = lambda f: json.load(open(os.path.join(HERE, f)))
c = J('a74_cauchy2d_dm.json'); a71 = J('a71_post.json'); S = c['S_d0sq']; h = 0.04; eta2 = a71['two_eta_2D']; EIG = a71['eig_allowance']
corn = {'p1': J('a73_fiber_p1_R16.json')['fiber_LB'], 'e': J('a69_fiber_e_R16.json')['fiber_LB'], "e'": J('a69_fiber_e_R16.json')['fiber_LB'], 'de': J('a73_fiber_de_R16.json')['fiber_LB']}
mn = min(corn.values()); chord = h * h / 4 * S; lb = mn - EIG - eta2 - chord
out = dict(tag='U(1)-false', label='rigorous* (float)', h=h, S=S, chord_2D=chord, two_eta_2D=eta2, eig_allowance=EIG, corners=corn, min_corner=mn,
           S_threshold=(mn - EIG - eta2) / (h * h / 4), certified_LB=lb, certified=lb > 0,
           sym_check_max_op_rel=max(x['op_diff'] / x['scale_op'] for x in c['symchk']), preflight1=c['preflight1'], grid=[c['N0'], c['N1'], c['r0']], R=c['R'], R_frac=c['R_frac'],
           Rloc_2D_dm=c['Rloc_2D_pc'], M_R=c['M_R'], bound=c['bounds'][str(c['d'])])
out['square_psi_pi2'] = dict(certified_LB=lb, certified=lb > 0, note='same corner fiber minima (conservative)')
out['cube_all_psi'] = dict(certified_LB=lb, certified=lb > 0)
json.dump(out, open(os.path.join(HERE, 'a74_post.json'), 'w'), indent=1); print(json.dumps({k: out[k] for k in ('S', 'chord_2D', 'min_corner', 'S_threshold', 'certified_LB', 'certified')}))