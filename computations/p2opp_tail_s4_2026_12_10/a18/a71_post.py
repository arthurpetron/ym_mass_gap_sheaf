"""A71 post-processing (pure arithmetic on JSON; rigorous* (float), U(1)-false).
Square Q = [pi/4, pi/4+0.02]^2 (psi = pi/2) and cube Q x [0, pi/2] via the bilinear-interpolation lemma (A70):
  lambda_min(G'(t, psi)) >= min_corners LB - EIG - 2 eta_2D - (h^2/8)(sup_Q||d0^2 G'_poly|| + sup_Q||d1^2 G'_poly||),
  sup_Q||d1^2|| = sup_Q||d0^2|| = S by W_X (A70 signed swap; A71 direct check U_X L(Zhat_ab) U_X^T = L(Zhat_ba)), S from a71_cauchy2d_pc.json (sup over all psi)."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); J = lambda f: json.load(open(os.path.join(HERE, f)))
a70 = J('a70_post.json'); c = J('a71_cauchy2d_pc.json'); S = c['S_d0sq']; h = a70['h']; eta2 = a70['two_eta_2D']; EIG = a70['eig_allowance']
chord = (h * h / 4) * S
out = dict(tag='U(1)-false', label='rigorous* (float)', S=S, chord_2D=chord, two_eta_2D=eta2, eig_allowance=EIG, h=h,
           sym_check_max_op_rel=max(x['op_diff'] / x['scale_op'] for x in c['symchk']), preflight1=c['preflight1'])
for nm in ('square_psi_pi2', 'cube_all_psi'):
    mn = a70[nm]['min_corner']; lb = mn - EIG - eta2 - chord
    out[nm] = dict(corners=a70[nm]['corners'], min_corner=mn, S_threshold=a70[nm]['S_threshold'], certified_LB=lb, certified=lb > 0, margin_S=a70[nm]['S_threshold'] - S)
json.dump(out, open(os.path.join(HERE, 'a71_post.json'), 'w'), indent=1); print(json.dumps(out, indent=0))
