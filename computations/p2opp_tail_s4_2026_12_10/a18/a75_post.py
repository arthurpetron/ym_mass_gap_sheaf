"""A75 post (pure arithmetic on JSON; rigorous* (float), U(1)-false): macro-cube Q4 x [0, pi/2], Q4 = [pi/4, pi/4+0.04]^2, A70 bilinear lemma + A74 dm-centred S,
with the A75 upgraded e corner (psi = 0 node re-solved, R = 16 refiber) and e' = W_X(e) (W_X proved A73)."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); J = lambda f: json.load(open(os.path.join(HERE, f)))
p74 = J('a74_post.json'); fe = J('a75_fiber_e_R16.json'); S = p74['S']; h = 0.04; eta2 = p74['two_eta_2D']; EIG = p74['eig_allowance']
corn = dict(p74['corners']); corn['e'] = fe['fiber_LB']; corn["e'"] = fe['fiber_LB']
mn = min(corn.values()); chord = h * h / 4 * S; lb = mn - EIG - eta2 - chord
out = dict(tag='U(1)-false', label='rigorous* (float)', h=h, S=S, chord_2D=chord, two_eta_2D=eta2, eig_allowance=EIG, corners=corn, binding_corner=min(corn, key=corn.get), min_corner=mn,
           e_fiber_old=p74['corners']['e'], e_fiber_new=fe['fiber_LB'], e_fiber_cells_pos=[fe['ncells_pos'], fe['ncells']], e_chord_pl=fe['chord_pl'],
           certified_LB=lb, certified=lb > 0, LB_A74=p74['certified_LB'], gain=lb / p74['certified_LB'])
json.dump(out, open(os.path.join(HERE, 'a75_post.json'), 'w'), indent=1); print(json.dumps(out))
