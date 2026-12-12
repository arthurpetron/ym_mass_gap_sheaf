"""A64 sec. 2: global 2D transfer error eta_2D = sup_{t in Delta, psi} ||G'_smooth - G'_poly||_op (A47 sec. 2 lemma / A48 constants, A62 2D lower bound,
A63 b00 Perron lower bound) + interior 2D mesh-size estimate from the bilinear cell lemma (A62 Lemma B) with EDGE exact G''_poly values (A49-A52 pc49_c<j>.json)
as a stand-in for the interior Hessian (stand-in: numeric/conjectural).  Pure arithmetic on committed JSON; no scratch.  -> a64_eta2d.json"""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); J = lambda f: json.load(open(os.path.join(HERE, f)))
tex = J('a62_tex2d.json'); st = J('a63_strip.json'); pp = J('a62_perron2d.json')
WN2 = 4.1114; NNEG = 14 ** 4                         # A46 ||W||^2 ; A48 sqrt(N_neg) <= 14^2
eps = -tex['LB']; l0lo = min(st['l0lb_min'], pp['lam0_vertex_min'])
eta = WN2 * 2 * eps ** 7 * math.sqrt(NNEG) / l0lo ** 7
o = dict(tag='U(1)-false', label='rigorous* (float)', eps=eps, lam0_lo=l0lo, WN2=WN2, sqrtNneg=math.sqrt(NNEG), eta_2D=eta, two_eta_2D=2 * eta,
         formula='||W||^2 * 2 eps^7 * sqrt(N_neg) / lam0_lo^7  (A47 sec.2 lemma; eps from A62 2D T_ex LB, lam0_lo = A63 min cell l0lb)')
# edge exact ||d^2_{t0} G'_poly(t_m)||_op and certified sup (QQ total as proxy for full op) from pc49
edge = []
for j in range(16):
    p = os.path.join(HERE, f'pc49_c{j}.json')
    if os.path.exists(p):
        d = json.load(open(p)); edge.append(dict(j=j, G2_mid_op=d['G2_mid']['op'], sup_QQ=d['sup']['QQ']['total']))
o['edge_G2'] = edge
Mmax_mid = max(e['G2_mid_op'] for e in edge[:9]); Mmax_all = max(e['G2_mid_op'] for e in edge)
# A55 psi-Hessians and fiber node margins (interior)
Delta_area = math.pi ** 2 / 4   # Delta* = triangle (0,0),(pi,0),(pi/2,pi/2)
rows = []
for M in [6.0e-4, Mmax_mid, 1.0e-3, Mmax_all, 3.3e-3]:
    for spare in [2.0e-7, 3.7e-7, 1.0e-6]:
        h = math.sqrt(8 * spare / (2 * M))            # bilinear: (h^2/8)(M00 + M11) <= spare, M00 = M11 = M
        nc = Delta_area / h ** 2
        rows.append(dict(M_each=M, spare=spare, h_t=h, cells=nc, vertices=nc + 2 * math.sqrt(nc)))
o['mesh'] = rows; o['Delta_area'] = Delta_area
json.dump(o, open(os.path.join(HERE, 'a64_eta2d.json'), 'w'), indent=1)
print('ETA2D', eta, 'eps', eps, 'l0lo', l0lo); print('edge G2 mid op max (j<=8, all j<=12):', Mmax_mid, Mmax_all)
for r in rows: print(r)
