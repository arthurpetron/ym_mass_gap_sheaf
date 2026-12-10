"""A13: psi-slice counts from Lemma P' (chi^2 transport): |arctan sqrt(h_e(x')) - arctan sqrt(h_e(x))| <= L_S r
when x, x' differ only in link 0 by S^3-geodesic distance r (q(psi) = (sin psi, 0, cos psi, 0) is unit speed).
Slices certified at h_e <= c_k cover psi-radius r = (atan sqrt c_t - atan sqrt c_k) / L_S; h even about psi = 0, pi/2 (reduction lemma),
so N = 1 + ceil((pi/2 - r) / (2 r)).  Compared with Lemma P (A12): r = log((1+c_t)/(1+c_k)) / (4 L_S).
L_S from a12/rig_Lk.json (arb upper bounds, rounded up at 4 decimals).  r rounded DOWN at 6 decimals after subtracting 1e-12
(rigorous arithmetic on proved constants).  Rows marked 'numeric' use a hypothetical averaged constant (not proved)."""
import json, math, os
H = os.path.dirname(os.path.abspath(__file__)); J = json.load(open(os.path.join(H, '..', 'a12', 'rig_Lk.json')))
L4 = math.ceil(J['S=4']['L_upper'] * 1e4) / 1e4
ct = 0.91491; out = dict(c_t=ct, L4=L4, rows=[])
def fl(x): return math.floor(1e6 * (x - 1e-12)) / 1e6
def N(r): return 1 + math.ceil((math.pi / 2 - r) / (2 * r))
for lab, L, st in [('L_4 (arb)', L4, 'rigorous arithmetic'), ('L2* config sup (numeric, A13 l2_config)', None, 'numeric')]:
    if L is None:
        try: L = json.load(open(os.path.join(H, 'l2_config.json')))['L2_star_numeric']
        except Exception: continue
    for ck in (0.60, 0.65, 0.70, 0.715, 0.75, 0.80, 0.85, 0.88, 0.90):
        rP = fl(math.log((1 + ct) / (1 + ck)) / (4 * L)); rQ = fl((math.atan(math.sqrt(ct)) - math.atan(math.sqrt(ck))) / L)
        out['rows'].append(dict(L=lab, Lval=L, status=st, c_k=ck, r_P=rP, slices_P=N(rP), r_Pprime=rQ, slices_Pprime=N(rQ), gain=rQ / rP))
        print(out['rows'][-1])
json.dump(out, open(os.path.join(H, 'psi_grid_P13.json'), 'w'), indent=1)
