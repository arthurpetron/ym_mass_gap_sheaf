# PORTED by cellchain/port.py from ../a154_gamma.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A154 (a154_gamma.py): crude a-priori gamma_n budget for review gap 2 (float-formed derived matrices of the A140 chain -- ad/D^2/D^4 with Omt, AFF corner sums F_s,
rows E^T M W (D^j G) W^T M^T E -- are taken as exact inputs in A143-A152).  U(1)-false.  Sum-of-norms bound: NOT a certificate of the chain, an a-priori size check.
Model.  G_k(psi) = sum_i b_i(psi) M_ik, b_i in {1, cos m psi, sin m psi}, m = (0,2,4,2,4,1,3,1,3); D = d_psi + ad_Omt (commuting), ||ad_Omt A||_F <= 2 ||Omt||_2 ||A||_F, ||Omt||_2 <= 6 (1 + 1e-9)
=> ||D^j G_k||_F <= B_j = sum_i (m_i + 12 (1 + 1e-9))^j A_i, A_i = S_max max_p mode_fro_i(p) (1 + 1e-9)  (||M_ik||_F <= sum_p |w_pk| ||mode_i,p||_F; S_max from a153_acc.json; mode_fro recorded by a130).
Per float-formed block Y = sym(EW^T (D^j G) EW), EW = fl(W^T (M^T E))[P], ||EW||_2 <= 1 + 4e-9: delta_Y(j) <= NOPS gamma_{n+40} B_j (1 + 4e-9)^2 with NOPS = 8 (two gemm, the 3-factor EW chain, j Omt products, 9-mode sum)
times 4 (4-corner sign sum for the AFF blocks; used for all blocks, conservative) and an extra factor 2 for the j Omt products.  Propagation: Eg[j] gets sum_k w_kj delta_Y(2) (w_kj = k_j (k_j-1)/2 over all 219 k),
interval term sps^2/8 pm gets sps^2/8 (4 delta_Y(4) + 215 delta_Y(2)), sps <= pi/8 (conservative), rem K2t gets (rem + 1) factor on the first.  Same e_B for all three blocks, so the effect on the surplus is bounded by 2 e_total
(PP + PQ^2/den; with den ~ 1e-5 and e_PQ ~ 1e-8 -> PQ^2/den ~ 1e-11 negligible but included as 2x)."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import os, sys, json, math
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE)
from flint import arb
from a147_vf import gamA, up
D3 = json.load(open(K.out('a153_acc.json'))); base = json.load(open(K.out('a154_recomb.json')))
nodes = [json.loads(l) for l in open(f'{K.AD}/nodes.jsonl')]; MO = ['A0', 'cos2', 'cos4', 'sin2', 'sin4', 'cos1', 'cos3', 'sin1', 'sin3']; MM = [0, 2, 4, 2, 4, 1, 3, 1, 3]
Smax = arb(D3['S_k_max']); A = [Smax * arb(max(x['mode_fro'][nm] for x in nodes)) * (1 + arb(1e-9)) for nm in MO]
a = 12 * (1 + arb(1e-9)); B = {j: sum((arb(m) + a) ** j * Ai for m, Ai in zip(MM, A)) for j in (2, 4)}
g = gamA(2744 + 40); ew2 = (1 + arb(4e-9)) ** 2; NOPS = 8
def dY(j): return up(NOPS * g * B[j] * ew2 * 4 * 2)
d2, d4 = dY(2), dY(4)
KALL = [(a_, b_) for a_ in range(18) for b_ in range(18) if a_ + b_ <= 20]; assert len(KALL) == 219
wj = [sum(k[j] * (k[j] - 1) // 2 for k in KALL) for j in (0, 1)]; rem = (arb.pi() / 16) ** 2 / 8; sps = arb.pi() / 8
Eg = up(arb(d2) * max(wj) * (1 + rem)); Epm = up(sps * sps / 8 * (4 * arb(d4) + 215 * arb(d2)))
tot = up(2 * (arb(Eg) + arb(Epm))); mn = min(base['surplus_sharp'].values())
out = dict(A_i=[float(x.mid()) for x in A], B2=float(B[2].mid()), B4=float(B[4].mid()), gamma_n40=float(g.mid()), delta_Y2=d2, delta_Y4=d4, wsum_j=wj, E_Eg=Eg, E_pm=Epm, e_apriori_total=tot,
           sharp_surpluses=base['surplus_sharp'], fraction_of_min_surplus=tot / mn, surplus_after_gamma={L: v - tot for L, v in base['surplus_sharp'].items()},
           closes_after_gamma={L: v - tot > 0 for L, v in base['surplus_sharp'].items()}, note='crude a-priori sum-of-norms budget; not part of the certified chain')
json.dump(out, open(K.out('a154_gamma.json'), 'w'), indent=1); print('GAMMA', json.dumps({k: out[k] for k in ('B2', 'B4', 'delta_Y2', 'delta_Y4', 'e_apriori_total', 'fraction_of_min_surplus', 'surplus_after_gamma', 'closes_after_gamma')}), flush=True)
