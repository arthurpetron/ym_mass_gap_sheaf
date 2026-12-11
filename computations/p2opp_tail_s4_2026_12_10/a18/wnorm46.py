"""A46 sec. 3: certified ||W||_op^2 for the t0-independent map W = Phi D (W W^* is DIAGONAL on C^{14^3}: W e_I = ph[I_S0] kh[I] e_rest(I)), hence ||L(Z)||_op <= ||W||^2 ||Z||_op only if P_V were op-contractive (it is a Frobenius-orthogonal projection, not proved op-contractive).  -> wnorm46.json"""
import numpy as np, sys, json, os
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
d = 14; S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0'])
ph = phis_q(np.array([1.0, 0, 0, 0]))[0]; kh = BL.kh
I = np.arange(d ** 4); A4 = np.array(np.unravel_index(I, (d,) * 4)); rest = [a for a in range(4) if a != S0]
rows = np.ravel_multi_index(A4[rest], (d,) * 3); w = np.abs(ph[A4[S0]] * kh[I]) ** 2
WW = np.bincount(rows, weights=w, minlength=d ** 3)
# per charge block b: W_b W_b^* is diagonal; ||W||^2 = max_r sum_s |.|^2 (all blocks share rows -> W W^* = sum_b W_b W_b^*)
blk = max(float(np.bincount(rows[BL.BLK[k]], weights=w[BL.BLK[k]], minlength=d ** 3).max()) for k in BL.keys)
o = dict(W_op_sq=float(WW.max()), W_op_sq_max_block=blk, ph_abs=[float(x) for x in np.abs(ph)], kh_max=float(np.abs(kh).max()))
json.dump(o, open('/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18/wnorm46.json', 'w'), indent=1); print(json.dumps(o)[:400])
