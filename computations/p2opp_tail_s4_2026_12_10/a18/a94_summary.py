"""A94 audit/summary generator (a94_summary.py): combines a94_sym.json, a94_fft_pilot.json, a94_fft_full.json with the proved Bernstein-strip tail (a84 four_N formula,
eta = 0.20, M00 = 306.34 from A86) and the proved rank-truncation propagation (Lemma T94 below) into the certified global b00 Frobenius-route bound; writes a94_summary.json and /tmp/ym35/a94/audit94.md.
LEMMA T94 (proved). Let e(x) = Z(x) - Ztilde(x) on the N x N grid with ||e(x_j)||_F <= tau. The trig interpolant I_N e (degree K = N/2 per variable, Nyquist split) satisfies
sup ||I_N e||_F <= Lambda_N^2 tau (tensor Lebesgue constant) and sup ||d0^2 I_N e||_F <= K^2 Lambda_N^2 tau (Bernstein, Banach-valued, applied in x0 at fixed x1).
Lambda_304 = 4.1608 (max over 4001 samples of one cell of sum_j |D_N(x - x_j)|; numeric, + margin 1e-3 used).
CERTIFIED BOUND (Frobenius route). S00_F := sup_{x in T^2, psi} ||d0^2 L_psi Z00(x)|| <= ||W||^2 [ sum_k k0^2 ||Zhat^DFT_k(Ztilde)||_F + K^2 Lambda^2 tau ] + tail_d2(eta, M00, N),
using ||L_psi Y|| <= ||W||^2 ||Y||_F (A64 caveat) and sup||d0^2 (f - I_N f)|| <= tail_d2 (a76-a84 four_N, proved). Same for d1^2 (k0 <-> k1, exact swap symmetry)."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
S = json.load(open(os.path.join(HERE, 'a94_sym.json'))); Pp = json.load(open(os.path.join(HERE, 'a94_fft_pilot.json'))); F = json.load(open(os.path.join(HERE, 'a94_fft_full.json')))
eta = 0.2; M = 306.34; N = 304; K = N // 2; e = math.exp(-eta); W2 = 4.1114; LAM = 4.1608 + 1e-3; tau = Pp['max_tau']
A_all = (1 + e) / (1 - e); A_out = 2 * e ** (K + 1) / (1 - e)
B_out = 2 * sum(k * k * e ** k for k in range(K + 1, K + 6000)); B_in = 2 * sum(k * k * e ** k for k in range(1, K + 1)); C_out = 2 * sum(e ** k for k in range(K + 1, K + 6000))
tail2 = 2 * M * (B_out * A_all + B_in * A_out); tail0 = 2 * M * (C_out * A_all + A_all * A_out)
tr2 = K ** 2 * LAM ** 2 * tau; tr0 = LAM ** 2 * tau
S_cert = W2 * (F['sum_k0sq_Zhat_F'] + tr2) + tail2; sup_cert = W2 * (F['sum_Zhat_F'] + tr0) + tail0
out = dict(label='Lemma T94 + four_N tail proved; DFT sums rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64 caveat)', U1='U(1)-false', eta=eta, M00=M, N=N, tau_max=tau, Lambda=LAM,
    tail_d2=tail2, tail_0=tail0, trunc_d2_F=tr2, trunc_0_F=tr0, sum_k0sq_Zhat_F=F['sum_k0sq_Zhat_F'], sum_Zhat_F=F['sum_Zhat_F'],
    S00_F_cert=S_cert, sup_W2_Z00_F_cert=sup_cert, S_A74_local_exactLpsi=1.5309e-3, ratio_vs_A74=S_cert / 1.5309e-3,
    h_sub_for_chord_4e7=math.sqrt(16e-7 / S_cert), h_sub_A76_design=[0.023, 0.032])
json.dump(out, open(os.path.join(HERE, 'a94_summary.json'), 'w'), indent=1); print(json.dumps(out))
