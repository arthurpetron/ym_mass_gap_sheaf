"""A123 (a123_M.py): rigorous* a-priori bound M(rho) >= sup ||G'_poly(z)||_B (B in PP, PQ, QQ) on the closed polydisc |z_j - t_j*| <= rho, and the 2D torus-DFT design.
Chain (each step proved; numbers rigorous* (float64)):
 H_B = blocks of E^T G E (E orthonormal columns, checked)  ->  ||H_B|| <= ||G||_op;  G = sym(D^* Q^T PV(M) Q D) (D = diag(1, i) unitary, Q orthogonal (checked), sym = (X + X^T)/2)
 -> ||G||_op <= ||PV(M)||_op <= ||PV(M)||_F <= ||M||_F  (PV = Pi1 (x) Pi1 (x) Pi1 on leg pairs: an orthogonal projector in Frobenius iff Pi1 is (checked); the op-norm contraction of PV is NOT used)
 M = S F S^H - tau/n I, ||S F S^H||_F <= ||S||^2 ||F||_F, ||S||^2 = ||S S^H|| = max_row sum |y|^2 (one nonzero per column), ||F||_F^2 <= sum_b m_b ||F_b||^2;
 ||F_b|| <= ||T_b(z)||^7 / |lam0(z)|^7 (b != Perron),  ||F_00|| <= (c + 1) ||P0|| + ||T_00||^7 / |lam0|^7, |lam0| >= Re lam0 >= a123_iso lower bound, ||P0|| <= a123_iso bound;
 ||T_b(z)|| <= max(lam_max, -lam_min over A121 C1 sub-cell centres t_c) + sum_k nb_k (e^{|k|_1 (rho + delta)} - 1) <= ... + (S0 + S1)(e^{12 (rho + delta)} - 1)/12 (|k_j| <= 6; (e^{au} - 1)/a increasing in a).
DFT design (2D Cauchy, holomorphic on the polydisc): sup_{C1} ||d_0^2 H_B|| <= sum_{n in [0,N)^2, n0 >= 2} n0(n0-1) ||chat_n||_B R^{-|n|} delta^{|n|-2} + M Err(N), with
 Err = [(1 - q^N)^{-2} - 1] sum_{in} n0(n0-1) x^{|n|} / delta^2 + sum_{out} n0(n0-1) x^{|n|} / delta^2,  q = R/rho, x = delta/rho.  U(1)-false."""
import numpy as np, sys, os, json, math, time, resource
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
PI = math.pi; d = 14; n = 2744; c = 0.715; tau = (1e-7 + 1e-8) * 285.7400595219444; delta = PI / 128
NM = argv[1]; ISO = json.load(open(os.path.join(HERE, f'a123_iso_{NM}.json')))['summary']; rho = ISO['rho']
assert ISO['certified']
S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); ph = phis_q(np.array([1.0, 0, 0.0, 0]))[0]; rem = [a for a in range(4) if a != S0i]
keys = list(KM.keys); rows = np.zeros(n)
for key in keys:
    I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d)); y = KM.kh[I] * ph[ix[S0i]]
    np.add.at(rows, row, np.abs(y) ** 2)
S2 = float(rows.max())
Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.hstack([Z[f'Q{i}'] for i in range(4)]); Pi1 = Z['Pi1']; del Z
chk = dict(Q_orth=float(np.abs(Q.T @ Q - np.eye(n)).max()), Pi1_sym=float(np.abs(Pi1 - Pi1.T).max()), Pi1_idem=float(np.abs(Pi1 @ Pi1 - Pi1).max()))
del Q
E = np.fromfile('/tmp/ym35/a122/E.bin').reshape(n, n); chk['E_orth'] = float(np.abs(E.T @ E - np.eye(n)).max()); del E
B = json.load(open(os.path.join(HERE, 'a121_blocks.json')))['blocks']
L = ISO['min_Re_lam0_lb']; P0b = ISO['max_P0_norm_ub']; T00 = ISO['max_T00_norm_ub']; u = rho + delta; fac = (math.exp(12 * u) - 1) / 12
F2 = 0.0; Fmax = 0.0; Tmax = 0.0; per = []
for b in B:
    Tb = max(b['lam_max_centres'], -b['lam_min_centres']) + (b['S0'] + b['S1']) * fac
    if tuple(b['key']) == (0, 0): Tb = min(Tb, T00); Fb = (c + 1) * P0b + (Tb / L) ** 7
    else: Fb = (Tb / L) ** 7
    F2 += b['m'] * Fb * Fb; Fmax = max(Fmax, Fb); Tmax = max(Tmax, Tb); per.append((tuple(b['key']), b['m'], Tb, Fb))
Mbound = S2 * math.sqrt(F2) + tau / math.sqrt(n)
def err(N, R):
    q = R / rho; x = delta / rho; ali = (1 - q ** N) ** -2 - 1
    tot = 2 * x * x / (1 - x) ** 3 / (1 - x) / delta ** 2
    ins = sum(n0 * (n0 - 1) * x ** (n0 + n1) for n0 in range(2, N) for n1 in range(N)) / delta ** 2
    return Mbound * (ali * ins + (tot - ins))
design = {}
for R in (delta, 1.25 * delta, 1.5 * delta):
    for N in range(6, 33, 2):
        e = err(N, R); design[f'R={R:.5f},N={N}'] = dict(R=R, N=N, err=e, nodes=N * N // 2 + 2, est_min=(N * N // 2 + 2) * 23.5 / 60)
best = {tol: min((v for v in design.values() if v['err'] <= tol), key=lambda v: (v['nodes'], -v['R'])) for tol in (1e-4, 1e-5, 1e-6)}
out = dict(iso=NM, rho=rho, S2=S2, checks=chk, Re_lam0_lb=L, P0_ub=P0b, max_T_b_ub=Tmax, max_F_b_ub=Fmax, sqrt_sum_m_F2=math.sqrt(F2), sum_m=sum(b['m'] for b in B), M=Mbound,
           top_blocks=sorted(per, key=lambda p: -p[3])[:6], design_best=best, maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024)
json.dump(dict(out, design=design), open(os.path.join(HERE, f'a123_M_{NM}.json'), 'w'), indent=1); print(json.dumps(out), flush=True)
