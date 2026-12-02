"""Phase 4 (3): pilot for a slice-free global B&B proving h < T on all of SU(2)^4 (centre (0,0)).
Random Haar sample; per point margin q_T = (T - h) u2 (s0 units).  Certified cell radius (geodesic-ray radius in the 12-dim chart) per order:
 n=1: rho = q/(c M1);  n=2 (exact gradient at node): solve q - |grad| rho - c M2 rho^2/2 = 0, |grad| <= ... (use Bernstein-free sample value);
 n=4 (exact jet to 3rd order at node, worst-case lower terms dropped -> optimistic): rho = (24 q/(c M4))^(1/4).
Cell count estimate = E_Haar[ Vol_11 / s(rho)^11 ], s = 2 rho/sqrt(11) (cube inscribed in the ray-ball), Vol_11 = (2 pi^2)^4/(2 pi)."""
import numpy as np, sys, json, time
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import *
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-9); mom = json.load(open('results/moments.json'))['M_over_cs0']
rng = np.random.default_rng(1); N = int(sys.argv[1]); Q = rng.normal(size=(N, 4, 4)); Q /= np.linalg.norm(Q, axis=2, keepdims=True)
hh = []; u2 = []
for i in range(0, N, 500): a_, t_, b_ = K.h(Q[i:i + 500].reshape(-1, 16)); hh.append(a_); u2.append(b_)
hh = np.concatenate(hh); u2 = np.concatenate(u2); V11 = (2 * np.pi ** 2) ** 4 / (2 * np.pi)
out = dict(N=N, h_max_sample=float(hh.max()), h_q=np.quantile(hh, [.5, .9, .99]).tolist(), u2_q=np.quantile(u2, [0, .01, .5, .99, 1]).tolist())
for T in (0.71, 0.80, 0.9178):
    c = T; q = (T - hh) * u2; r1 = q / (c * mom['1']); r2 = np.sqrt(2 * q / (c * mom['2'])); r4 = (24 * q / (c * mom['4'])) ** .25
    est = {k: float(np.log10(np.mean(V11 / (2 * r / np.sqrt(11)) ** 11))) for k, r in (('n1', r1), ('n2_nograd', r2), ('n4_nolower', r4))}
    out[f'T{T}'] = dict(q_min=float(q.min()), rho_median={k: float(np.median(r)) for k, r in (('n1', r1), ('n2', r2), ('n4', r4))}, log10_cells=est)
print(json.dumps(out, indent=1)); json.dump(out, open('results/global_pilot.json', 'w'), indent=1); res('end')
