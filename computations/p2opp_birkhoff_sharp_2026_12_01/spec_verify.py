"""(C) Verified spectral data for T_th = Kh M_th Kh (145 charge blocks), static twist, and the operator bound needed by the
CS lemma:   || T^7 - V L^7 V^* || <= eta_C   (per block, spectral norm),  where (L, V) = float eigh of the float-assembled block.
Bound chain (all norms spectral <= Frobenius):
  alpha = ||T - That||          a-priori floating-point assembly bound: (4e-14 + gamma_{4nb+8}) * || |B3||B2||B1||B0| ||_F * max kh^2
                                (pair matrices from exact-CG floats: entrywise rel. error <= 1e-14 assumed per factor)
  f     = ||V^*V - I||_F + gamma_nb ||V||_F^2          (computed residual + rounding of the residual computation)
  r     = ||That V - V L||_F + gamma_nb ||That||_F ||V||_F
  beta  = alpha + (r + sqrt(1+f) * lmax * f) / sqrt(1-f)   >= ||T - V L V^*||
  eta_C = 7 beta (lmax + beta)^6                            >= ||T^7 - (V L V^*)^7|| ,  (V L V^*)^7 = V L^7 V^* + O(f) -> add 7 f lmax^7 (1+f)^3
Eigenvalue enclosure (Weyl + Ostrowski): every eigenvalue of T lies within beta + f |l| of a computed l (same count per block).
STATUS: rigorous under the standard floating-point error model (gamma_n), not interval-verified."""
import numpy as np, sys, json, time
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from blocks import *
a, b, tag = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
th = (np.pi / 2 + a, np.pi / 2 + b); A4 = pair_mats(th); u = 2.0 ** -53; t0 = time.time()
def gam(k): return k * u / (1 - k * u)
rows = []; allev = []
for key, I in BLK.items():
    nb = len(I); Bs = [restrict(A4[k], AX[k], I) for k in range(4)]
    y = Bs[3] @ Bs[2] @ Bs[1] @ Bs[0]; z = Bs[0] @ Bs[1] @ Bs[2] @ Bs[3]
    That = kh[I][:, None] * (0.5 * (y + z)) * kh[I][None, :]
    Ab = [np.abs(x) for x in Bs]; absprod = np.linalg.norm(Ab[3] @ Ab[2] @ Ab[1] @ Ab[0]); del Ab, y, z
    alpha = (4e-14 + gam(4 * nb + 8)) * absprod * kh[I].max() ** 2 * 1.01
    lam, V = np.linalg.eigh(That)
    f = np.linalg.norm(V.conj().T @ V - np.eye(nb)) + gam(nb) * np.linalg.norm(V) ** 2
    r = np.linalg.norm(That @ V - V * lam) + gam(nb) * np.linalg.norm(That) * np.linalg.norm(V)
    lmax = np.abs(lam).max()
    beta = alpha + (r + np.sqrt(1 + f) * lmax * f) / np.sqrt(1 - f)
    rows.append(dict(key=key, nb=nb, alpha=alpha, f=f, r=r, beta=beta, lmax=lmax)); allev.append(lam)
    del That, V, Bs
ev = np.sort(np.abs(np.concatenate(allev)))[::-1]; l0 = ev[0]
beta = max(x['beta'] for x in rows); f = max(x['f'] for x in rows)
eta_C = 7 * beta * (l0 + beta) ** 6 + 7 * f * l0 ** 7 * (1 + f) ** 3
encl = [(float(x / l0), float((beta + f * x) / l0)) for x in ev[:12]]
out = dict(tag=tag, th=th, l0=float(l0), beta_max=float(beta), f_max=float(f), alpha_max=float(max(x['alpha'] for x in rows)),
           eta_C_over_s0=float(eta_C / l0 ** 7), top_ratios_with_radius=encl,
           gap_ratio_upper=float((ev[1] + beta + f * ev[1]) / (l0 - beta - f * l0)), secs=time.time() - t0)
print(json.dumps(out), flush=True); json.dump(dict(out, blocks=[{k: (list(v) if k == 'key' else float(v)) for k, v in x.items()} for x in rows]), open(f'results/spec_verify_{tag}.json', 'w'), indent=1)
res('end')
