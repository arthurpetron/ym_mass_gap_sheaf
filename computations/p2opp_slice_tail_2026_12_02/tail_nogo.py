"""Goal B: rigorous (arb) constants for the norm-based truncation tail, exact positive-kernel model.
Per link heat kernel k(z) = sum_s (s+1) w^{s(s+2)} chi_s, w = 779/1000; plaquette f = k (same w).  B = K m K m ... K (8 K, 7 m).
Bounds used (T = K^1/2 m K^1/2 >= 0, Y = m (K m)^6 >= 0, ||m^1/2 K m^1/2|| = lambda0):
  END:  |B(x,y) - B^P(x,y)| <= sqrt(||m||_inf lambda0^6 tau_S) (sqrt B(x,x) + sqrt B(y,y)),  tau_S = ||P_S^perp K_x||^2 (x-independent)
  INT:  each of 6 internal K: ||m^1/2 P^perp K m^1/2|| / lambda0 <= ||m||_inf w^{c(S+1)} / lambda0
Relative kernel error then needs division by s0 u0(x)u0(y) Btilde_min; inputs lambda0, D_min, Btilde_min, H are NUMERIC (s<=2 model)."""
from flint import arb, ctx
import json
ctx.prec = 200; w = arb(779) / 1000
c = lambda s: s * (s + 2)
k_e = sum((s + 1) ** 2 * w ** c(s) for s in range(80))           # f(e) = sup f
k2 = lambda S: sum((s + 1) ** 2 * w ** (2 * c(s)) for s in range(S + 1))
k2all = k2(80); minf = k_e ** 4
lam0, Dmin, Btmin, H = 2.6236, 0.01126, 0.25, 0.74        # NUMERIC inputs (s<=2/3 model): lambda0, min|u0|^2/s0 (slice), min Btilde (approx), sup h
out = {'f_e': float(k_e), 'norm_m_inf': float(minf), 'norm_m_over_lam0': float(minf / lam0)}
for S in (2, 3, 4, 5, 6, 7):
    tau = k2all ** 4 - k2(S) ** 4
    end = (minf / lam0 * tau).sqrt()                               # relative to sqrt(s0) units
    rel_end = 2 * end * (1 + arb(H)).sqrt() / (arb(Dmin).sqrt() * arb(Btmin))
    intk = minf * w ** c(S + 1) / lam0
    out[f'S={S}'] = dict(tau_S=float(tau.upper()), end_amp=float(end.upper()), rel_end_kernel=float(rel_end.upper()), int_per_K=float(intk.upper()), int_6K=float((6 * intk).upper()))
print(json.dumps(out, indent=1)); json.dump(out, open('results/tail_nogo.json', 'w'), indent=1)
