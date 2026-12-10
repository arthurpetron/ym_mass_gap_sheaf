"""A13: twist-centre radii, Delta-level (L2 / Lemma T; A10) vs h-level with Lemma P' (chi^2 transport in the twist).
h-level twist transport (proved in A13 section C): F = K_4 (m K_4)^3 m^(1/2) contains 3.5 twisted m-factors, each a translate of the full k with
centre speed <= |dtheta|_1, so |d/dt atan sqrt h_e| <= 3.5 L |dtheta/dt|_1 with L = 3.3028 (pointwise, arb; Lemma T's 3.015 is proved for the
full-kernel chain only).  A centre certified at h_e <= c_k covers h_e <= c_t = 0.91491 (=> Delta(B_4^ex) <= 6.2274 => Delta(B) <= 6.30) in the L1 twist
ball of radius rho_h = (atan sqrt c_t - atan sqrt c_k)/(3.5 L).  Delta-level: rho_D = (6.30 - 4 artanh c_k - 0.072575)/(28 L_eff), L_eff = 3.015.
Diamond count estimate (2A)^2 / (2 rho^2), A = 0.255 (lower estimate, no boundary overlap).  Rigorous arithmetic (float, rounded down)."""
import math, json, os
ct, A, L, Le = 0.91491, 0.255, 3.3028, 3.015; rows = []
for ck in (0.40, 0.50, 0.60, 0.66, 0.70, 0.715, 0.80):
    rh = (math.atan(math.sqrt(ct)) - math.atan(math.sqrt(ck))) / (3.5 * L); rd = (6.30 - 4 * math.atanh(ck) - 0.072575) / (28 * Le)
    rows.append(dict(c_k=ck, rho_h=rh, rho_Delta=rd, ratio=rd / rh, diamonds_h_est=math.ceil((2 * A) ** 2 / (2 * rh ** 2)), diamonds_Delta_est=math.ceil((2 * A) ** 2 / (2 * rd ** 2))))
    print(rows[-1])
# local comparison at r -> 0: d/dr of 4 artanh(h) via h-level = 28 L sqrt(h)/(1-h) vs Delta-level 28 L: h-level better iff sqrt(h) < 1-h iff h < (3-sqrt 5)/2
out = dict(rows=rows, crossover_h=(3 - math.sqrt(5)) / 2)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'twist_h_vs_delta.json'), 'w'), indent=1); print(out['crossover_h'])
