# A151 plan (draft, NOT run, NOT committed): retire delta_L (A128), and with it the corner m/Lambda (A116/A117), by certifying the corner LMIs directly on G'_poly. U(1)-false.

## What delta_L is now (A128 sec. 3, rigorous* (float64))
- delta_L = max over the layer's corners of -lambda_min(D'(t_c, psi_c)), with D' = G'_poly - G'_hard = P_V[-sum_{dropped} r_k x_k x_k^*] (dropped = |r| < 1e-7, r = lam^7/s0 per non-Perron block eigenvalue).
- At every corner, 38255 of the 38415 non-Perron modes are dropped and 160 kept. lambda_min(T_b) >= 2.4954e-5 > 0 (float), so every r_k >= 0 and D' <= 0. delta_L = 1.0278e-9 .. 1.2689e-9.
- The A117 corner LMIs E^T A_c E - diag(m I_r, Lam I) >= 0 (A_c = G'_hard(c) + sym(L_c), witnesses L_c, common layer basis E_L) are float64 (A115 Cholesky with Lanczos mu); Weyl then gives the G'_poly LMI with (m - delta_L, Lam - delta_L).

## Route 2 (certify delta_L itself): rejected
- Needs the exact spectral projector onto {|r| < 1e-7} of each of the 145 T_b. The cut sits at lam_cut = (1e-7 s0)^(1/7) ~ 0.17, inside a dense spectrum (38255 modes below it), so no certified spectral gap at the cut can be expected. Davis-Kahan would not close.
- The spectral bound ||g(T_b)|| <= 1e-7 (no gap needed) gives ||D'|| <= S2 * 1e-7 ~ 4.1e-7. That is about 8x the smallest layer surplus (5.25e-8), so the crude route fails.

## Route 1 (recommended): LMI directly on G'_poly at the corners
G'_poly needs no cut: F_b = -T_b^7/s0 (b != 0) and F_00 = (c+1) P0 - (T Q)^7/s0 are polynomials in T_b, except for the Perron projector P0 and s0 = lam0^7.
For each layer L (C dict of a116_lib.basis: corners 000, 100 at psi = pi/2 and 01|JA, 01|JB, 11|JA, 11|JB):
1. **T_b(t_c)**: the exact 85-term Fourier sum with the a147_M_cert.build rounding bound delta_X (phases in arb). The tk/blocks inputs of A147 are already certified. Real t, so this is the A147 build at a real point.
2. **Perron block**: v~ from float eigh, Rayleigh quotient, residual ||T v~ - rq v~||, and the certified gap (A147 perron stage: lam1 upper bound, lam0 lower bound) give
   - ||P0 - v^ v^^H|| <= residual / gap (Davis-Kahan sin theta),
   - |lam0 - rq| <= residual^2 / gap (Kato-Temple),
   - hence s0 = lam0^7 with an arb enclosure.
3. **F_b = -T_b^7/s0**: repeated products T^2, T^4, T^6 T in binary64, with the rounding of each product bounded by cdot(m) ||X||_F ||Y||_F (a147_vf model). The ||T_b|| bounds come from A147 blocks (<= 1.57) and s0 >= 47.9, so ||F_b|| <= ~0.6 and the rounding is ~1e-13 relative.
4. **Assembly**: sum_b S_b(psi) F_b S_b(psi)^*, then P_V, then K-real Q, minus tau/n P_V. Rounding is bounded with ||S||^2 <= S2 = 4.1114 (A147 s2) and ||Q||^2, ||Pi1||^3 (A147 orth). This gives G'_poly,float(c) with ||G'_poly,exact - G'_poly,float||_2 <= eps_G (expected <= 1e-11).
5. **LMI**: A_c^poly = G'_poly,float(c) + sym(L_c) (stored witness). Certify lambda_min(E^T A_c^poly E - diag(m' I_r, Lam' I)) >= -eps_E with a147_vf.psd_lb (verified Cholesky). The E projection rounding is bounded by cdot(n) ||E||_F^2 ||A||_F, and ||E_L||^2 <= 1 + 1.68e-9 (A150). Take m' = m - delta_L - 2(eps_G + eps_E) and Lam' = Lam - delta_L - 2(eps_G + eps_E). Expected loss vs A128: ~1e-11, against surpluses >= 5.25e-8.
6. **Recombine** with m', Lam' in place of b['m'] - dL, b['Lam'] - dL (one more patch to the A146 combine, as in a150).
- **Outcome**: m, Lambda and delta_L become rigorous (verified binary64 + arb) at once. That leaves the A142 subcell bounds and the A123 isolation (outside the surplus) as the last float64 items.
- **Cost**: 4 t-corners x (145 Fourier sums + T^7, a few min each) + ~24 psi contractions (~5 s each, A128) + 30 LMIs (n = 2744 verified Cholesky, ~10 s each). Roughly 30-60 min serial; peak RSS < 600 MiB (A128 peaked at 494 MiB).
- **Risks**:
  - The A117 LMI slack at the best (m, Lam) may be thinner than the rounding budget. Mitigation: lower m', Lam' by ~1e-10 (1:1 surplus cost).
  - The witnesses L_c must be read from the A110-A116 caches unchanged (read-only).
  - The step-2 Perron gap at real corners is about 0.9 (A147 cells: lam0 ~1.83, lam1 ~0.84), so it is safe.

## Scripts
Not written yet. A correct assembler has to reproduce a128_corner/a125 node internals (S_b, P_V, K-real) and the a116 LMI witness assembly, with a rounding budget at every step. I estimate 1-2 h to write and self-test (against a128_corner_c*.json lambda_min(D') and a117 lmi_verify_min_eig), then ~1 h to run.
