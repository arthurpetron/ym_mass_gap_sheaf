# A152 plan (2026-12-15): (1) G'_poly vs G'_hard in the non-corner A140 terms; (2) A123 isolation and the A142 subcell bounds made rigorous

## (1) Trace (no computation needed beyond the existing reproductions)
- Non-corner A140 inputs (K2op/K4op, Eg rows, REST, the 252 multi-affine corner blocks, ERR_psi/TAIL20/aliasing) are all built from /tmp/ym35/a130/acc.bin.
  acc.bin is the 2D torus DFT of the a129/a130 node evaluation, which uses F_b = -T_b^7/s0 and F_00 = (c+1) P0 - T_00^7/s0 with all modes, i.e. G'_poly (the a122 definition). It is NOT G'_hard.
- Reproductions already on record: A122 node vs G'_hard + D' (5e-17); A137 psi = pi/2 read-out of acc.bin vs A127 (max coefficient 2.7e-16 relative); A151 self-test G'_poly(c00) vs G_00 + D_00 (2.3e-18).
- The corner LMI inputs were G'_hard - delta_L until A148 (correct for G'_poly by Weyl at the corners, rigorous* only). Since A149 they are certified on G'_poly directly. So there is no G'_hard/G'_poly mismatch to absorb.
- Residual convention to state explicitly: acc.bin is a binary64 computation of the DFT coefficients of G'_poly, and the A143-A149 convention takes it as exact. Its float error versus the exact DFT is not certified (C-acc). Give a sensitivity estimate only.

## (2a) A123 isolation
- Done rigorously inside A147 stage perron: the same 16 real-centred A123 cells at rho = pi/24 (NC = 4) with full imaginary range, verified binary64 + arb. All ok, min margin 0.15716, Re lam0 >= 1.4688, ||P0|| <= 1.585.
- Action: verify the journal (coverage, all ok) and record the status correction (A148/A149 still listed it as float64).

## (2b) A142 subcell bound for G'_smooth (|T|^7 kernel) vs G'_poly, all 64 subcells (h = pi/1024)
- Exact identity: G'_smooth - G'_poly = (tau/n) Phi(I) - 2 Phi(N), with Phi the linear map M -> sym Kreal(Q^T PV(Re M) Q, Q^T PV(Im M) Q) and N = sum_b S_b N_b S_b^* >= 0.
- Hence lam_min(G'_smooth - G'_poly) >= (tau/n)(1 - devQ - ||Q||^2 ||PV(I) - I||_F) - 2 ||Q||^2 ||Pi1||^3 S2 sum_b tr N_b(t).
- tr N_b(t) <= sum_i max(eps_b - mu_i^lo, 0)^7 / s0_lo, where:
  - eps_b = h_u (S0_b + S1_b), with nb_k = rigorous min(Fro, sqrt(||.||_1 ||.||_inf)) per stored coefficient;
  - mu_i^lo are rigorous lower bounds on the sorted eigenvalues of T_b(c): Ostrowski for V w V^H (theta_i in [1 - dev, 1 + dev]) plus Weyl for ||T(c) - V w V^H|| <= ||E~||_F + rounding + the Fourier-sum bound;
  - s0_lo = ((1 - dev) w_max - eta - eps_00)^7.
- Pass (literal order G'_poly <= G'_smooth on the subcell, all psi) iff the bound is < 0. Also report the weaker A140-transfer condition: B < tau/n + surplus_L.
- Self-test: subcell 0 against a142 sub_8 record 0 (float 8.2214e-9).
- Run: 64 subcells, serial, journal /tmp/ym35/a152/sub.jsonl, resumable.
