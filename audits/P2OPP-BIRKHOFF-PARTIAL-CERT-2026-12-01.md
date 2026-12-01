# P2opp 8-step Birkhoff Δ — partial-certificate quick test (2026-12-01)

Request (darthur t404u): a partial certificate of the 8-step Birkhoff bound Δ ≤ 6.30 on the region most likely to fail.
Code/results: `computations/p2opp_birkhoff_cert_2026_12_01/`. Model: PW s≤2 per link (as in ladder_wt `kstep_birkhoff.py`
and plan_2026_12_01 `birkhoff8_mc.py`), w = 0.779. **U(1)-true** (the 4-link ring structure and the method have nothing non-abelian in them).

## Outcome (short)
**No certificate: 0 cells certified.** The quick test found a structural obstruction, not a failure of the target:
- The cheapest rigorous upper-bound route (one-point Gram/Cauchy–Schwarz reduction, below) **cannot reach 6.30 everywhere in the box**.
  At static twists (π/2∓0.25, π/2±0.25) its bound is ≥ 8.66. That is a lower bound on what the route can give, at an explicit point, so the route fails there.
- At that same twist, the true kernel's sampled Δ is still ≥ 2.87, far below 6.30. A 4-point method could still certify; the one-point reduction is too lossy (about 3×).
- No interval arithmetic was run, because no route reached the stage where arithmetic error is the bottleneck. The blockers are a supremum over configuration space and spectral completeness (below).

## Setup
Static twist θ: B = K M_θ K … M_θ K (8 K, 7 M) = K^{1/2} T^7 K^{1/2}, T = K^{1/2} M_θ K^{1/2}, with kernel B(x,y) = Φ(x)ᵀ B conj Φ(y)
on x, y ∈ SU(2)^4. The Birkhoff Δ is the sup of the log cross-ratio over 4 points in SU(2)^4: a 24-dimensional sup.

**Lemma (exact, elementary).** Take the SVD K^{-1/2}BK^{-1/2} = Σ s_k U_k V_kᵀ, with u_k(x) = Φ(x)ᵀK^{1/2}U_k, w_k likewise, and
g_U(x) = [Σ_{1≤k<m} (s_k/s_0)|u_k(x)|² + (s_m/s_0)|K^{1/2}Φ(x)|²]/|u_0(x)|², where |K^{1/2}Φ(x)|² = (Σ_s (s+1)² w^{s(s+2)})^4 = 285.6 exactly.
Then |B(x,y)/(s_0 u_0 w_0) − 1| ≤ sqrt(g_U(x) g_V(y)), so Δ ≤ 4 artanh(sqrt(sup g_U · sup g_V)).
Target 6.30 ⇔ sqrt(sup g_U sup g_V) ≤ tanh(1.575) = 0.9178. This reduces the 4-point sup to a one-point sup on SU(2)^4 (10 dimensions after the collective U(1)×U(1)).

## Numbers (NUMERIC: float spectra and multistart optimisation; each "sup" is a lower estimate of the true sup)
Spectrum at (π/2,π/2): T eigenvalue ratios 1, 0.848(×2), 0.558(×2), 0.4775(×4), 0.373(×8). 8-step s_k/s_0: 1, 0.315(×2), 0.0169(×2), …; tail s_30/s_0 = 3.5e-5.

Maximisers lie on the off-diagonal slice z_a = [[0,−e^{−iφ}],[e^{iφ},0]]; at the centre the worst point is φ = (0,π,0,π).

| static twist (π/2+a, π/2+b) | sup g (estimate) | CS-route Δ bound | vs 6.30 |
|---|---|---|---|
| (0, 0) | 0.880 | 5.50 | passes, 13% margin |
| (−.25,−.25), (+.25,+.25) | 0.914 | 6.20 | passes, 1.6% margin |
| (−.25, 0), (0,−.25), (0,+.25), (+.25,0) | 0.779 | 4.17 | passes |
| (−.25,+.25), (+.25,−.25) | 0.974 | **8.66** | **fails** |

Direct-kernel sampled Δ, using 120 slice points plus 60 ladder points (a sharper lower estimate than earlier): **2.880** at (π/2,π/2), up from 2.67–2.84; **2.874** at (π/2−.25, π/2+.25).
Non-static and steered sequences (`spec_j4..j8.json`) were not run: the route already fails statically.

## What a real certificate needs (status of each piece)
1. **Spectral completeness.** Feasible next. T conserves collective (Q_L, Q_R) charge: 145 blocks, the largest 1468. Assembling dense blocks
   (≈38k batched matvecs, ~10 CPU-min) plus verified Hermitian eigen-enclosures gives rigorous s_k, U_k and the tail.
2. **A sup over SU(2)^4 / U(1)².** The blocker. Sector triangle inequalities lose ≈13× and cannot even certify u_0 > 0. Interval branch-and-bound in 10 dimensions is out of budget.
   Needs either a 4-point method that keeps the sign structure, or a proof that the extremum lies on the off-diagonal slice (where it is 3-dimensional and cheap to certify).
3. **The s≤2 truncation.** NOT covered; it is an assumption. The cheap operator-norm tail loses a factor of ~285 (|K^{1/2}Φ|²) and the true ‖M‖ is about f(1)^4 ≈ 430, so no cheap rigorous tail exists.
4. **Model choices** (assumptions): collective steering only; the symmetrised product of compressed plaquette operators (it differs from the exact compression at the s = S edge).

## Resources
Box only. Every job ≤ 20 CPU-min and ≤ 1 GiB AS (peak RSS 453 MiB), OMP_NUM_THREADS=1, `python3 -P`, nice 19. Free RAM stayed ≥ 70% throughout; no pauses.
Total ≈ 75 CPU-min.
