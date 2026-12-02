# P2opp 8-step Birkhoff Δ: sharp bound and conditional certificate (2026-12-01, evening)

Follows `P2OPP-BIRKHOFF-PARTIAL-CERT-2026-12-01.md` (98e040f1), where the one-point CS route gave 8.66 at the anti-diagonal corners.
Code and results are in `computations/p2opp_birkhoff_sharp_2026_12_01/`. Model as before: P2opp ring, PW s≤2 per link, w = 0.779, symmetrised M.
Block B = K(MK)^7 (8 K, 7 M), so B = K^{1/2} T^7 K^{1/2} with T = K^{1/2} M K^{1/2}. Target: Δ(B) ≤ 6.30, i.e. τ ≤ 0.9178.
**Everything here is U(1)-true.** Charge sectors, Perron-plus-doublet structure and the Hilbert-metric lemmas contain nothing non-abelian.

## 0. Diagnosis: the "3× loss" came from the tail term, not from CS decoupling
The old route kept 30 singular modes and bounded the rest by (s_30/s_0)|K^{1/2}Φ(x)|²/|u_0(x)|².
|u_0(x)|² ranges over about 0.011…16, so wherever u_0 is small this tail term dominated, and the optimiser found exactly those points.
With **all** modes (dense charge blocks, cut 1e-7…1e-9, tail ≤ 3e-3 even at the u_0 minimum), the same one-point CS function gives
H = sup h ≈ 0.677 at the centre, so Δ ≤ 4 artanh(H) ≈ 3.29, not 8.66.

## 1. New machinery (exact in the model)
- `blocks.py`: T conserves collective (Q_L, Q_R). There are 145 blocks, the largest 1468. Each block is assembled densely from four 196×196 pair matrices.
  Agreement with the matrix-free operator is 1.5e-14, and assembly takes 14 s, against about 3 h for matvec assembly.
- `kern.py`: low-rank kernel per block (eigh for static sequences, SVD for non-static). It matches `kstep_birkhoff.kernel` to 5e-9.

## 2. Lemmas (proved; elementary)
**L1 (CS with a matrix majorant).** B is Hermitian with a positive kernel B(x,y) = Φ(x)ᵀ B Φ̄(y). Take any vector ũ_0 and s_0 > 0, and a PSD Q with −Q ≼ B − s_0 ũ_0ũ_0* ≼ Q.
Then |B(x,y)/(s_0 ũ_0(x) ũ_0(y)^*) − 1| ≤ √(h(x)h(y)), where h = Φ*QΦ/(s_0|ũ_0|²).
So Δ(B) ≤ 4 artanh(sup h), provided sup h < 1. The ũ_0 phases cancel in the cross-ratio, so ũ_0 need not be real.
Proof: [[Q,R],[R,Q]] ≽ 0, so CS holds in that semi-inner product. Each factor of the cross-ratio lies in the disc |z−1| ≤ e.
**L2 (κ-lemma: twist perturbation, exact untruncated model).** Changing the twist of step j from θ_j to θ'_j multiplies M_j pointwise by
f(Ub')/f(Ub) ∈ e^{±L|θ_j−θ'_j|_1}, with L = sup|f'/f|. All kernels are positive integrals, so B'/B ∈ e^{±κ} with κ = L Σ_j |θ_j−θ'_j|_1.
Hence Δ(B') ≤ Δ(B) + 4κ. This covers **non-static** (unsteered) sequences near a static centre.
**L3 (symmetries).** Three maps preserve h and Δ:
- (θ0,θ1) ↦ (θ1,θ0): links z ↦ z^{-1}, then collective conjugation by j.
- (θ0,θ1) ↦ (π−θ0, π−θ1): both b's pick up −1, which cancels in the twisted plaquette.
- ι: z_a ↦ −σ z_a σ^{-1} on every link, with σ = e^{iπσ3/2}. This is a collective U(1)² element times the centre.
Fix(ι) is exactly the off-diagonal slice {q0 = q1 = 0}. **By symmetric criticality, slice critical points of h are critical points on SU(2)^4.**
That fact is proved; that the maximum lies on the slice is not.

## 3. Results
### 3a. Rigorous pieces
- **L = sup|d log f/dα| ≤ 3.3028**, with f_min ≥ 0.00870 > 0 (`lip_f.py`, arb, 40000 cells; terms t ≤ 60 plus a tail bound). This is rigorous.
- **Spectral enclosures (C)** (`spec_verify.py`, `certify_point.py`) cover all 145 blocks at every grid centre.
  They bound ‖T − VΛV*‖ ≤ β ≤ 7.3e-10 (relative to λ0, about 2.7e-10), with orthogonality defect f ≤ 2.4e-10.
  At the centre, the eigenvalue ratios are 1, 0.8479713978(×2), 0.5580916(×2), 0.47748(×4), 0.37323(×3…), each ±5e-10.
  The operator bound needed for L1 is ‖T^7 − V_kept Λ^7 V_kept*‖/s_0 ≤ η_rel = 1.04e-7 (this includes the dropped modes).
  Status: rigorous under the standard floating-point error model (γ_n a-priori bounds). These bounds are not interval-verified.
  The assembly error of the T entries (CG coefficients, w^{t(t+2)}) is bounded a priori at 4e-14 relative per factor.
- **Slice certificates (B, second half):** On the slice, every PW function is a trig polynomial of degree ≤ 2 per link.
  With φ1 = 0, c·D − N is therefore a trig polynomial on T³ of degree ≤ 4 per variable (9³ coefficients, saved as `results/cert_*_Pcoeffs.npz`).
  Positivity is certified by a 128³ grid plus a second-order remainder bound, with adaptive refinement available but not needed so far.
  The result: **sup_slice h ≤ 0.69 at every certified centre.** That certificate is rigorous for the float-defined (Q, ũ_0), up to a rounding allowance of 4e-12·Σ|p_m|.
  The positivity also gives |ũ_0|² ≥ 0.0113 s_0 on the slice, so ũ_0 does not vanish there.

### 3b. Conditional on the slice conjecture (and on the s≤2 model)
**Slice conjecture (SC).** For every twist (static or non-static, unsteered) in the box, sup over SU(2)^4 of h is attained on the off-diagonal slice.
**Grid:** centres (π/2+a, π/2+b), with a, b ∈ {−0.24, −0.21, …, 0.24} and a ≤ b (the swap symmetry L3 covers the rest).
Each centre gives Δ(B_θc) ≤ 4 artanh(0.69) = **3.392** (L1 plus the certificates in 3a).
L2 with cell L1-radius 0.03 adds 4·7·3.3028·0.03 = 2.774, so every static twist in [π/2 ± 0.255]² has **Δ ≤ 6.166 < 6.30**.
L2 also covers every **non-static** unsteered sequence whose total deviation from some certified centre is Σ_j |θ_j − θ_c|_1 ≤ (6.30 − 3.392)/(4L) = **0.220**.
**Grid status: all 153/153 centres certified (0 failures).**
- Max slice h is 0.67665, at the centre.
- Min |ũ_0|²/s_0 on the slice is 0.01126.
- η_rel ≤ 1.04e-7 and β ≤ 7.3e-10.
- The doublet gap ratio λ1/λ0 lies in [0.8433, 0.8480].
- The weakest positivity margin (after the remainder term) is 5.0, in s_0-normalised units.

See `results/grid_summary.json`.
Caveat on mixing models: L2 is proved for the exact positive-kernel model, while the centre certificates are for the s≤2 model. The combination is only as good as the truncation (§4).

### 3c. Numerical only
- Static: the max of h is 0.6767 at the centre and decreases toward the box edges. The 2-point exact bound 2 log(max B̃/min B̃) is about 2.95.
  The sampled 4-point Δ is about 2.77. So the one-point CS route now loses only about 1.15×.
- Non-static, unsteered (spec_j4/j5/j6, SVD path):

  | sequence | H_U | H_V | CS bound on Δ | sampled Δ |
  |---|---|---|---|---|
  | alternating corners ++/−− | 0.682 | 0.682 | 3.33 | 2.87 |
  | alternating corners +−/−+ | 0.660 | 0.660 | 3.17 | 2.74 |
  | random in box | 0.673 | 0.674 | 3.27 | 2.82 |

  In every case the maximisers are on the slice (distance < 1e-4).
- Steered (spec_j8: centre plus Rx/Lx steering), svds with 40 modes: H ≈ 0.6716, tail at the argmax 2e-4, CS bound **3.26**.
  The maximiser is off the standard slice (distance 0.3–0.5). That is expected: the end rotations move the slice.
  Not covered by L2, and SC is not formulated for this case.
- **SC evidence** (`slice_conj.py`): from 150 uniformly random starts, centre: 150/150 local maxima reach the slice max 0.6766508;
  corner (−.25, +.25): 146/150, with the rest lower. Every off-slice local max is ≤ the slice max.
  The transverse second variation along 40 random normal directions is negative but small: (h − H)/t² ≈ −0.018 for t ∈ [1e-3, 0.3].
  Random 3000-point maxima are always 0.02–0.03 below the slice max.
  More corners, 60 random starts each: (−.24,+.24) gave 59/60 reaching the slice max 0.672375, with no off-slice max above it.
  (+.24,+.24) gave 58/60 reaching 0.662524, with no off-slice local max at all. The transverse curvature is about −0.018 at both.

## 4. Strategy note (D): the s≤2 truncation tail
- The truncated model is not a pointwise-faithful approximation at w = 0.779. Per link, the s ≥ 3 part of |K^{1/2}Φ|² is 0.446/4.558 = 9.8% (34% over 4 links).
 
- But B starts and ends with a **full** K. The s ≥ 3 share of |KΦ|² per link is only 0.0091/2.068 = 0.44% (1.7% over 4 links); the amplitude is about 6.6% per link.
- What is needed: a two-sided pointwise bound |B_true/B_S − 1| ≤ ε_T. Then Δ_true ≤ Δ_S + 2 log((1+ε_T)/(1−ε_T)).
  At a static centre (3.39 vs 6.30) this tolerates **ε_T ≤ tanh(2.9/4) ≈ 0.62**. With the 0.03 cells (6.17) it tolerates only ε_T ≤ 0.032.
  Trade cell size against tail.
- How to get ε_T: write B_true = B_S + E_out + E_in.
  E_out comes from the end K's acting on s > S: relative size ≲ (per-link amplitude 0.066)·|KΦ|/|ũ_0| at the worst ũ_0, i.e. O(1) at S = 2. **S = 2 cannot be made rigorous;**
  at S = 4 the end-mode weight per link is 36 w^{70} ≈ 1e-6, which is negligible.
  E_in is the compression error of the internal M's: each internal high mode passes through two K's, w^{30} = 5.6e-4 per crossing.
  Feasible plan: S = 4 (d = 55, 9.15M states; charge blocks of about 30–60k, so matrix-free Lanczos per block) to get B_S4 on the slice.
  Then bound S ≥ 5 analytically by the K-weights. About 1–2 CPU-h; not attempted today.
- **S = 3 check (done, `trunc_check.py`, NUMERIC).** At the centre I compared kernels on 6 points: the h argmax, the B̃ argmin pair, 2 collective partners and 1 random point.
  The entries satisfy max |B_3/B_2 − 1| = 0.27 (median 0.14).
  The sampled 4-point Δ on this set goes from 2.95 (S = 2) to **3.23 (S = 3)**, a +10% shift.
  **The s≤2 model is not converged pointwise.** Δ moves by about 10% from S = 2 to S = 3, though it stays far below 6.30.
  The cell budget (6.17 vs 6.30) is therefore **not** robust to truncation. The static-centre margin probably survives: the S = 3 CS bound was not computed, but a similar +10% shift would give about 3.7, still well under 6.30.
  The next step must be the S = 3 and S = 4 CS bound, not just sampled Δ.

## 5. Lean-kernel candidates (report only, not handed to bots)
1. The L bound for f: a 1-D polynomial ratio bound with rational w. Clean finite arithmetic.
2. Positivity of each 9³-coefficient trig polynomial on T³ (grid plus remainder). The coefficients are explicit, but tying them to the operator needs the spectral chain.
3. L1 and L2 are abstract lemmas (Hilbert metric / positive kernels), Mathlib-free provable.

## 6. Resources
Phase 1 total about 253 CPU-min across all runs. Every job stayed ≤ 20 CPU-min (max 19.7) and ≤ 1 GiB AS (peak RSS 570 MiB).
The last job was paused by my own monitor during other bots' Lean builds and resumed manually; available RAM never went below about 29%.
All on the box: ≤ 1 GiB AS per job, 1 thread, nice 19, `python3 -P`, ≤ 20 CPU-min per run; up to 5 concurrent jobs. Pauses were logged when Lean was running or memory was low.

## 7. Phase 2 (17:15–19:00 PT)
### 7.1 Truncation robustness: s≤3 full-mode CS (`sgen.py`/`s3.py`, NUMERIC)
Method: charge blocks (313 blocks, the largest 17124) with a sparse restriction of the four 2-link factors. eigsh runs per block until |λ| < cut^{1/7} λ0, so every mode with |s_k| ≥ 1e-7 s0 is kept (141 modes), plus the tail term.

| twist | S | doublet ratio λ1/λ0 | H = sup h | Δ_CS = 4 artanh H | argmax on slice? |
|---|---|---|---|---|---|
| centre | 2 | 0.8480 | 0.6767 | 3.29 | yes |
| centre | 3 | 0.8550 | 0.7387 | **3.79** | yes (dist 0) |
| (−.25,+.25) | 2 | 0.8464 | 0.6720 | 3.26 | yes |
| (−.25,+.25) | 3 | 0.8530 | 0.7308 | **3.72** | yes (1e-6) |

- Going from S = 2 to S = 3 raises Δ_CS by about 0.5 (+15%). It stays far below 6.30, and the slice is still where the maximum sits.
- The sampled 4-point Δ moves by +10% (§4).
- **s≤4 is not feasible within 1 GiB.** The largest block is 124k states, and the sparse factors alone exceed 1 GiB. RSS reached 700 MiB before the block stage.
- **Rigorous per-link mode weights** (`tail_weights.py`, arb). Share of s > S:

  | weight | S = 2 | S = 3 | S = 4 |
  |---|---|---|---|
  | K^{1/2}-weighted, per link | 9.79% | 1.50% | 0.133% |
  | end-K weighted, per link | 0.439% | 7.56e-5 | 4.46e-7 |
  | end-K weighted, 4 links | 1.74% | 3.0e-4 | 1.8e-6 |
  | end-K amplitude, per link | 6.6% | 0.87% | 0.067% |

- Heuristic extrapolation, not a bound. If the S2→S3 shift (+0.50) scales with the end-K amplitude ratio (about 7.6), the further shift is about 0.07.
  If it scales with the K^{1/2} amplitude ratio (about 2.6) and continues geometrically, it is about 0.3. So Δ_CS(S = ∞) ≈ 3.9–4.1 at the centre.
- **Cell size re-estimated via L2 at S = 3.**
  - If the centre is certified at c = 0.75 (Δ_c = 3.89, above the S = 3 value H = 0.739): the total L1 budget is (6.30 − 3.89)/(4·3.3028) = 0.182, so a static cell L1-radius of 0.026.
    That is spacing 0.026, about 400 centres (about 200 using the swap symmetry, about 100 also using (θ0,θ1) → (π−θ0, π−θ1)).
  - With a converged Δ_c ≈ 4.2 (c ≈ 0.78): the budget is 0.159, a radius of 0.023.

### 7.2 Slice conjecture: second-order structure (`hess.py`, NUMERIC)
- Proved: ι acts as α → −α (α is the {1,i}-component of every link), so h is even in the transverse coordinates. The slice is a critical manifold (L3).
- Transverse Hessian at the slice maximiser (centre, S = 2): all 8 eigenvalues are negative, −0.076 (×4) and −0.033 (×4). So the slice maximiser is a non-degenerate transverse maximum (numerically).
- Along the top and bottom transverse eigen-directions, h decreases **monotonically along the whole normal geodesic** (t = 0…π/2): 0.6766 → 0.612 and 0.6766 → 0.567.
- **But the slice is not transversally maximal everywhere.** At low-h slice points (h0 ≈ 0.19) the top transverse eigenvalue is +0.44.
  So a "slice is a ridge" argument cannot prove SC. Any proof must use the level structure: only the region near the top level set matters.
- A **certified** local result (strict local max with an explicit basin radius) was **not** achieved. It needs certified third-order bounds on the transverse expansion.
  The quadratic part, H_T(φ), has trig-polynomial entries on the slice. Its negativity near the maximiser is certifiable like §3a; a basin radius needs a quartic remainder bound in the 8 transverse variables. This is next work.

### 7.3 Steered j8: the maximiser lies on a rotated slice (`j8_shape.py`)
- The argmax of h_U and h_V (svds with 40 modes) has q1, q2 ≈ 0 (≤ 2e-4) on every link, i.e. z_a ∈ span{1,k} = U(1)_k.
  The link angles are ψ ≈ (2.111, 2.046, 2.047, 2.111) for U and (1.816, 1.881, 1.881, 1.816) for V.
- **Algebra (exact; numerical check 2e-16):** U(1)_k = g·(slice)·h with g = r j^{-1}, h = r^{-1}, r = e^{jπ/4}. So the steered maximiser is on a collective (left g, right h) image of the off-diagonal slice.
  This is consistent with SC holding in the steered frame. The identification of (g, h) with the cumulative steering rotations is not checked.
- H ≈ 0.6716, so Δ_CS ≈ 3.26, close to the unsteered centre.

## 8. Phase 3: making the slice a certified local maximum (s≤2)
Files: `moments.py` (arb), `tube.py`.
### 8.1 Rigorous derivative bounds along transverse rays (proved; arb numbers)
- Every x with all |α_a| < 1 can be written x = at(s, v): s is on the slice, |v_a| = arcsin|α_a|, and the transverse distance is t = |v|₂. Each link moves along a great circle, i.e. a right translation.
- On the spin-s_a part of K^{1/2}Φ, the frequencies are ≤ w_a s_a, and Σ w_a s_a ≤ |s|₂.
- Write g(t) = P_c(x(t)) = ⟨ψ_t, A'ψ_t⟩ with ψ = K^{1/2}Φ and ‖A'‖ ≤ c s₀. Then |g^{(n)}| ≤ c s₀ M_n, where M_n = Σ_j C(n,j) m_j m_{n−j}.
- The moments m_j = (Σ_{(s_a)} |s|₂^{2j} Π_a (s_a+1)² w^{s_a(s_a+2)})^{1/2} are 16.90, 43.39, 123.5, 375.7, 1199.4. Hence M₂ = 7942, M₃ = 44864, M₄ = 2.63e5.
- By L3 (ι: α → −α), g is **even**, so g'(0) = 0.
### 8.2 Certified tube (RIGOROUS, same status as the slice certificates)
- g(t) ≥ g(0) − c s₀ M₂ t²/2, and g(0) ≥ min_lower from the slice certificate.
- So at every one of the 153 static centres, **h ≤ 0.69 on the whole tube of transverse radius r = 1.53e-3** around the slice (the worst centre is (−.24,−.24), where min_lower/s₀ = 6.4e-3).
- This is a uniform tube result. It is not yet the requested "strict local max with Hessian".
### 8.3 Strict local max: (a) and (b) NOT certified; obstruction quantified
- The moment bounds are crude by about 10³. The actual |P''| on the slice is about 7 s₀ (numerical Hessian ≤ 0.44, D ≤ 16 s₀), against the crude c s₀ M₂ = 5480 s₀.
- Certifying the Hessian region (a) needs the Hessian's φ-variation. The crude bound c s₀ M₃ ≈ 3.1e4 s₀ forces a slice grid spacing of about 3e-4 (≈ 1e13 points). Infeasible.
- A cubic-remainder basin around the maximiser would have radius 3·D·|λ_h|/(H M₃) ≈ 5e-5. That uses the numerical λ_h = 0.033, so it is not certified.
- **What would work:** exact transverse Taylor coefficients as trig polynomials on the slice, as in the slice certificate.
  At α = 0, PW functions are quadratic polynomials in the quaternion entries, so the first- and second-order transverse jets are exact via polarisation. That is about 45 einsums per mode, i.e. 8×8 Hessian entries that are trig polynomials of degree ≤ 4. Their coefficient sums replace M₂ and M₃.
  The 4th-order remainder needs the same treatment, with up to 16 transverse powers per term.
  Expected gain: roughly 10²–10³ in the constants, giving a tube radius of about 0.03–0.05. That is still a thin tube.
### 8.4 (c) Off-tube region by branch-and-bound: cost estimate (not run)
- The crude Lipschitz constant for the Δ ≤ 6.30 target (c = 0.9178) is 0.9178·M₁ s₀ = 1346 s₀. The available margin is D(0.9178 − h) ≈ 0.011 s₀ × 0.24 ≈ 2.7e-3 s₀.
  So cells of radius about 2e-6 are needed. Even with a 10³ better (coefficient-sum) constant, cells are about 2e-3, and covering the 10-dimensional quotient SU(2)⁴/U(1)² (volume ≈ 3.8e3) needs about 10²⁷ cells.
- **Infeasible.** A global statement needs a structural argument, not branch-and-bound.
  Candidate routes:
  - Write P_c as an even polynomial in the transverse variables α (degree ≤ 16) with slice-dependent coefficients, and prove it is nonnegative by an SOS / matrix-positivity certificate in the α-variables per slice point. That is a 3-parameter family of fixed-size SDPs.
  - Use a majorisation in |α_a| that exploits the collective α-phase U(1).

### §8.5 Second-order jet tube (tube2.py), 2026-12-01 ~17:55 PT  [U(1): rigorous*, s≤2]
Setup: g = c·D − N with c = 0.69. Along each transverse unit geodesic, g is even (ι-symmetry), so
g(t) ≥ g0(φ) + ½λ_min(Hess_⊥ g(φ)) t² − c·s₀·M₄ t⁴/24, with M₄ = 2.625e5.
- g0 is a trig polynomial of degree ≤4 per variable, recovered exactly from a 9³ sample (interpolation check 2e-14). It is lower-bounded on a G³ grid by a second-order Taylor bound (gradient at the node + M2g).
- Hess_⊥ g comes from a central FD of step 1e-4 on the 9³ grid, with FD error ≤ 3.1e-4 from the moment bounds. It is interpolated, and its error is bounded by Herr.
- Result (r_cert = largest r with g(t) ≥ 0 for all |t| ≤ r):

| centre (a,b) | G | g0_min | g0_lo_min | λ_min Hess g | Herr | r_cert |
|---|---|---|---|---|---|---|
| (0,0) | 48 | 0.00774 | 0.00211 | −0.130 | 0.497 | **0.0226** |
| (−.25,.25) mp | 48 | 0.00791 | 0.00109 | −0.148 | 0.468 | **0.0191** |
| (−.24,−.24) worst | 48 | 0.00787 | −0.0023 | −0.512 | 0.445 | 0 |
| (−.24,−.24) worst | 80 | 0.00787 | 0.00422 | −0.512 | 0.280 | **0.0272** |

Meaning: h ≤ 0.69 on the transverse tube of radius ~0.02 around the slice. That is 12–18× the §8 radius of 1.53e-3, and it holds at the centre, mp and the worst corner. The radius is set almost entirely by g0_lo vs the M₄ term, because ½λ r² is negligible at r ~ 0.02.
*Rigorous modulo the float-error model, as in §4. The 153-centre sweep at G=80 has NOT been run (about 2 CPU-min per centre). It is a straightforward extension.

NOT achieved: (a) a certified negative-definite transverse Hessian of h near the top level. At the g0-argmin the min eigenvalue of Hess g is only +0.0017 to +0.0020, far below Herr (0.28–0.5). (b) is therefore also not achieved, so "strict local max with basin" stays uncertified. Proving it needs Herr < 1e-3, i.e. an analytic Hessian with coefficient bounds plus G ≳ 10³ near the argmin (a local refinement only), or an interval Newton step around the slice argmax. (c) The global B&B is still infeasible (~1e27 cells; §8.4). Cutting out the r = 0.02 tube removes only a negligible fraction of the volume, so the cost is essentially unchanged (not re-estimated in detail).

## §9 Phase 4 (2026-12-01, 18:00–19:15 PT)

### §9.1 Certified strict local max at the slice argmax: exact-DFT jet (lmax.py)  [U(1): rigorous*, s≤2, numerical model h_num]
- **Chart.** x = at(x̂, ξ), with ξ ∈ ⊕_l T_{x̂_l}S³ (12 dims). Along a ray t ↦ at(x̂, t w), each link moves on a great circle at speed |w_l|, so q = (c − h)·u2 is a trig polynomial in t with frequencies ≤ 2Σ s_l|w_l| (s_l ≤ 2).
- **Exact derivatives.** The gradient and all 78 Hessian entries come from exact DFT samples: 9 points for one link, and 17 points at speed 1/√2 for two links. There is no finite-difference error, only rounding (allowance 1e-9 per entry).
- **Gauge.** There is one null direction, the U(1) gauge orbit. q varies by ≤2e-15 along it, so it is removed and we work on the 11-dim transversal.
- **Remainder.** Along unit rays, |q'''| ≤ 0.69·M3 with M3 = 44864 (moments.py; valid for products of link geodesics with Σw² = 1).
- **Newton.** After Newton refinement, |∇q| ≈ 1e-12.
- **Bound.** For every unit ray w ⊥ gauge: q(t) ≥ q(0) − |∇|t + λt²/2 − 0.69·M3·t³/6. It is positive for ρ < t ≤ r_basin.

| centre | h_max (slice argmax) | λ_min Hess q (11-dim) | Hess h eigenvalues (max) | ρ | r_basin | r_conv = λ/(cM3) |
|---|---|---|---|---|---|---|
| (0,0) | 0.676651 | 0.1070 | −0.00676 | 2.6e-7 | **1.04e-5** | 3.5e-6 |
| mp (−.25,.25) | 0.672000 | 0.0819 | −0.00480 | 1.3e-8 | **7.9e-6** | 2.6e-6 |
| worst (−.24,−.24) | 0.662524 | 0.0648 | −0.00366 | 4.4e-7 | **6.3e-6** | 2.1e-6 |
| pp (.24,.24) | 0.662524 | 0.0648 | −0.00366 | 6.9e-7 | **6.2e-6** | 2.1e-6 |

(pp equals worst, as the (θ→π−θ) symmetry requires; this is a consistency check.)

ρ is set by the rounding-level |q(0)| ≈ 1e-15; for |ξ| < ρ we only have h ≤ h_max + O(1e-15).

**Statement.** On the 11-dim gauge transversal, x̂ is a strict local maximum of h_num: h_num(x) < h_num(x̂) for ρ ≤ |ξ| ≤ r_basin. Every ray is strictly concave for h, i.e. q is strictly convex, for |ξ| ≤ r_conv. Basin radius at the centre is 1.0e-5 (worst corner 6.2e-6).
The slice Hessian of h has eigenvalues down to −0.0037 at the worst corner and −0.0068 at the centre; the transverse block is −0.033 / −0.077 as before.

*Caveats:*
- "rigorous*" means modulo the float spectral data, i.e. this is a statement about the computed s≤2 operator.
- Transferring it to the exact s≤2 operator with spectral slack η is not done. η·M1 ≈ 7e-6 perturbs the gradient, so the critical point could move by up to ≈ 2·7e-6/λ ≈ 1.4e-4 > r_conv. That transfer needs a better third-derivative constant than the moment bound M3, or a tighter η.
- The radius is limited by M3 (moment bound ≈ 4.5e4); along these rays the true q''' is surely O(1–10).

**Lean-suitable.** Given the float matrices, the certificate is finite arithmetic: 12 + 66 DFTs of degree ≤8, an 11×11 eigenvalue lower bound (LDLᵀ of Hess − λ'I) and a cubic inequality.

### §9.2 G=80 tube sweep (tube3.py), completed 2026-12-01 18:58 PT  [U(1): rigorous*, s≤2]
All 153 centres certified; none failed. r ∈ [0.02653, 0.02889], minimum at (−0.24,−0.24); g0_lo_min = 0.00422. Thus h ≤ 0.69 on the transverse tube of radius 0.0265 around the slice at every centre of the a≤b grid on [−0.24,0.24]² (step 0.03).
