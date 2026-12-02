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
Total about 253 CPU-min across all runs. Every job stayed ≤ 20 CPU-min (max 19.7) and ≤ 1 GiB AS (peak RSS 570 MiB).
The last job was paused by my own monitor during other bots' Lean builds and resumed manually; available RAM never went below about 29%.
All on the box: ≤ 1 GiB AS per job, 1 thread, nice 19, `python3 -P`, ≤ 20 CPU-min per run; up to 5 concurrent jobs. Pauses were logged when Lean was running or memory was low.
