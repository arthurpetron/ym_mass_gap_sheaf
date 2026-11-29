# Route G follow-up (2026-11-29): W1 decisive relaxation test and W3 local patch gaps

Follow-up to `audits/BACKCHAIN-CLAY-2026-11-29.md` (§5, §7, §9 briefs W1/W3), which is left unchanged. Labels are as there. Base 49f38682; `origin/main` is now 419a2ac2, so the Prover must **cherry-pick** this branch's commits. Machine-checked: nothing. No Lean. `docs/pdf_references` is untouched.

**Reminder.** Every Monte Carlo number below is an estimated **upper bound** on a spectral gap. For a reversible dynamics, ⟨v,P_t v⟩/⟨v,P_{t0} v⟩ ≤ e^{−γ(t−t0)} for every v. So small numbers can falsify HG; large numbers never prove it.

## 0. Answer first

**W1 verdict: INCONCLUSIVE / MARGINAL. Not a no-go, not a go.** HG at the certified γ = 0.137 is not falsified, but the SU(2) k0 channel sits on the threshold at L = 11 and 13.
- SU(2), k0 channel, two-exponential E1: 0.220±0.052 (L=9), 0.130±0.019 (L=11), 0.140±0.043 (L=13, 3.75x fewer samples). The variational upper bounds at the largest resolved t (these bound the true gap from above) are 0.253, 0.197 and 0.219, all above 0.137.
- SU(2), k1 channel (lowest Neumann mode, pooled over axes): E1 = 0.240±0.024, 0.190±0.024, 0.270±0.039. No downward trend.
- U(1) control: k0 E1 = 0.060±0.021 (L=9), 0.040±0.014 (L=11), clearly below 0.137 and falling. Its k1 channel is 0.050±0.021 at L=11. The U(1)/SU(2) split is therefore clear, as the go criterion required.
- The go criterion (SU(2) >= 0.137 with no downward trend in L) is NOT cleanly met: the L=9 to L=11 drop is 0.220 to 0.130 and L=13 does not recover it beyond errors. Estimators (B) and (C) at L=11 and 13 are statistically at 0.137, and a gap that stays at about 0.13-0.14 would make Theorem G's required rate (eta = 0.958, the weakest) zero-margin. The true gap is at most the variational bound (~0.2), so margin cannot be established from this data.
- W3 result: Knabe n=2 is falsified numerically, the plain 1/n threshold route needs n >~ 14 (not viable), the proved all-configuration 2-link bound is improved from r^2 = 3.7e-6 to r = 1.9e-3, and the adversarial worst case found is about 0.38 (not a collapse).

## 1. W1: heat-bath relaxation, SU(2) w = 0.779 vs U(1), open boundary

**Kernel** (`glauber_hb_open.py`). K_ℓ = 2 independence Metropolis–Hastings steps. The proposal is the *exact* heat bath of a Wilson surrogate exp(b_eff Σ_p Re tr(U S_p)/2), sampled with the Creutz sampler for SU(2) and von Mises for U(1), with b_eff = 1.8505 (SU(2)) and 1.1199 (U(1)). The MH correction makes K_ℓ exactly reversible for the true heat-kernel/Villain action, which is tabulated at 16385 points. Acceptance is 0.88 (SU(2)) and 0.91–0.94 (U(1)), so K_ℓ ≈ the exact heat bath. Dynamics and time unit are as in §5.6 of the main note: rate-1 random scan, t = mean K_ℓ applications per link.

**Operators.** 5 fields per plane:
- SU(2): χ_{1/2}/2, χ_1, χ_{3/2}, and the two 1×2 rectangles;
- U(1): cos θ_p, sin θ_p, cos 2θ_p, and cos/sin of the rectangle.

Two channels:
- k0: the plane-summed A1 combination, 5 ops;
- k1: the lowest Neumann mode cos(π(x_a+½)/(L−1)), with planes containing / not containing the axis a, 10 ops, and the correlation matrices **pooled over the 4 axes**.

**Estimators** (`hb_analyze.py`; delete-one jackknife over 20 blocks):
- (A) the variational bound −ln λ_max[C(0)^{−½}C(t)C(0)^{−½}]/t;
- (B) the GEVP-optimised operator v* (t0 = 0.5, t1 = 2), with ρ*(t), local effective rates E(t) = ln ρ*(t)/ρ*(t+1), and the late-window mean of E over t ∈ [4,8];
- (C) a two-exponential fit of ρ*(t) up to the last 3σ point, with a jackknifed E1.

The plain-slope "lost tail" problem is removed. The optimised operator keeps ρ* > 3σ to t = 10–12 for SU(2), against t ≈ 6 for the single-operator slopes before.

**Statistics.** Measurements every 0.5 time units. L = 9 and 11: 4000 units after 200 units of thermalisation (8000 samples), i.e. 10× the earlier open-bc runs. L = 13: **1500 units** after 100 (3000 samples), reduced for time, so its errors are larger.

| channel | L=9 | L=11 | L=13 (1500 units) |
|---|---|---|---|
| SU(2) k0, E1 (2-exp) | 0.220±0.052 | 0.130±0.019 | 0.140±0.043 |
| SU(2) k0, late-window E | 0.196±0.034 | 0.144±0.027 | 0.096±0.045 |
| SU(2) k0, variational bound at largest t | 0.253±0.031 | 0.197±0.014 | 0.219±0.024 |
| SU(2) k1, E1 | 0.240±0.024 | 0.190±0.024 | 0.270±0.039 |
| U(1) k0, E1 | 0.060±0.021 | 0.040±0.014 | not finished (job stopped) |
| U(1) k1, E1 | not recorded | 0.050±0.021 | not finished |

## 2. W3: local patch gaps

### 2.1 Two-link patch, all outside configurations

Recall (main note §5.5): for two links sharing a plaquette, the fibre gap of (I−E₁)+(I−E₂) is 1 − ρ_max(U₁,U₂ | η), with law ∝ a(U₁) b(U₂) f(U₁U₂). Here a and b are products of m₁, m₂ ≤ 5 heat-kernel factors with arbitrary outside staples.

**Improved rigorous bound (PROVED, U(1)-TRUE): gap ≥ r = f_min/f_max = 1.921·10⁻³ for every η** (previously r² = 3.69·10⁻⁶).
*Proof.* p(u₂|u₁) = b(u₂)f(u₁u₂)/∫b f ≥ r·b(u₂)/∫b =: r ν(u₂) with ν independent of u₁. So the Dobrushin coefficient satisfies δ(K) ≤ 1−r, and likewise δ(K*) ≤ 1−r, hence δ(KK*) ≤ (1−r)². KK* is self-adjoint and positive on L²(p₁). For bounded mean-zero φ, ⟨φ,(KK*)^n φ⟩ ≤ ‖φ‖₂ ‖(KK*)^nφ‖_∞ ≤ ‖φ‖₂ δ(KK*)^n osc φ. Taking n-th roots, the spectral measure of φ is supported in [0, δ(KK*)]. Bounded functions are dense, so ρ_max² = ‖KK*‖_{L²₀} ≤ (1−r)², and gap = 1 − ρ_max ≥ r. ∎

**Adversarial search (COMPUTED, heuristic; `patch2_adversarial.py`).** This was a hill-climb over the 10 outside staples (SU(2)^10) from 8 starts (structured and random) for each (m₁,m₂). Quadrature used 1500 Haar points per link with a randomised rank-160 factorisation. The 4 best configurations were re-verified with an independent importance-resampled quadrature (3000 points drawn ∝ a resp. b from a 2·10⁵ Haar pool) and a dense SVD.

| (m₁,m₂) | min gap found (search) | verified (dense, 2 independent draws) |
|---|---|---|
| (5,5) bulk | 0.3667 | **0.379, 0.390** |
| (2,5) | 0.408 | — |
| (5,0) | 0.430 | — |
| (3,3) | 0.421 | — |
| (2,2) | 0.453 | — |
| (1,1) | 0.482 | — |
| (0,0) flat | 0.5065 (quadrature) | exact 1 − w³ = 0.5273 |

The search quadrature is biased low by about 0.02 (the flat case reads 0.5065 against the exact 0.5273), which is conservative. **Worst case found: ≈ 0.38.** The minimisers are *not* singular. The outside staples are spread out, the conditional marginals stay broad (importance-sampling ESS 1.3–1.5·10⁵ of 2·10⁵), and nothing is bimodal or frozen. The extra outside plaquettes lower the gap smoothly, from 0.53 (none) to 0.38 (five per link). **So the feared adversarial-boundary collapse does not occur at the 2-link level.** The rigorous bound r is about 200× pessimistic. Closing that requires a sharper proof, e.g. a computer-assisted bound on the compact set SU(2)^10 (30 dimensions; plain Lipschitz grids are infeasible) or an analytic bound exploiting positive-definiteness of f (c_s > 0). OPEN.

### 2.2 A rigorous local-to-global criterion for the single-link generator (Lemma KN, PROVED; U(1)-TRUE)

Let Λ be any finite box with free boundary, H = Σ_{ℓ∈Λ} P_ℓ with P_ℓ = I − E_ℓ on L²(μ_Λ), and for n ≥ 2 and x ∈ ℤ⁴ let B_x be the links with both endpoints in x + [0,n−1]⁴. Let g_n be the infimum, over Λ and x with B_x∩Λ ≠ ∅, of the largest g with H_{B_x∩Λ}² ≥ g·H_{B_x∩Λ}. Equivalently, g_n is the ess-inf over outside configurations of the fibre gap of the (possibly truncated) block patch. **Then gap(H) ≥ (n g_n − 1)/(n − 1)** on L²₀(μ_Λ), and hence on its gauge-invariant part.

*Proof.* The ingredients:
- (i) If ℓ, ℓ′ share no plaquette, then U_ℓ and U_ℓ′ are conditionally independent given the rest. So E_ℓ and E_ℓ′ commute, and P_ℓP_ℓ′ + P_ℓ′P_ℓ = 2P_ℓP_ℓ′ ≥ 0.
- (ii) Count translates of the block in ℤ⁴ (not in Λ). This makes multiplicities boundary-independent:
  - every link lies in m₁ = (n−1)n³ blocks;
  - every pair sharing a plaquette spans a unit square and lies in m₂ = (n−1)²n² blocks;
  - every other distinct pair has bounding-box extents with Σe ≥ 3 or some e ≥ 2, so it lies in at most max((n−1)³n, (n−2)n³) < m₂ blocks.
- (iii) Write Q for the sum over neighbouring ordered pairs of P_ℓP_ℓ′ and R ≥ 0 for the non-neighbour part. Then H² = H + Q + R, and Σ_x H_{B_x}² = m₁H + m₂Q + Σ m(ℓ,ℓ′)·(non-neighbour terms).
- (iv) Using m(ℓ,ℓ′) ≤ m₂ and positivity: H² ≥ H + (Σ_x H_{B_x}² − m₁H)/m₂ ≥ H + (g_n − 1)(m₁/m₂)H = ((n g_n − 1)/(n−1)) H.
- (v) H ≥ 0 and H² ≥ cH give spec(H) ⊂ {0} ∪ [c, ∞). ∎

This is the D = 4 analogue of Knabe's argument, derived here from scratch. It does not rely on the unread literature. Consequences:
- positivity needs g_n > 1/n;
- **HG at γ = 0.137 needs g_n ≥ (1 + 0.137(n−1))/n**: 0.5685 (n=2), 0.4247 (n=3), 0.3528 (n=4), 0.2466 (n=8), → 0.137 + 0.863/n.

**Numerical test of the hypothesis at n = 2 (COMPUTED-MC, upper bounds; `patch_gap_mc.py`).** Fibre dynamics on the patch, with the outside frozen inside an open 6⁴ box. Basis: plaquette traces (spin ½, 1) plus link components (58 ops for the plaquette patch, 80 for the tesseract). Values are −ln λ_max(t)/t ± jackknife.

| patch | outside η | t = 0.5 | t = 1 | t = 2 | t = 4 |
|---|---|---|---|---|---|
| plaquette (4 links) | typical #1 / #2 | 0.633 / 0.675 | 0.622 / 0.653 | 0.562 / 0.601 | 0.489±0.031 / 0.504±0.042 |
| plaquette | Haar / centre-twist | 0.485 / 0.484 | 0.464 / 0.477 | 0.435 / 0.451 | 0.388±0.032 / 0.391±0.020 |
| tesseract (32 links, the n = 2 block) | typical #1 / #2 | **0.377±0.023 / 0.406±0.018** | 0.335 / 0.377 | 0.296 / 0.334 | 0.255±0.021 / 0.284±0.022 |
| tesseract | cold / Haar / twist | 0.634 / 0.341 / 0.421 | 0.600 / 0.318 / 0.403 | 0.553 / 0.274 / 0.368 | 0.387 / 0.215 / 0.301 (±0.02) |

Reading:
1. **Knabe at n = 2 is falsified, even at typical outside configurations.** The tesseract fibre gap is ≤ 0.38–0.41 already at t = 0.5, where noise bias is negligible. That is below the positivity threshold 0.5, let alone the 0.5685 needed for 0.137. The (A) bound at large t carries a downward noise bias, so the t = 4 entries are not used for this conclusion.
2. Patch gaps fall with patch size toward the global value (≈ 0.15–0.25 from W1). Under the 1/n threshold the criterion would need g_n ≥ 0.137 + 0.863/n with g_n ≈ 0.2, i.e. **n ≳ 14**, where the patch problem is as hard as the original. **The plain Knabe route (P25 with a 1/n threshold) is therefore not viable.**
3. Adversarial-looking outside classes (Haar, centre-twisted, cold) change patch gaps by factors ≤ 1.5, never catastrophically. All-configuration uniformity (H3) looks benign numerically. **The binding constraint is the local-to-global threshold, not boundary uniformity.**

### 2.3 What this does to the proof outline (route G, H2–H5)

- **H2 (local-to-global):** the 1/n Knabe lemma is now PROVED, but numerically useless at accessible n. It must be replaced by one of:
  - (a) an O(1/n²)-threshold criterion (Gosset–Mozgunov-type weighted patches; D-dimensional versions by Lemm–Mozgunov and Anshu exist for quantum frustration-free Hamiltonians — **not read; to read in full before use**). With threshold κ/n², n = 4 would need g_4 ≥ 0.137 + κ/16;
  - (b) the block-comparison route (H4/P32): γ_single ≥ (g_min/k)·γ_block, with k the block overlap multiplicity and γ_block from a static strong-spatial-mixing estimate at w = 0.779 (P8);
  - (c) running Theorem G directly with a block heat-bath dynamics (P32). Its local gap is 1 by construction, but the light-cone velocity is larger. Constants still to be recomputed.
- **H3 (bc uniformity):** downgraded from "main obstruction" to "needs proof of a numerically benign fact". 2-link worst case ≈ 0.38 found against the proved r = 1.9·10⁻³.
- **H5:** unchanged.

## 3. Compute

About 1.0 CPU-h per SU(2) L=11 run and 0.37 CPU-h for L=9; peak RSS 58-67 MiB per job; one heavy job at a time; the U(1) L=13 run was stopped unfinished. Box free RAM stayed above 2.9 GiB.
