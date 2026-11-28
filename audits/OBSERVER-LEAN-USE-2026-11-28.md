# Are the five observer/scale-time ideas in Lean as *useful* proofs? Status, candidates, sheaf angle (2026-11-28)

**Label: audit + exact-rational box checks + one UNCHECKED Lean draft. NOT gap evidence. Docs/draft only; nothing pushed.**
Base: origin/main **172c7367**. Branch `obs-lean-use-2026-11-28` (local). Question: darthur t347u/t348u.
Checks: `/workspace/obs_checks/` (box-only: `check1_weights.py`, `check2_lemmas.py`, `check3_vortex.py`, `check4_h2.py`,
`check4b_h2.py`); NG-BE re-run from `/workspace/novel_paths/yb14/be_nogo_cert.py`. All `python3 -P`, `prlimit --as=1GiB`,
`OMP_NUM_THREADS=1`; every job < 2 s CPU, peak RSS < 60 MiB.

## 0. Verdict
1. **Mostly no.** Of the five ideas, only (3) log-convexity is in Lean *and* load-bearing (positive direction: decay ⇒ ratio bound,
   used for prefactor removal in Step 0). (1) conditioning has combinatorial scaffolding that is **unused and, as stated, the wrong shape**.
   (2) is docs-only for volumes (Cauchy-with-modulus exists only for Fourier cutoffs). (4) is docs-only. (5) is docs-only and should stay so.
2. **Real finding (exact arithmetic):** `DobrushinNeumann` (symmetric weights `ρ ^ (d i j) ≥ 1`) **cannot express** the one-sided time
   weights `e^{m(t_j−t_i)}` used by Step 1's certificate and by TB-DOB/SLICE-AMP at step 2. Step 1: repo certificate
   `(12+cE+cEi)κ = 0.9383 < 1`, symmetric form `(12+2cE)κ = 1.0913 > 1`. Step 2: `κ(R+1/R) = 1` exactly at `κ = 216/793, R = 27/8`;
   symmetric `2κR = 1458/793 = 1.84 > 1`; the symmetric form only reaches `R⁴ ≥ 128` for `κ ≤ 1/(2R) ≈ 0.1486`, a factor 1.83 below
   the budget 0.2724. So the sentences in `SLICE-AMP-DESIGN` §1.4 ("`DobrushinNeumann.cpow_resolvent` … would give `fineAtT W 2 (1/128)`") and
   `work_plan.md` YB-14 ("`DOB-NEU` … combinatorial half of `hDob_OPEN`/`hDobW1_OPEN`") **overclaim for the one-sided steps**.
   Fix = cocycle-weighted Neumann bound **DOB-COB** (drafted, UNCHECKED, `lean/YMGap/Continuum/DobrushinCocycle.lean`). It is the
   multiplicative Čech-1-coboundary (gauge) form of the same bound: sheaf language here gives an actual, finite, exact lemma.
3. **Honest limit:** DOB-COB is combinatorial scaffolding (V1 "shape fix", U(1)-true). It does not touch SLICE-AMP, Föllmer/W₁, `hDobW1_OPEN`,
   `hfine_T2_half_OPEN`, `hfine_T3_6068_OPEN`, or step 4. Nothing here is non-abelian evidence.

## A. Status of the five ideas (file:line on origin/main 172c7367)
Legend: (a) in Lean and load-bearing, (b) in Lean, unused or V0, (c) docs-only, (d) not present.

| # | idea | status | Lean evidence | consumers | flag |
|---|---|---|---|---|---|
| 1 | inside observer = conditioning on a finite slab → finite constructive certificates (TB-DOB) | **(b)** scaffolding + conditional no-go; method itself **(c)** | `DobrushinNeumann.cpow_weighted` :265, `tpow_weighted` :314, `cpow_resolvent` :322 (symmetric `ρ^d`); `SmallBlockNoGo.AlignedW1LowerOPEN` :1508, `twelve_kappa_gt_one` :1514, `sixteen_kappa_gt_one` :1520, `saw_path_sum_misses_budget` :1526 (all conditional on `AlignedW1LowerOPEN κ`); slab carriers `completedTime`/`VacuumComplement`, `CentredPowerDecayVC` (Step0:107) ∀ width | `DobrushinNeumann`: **none** (only `YMGap.lean` import). `SmallBlockNoGo`: none. `CentredPowerDecayVC` → `evenDecay_of_centredPowerDecayVC` (Step0:449) → `fineAt_step0_all_widths` (Step0:477), `fineAt_step1_all_widths` (Step1:63), both taking `hDob_OPEN`/`hDobW1_OPEN` as hypotheses | **shape mismatch for one-sided steps (see §0.2)**; TB-DOB is a design, no Lean |
| 2 | infinite-volume limit = Cauchy with explicit rate, not compactness (GRID-SUP, DOB-CAUCHY) | **(d)** for volume limits and for GRID-SUP; Cauchy-with-modulus **(a)** only for *Fourier cutoff K* | `BF4ExactSlabAllExtentActionLimit.heatProductHaarCauchy` :65, `fullActionLimit` :98; `BF4ExactSlabAllExtentAnchoredCutoffLimit.exactCutoffPairingLimit` :84; generic `CRealComplete*.lean` | feed the all-nome completion (`completedInner`), i.e. the Hilbert-space carrier, not an infinite-volume limit; `…ReflectionPositivity` explicitly disclaims "compatibility between slabs, larger-slab limit" | the strong-tier chain already avoids limits by quantifying `∀ W` (`fineAtT W n f`, Robust3CrossStrongTier:216, hypotheses :252–259). So DOB-CAUCHY is **not on the critical path** of any open box |
| 3 | log-convex correlators ⇒ finite data only upper-bound the gap; gap = rational floor | positive direction **(a)**; honesty direction = contrapositive, **(b)/V0**; trace/PW form **(b)** | `completedInner_cauchySchwarz` BF4WilsonAllNomeCompletedLogConvexity:101; `response_log_convex` :107; `response_square_le_zero_mul_four` :116; `SU2LogConvexGapInfinite.gap_infinite` :104 (decay ⇒ `G 1 ≤ q G 0`); `CRealLogConvexRatioMono.ratio_mono` :96; `FiniteTransferTrace.trace_cs` :238, `trace_holder4` :278 | `response_square_le_zero_mul_four` used at Step0DobrushinUniform:248, :362 (prefactor removal); `completedInner_cauchySchwarz` at RGTwoStepRecovery:65 and Robust3Width2Electric:67. **`gap_infinite`, `ratio_mono` (imported at Step0:16), `trace_cs`: no consumer** | OBSERVER-TIME C3 "PW-CONVEX candidate Lean" is the contrapositive of `gap_infinite` (a finite ratio `G(k+1) > q G(k)` refutes any envelope `C q^n`): **do not port** (V0). The floor *is* stated: `floor_T_pos` (Robust3CrossStrongTier:203) |
| 4 | centre-vortex sheets destroy uniform BE curvature; SO(3)×Z₂ split | **(c)** docs-only. Algebraic precursors only | `QuaternionSignQuotientRepresentedHaar.Even` :36 (invariance under the two central signs; `EvenRepresented` algebra with Haar `integration` :59): algebraic SO(3)-function algebra, no measure/curvature. No Ricci/Γ₂/BE for the slab anywhere in `lean/` | none | no-go NG-BE and all numbers are paper/python (`SCOPE-SLAB-CURVATURE`); exact certificate re-run OK (§D) |
| 5 | modular (thermal) time vacuous for the gap | **(c)** docs-only; correct to leave | Euclidean time is the Lean notion: `completedInner_time_sum` BF4ExactSlabFixedSpatialCompletedTimeForm:58, `…_time_balance` :69, `completedInner_even_diagonal` :101 | — | nothing to do |

Other repo structure the user asked about (grep of `lean/YMGap`):
- `Sheaf/{Site,BoundWitness,Summability,Gluing,PolymerDomination,SU2KP}.lean`: the small-field / large-field / buffer *bound-witness* presheaf
  (`domGlue` = pointwise sup; `flabby` is trivial via the constant-⊤ section, BoundWitness:141). Consumers: `RG/InductiveState`, `RG/BlockSpin`,
  `Categorical/RGCategory`, KP bookkeeping (`ClusterCount`, `BddLatticeAnimal`). **Not imported by the strong-tier chain** (`Robust3CrossStrongTier`,
  `Step0/1DobrushinUniform`, `Steps25Open`). Its inputs are weak-coupling pilots (g = 0.30, 0.50).
- `Categorical/ScaleSheaf.lean` + `Continuum/AFScaleCocycle.lean`: a genuine Čech 1-cocycle on the thin scale nerve (`Lambda_split`,
  `af_BetaNonzero`), used by `Nontriviality`. It encodes the *running* of the coupling, not any correlation estimate. The
  `…NaturalTransformation.lean` files state themselves "not a sheaf-gluing theorem".
- `Continuum/FiniteChessboard.chessboard_pow` :184 (abstract RP chessboard, Cauchy–Schwarz doubling): no consumer.
- RP at finite slab: `BF4ExactSlabAllExtentReflectionPositivity.exact_quadratic_nonnegative` :112, `…AllCutoffReflectionPositivity` :84.
**Bottom line on sheaves:** today no sheaf/gluing condition for *correlation estimates* is load-bearing anywhere. The sheaf layer is bookkeeping.

## B. Candidates, ranked (V2 finite check first → V1 bound moves → V3 no-gos; no V0)
Signatures in repo style. "Moves" = which open input it reshapes; none discharges an OPEN input.

| rank | id | statement (Lean shape) | needs | est. size | moves | U(1) | method class |
|---|---|---|---|---|---|---|---|
| **1** | **DOB-COB** (drafted) | `cpow_cocycle (n) (C) (W : Nat → Nat → Q') (α) (hC) (hW0 : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, W i i ≤ 1) (hsub : ∀ i j l, W i j ≤ W i l * W l j) (hα) (hrow : ∀ i<n, finSum (fun l => C i l * W i l) n ≤ α) {i j} (hi) (hj) : ∀ k, cpow n C k i j * W i j ≤ α ^ k`; `cpow_cocycle_resolvent` (α<1 ⇒ `≤ 1/(1−α)`); gauge form `cpow_gauge` with `W i j = g i * h j`, `g i * h i ≃ 1` | `DobrushinNeumann` only (`cpow`, `cpow_nonneg`, `finSum_le`, `geom_le`); proof = copy of `cpow_weighted` with `ρ^{d i j} ≤ ρ^{d i l}ρ^{d l j}` replaced by `hsub` | ~110 lines core + ~60 gauge/arith (file 228 lines incl. docs) | **shape of the combinatorial half of `hDobW1_OPEN` (Step 1) and of `hfine_T2_half_OPEN`/`hfine_T3_6068_OPEN` (TB-DOB)**; `DobrushinNeumann.cpow_weighted` becomes the special case | U(1)-true | V1 (shape fix) + V2 (arith) |
| 1b | arithmetic certificates (in the same file) | `tbdob_cocycle_row : (kapT2*rT2 + kapT2*rInvT2).eqv 1` (216/793, 27/8, 8/27); `tbdob_symmetric_row_fails : 1 < kapT2*rT2 + kapT2*rT2`; `tbdob_rate : 128 ≤ rT2^4`; `step1_onesided_lt_one`, `step1_symmetric_fails` | `decide` | ~25 lines | documents the §0.2 gap in machine-checked form (V3 on the symmetric form) | U(1)-true | V2/V3 |
| **2** | **TBDOB-CHAIN** (not drafted) | time chain of `n` slices, `C i j = κ` if `|i−j| = 1`; `g i = rInv^i`, `h j = r^j`, `(r*rInv) ≃ 1`, `κ*(r+rInv) < 1` ⇒ `(Σ_{k<K} C^k)_{0,m} * r^m ≤ 1/(1−κ(r+rInv))` | DOB-COB + `pow_mul`-type eqv lemmas for `(r*rInv)^i ≃ 1` | ~100 lines | step 2/3: once SLICE-AMP(κ) and Föllmer are supplied, gives the per-tick decay `r^{-1}` with `r = 27/8`, i.e. `R⁴ ≥ 128` ⇒ `fineAtT W 2 (1/128)`; step 3 budget `κ ≤ 120/289` with `R = 15/8` (`R⁴ = 12.36 ≥ 12`) | U(1)-true | V1 |
| 3 | **NEU-EXIT** (gluing defect between box and bigger box; volume modulus) | for `C_Λ` = `C` masked to `Λ`, `D = min_{b∉Λ} d(x,b)`: `ρ^D * Σ_y (C^k − C_Λ^k)_{xy} ≤ k α^k` (paths leaving Λ), hence `ρ^D Σ_k Σ_y (…) ≤ α/(1−α)²` | `cpow_weighted`/DOB-COB, first-exit decomposition | ~200 lines | none of the five open boxes. It is the finite-matrix core of DOB-CAUCHY (infinite-volume limit with rate `ρ^{-D}`); only needed once Föllmer/measure layer exists | U(1)-true | V1 for a non-critical-path goal |
| 4 | CHESS-VORTEX (scoping only) | instantiate `FiniteChessboard.RPFunctional` on the SU(2) torus (`SU2TorusRPCSRat`): `P(plaquettes in A all near −1) ≤ ε^{|A|}`, `ε = ‖1_N‖_chess` exact-rational from small-torus partition functions | large (torus instance + enclosures) | large | step 4: the *large-field (Peierls)* half only; small-field half is the Balaban part | U(1)-true (chessboard holds for U(1); value differs) | V1/V2, scoping |
| 5 | NG-BE-ℚ | `2*Fpi w 40 + λ*Spp w 40 + tail < 0` at the four nomes (λ = 12, 15.847) | decide + geometric tail | ~120 lines | none (documents that BE cannot discharge `hfine_T2/T3/T4`); re-run OK (§D) | n/a (method) | V3, low priority |
| 6 | VORTEX-ACT-ℚ | exact enclosures `t = f_o/f_e(1)`: 0.1712, 0.4835, 0.7745, 0.9962 at the four nomes; `18 t > 1` | decide | ~60 lines | none; makes the "Z₂-sector Dobrushin fails" numbers machine-checked | Z₂-sector U(1)-analogous | V3 |
| — | not proposed (V0) | contrapositive of `gap_infinite`; GRID-SUP as a 3D raw net (infeasible, `SLICE-AMP-DESIGN` §2.3); `DobrushinNeumann` re-statement; modular time | | | | | |

Recommendation: **port 1 + 1b now (after a Prover build)**, then 2. Park 3 until a measure-level comparison (Föllmer/W₁) exists in the repo's
abstraction. Scope 4 only if darthur wants step-4 work.

## C. Sheaf-theoretic angle: what yields a lemma, what is reframing
High-perplexity list, then filtered. "Lemma" = a provable, constructive statement with an exact-rational finite instance; "reframing" = vocabulary only.

**Yields a lemma**
1. **Gauge / coboundary weights (DOB-COB).** A multiplicative weight `W i j = h_j/h_i` is a Čech 1-coboundary; conjugating the influence
   matrix `C` by `diag h` preserves the Neumann series, changes only the weighted row sums. `inf_h max_i (C h)_i/h_i = spectral radius`
   (Collatz–Wielandt), so a positive vector `h` is a *finite certificate* for `r(C) < 1`. This is exactly the repo's one-sided weights; the existing
   Lean only has the *non-coboundary* family `ρ^{d}`. Lemma moves the *shape* of `hDobW1_OPEN`/`hfine_T2_half_OPEN`/`T3`. Exact check: §D.1, §D.2.
   For the time chain the twisted symbol is `κ(R+1/R) = 2κ cosh m`, so the best provable per-tick mass is `m = arccosh(1/(2κ))`; at κ = 216/793 that is `R = 27/8`.
2. **Gluing defect of local solutions = first-exit paths (NEU-EXIT).** Local sections over boxes Λ ⊂ Λ′ (Neumann solutions of the box
   problem) differ only through paths that exit Λ; the defect decays as `ρ^{−dist(x,Λ^c)}·α/(1−α)²`. This is the constructive "Cauchy with explicit
   rate over a directed cover" and the *finite* half of DLR/uniqueness (Dobrushin contraction ⇒ unique global section, built as a limit, no compactness).
   Exact check §D.2. Yields a lemma but moves no open box (limits are avoided by `∀ W`).
3. **Z₂ Čech class of the curvature counterexample (exact finite check, V3).** The BE-killing configuration is the all-(−1) Z₂ 2-cochain; in
   SO(3) variables it is the trivial (flat) connection. It exists **iff** that cochain is a coboundary: GF(2) check on temporal-gauge slabs
   with periodic L³ and open time: exists for L = 2, 4, none for L = 3 (any N); on the full periodic 4D torus L = 2 yes, L = 3 no (§D.4).
   Interpretation: obstruction class `[1] ∈ H²(T; Z₂)` = the `w₂`-type class of `SU(2) → SO(3)`; the SO(3) × Z₂ split is the Z₂-torsor structure.
   A lemma only in the trivial sense (staggered σ has δσ = 1); it explains why the curvature failure is *entirely* in the Z₂ fibre and why odd L has no counterexample,
   but BE must hold for all W, so it rescues nothing.

**Reframing only (no new provable lemma beyond what exists)**
4. **Presheaf of finite-slab conditional specifications, restriction = marginalisation, DLR = sheaf condition.** True and clarifying, but the
   cocycle condition is Chapman–Kolmogorov, trivially satisfied; the content is Dobrushin contraction, i.e. items 1–2. Existing `Sheaf/` is a different presheaf (bound witnesses).
5. **Inside vs outside observer = local vs global section.** An inside certificate = local section over a slab; "extends uniquely" = contraction. The repo already says this (TB-DOB).
6. **Dobrushin uniqueness = unique global section.** See 2. Existence constructively needs the Neumann/Cauchy construction (not compactness).
7. **OS reflection as a morphism across a hyperplane.** Exists as finite-slab RP (`…AllExtentReflectionPositivity`), chessboard (`FiniteChessboard`). Only candidate with a possible new lemma is CHESS-VORTEX (§B.4), and that is step-4 large-field only.
8. **Multiscale RG as a tower of covers/pushforwards (steps 2, 4).** `ScaleSheaf` already has the cocycle `Lambda_split`; it encodes running, not estimates. Time-decimation is an exact
   semigroup; spatial block-spin is only an inequality, i.e. the *failure of the cocycle condition* is the spatial blocking defect. Nice slogan, no lemma; step 4 needs analytic small/large-field estimates.
9. **Local-to-global failure of curvature as a nonzero Čech class.** Curvature is positive on the small-field open `U_sf` (all plaquettes near 1: Wilson Hess = β cos ψ ≥ 0, Ric = 2) and fails on overlaps
   with vortex sheets. This matches the repo's small-field / large-field / buffer site (`Sheaf/Site`), which is the natural container for the step-4 argument, but its compatibility predicates are
   abstract and unwired to the strong tier. Reframing until someone supplies the estimates.
10. **Overlapping-block (Čech-nerve) Dobrushin–Shlosman / Martinelli–Olivieri finite-box criteria.** The right literature, but the finite certificate needs a 3D S³-net (`SLICE-AMP-DESIGN` §2.3) and box side ≳ 8 at step 4. Not constructible now.
11. **Kramers–Wannier duality of the Z₂ sector.** 4D Z₂ gauge is self-dual: activity `t` ↔ `(1−t)/(1+t)`; at w = 1/2, `t = 0.4835 ↔ 0.3485` (< self-dual 0.4142). Dual strong-coupling gives no help: needs Kotecký–Preiss at `0.35·μ`, μ ≳ 6 (surface entropy). Reframing.

## D. Checks run (exact rationals; CPU/RAM at the end)
1. `check1_weights.py` (Fraction):
   - Step 0: symmetric `(12+2cSqrt)·cF1 = 0.1395 ≤ 0.14` ✔. (Step 0 fits the symmetric form.)
   - Step 1: one-sided `(12+cE+cEi)κ = 4691547/5000000 = 0.9383 < 1` ✔; symmetric `(12+2cE)κ = 2728161/2500000 = 1.0913 > 1` ✘.
   - Step 2: `κ(R+1/R) = 1` (exact), symmetric `2κR = 1458/793 = 1.8386`; `R⁴ = 531441/4096 = 129.75 ≥ 128` ✔; `(R⁻²)² = (64/729)² ≤ 1/128` ✔; with `κ = 27/100`: `α = 793/800 = 0.99125`, `1/(1−α) = 800/7`.
   - Steps 3/4 (η = 1/12): smallest simple `R` with `R⁴ ≥ 12` is `15/8` (`R⁴ = 12.36`); ceiling `120/289 = 0.4152` (the budget is looser than at step 2; the obstruction at steps 3–4 is the size of κ, not the budget).
2. `check2_lemmas.py` (random exact instances; seed 20261128): DOB-COB with random cocycle weights: 0 violations in 44345 `(k,i,j)`; with random asymmetric
   submultiplicative `ρ^d`: 0 of 21168; negative control (non-submultiplicative `W_02 = 100 > W_01W_12 = 4`) violates as expected; NEU-EXIT bound: 0 of 3969, worst ratio 0.853.
3. `check3_vortex.py`: `t = f_o/f_e(1)` (coeffW, exact with tail bound < 10⁻⁷⁰): 0.17116 (7/20), **0.48349 (1/2)**, 0.77450 (606841/10⁶), 0.99617 (779/1000); `18t = 3.08, 8.70, 13.9, 17.9 > 1`.
   **Discrepancy flag:** `SCOPE-SLAB-CURVATURE` §5 quotes `f(−1)/f(1) = 0.0088` at w = 0.779; with the repo's `coeffW`, `f(−1)/f(1) = (1−t)/(1+t) = 0.00192`
   (consistent with its own `t ≈ 0.996`). Could not reproduce 0.0088; the exact NG-BE certificate and the conclusion are unaffected, but anything derived from 0.0088 should be rechecked.
4. `check4_h2.py`, `check4b_h2.py` (GF(2) Gaussian elimination): all-(−1) plaquette 2-cochain is a coboundary iff spatial side is even
   (open time, temporal gauge: L = 2, 4 yes for N = 2, 3, 4; L = 3 no. Full periodic L³×N torus: L = 2 yes for N = 2, 3, 4; L = 3 no).
   (A first version with all temporal links gauge-fixed on a *periodic* time circle also needed N even; that was a modelling artefact, the repo slab has open time.)
5. NG-BE certificate re-run (`be_nogo_cert.py`): `2F_π + λS'' < 0` at all four nomes, λ = 12 and 15.847; e.g. w = 1/2: −3.83 (λ=12), −5.41 (λ=15.85). ✔ unchanged.
6. Lean: **not run.** `lean` panics with out-of-memory under `prlimit --as=1GiB`, and there are no oleans on the box (36-module closure of `DobrushinNeumann`, ~10.5k lines).
   `DobrushinCocycle.lean` is therefore **UNCHECKED**. Risk points for the Prover: the `rw [hij, ident_diag]` base case, `α ^ 0` vs `1` defeq (`Q'.pow_zero` is `rfl`),
   the poly-identity `fun | 0 => … | _ => …` environments, `decide` on `eqv`/`<` with the local `def`s, and the recursive call that changes the implicit `i`.

## E. Files
- `audits/OBSERVER-LEAN-USE-2026-11-28.md` (this note)
- `lean/YMGap/Continuum/DobrushinCocycle.lean` (DRAFT, UNCHECKED, not added to `YMGap.lean`)
- local branch `obs-lean-use-2026-11-28` in worktree `/workspace/obs_wt` (clone `/workspace/ym_step2cond`). Not pushed; Mac untouched; `docs/pdf_references` untouched.
- If the Prover accepts it: add `import YMGap.Continuum.DobrushinCocycle` to `YMGap.lean`; consider rewiring Step 1's `dobrushin_W1_7_20` into a `cpow_cocycle_resolvent` call (needs the Föllmer layer to be non-vacuous).
