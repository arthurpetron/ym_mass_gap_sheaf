# MULTISCALE-RG-SCOPE (2026-11-28): multiscale RG for steps 2 and 4 of schedule T

**Approved by darthur (t349u: "go ahead with the scoping here"). Docs and box heuristics only.**
- No Lean theorems and no chart change.
- Machine-checked: **nothing new**. The candidate Lean statements in §7 are UNCHECKED drafts and are not in the build.
- Numerics are labelled HEURISTIC (Migdal–Kadanoff), which is not a bound.

Targets:
- `hfine_T2_half_OPEN`: w = 1/2, η = 1/128. Reduction is SLICE-AMP κ* ≤ 216/793 at u = 1/8, R = 27/8.
- `hfine_T4_779_OPEN`: w = 0.779, η = 1/12. The AF half fails here.

## 0. Verdict (short)

1. **Literal Balaban does not apply to step 2 or step 4.**
   - Balaban's programme, and Dimock's exposition "RG according to Balaban" I–III (arXiv:1108.1335, 1212.5562, 1304.0705), is a *small-field, weak-coupling* UV stability method. Every scale needs a small running coupling g_k, and the small-field region is defined by |U_p − 1| ≤ p(g_k) ≪ 1.
   - It gives UV stability bounds on effective actions. It has never controlled the IR, area law or mass gap.
   - Step 2 has β_W ≈ 0.5, which is strong coupling: there is no small g, so the small-field expansion is about the wrong point.
   - Step 4 has β_W ≈ 2.25 (g² ≈ 1.8). This is the crossover, where neither weak- nor strong-coupling expansions are known to converge. One data point: Drouffe–Zuber (Phys. Rep. 1983, §3.4.3, read) put the 4D roughening point at t_R ≈ 0.40 ± 0.01 in the fundamental character variable, and step 4 has u = 0.4727 > t_R.
2. **Step 2: the realistic route is a finite-scale, computer-assisted RG near the strong-coupling (high-temperature) fixed point.**
   - In the character basis, the fixed point is the Haar measure.
   - The model to copy is Kennedy–Rychkov (rigorous TRG at the high-T fixed point, arXiv:2107.11464) and Ebel–Kennedy–Rychkov ("TRG meets computer assistance", arXiv:2506.03247). The latter certifies a 2×1 TRG map with rigorous bounds in 63 sectors, but only for 2D Ising/XY.
   - The other ingredient is Haller–Kennedy (JSP 85, 1996): the RG map is well defined when the measures *conditioned on the block variables* are uniformly high-temperature. They prove this via Dobrushin uniqueness for decimation b = 2 in 2D Ising up to β < 1.36 β_c, which is **beyond the unconditioned uniqueness region**.
   - This is a 2–3 step, research-level programme. No 3D/4D gauge analogue exists in the literature.
   - It is **not** a Balaban small-field/large-field induction. The "large field" at strong coupling is not a rare event, so there is nothing to split off. The split that matters is in *character/representation space*: low spins certified exactly, high spins as an analytic tail.
3. **Step 4: no-go with current technology** (§5).
   - A rigorous block-step flow from w = 0.779 into a certified strong window would have to control about 4–8 block maps at intermediate coupling (heuristic MK count, §6).
   - It would be U(1)-false content: at matched activity U(1) sits on its Coulomb line, which is an MK fixed line (§6).
   - No method is known to do that, and building one is a new theorem about non-abelian confinement at intermediate coupling, not engineering. Recommendation: keep `hfine_T4_779_OPEN` as a named OPEN crossover. Do not schedule RG work on it beyond the bookkeeping interface in §7.

## 1. Literature actually available, and what was read

- `docs/pdf_references` (read-only, untouched) holds **no** Balaban, Dimock, Brydges–Fröhlich–Sokal, Federbush, Magnen–Rivasseau–Sénéor or Kennedy–Rychkov PDFs. Only these four PDFs are there:
  - Chevyrev–Garban 2404.09928;
  - universal dualities 2604.16252;
  - Lemoine–Nohra 2608.15923;
  - Drouffe–Zuber 1983.
- **Read in full for the relevant parts:** Drouffe–Zuber §3.1.2 (convergence of the strong-coupling expansion: |⟨X⟩_n| ≤ C₂ 2^k [16(d−1)C₁β]^k, a finite radius uniform in volume, giving exponential clustering and area law) and §3.4.3 (roughening, t_R ≈ 0.46 / 0.40 / 0.37 in d = 3 / 4 / 5).
- **Checked online by abstract/listing only (not the full text):** Dimock I–III scope; Kennedy–Rychkov 2107.11464; Ebel–Kennedy–Rychkov 2506.03247; Haller–Kennedy JSP 85 (1996); Dobrushin–Kolafa–Shlosman CMP 102 (1985; computer-assisted C_V criterion on a 3×4 box, discrete spins).
- **From memory, not verified this session:** Balaban CMP 1983–89 (the YM UV series); Balaban–Imbrie–Jaffe; Brydges' Park City lectures. Claims about those papers below are labelled (recalled).
- **Repo, read:** `docs/balaban-scouting.md`; `Continuum/BalabanExactProgress.lean`; `Continuum/BalabanLargeFieldEntropy.lean`; `Continuum/BrydgesKennedyForest.lean`; `RG/BlockSpin.lean`; `RG/InductiveState.lean`; `Sheaf/SU2KP.lean`; `PolymerDomination.lean`; `RG/Robust3CrossStrongTier.lean`; `audits/POLYMER-SLICE-2026-11-28.md`; SLICE-AMP-DESIGN; SCOPE-SLAB-CURVATURE; `audits/OBSERVER-LEAN-USE-2026-11-28.md`.

## 2. Scope of a multiscale scheme, component by component

Each item is tagged with:
- **[V2]**: a finite exact-rational check (decide / box Fractions);
- **[AN]**: needs analysis (an inequality on a continuous family or an infinite tail);
- **[INT]**: an internal lattice deduction, provable in Lean from finite data;
- **[TR]**: a transfer assumption, i.e. a probabilistic or analytic fact about the SU(2) measure that the repo would take as a named OPEN/BRIDGE input.

Each item also gets a U(1) mark: U(1)-true means the matched U(1) model satisfies it too, so it is not non-abelian evidence.

### 2.1 Block-spin map

| Option | What it is | Fits steps 2/4? | Tags |
|---|---|---|---|
| (a) Balaban axial-gauge averaging (recalled) | Coarse link = Gaussian-smeared average of fine Wilson lines in a block, with axial gauge fixing in blocks. Needs the logarithm/Lie-algebra chart (small field). | Step 2: no, because fields are not small. Step 4: no, because g² ≈ 1.8 makes the chart radius O(1) and large-field regions dense. | [AN], U(1)-true |
| (b) Wilson-line / heat-kernel averaging | Coarse U' drawn from a heat kernel of width a' centred on a product of fine links along the block path. Compact-group native, no chart. | Usable at any coupling as a *definition*. Control is the issue (§2.4). | Definition [INT]; control [TR] |
| (c) Decimation (pure product of links, b = 2) | Coarse link = product of 2 fine links. | Fails as a one-step certificate (POLYMER-SLICE §6: a coarse 2×2 loop is nearly Haar, z' ≥ 0.0307). The *conditioned* fine measure may still be high-T, in the Haller–Kennedy sense. | [TR], U(1)-true |
| (d) TRG in the character basis | Contract the plaquette/link tensor network into a coarse tensor in the spin-network basis, with exact CG/6j coefficients. | Best match for step 2: the strong-coupling fixed point is an exact rank-one tensor (Haar), and deviations are small at u = 1/8. 3D/4D gauge TRG is not rigorous anywhere yet. | Finite part [V2]; truncation [AN] |

**Recommendation:** (d) for the step-2 certificate. Use (b)/(c) only as the *definition* of the block variable when phrasing the Haller–Kennedy condition.

### 2.2 Small-field / large-field split

- **At weak coupling (Balaban):** a plaquette is small-field if |1 − U_p| ≤ p(g) with p(g) ~ g^{1−ε}. Large-field regions are suppressed by e^{−c p(g)²/g²}, and that suppression must beat entropy.
  - `BalabanLargeFieldEntropy.lean` already shows the *single-scale* trade-off and names the multiscale `singleStep` as OPEN.
- **At steps 2–4 this split is vacuous or harmful.**
  - Step 2: the plaquette distribution under the kinetic product is nearly Haar (E₀ f ≈ 1.002, POLYMER-SLICE §2). "Large field" is typical, not rare.
  - Step 4: the vortex activity is t = f_o/f_e(1) = 0.9962 (OBSERVER-LEAN-USE §3), so Z₂ vortices cost almost nothing. A Peierls/chessboard large-field bound gets no suppression from vortices at step 4.
- **The useful replacement is a representation split** (low/high spin). The heat-kernel coefficients (s+1)w^{s(s+2)} make the high-spin tail analytically tiny: at w = 0.779 and s ≥ 16, the relative tail is < 10⁻⁴⁰. Each truncation is a certified rational tail bound, [V2] once the closed form is bounded. U(1)-true in structure (U(1) has the same split with n² in place of s(s+2)).
- **Where a Z₂ large-field split *does* help:** in the SO(3)/Z₂ decomposition, when the Z₂ cochain is the variable (OBSERVER-LEAN-USE §2.3, H² exactness iff the spatial side is even).
  - It is the right language to *state* the obstruction at step 4: vortices are free (t ≈ 1), so the Z₂ sector carries no suppression.
  - The SO(3) sector would have to carry the gap, which is the SO3-BE line already in the queue.
  - This is U(1)-false in content (U(1) has no centre-vortex Z₂ sector of this kind), but it is a framing, not a bound.

### 2.3 Per-scale polymer expansion of the effective action

- **Form.** The effective action at scale k is Σ_X E_k(X), a sum over connected polymers X of coarse plaquettes. The norm is ‖E_k‖_h = sup_x Σ_{X∋x} e^{h|X|} sup_U |E_k(X;U)|.
- **Step 2 inputs.** 3D KP at the fine scale fails by 8.2× (POLYMER-SLICE §2). The question is whether, *after* a character-TRG step, the coarse activities enter the KP window.
  - The MK heuristic (§6) says one isotropic b = 2 step takes u = 1/8 → u' ≈ 0.030. That is still 2× above the KP window u < 0.0153, but below the step-1 W1 window u ≤ 0.0429.
  - Two steps give u'' ≈ 2·10⁻⁴, deep in the KP window.
- **What is [V2]:** truncated tensor entries; the coarse polymer activities for |X| ≤ L₀ on a finite box, as exact rationals or interval bounds; KP sums for a finite list of polymer shapes.
- **What is [AN]:** the tail over large polymers (KP needs a geometric series bound, already done once in `Sheaf/SU2KP.lean`); the sup over boundary conditions U (here a sup over S³-valued fields, which no finite net covers at this size); and the truncation error of the tensor map.
- **Locality / gluing defect.** NEU-EXIT (OBSERVER-LEAN-USE §2.2) gives ρ^D Σ_y (C^k − C_Λ^k)_{xy} ≤ k α^k. This is the right *quasi-locality modulus* for "an effective activity computed in a finite box Λ approximates the infinite-volume one". It is an [INT] deduction from a [TR] row-sum bound. U(1)-true.

### 2.4 Inductive estimates

The induction hypotheses at scale k are, schematically:
- (I1) ‖E_k‖_{h_k} ≤ ε_k;
- (I2) the conditioned fine-given-coarse measure satisfies Dobrushin with one-sided cocycle weights (DOB-COB) and constant α_k < 1;
- (I3) the coarse effective nome is w_k ≤ w̄_k.

The step k → k+1 has two parts:
- The **coarse** part is [V2]: a finite tensor contraction plus truncation tails.
- The **conditional** part is [TR]: Haller–Kennedy uniformity, i.e. a Dobrushin-type bound uniform over the coarse configuration.

The conditional part has the **same "sup over S³-valued boundary data" obstruction** that killed small-block Dobrushin at the fine scale. The hope is that conditioning on the block variable kills the low-energy directions that made the fine sup bad. That is exactly the Haller–Kennedy mechanism, and it is untested for gauge fields.

**The DOB-COB composition is the internal [INT] piece.**
- If the coarse chain has one-sided weight α_c and the conditional chain has α_f, a gauge-weighted Neumann series composes them with α ≤ α_c + α_f + (cross term). This is a finite-dimensional Collatz–Wielandt argument.
- `DobrushinCocycle.lean` on branch `obs-lean-use-2026-11-28` is the UNCHECKED draft of the one-scale cocycle lemmas.
- Two-scale composition is new but elementary. U(1)-true.

### 2.5 Rate bookkeeping, the decisive arithmetic

- The fine target 1/128 per fine two-step corresponds to e^{−4m} with m ≥ 1.213 per fine tick (`certT2_rate`: 1.385¹⁶ ≥ 128).
- After k block steps of factor 2, the same physics needs a **coarse** two-step factor ≤ (1/128)^{2^k}: 1/16384 for k = 1 and 3.7·10⁻⁹ for k = 2. Equivalently m_coarse ≥ 2^k · 1.213. This is [INT] (decide) and U(1)-true.
- **Consequence.** A coarse certificate only helps if the certified rate *grows faster than 2^k* along the flow.
  - Strong-coupling physics does this: m ≈ −4 ln u, and an exact RG has u' ≈ u².
  - The question is whether a *certificate* captures it.
- Interpolating the two certified head rates:
  - step 0: u = 1/512, factor 2⁻²⁰, so m_cert = 3.47;
  - step 1: u = 0.0429, factor 1/100, so m_cert = 1.15.
- In log u (HEURISTIC; these are budget targets, not the maximum certifiable rates), m_cert(u) ≈ 1.15 + 0.75 ln(0.0429/u). Then:
  - **k = 1:** need m ≥ 2.43, i.e. u' ≲ 0.008 (w' ≲ 0.20). MK gives u' ≈ 0.030, so **one block step does not suffice** even heuristically.
  - **k = 2:** need m ≥ 4.85. MK gives u'' ≈ 2.1·10⁻⁴, so m_cert ≈ 5.1. Two steps **suffice only marginally** (≈ 5% slack), and MK is uncontrolled.
- In short, the "two-scale certificate" milestone is plausible only as a *three-scale* (b = 4) certificate. Even then it is marginal on heuristics that could be off by a lot.

## 3. Internal deductions vs transfer assumptions

| # | Item | Kind | U(1) |
|---|---|---|---|
| 1 | Rate bookkeeping (1/128)^{2^k}, m_coarse ≥ 2^k m | INT, V2 (decide) | true |
| 2 | DOB-COB one-scale cocycle lemmas (`cpow_cocycle`, `cocycleW_*`) | INT (draft, unchecked) | true |
| 3 | Two-scale DOB-COB composition (coarse α_c ⊕ conditional α_f ⇒ fine α) | INT (new, finite linear algebra) | true |
| 4 | NEU-EXIT quasi-locality modulus k α^k | INT given a row-sum bound | true |
| 5 | Heat-kernel character tail bounds, Σ_{s>S}(s+1)² w^{s(s+2)} ≤ explicit rational | V2 + AN (geometric majorant) | true (n² analogue) |
| 6 | Truncated CG/6j tensor contraction for one TRG step on a finite block | V2 (exact rationals) | U(1) analogue true |
| 7 | TRG truncation-error propagation (operator norm of the linearised map at Haar) | AN | true |
| 8 | Coarse polymer activities ⇒ coarse KP (finite shapes + geometric tail) | V2 + AN | true |
| 9 | Haller–Kennedy conditional uniformity: fine-given-coarse Dobrushin, uniform in coarse data | **TR** (sup over S³ fields) | true at step 2 (U(1) at u = 1/8 flows to strong coupling as well) |
| 10 | Infinite-volume / width-uniform transfer of the box certificate | TR | true |
| 11 | Coarse certificate ⇒ `fineAtT W 2 (1/128)` (bridge, like `KPToFineAt_BRIDGE_decay_OPEN`) | TR (BRIDGE) | true |
| 12 | Chessboard large-field (vortex Peierls) bound via `FiniteChessboard.chessboard_pow` | INT given reflection positivity [TR] | true; useless at step 4 (t ≈ 1) |
| 13 | Step-4 flow: each block map at w ∈ [0.58, 0.78] contracts toward strong coupling | **TR, research-level** | **false**: at matched q = 0.4727 U(1) is an MK fixed point |

**Bottom line for U(1).** Every item that could close step 2 is U(1)-true. That is consistent with the project rule: step 2 is a strong-coupling statement and U(1) at u = 1/8 also confines. A step-2 proof is a *certification* milestone, not non-abelian evidence. Only item 13 is U(1)-false, and it is the one with no method.

## 4. How u = 1/8 differs from weak coupling

| | Weak coupling (Balaban) | Step 2, u = 1/8 | Step 4, u = 0.4727 |
|---|---|---|---|
| Expansion point | Gaussian / g = 0 | Haar / β = 0 | neither |
| Large fields | rare, e^{−p²/g²} | typical (plaquette ≈ Haar) | typical; vortices free (t = 0.996) |
| What flows | g_k → 0 (UV), AF | u_k → 0 fast (MK: 1/8 → 0.03 → 2·10⁻⁴) | u_k → 0 slowly (MK: 0.47 → 0.42 → 0.36 → 0.29 → 0.20) |
| Known rigorous control | UV stability only (Balaban, recalled) | single-scale KP if u ≲ 0.015; Dobrushin at w ≤ 0.24/0.35 | none |
| Correlation length (lattice units) | ≫ 1 | ≪ 1 (m ≈ −4 ln u ≈ 8 heuristically) | O(1) |
| Real obstruction | — | *certification*: sup over S³ boundary data in boxes ≥ 2³ | physics *and* certification |

## 5. Step 4 no-go, with reasons

1. **No small parameter.** g² ≈ 1.8, u = 0.47 > t_R ≈ 0.40. Strong-coupling series for long-distance quantities pass through roughening, and weak-coupling small-field regions are not dominant.
2. **The flow is slow.** MK (HEURISTIC, §6) needs about 4 block steps just to reach w ≈ 0.59 (step-3 territory) and about 6–8 to reach the step-2/W1 windows. Every one of those maps sits at intermediate coupling.
3. **Large-field / vortex suppression is absent** (t = 0.9962). Chessboard/Peierls bounds give nothing.
4. **It is U(1)-false in an essential way.** Matched U(1) sits on its Coulomb line (MK fixed: q stays at 0.473 → 0.469 over 6 steps), while SU(2) flows to confinement. Any certificate must therefore see the non-abelian mechanism (centre vortices / SO(3) disorder) at intermediate coupling. That is the content of the confinement problem itself at this β, not a sub-lemma.
5. **No literature precedent.** Rigorous computer-assisted RG exists only for 2D scalar/spin models near trivial fixed points (Kennedy–Rychkov; Ebel–Kennedy–Rychkov).
6. **Box cost would be prohibitive anyway.** A 4D character-TRG step with a bond dimension that captures w = 0.78 (spins up to s ≈ 8–10, fused-channel count ≈ 26 per `balaban-scouting.md`) gives tensors of size ≳ 26⁸ per site in 4D. That is beyond 1 GiB by orders of magnitude, before any rigorous error propagation.

## 6. Experiment (box, HEURISTIC, not a bound)

**Setup.**
- Scripts: `computations/msrg_2026_11_28/mk_flow.py` (SU(2), exact Fractions, spin truncation s ≤ 16, rounding to 10⁻¹² between steps) and `computations/msrg_2026_11_28/mk_u1.py` (U(1), floats, |n| ≤ 40).
- Migdal–Kadanoff, b = 2: bond moving f → f^{2^{d−2}} (exact CG fusion χ_a χ_b = Σ χ_c), then decimation β_s → β_s⁴. The result is u = β_{1/2} = w³ for the heat kernel.
- Isotropic d = 4 is the honest analogue because kinetic factors are temporal plaquettes. d = 3 ignores the kinetic pins and is optimistic.

**SU(2), d = 4, w_eff = u^{1/3} after k steps:**

| w₀ | k = 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| 7/20 | 0.350 | 0.092 | ~0 | | |
| 1/2 | 0.500 | **0.312** | 0.059 | ~0 | |
| 0.606841 | 0.607 | **0.500** | 0.312 | 0.059 | |
| 0.779 | 0.779 | 0.750 | 0.713 | 0.662 | 0.587 |

Notes:
- 0.606841 → 0.4998 matches the schedule T step 3 → step 2 nome ratio. That is a coincidence or a design choice worth noting; it is not evidence.
- SU(2), d = 3 (optimistic): w = 1/2 → 0.148 → 0.001; w = 0.779 → 0.577 → 0.244 → 0.009.
- **U(1) contrast, d = 4, matched q = u:**
  - q₀ = 0.125 → 0.038 → 0, so it flows to strong coupling (step 2 is U(1)-true).
  - q₀ = 0.2235 → 0.168 → 0.088 → 0.012, which also flows.
  - q₀ = 0.4727 → 0.472 → 0.471 → … → 0.469, which is a **fixed line** (Coulomb). Step 4 is U(1)-false.

**Reading.**
- (i) Step 2 needs **two** b = 2 steps under the §2.5 rate bookkeeping, and they are marginal.
- (ii) Step 4 needs about 6–8 intermediate-coupling steps, and its flow direction is the non-abelian signal.
- (iii) MK is uncontrolled, and it is known to be qualitatively right but quantitatively off for 4D SU(2). Treat (i) and (ii) as depth estimates only.

**Cost.** About 3 s CPU per script; peak RSS ≈ 13 MB. An s ≤ 24 rerun (≈ 35 s) agrees with s ≤ 16 to all printed digits.

## 7. Candidate OPEN Lean statements (UNCHECKED; repo style; not added to the build)

```lean
namespace YMGap.RG.Multiscale
open YMGap.RG  -- Q', fineAtT, ...

/-- Rate bookkeeping (decide-able, INT): after `k` dyadic block steps the fine two-step factor `f`
requires the coarse two-step factor `f ^ (2 ^ k)`. -/
def coarseTarget (f : Q') (k : Nat) : Q' := f ^ (2 ^ k)

theorem coarseTarget_T2_one : coarseTarget (Q'.mkPos 1 128 (by decide)) 1
    = Q'.mkPos 1 16384 (by decide) := by decide

/-- Abstract dyadic block step (bookkeeping only). `condUnif` = Haller–Kennedy uniformity of the
fine-given-coarse measure with one-sided cocycle constant `α`; `coarseNome` = certified upper
envelope of the effective nome. Both are uninterpreted relations, as in
`KPToFineAt_BRIDGE_decay_OPEN`. -/
structure BlockStepData where
  condUnif   : Nat → Q' → Q' → Prop   -- width, fine nome, α
  coarseNome : Nat → Q' → Q' → Prop   -- width, fine nome, coarse nome bound

/-- [TR, OPEN, U(1)-true] Conditional uniformity at step 2: fine-given-coarse Dobrushin with
cocycle constant ≤ 216/793 (the TB-DOB budget), uniformly in the coarse configuration. -/
def CondUniformAfterBlock_T2_OPEN (B : BlockStepData) : Prop :=
  ∀ W, B.condUnif W (Q'.mkPos 1 2 (by decide)) (Q'.mkPos 216 793 (by decide))

/-- [TR, OPEN, U(1)-true] Effective nome after `k` block steps from w = 1/2 is ≤ `wk`. -/
def EffectiveNomeAfterBlocks_OPEN (B : BlockStepData) (k : Nat) (wk : Q') : Prop :=
  ∀ W, B.coarseNome (W k) (Q'.mkPos 1 2 (by decide)) wk

/-- [BRIDGE, OPEN, U(1)-true] Two-/three-scale transfer: conditional uniformity plus a coarse
two-step factor at the coarse target implies the fine step-2 factor. -/
def MultiscaleToFineAt_T2_BRIDGE_OPEN (B : BlockStepData) (k : Nat)
    (coarseFine : Nat → Q' → Prop) : Prop :=
  CondUniformAfterBlock_T2_OPEN B →
    (∀ W, coarseFine (W k) (coarseTarget (Q'.mkPos 1 128 (by decide)) k)) →
      ∀ W, fineAtT W 2 (Q'.mkPos 1 128 (by decide))

/-- [INT, provable, U(1)-true] Two-scale DOB-COB composition: one-sided cocycle constants
compose (finite Collatz–Wielandt / gauge-weighted Neumann). Statement over finite matrices
with `Q'` entries; target `α_c + α_f + α_c * α_f ≤ 1 → fine cocycle row sum ≤ 1`. -/
def TwoScaleCocycleCompose_TODO : Prop := True  -- placeholder: state over `DobrushinCocycle` once checked

/-- [TR, OPEN, U(1)-FALSE] Step-4 flow into the strong window: within `K ≤ 8` controlled block
maps the effective nome from 779/1000 drops to ≤ 1/2. Recorded as a NO-GO crossover; no method. -/
def RGFlowIntoStrongWindow_T4_OPEN (B : BlockStepData) : Prop :=
  ∃ K, K ≤ 8 ∧ ∀ W, B.coarseNome (W K) (Q'.mkPos 779 1000 (by decide)) (Q'.mkPos 1 2 (by decide))

end YMGap.RG.Multiscale
```

Caveats:
- `TwoScaleCocycleCompose_TODO` is a placeholder and should not land as `True`. The real statement waits on `DobrushinCocycle.lean` being Lean-checked (it is unchecked on `obs-lean-use-2026-11-28`).
- None of these props has a consumer that would move the chart unless the BRIDGE is accepted. They record the interface, not progress.

## 8. Ranked milestones (smallest first)

| Rank | Milestone | Moves a box? | Feasibility | Box cost |
|---|---|---|---|---|
| M0 | Land §2.5 bookkeeping (`coarseTarget`, decide) and the DOB-COB one-scale lemmas (check the draft on the Mac) | No; it sets the interface and the arithmetic that rules out one-step schemes | High | negligible |
| M1 | **Character-TRG feasibility at u = 1/8, 3D slice first:** exact-rational one-step contraction of the truncated plaquette tensor around Haar on a 2³ block, with certified tail; measure the coarse u' and the linearised map's norm | No; it decides whether a rigorous M2 is worth attempting. Go if certified u' ≤ 0.03 in d = 4-style blocking *and* the deviation norm contracts | Medium-low (no 3D gauge precedent) | ~0.5–2 CPU-h per truncation level at s ≤ 2–3 in 1 GiB; larger s infeasible on the box |
| M2 | **Three-scale (b = 4) step-2 certificate:** two certified TRG steps + coarse KP/W1 at u'' ≲ 10⁻³ + conditional uniformity (item 9) as a named TR input ⇒ `hfine_T2_half_OPEN` modulo one BRIDGE | **Yes (step 2), modulo item 9/11 TR inputs** | Low-medium. Marginal on heuristics (≈ 5% rate slack); item 9 is the same sup-over-S³ obstruction, possibly softened by conditioning | Weeks of design; box ≫ 2 CPU-h; needs a bigger machine for the rigorous tensor bounds |
| M3 | Haller–Kennedy conditional uniformity (item 9) for heat-kernel decimation at w = 1/2, via a DKS-style finite-box C_V criterion in the character basis | Yes, combined with M2 | Low (continuous S³ spins; DKS was discrete) | unknown; likely beyond the box |
| M4 | Step 3 (w = 0.6068) by the same route: MK says one step lands on step 2's nome, so it composes with M2 | Yes (step 3) | Low | as M2 |
| — | Step 4 by RG flow (item 13) | — | **No-go** (§5) | — |

**The cheapest experiment that could falsify M2 was run (§6).** It did *not* falsify M2, but it lowered the target: one block step is not enough, and two steps are marginal. No exact-rational *bound* experiment fits the box budget beyond what is recorded. M1 is the next one, and it is a research-coding task (CG/6j tensor contraction with tail control), not a 2-CPU-h job.

## 9. Proposed work_plan section

See the YB-16 block appended to `work_plan.md` on this branch.

## Addendum: M1 results (2026-11-28)

**Approved by darthur (t352u).** Box only. Exact rationals with explicit tails. No Lean. Machine-checked in Lean: nothing new.

**Scripts** (all in `computations/msrg_m1_2026_11_28/`):
- `m1_pins.py`: the certificate. Output is in `m1_pins_output.txt`.
- `sanity_float.py`: a float Monte Carlo cross-check. It is NOT part of the certificate.
- `memlog.sh`: the free-RAM/load logger.

**Cost:** 2.4 s CPU, peak RSS 11 MB, minimum available RAM 12.3 GB during runs. Total about 0.01 CPU-h including the float sanity check.

### M1.0 What was and was not attempted

The brief asked for an exact truncated character-basis contraction of a 2³ block at spins up to 2–3, with a certified tail.

**The full contraction is not feasible within the limits.** It breaks in two places.

1. **Contraction cost.** The open 2³ block has 36 plaquettes and 54 links, with link valence 2, 3 and 4.
   - A certified truncation tail needs plaquette spins s ≤ 3. With s ≤ 2, the tail gives b/a = ((1+ε)/(1−ε))^36 ≈ 1.068, so ±0.137 on ⟨χ/2⟩, which is above the 0.03 gate. With s ≤ 3 it gives ±4·10⁻⁴.
   - At s ≤ 3 the magnetic bond dimension per plaquette–link slot is Σ(s+1)² = 30, and a mid-cube cut crosses about 12 slots: 30¹² ≈ 5·10¹⁷.
   - The gauge-reduced layer transfer (spin networks on the 3×3 grid) still needs 9j/12j recoupling. Its state space reaches about 10⁵–10⁶ networks, with irrational CG normalisations.
   - Neither route fits 1 GiB, 2 CPU-h and Fraction arithmetic.
2. **Crude polymer remainder.** sup|f/a₀ − 1| = 0.5357 per plaquette, which is about 4u: the bound |χ_s| ≤ s+1 discards every cancellation. That makes the remainder bound useless (the 4-plaquette term alone is crude-bounded by 0.082 > 0.03). This is the same 3D entropy obstruction as KP being 8.2× over.

**What was certified instead** is the largest clean piece: a **conditional-pin bound** on the coarse 2×2 loop, plus the exact linearisation, the exact 2D slice, and a full U(1) control.

### M1.1 Certified results (SU(2), w = 1/2, u = 1/8)

**Block map:** decimation (coarse link = product of the two collinear fine links). The block-local coupling is u′_block := ⟨χ_{1/2}(P)⟩/2, where P is a coarse face loop.

**Lemma (conditional pins, proved on paper).**
- Pick 4 links of the 2×2 loop, one per fine plaquette of the face, pairwise sharing no plaquette.
- Condition on everything else. The 4 links become independent, and each has density ∏_{i≤k} f(b X_i) (k = number of plaquettes containing it).
- Then |⟨χ_{1/2}(P)⟩/2| ≤ ρ_k⁴, where ρ_k = sup over pin data of ‖E[D^{1/2}(b)]‖_op.
- For two pins, E[D(x)] under f(x)f(xC) is diag(λ, λ̄) with |λ| = |A(C)|/(2cos(φ/2)). Here A = ∫χ_{1/2}(x)f(x)f(xC)/∫f(x)f(xC) is a rational function of c = cos φ (Chebyshev U_s).
- Float Monte Carlo agrees to 3 digits at φ = 0, 0.7, 1.6, 2.5, 3.0.

| Item | Certified value | How | U(1) |
|---|---|---|---|
| Linearised block map at Haar | **norm 0**. The 2nd and 3rd derivatives also vanish; the first nonzero order is 4. | Exact closure argument: a coarse loop needs a spanning surface of ≥ 4 plaquettes. Holds in any volume. | true |
| 2D slice (exact decimation, all spins) | u′ = u⁴ = **1/4096**; du′/du = 4u³ = 1/128 | Exact identity β′_s = β_s⁴ | true (same formula) |
| ρ₂ (two pins), sup over pin offset | ρ₂ ∈ [0.2380220, 0.2380220], attained at aligned pins | Bernstein positivity of 2R′(Z_S − T_Z)² − (1+c)(Ñ_S ± T_N)² on [−1,1], 2 pieces. Tails ≤ 4·10⁻⁷⁴. | true |
| **Isolated open 2³ block, u′_block** | **u′_block ∈ [−321/100000, 321/100000]**, i.e. ρ₂⁴ = 0.0032097 | Lemma with k = 2: cube-edge links have valence 2 | true |
| Bulk 3D coarse loop (k = 4), method floor | ρ₄⁴ ≥ **0.0304366 > 0.03** | aligned pins, exact (relative ε = 3·10⁻⁴¹) | true |
| 4D / 3D slice with 2 kinetic pins (k = 6), method floor | ρ₆⁴ ≥ **0.0857636** | aligned pins, exact | true |

**Observation.** The aligned-pin values ρ₂⁴ = 0.0032097 and ρ₄⁴ = 0.0304366 are *exactly* the Migdal–Kadanoff u′ of §6 (d = 3 and d = 4). So MK bond moving is the aligned-pin case of this conditional bound, and the §6 MK numbers are best-case values of a rigorous-style *upper* bound, not estimates of the true u′. The true block-local value is near the leading strong-coupling term u⁴ ≈ 2.4·10⁻⁴ (heuristic for SU(2); exact for U(1), below).

### M1.2 U(1) control (matched q = u = 1/8)

- **Exact open 2³ cube.** Plaquette integer labels are n = δm + S₀ with m ∈ ℤ⁸ (H₂ = 0 for the contractible cube), so the cube becomes an 8-dim lattice sum. |m| ≤ 2 is summed exactly, and each cube's 3 outer faces give the certified tail (≤ 5.1·10⁻⁷). Result: **W_U(1) ∈ [2.43862·10⁻⁴, 2.44889·10⁻⁴]**, against q⁴ = 2.44141·10⁻⁴.
- **Two-pin bound:** ρ₂⁴ = 3.457·10⁻³, sup certified at aligned pins. It is loose by 14× against the exact W.
- **Aligned-pin floors:** k = 4 gives 0.03766; k = 6 gives 0.1159.
- Every number moves in the same direction as SU(2), with similar size. **Nothing in M1 distinguishes SU(2) from U(1).**

### M1.3 Uncertified assumptions (explicit)

1. **Isolated block ≠ RG step (the decisive gap).** u′_block ignores the plaquettes that couple the block to its neighbours. In the bulk, every loop link has 4 plaquettes (3D) or 6 (4D / slice), not 2. Treating the block's coarse law as the coarse effective action is a Haller–Kennedy / KP transfer assumption **[TR, U(1)-true]**. The bulk version of the same certificate is floored at 0.0304 (3D) and 0.0858 (slice/4D), both above 0.03.
2. **u′ := ⟨χ_{1/2}(P)⟩/2.** Identifying a loop expectation with a single-plaquette effective coupling holds only to leading strong-coupling order. The true effective coarse action is not on the Wilson line (§2.5: an exact RG would give u′ ≈ u², not u⁴). **[definition choice, U(1)-true]**
3. **Block map = decimation** in a fixed orientation. A heat-kernel-smeared map would change the pin densities. The linearisation result is unchanged; the ρ values are not computed for it. **[choice]**
4. **Bulk sup over pins** for k = 4 and 6 is not certified. Only the aligned-pin *lower* bound is, and it already kills the method. **[AN, U(1)-true]**
5. The SU(2) open-cube value ≈ u⁴ is the leading term only, and is not certified. **[heuristic]**
6. The infinite-volume / width-uniform transfer to `fineAtT W 2 (1/128)` is untouched **[TR/BRIDGE]**, as are the rate-doubling requirements of §2.5.

### M1.4 Gate

**FAIL, as an RG-step certificate.**
- The certified number u′_block ≤ 0.00321 < 0.03 holds only for the *isolated* block (assumption 1).
- For the bulk, which is where the RG step lives, the only certified statement is negative: the conditional-pin method cannot go below 0.0304 in 3D (1.5% over the gate) or 0.0858 in the slice/4D geometry relevant to step 2.
- Linearised contraction at Haar holds trivially (norm 0) and is not informative at u = 1/8.
- The real obstruction remains assumption 1 (Haller–Kennedy conditional uniformity, a sup over S³-valued pin data). That is the same obstruction as small-block Dobrushin.
- Everything is U(1)-true.

**Recommendation:** do not start M2. A future M1′ would need either:
- a typical-pin (non-sup) bound with a rigorous large-deviation estimate for pin alignment; or
- an exact 2³ spin-foam contraction on a machine with ≥ 64 GB and algebraic-number CG arithmetic.

Neither fits the box.
