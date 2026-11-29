# FINITE-BOX-DS-MO: Lean-ready drafts (2026-11-28). FOR THE PROVER, NOT COMPILED

- Markdown only. **No `.lean` file was added and nothing was compiled on the box.**
- Base: `origin/main` b4b81977. Do not depend on the Prover's local `eea295b2`.
- Mathlib-free, constructive, over the repo's `Q'` and `RCle`. Paper proofs: `audits/FINITE-BOX-DS-MO-2026-11-28.md` §3.
- Status per item is in brackets. All items are **U(1)-TRUE plumbing**; none of this is non-abelian content.

## D1. Existing repo endpoints used (on b4b81977)

```lean
-- YMGap/Continuum/BF4WilsonAllNomeRGStepComposition.lean:278
def WilsonVacuumSqTwoStepFactor {w : Q'} (hw0 : 0 < w) (hw1 : w < 1) (width : Nat) (α : Q') : Prop
-- YMGap/RG/Step0DobrushinUniform.lean:107, :449
def CentredPowerDecayVC {w} (hw0) (hw1) (width : Nat) (q : Q') : Prop
theorem evenDecay_of_centredPowerDecayVC (q) (hq : 0 < q) (H : CentredPowerDecayVC hw0 hw1 width q) :
    ∀ y, EvenDecay hw0 hw1 width y.val q
-- YMGap/Continuum/EvenDecayTwoStepFactor.lean:89
theorem twoStepFactor_of_even_decay (r) (h : ∀ y, EvenDecay hw0 hw1 width y.val r) :
    WilsonVacuumSqTwoStepFactor hw0 hw1 width (r * r)
-- YMGap/Continuum/DobrushinCocycle.lean
def cocycleW (g h : Nat → Q') (i j : Nat) : Q' := g i * h j
theorem cpow_cocycle ...
```

## D2. The finite-box condition (abstract, finite data) [definition]

Keep the condition combinatorial, so that the analytic content sits in one named hypothesis.

```lean
/-- Finite block data on the temporal-gauge slab. Sites are links; `time : Site → Nat`. -/
structure BlockSystem where
  Site      : Type
  time      : Site → Nat
  blocks    : List (List Site)      -- the block family A (translates + truncations), finite
  influence : List Site → Site → Q' -- K_B(z): sup over boundary pairs differing at z of
                                    -- W1_{ρ_w}(μ_B^η, μ_B^η') / (w_z · d(η_z, η'_z))

/-- DS-COB(V, R, α): Σ_{B ∈ A} K_B(y) ≤ α·|V| for every link y. Weights w = R^t
    enter through `influence` (cocycle form W_xy = g_x h_y, g = R^t, h = R^{-t}). -/
def DSCOB (S : BlockSystem) (V : Nat) (α : Q') : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∀ y : S.Site, RCle (sumList (S.blocks.map (fun B => S.influence B y))) (α * V)
```

## D3. Theorem A [PROVED on paper; Lean OPEN; needs G1, G2, and the measure-level step A1–A3]

```lean
/-- Measure-level content of §3 A1–A3, packaged as ONE named hypothesis (the Prover can't
    prove it without a probability/W1 layer; it is paper-proved in the audit). -/
def DSCOB_implies_CentredPowerDecay (S : BlockSystem) (V : Nat) (α R : Q') : Prop :=
  DSCOB S V α → ∀ width, CentredPowerDecayVC hw0 hw1 width (1 / (R * R))

/-- Pure plumbing, should close from repo lemmas: -/
theorem theoremA_plumbing (R : Q') (hq : 0 < 1 / (R * R)) (S) (V) (α)
    (hA : DSCOB_implies_CentredPowerDecay S V α R) (hS : DSCOB S V α) :
    ∀ width, WilsonVacuumSqTwoStepFactor hw0 hw1 width ((1/(R*R)) * (1/(R*R))) := by
  intro width
  exact twoStepFactor_of_even_decay _ (evenDecay_of_centredPowerDecayVC _ hq (hA hS width))
-- (implicit hw0 hw1 for the nome are omitted in this draft; thread them as in fineAtT)
```
- Specialisations: R = 10108/10000 gives η ≤ 0.958 (check `(10000/10108)^4 ≤ 958/1000` by `decide`/`norm_num`-free rational arithmetic). R⁴ ≥ 5 gives η = 1/5.

## D4. Identification gaps [OPEN, Prover]

```lean
/-- G1: the repo's completed form B on spatial Wilson-loop polynomials equals the covariance
    of the (unique) infinite-time slab state at `width`, and `completedTime` is the one-step
    transfer (Markov) map of that state. -/
def G1_slabStateCovariance (width : Nat) : Prop

/-- G2: centred intrinsic expressions (`centeredExcitation`) are dense in VacuumComplement for
    the B-norm, so decay on Lipschitz local observables passes to all y. Expected routine
    (the repo builds VacuumComplement as this completion). -/
def G2_centredDense (width : Nat) : Prop
```

## D5. Certified single-link no-go [COMPUTED-CERT, rational; candidate `decide` lemma]

- Exact data: `computations/finite_box_2026_11_28/single_link_exact.py`.
- Statement: for the single-link block in temporal gauge, Σ_z K(z) ≥ (14/6)·m₁ with m₁ = E[½ tr U] ≥ 0.8643 > 3/7. So the DS sum is > 1 and `¬ DSCOB` for that family.
- Lean form: a rational truncated-sum inequality (S ≤ 11, tail ≤ 1.1e-16), provable by `decide` on `Q'` once the lower bound K(z) ≥ k₁ (Lemma K, linear response, §4) is stated as a hypothesis.

## D6. Gauge-quotient criterion (2026-11-29; `audits/FINITE-BOX-QUOTIENT-2026-11-29.md`) [definition]

```lean
/-- Block system for the non-gauge-fixed slab: influences measured in the boundary-penalised
    quotient metric rho_pen (gauge free at interior box vertices, cost c_u * d(1,g_u) at boundary
    vertices). Same combinatorial shape as `BlockSystem`; only the meaning of `influence` changes. -/
def DSCOB_pen (S : BlockSystem) (N : S.Site → Nat) (α : Q') : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∀ y : S.Site, RCle (sumList (S.blocks.map (fun B => S.influence B y))) (α * N y)
```
- `N y` = number of blocks containing a link of y's direction (per-direction normalisation).

## D7. Theorem Â [PROVED on paper; Lean OPEN]

```lean
def DSCOBpen_implies_CentredPowerDecay (S : BlockSystem) (N) (α R : Q') : Prop :=
  DSCOB_pen S N α → ∀ width, CentredPowerDecayVC hw0 hw1 width (1 / (R * R))
-- plumbing identical to `theoremA_plumbing` (D3)
```

## D8. New identification gap [OPEN, Prover]

```lean
/-- G3: the non-gauge-fixed slab measure restricted to gauge-invariant spatial Wilson-loop
    polynomials has the repo's OS form `completedInner` and transfer map `completedTime`
    (Gauss-law projection of the temporal-gauge transfer matrix). -/
def G3_nonGaugeFixedCarrier (width : Nat) : Prop
```
- Lemmas Q1–Q3, Q5 and Q6 are measure/metric statements with no repo counterpart. They are not Lean targets until a W1/probability layer exists.
