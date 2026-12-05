/-
# Width ladder and gluing on the real carrier at `w = 779/1000` (reductions only)

**Label: PROVED bookkeeping reductions, exact-rational facts, and NAMED OPEN hypotheses.  The ladder
inputs are U(1)-FALSE at the matched coupling; the implications are group-blind plumbing.  NOT gap
evidence; NO chart change; NOT chart closure.**  Additive; every existing module is untouched.
Source: the box shadow-carrier round `weekly_20261130_lift` (candidates W4/W5/O1/O7, `Core.lean` K3,
K4, K5), re-stated here on the REAL width-`W` carrier in the convention of `fineAtTmin`.

* `TS779 w a` is the real two-step factor `WilsonVacuumSqTwoStepFactor` at the nome index `1`
  (`779/1000`) at spatial width `w`.  `hfine_Tmin_779_eta_OPEN η` is exactly `∀ w, TS779 w η`
  (`hfine_eta_iff_width`).
* OPEN inputs (Prop defs, not axioms): `LadderBase_OPEN η0` (two-step factor `η0` at width `1`),
  `LadderDoubling_OPEN δ` (`TS779 (2^k) a → TS779 (2^(k+1)) (a + δ k)`), `WidthMono_OPEN`
  (a smaller width inherits the factor of a larger one), `WidthGluing_OPEN η` (lossless gluing
  `W1, W2 ↦ W1 + W2`).  None is a known theorem; the ladder budget is the whole non-abelian content.
* PROVED: `ladder_dyadic`, `hfine_eta_of_ladder` (any `η`, budget `η0 + Σδ ≤ η`), `T5_of_ladder`
  (`η = 1/5`, `hfine_Tmin_779_OPEN`), `hfine_eta958_of_ladder` and `hfine_etaV_of_ladder` (the
  `958/1000` budget, feeding `RouteG.robust3TminV_floor_width_uniform`), `hfine_eta_of_gluing`.
* Exact rational curvature thresholds (decide) for the free-carrier constants `w⁸, w¹²` and the
  required retention `34/100` (`η = 1/5`), `11/1000` (`η = 958/1000`).  These are statements about
  exact rationals only; `CurvatureRetention_OPEN` is a labelled OPEN placeholder and NO curvature
  claim about the interacting slab is made or derived.

Re-based ladder (added): the base is at width `2` (`LadderBase2_OPEN`), doubling from `k = 1`
(`LadderDoublingFrom1_OPEN`), monotonicity from width `2` (`WidthMonoFrom2_OPEN`); `hfine_eta_of_ladder2`
concludes `∀ W ≥ 2`, and `hfine_eta_of_from2` states exactly what remains at widths `0, 1`.  Finding
(widths `0, 1`): `TS779 w a` has no width case split; it is `∀ y ∈ VacuumComplement, B(T²y,T²y) ≤
a·B(y,y)`.  Only `a ≥ 1` is trivial (`TS779_of_one_le`, for every width).  `baseLinks 0` has `3`
links (a tree: every closed word is backtracking, so the width-0 carrier plausibly collapses to
constants and `TS779 0 a` would hold for all `a ≥ 0`), but that is NOT proved here (it needs the
reflected Haar form on all intrinsic expressions at width 0); `baseLinks 1` has `24` links
(the cube `[0,1]³` with its `12` internal edges, so nontrivial loops exist) and is not trivial.

Real-carrier vs shadow (checked): (i) the shadow `CPD` uses `B U U`; the real carrier has
`completedInner (unitState) (unitState) = RCone'` for every width and nome (`unit_norm_eq_RCone'`),
so the two agree exactly (the shadow's normalisation hypothesis holds on the real carrier); the
ladder statements below do not use `CPD` at all.  (ii) The real width is `Nat` at the nome index
`1` of `fineAtTmin W 0 _`, i.e. `W 1`; widths `0` and `1` are well-typed (`unit`, `unitState` exist
for every `Nat`) but are degenerate boxes (the audit's full-angular words need width `≥ 2`), so
the base cases `LadderBase_OPEN` at width `1` and the gluing base widths `0, 1` are OPEN inputs and are
NOT claims about nondegenerate physics.  (iii) The shadow no-go candidates W15/W16 quantify over
abstract carriers/families and have no content for the single real family; not ported.

Mathlib-free; constructive, none of the banned tactics or axioms; axioms within `propext`,
`Quot.sound`.
-/

import YMGap.RG.RouteG

namespace YMGap.RG.WidthLadder

set_option autoImplicit false

open YMGap.Constructive YMGap.Constructive.CReal
open YMGap.Continuum.BF4WilsonAllNomeCompletedInner
  (completedInner completedInner_nonnegative unitState unitState_norm_one)
open YMGap.Continuum.BF4WilsonAllNomeCompletedTime (completedInner_time_contraction)
open YMGap.Continuum.BF4WilsonAllNomeRGStepComposition (WilsonVacuumSqTwoStepFactor)
open YMGap.RG.Robust3CrossStrongTier (twoStepFactor_mono)
open YMGap.RG.Robust3ScheduleTmin
open YMGap.RG.RouteG

/-! ## The real width-indexed two-step factor -/

/-- Two-step factor `a` at spatial width `w` and the `T_min` crossover nome `779/1000` (nome index
`1`): the real `WilsonVacuumSqTwoStepFactor`. -/
def TS779 (w : Nat) (a : Q') : Prop :=
  WilsonVacuumSqTwoStepFactor (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) w a

/-- `fineAtTmin W 0 a` is `TS779 (W 1) a` (definitional). -/
theorem fineAtTmin_zero_iff (W : Nat → Nat) (a : Q') : fineAtTmin W 0 a ↔ TS779 (W 1) a := Iff.rfl

/-- The factor is monotone in `a` (PROVED). -/
theorem TS779_mono {w : Nat} {a b : Q'} (h : a ≤ b) : TS779 w a → TS779 w b :=
  twoStepFactor_mono _ _ _ h

/-- `hfine_Tmin_779_eta_OPEN η` is exactly the width-wise statement `∀ w, TS779 w η` (PROVED). -/
theorem hfine_eta_iff_width (η : Q') : hfine_Tmin_779_eta_OPEN η ↔ ∀ w, TS779 w η :=
  ⟨fun h w => h (fun _ => w), fun h W => h (W 1)⟩

/-- The real carrier is normalised at the unit state: `B(U, U) = RCone'` at every width and nome
(so the shadow's `B U U` and the repo's `RCone'` agree). -/
theorem unit_norm_eq_RCone' {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (width : Nat) :
    completedInner hw0 hw1 (unitState hw0 hw1 width) (unitState hw0 hw1 width) =
      YMGap.RG.Step0DobrushinUniform.RCone' :=
  unitState_norm_one hw0 hw1 width

/-! ## OPEN ladder inputs (Prop defs; not axioms) -/

/-- **OPEN (a), base:** the real two-step factor `η0` at width `1`, nome `779/1000`.  Width `1` is a
degenerate box.  U(1)-true for a suitable `η0` (any finite box is gapped); the content is the budget. -/
def LadderBase_OPEN (η0 : Q') : Prop := TS779 1 η0

/-- **OPEN (b), doubling loss:** `TwoStep(2^k) a → TwoStep(2^(k+1)) (a + δ k)`.  U(1)-FALSE in the
sense that no summable budget can hold for the matched U(1) (its photon gap closes like `1/W`). -/
def LadderDoubling_OPEN (δ : Nat → Q') : Prop :=
  ∀ (k : Nat) (a : Q'), TS779 (2 ^ k) a → TS779 (2 ^ (k + 1)) (a + δ k)

/-- **OPEN (c), width monotonicity:** a smaller width inherits the factor of a larger one.  Not a
known theorem for the real transfer operator. -/
def WidthMono_OPEN : Prop :=
  ∀ (W W' : Nat) (a : Q'), W ≤ W' → TS779 W' a → TS779 W a

/-- **OPEN, lossless gluing at factor `η`:** `W1, W2 ↦ W1 + W2`.  U(1)-FALSE at `η < 1`. -/
def WidthGluing_OPEN (η : Q') : Prop :=
  ∀ (W1 W2 : Nat), TS779 W1 η → TS779 W2 η → TS779 (W1 + W2) η

/-! ## The ladder -/

/-- Partial sums `Σ_{i<k} δ i`. -/
def ladderSum (δ : Nat → Q') : Nat → Q'
  | 0 => 0
  | k + 1 => ladderSum δ k + δ k

/-- **Dyadic ladder (PROVED):** base and doubling give `TwoStep (2^k) (η0 + Σ_{i<k} δ i)`. -/
theorem ladder_dyadic (η0 : Q') (δ : Nat → Q') (hbase : LadderBase_OPEN η0)
    (hstep : LadderDoubling_OPEN δ) :
    ∀ k : Nat, TS779 (2 ^ k) (η0 + ladderSum δ k) := by
  intro k
  induction k with
  | zero =>
    show TS779 1 (η0 + 0)
    rw [Q'.add_zero']; exact hbase
  | succ k ih =>
    exact TS779_mono (Q'.le_of_eqv (Q'.add_assoc_eqv η0 (ladderSum δ k) (δ k))) (hstep k _ ih)

private theorem lt_two_pow_ladder (n : Nat) : n < 2 ^ n := Nat.lt_two_pow_self

/-- **`hfine_Tmin_779_eta_OPEN η` from a width ladder (PROVED), for any `η`.**  Base, doubling losses,
budget `η0 + Σ_{i<k} δ i ≤ η` for all `k`, and width monotonicity give the width-uniform factor `η`. -/
theorem hfine_eta_of_ladder (η η0 : Q') (δ : Nat → Q') (hbase : LadderBase_OPEN η0)
    (hstep : LadderDoubling_OPEN δ) (hbudget : ∀ k, η0 + ladderSum δ k ≤ η)
    (hmono : WidthMono_OPEN) : hfine_Tmin_779_eta_OPEN η := by
  refine (hfine_eta_iff_width η).mpr ?_
  intro W
  exact hmono W (2 ^ W) η (Nat.le_of_lt (lt_two_pow_ladder W))
    (TS779_mono (hbudget W) (ladder_dyadic η0 δ hbase hstep W))

/-- **`T5_of_ladder` (PROVED):** budget `≤ 1/5` gives the original OPEN head input. -/
theorem T5_of_ladder (η0 : Q') (δ : Nat → Q') (hbase : LadderBase_OPEN η0)
    (hstep : LadderDoubling_OPEN δ)
    (hbudget : ∀ k, η0 + ladderSum δ k ≤ Q'.mkPos 1 5 (by decide))
    (hmono : WidthMono_OPEN) : hfine_Tmin_779_OPEN :=
  hfine_Tmin_of_eta (hfine_eta_of_ladder _ η0 δ hbase hstep hbudget hmono)

/-- The `958/1000` budget (PROVED). -/
theorem hfine_eta958_of_ladder (η0 : Q') (δ : Nat → Q') (hbase : LadderBase_OPEN η0)
    (hstep : LadderDoubling_OPEN δ)
    (hbudget : ∀ k, η0 + ladderSum δ k ≤ Q'.mkPos 958 1000 (by decide))
    (hmono : WidthMono_OPEN) : hfine_Tmin_779_eta_OPEN (Q'.mkPos 958 1000 (by decide)) :=
  hfine_eta_of_ladder _ η0 δ hbase hstep hbudget hmono

/-- The `958/1000` budget gives the exact head input `etaV = 479/500` of
`RouteG.robust3TminV_floor_width_uniform` (PROVED). -/
theorem hfine_etaV_of_ladder (η0 : Q') (δ : Nat → Q') (hbase : LadderBase_OPEN η0)
    (hstep : LadderDoubling_OPEN δ)
    (hbudget : ∀ k, η0 + ladderSum δ k ≤ Q'.mkPos 958 1000 (by decide))
    (hmono : WidthMono_OPEN) : hfine_Tmin_779_eta_OPEN etaV :=
  hfine_Tmin_eta_mono (by decide : Q'.mkPos 958 1000 (by decide) ≤ etaV)
    (hfine_eta958_of_ladder η0 δ hbase hstep hbudget hmono)

/-- **Gluing corollary (PROVED):** lossless gluing plus the base widths `0` and `1` give the
width-uniform factor `η`.  Widths `0, 1` are degenerate boxes; both are OPEN inputs. -/
theorem hfine_eta_of_gluing (η : Q') (h0 : TS779 0 η) (h1 : TS779 1 η)
    (hglue : WidthGluing_OPEN η) : hfine_Tmin_779_eta_OPEN η := by
  refine (hfine_eta_iff_width η).mpr ?_
  intro W
  induction W with
  | zero => exact h0
  | succ W ih => exact hglue W 1 ih h1

/-! ## Exact rational curvature thresholds (decide) -/

/-- The nome `779/1000` as an exact rational. -/
def w779Q : Q' := Q'.mkPos 779 1000 (by decide)

theorem w779Q_eq_nome : w779Q = r3NomeTmin 1 := r3NomeTmin_one.symm

/-- `w⁸ ≤ 1/5` (`w = 779/1000`; `w⁸ ≈ 0.1356`). -/
theorem w779_pow8_le_fifth : w779Q ^ 8 ≤ Q'.mkPos 1 5 (by decide) := by decide

/-- `¬ w⁸ ≤ 1/12`: the free-carrier factor `w⁸` fails the old step-4 target `1/12`. -/
theorem w779_pow8_not_le_twelfth : ¬ (w779Q ^ 8 ≤ Q'.mkPos 1 12 (by decide)) := by decide

/-- `w¹² ≤ 1/5` (`w¹² ≈ 0.0499`). -/
theorem w779_pow12_le_fifth : w779Q ^ 12 ≤ Q'.mkPos 1 5 (by decide) := by decide

/-- `(1 − 34/100)⁴ ≤ 1/5`: a per-link retention `34/100` gives the factor `1/5`. -/
theorem retention34_pow4_le_fifth :
    ((1 : Q') - Q'.mkPos 34 100 (by decide)) ^ 4 ≤ Q'.mkPos 1 5 (by decide) := by decide

/-- `(1 − 11/1000)⁴ ≤ 958/1000`: a per-link retention `11/1000` gives the factor `958/1000`. -/
theorem retention11_pow4_le_958 :
    ((1 : Q') - Q'.mkPos 11 1000 (by decide)) ^ 4 ≤ Q'.mkPos 958 1000 (by decide) := by decide

/-- `34/100 ≤ 1 − w²`: the free SU(2) per-link curvature `1 − w² ≈ 0.393` exceeds the retention
`34/100` needed at `η = 1/5`.  A statement about the exact rational `1 − w²` only (not about the
interacting slab). -/
theorem retention34_le_free_curvature :
    Q'.mkPos 34 100 (by decide) ≤ (1 : Q') - w779Q ^ 2 := by decide

/-- **OPEN placeholder, no content.**  `CurvatureRetention_OPEN Retained κ` is meant to say that the
INTERACTING width-`W` slab Gibbs measure retains per-link (orbit-metric) contraction curvature `≥ κ`,
uniformly in `W`; `Retained` is an abstract predicate because the library has no vocabulary for
Ollivier–Wasserstein curvature of the interacting slab.  The numerical facts above only say how much
retention would suffice (`κ = 34/100` for `η = 1/5`, `11/1000` for `958/1000`, via the free-carrier
formula `(1 − κ)⁴`); NO implication from this hypothesis to any two-step factor is stated or proved
here, and no curvature claim about the interacting slab is made.  Not an axiom. -/
def CurvatureRetention_OPEN (Retained : Q' → Prop) (κ : Q') : Prop := Retained κ

/-! ## Re-based ladder at width 2 (widths 0 and 1 are degenerate boxes) -/

/-- **Trivial values of the factor (PROVED).**  Every `a ≥ 1` is a two-step factor at EVERY width,
from the constant-one contraction `completedInner_time_contraction` (no gap content).  Nothing
smaller than `1` is trivial at any width that this module can prove (see the module notes). -/
theorem TS779_of_one_le {w : Nat} {a : Q'} (ha : (1 : Q') ≤ a) : TS779 w a := fun y => by
  have hc := completedInner_time_contraction (robust3ScheduleTmin.nome_pos 1)
    (robust3ScheduleTmin.nome_lt_one 1) 2 y.val
  have hm := RCscale_mono_scalar ha
    (completedInner_nonnegative (robust3ScheduleTmin.nome_pos 1)
      (robust3ScheduleTmin.nome_lt_one 1) y.val)
  rw [RCscale_one] at hm
  exact RCle_trans hc hm

/-- **OPEN (a2), base at width 2:** the real two-step factor `η0` at width `2 = 2^1` (the first
nondegenerate box: `baseLinks 2` has `81` links, `baseLinks 1` has `24`, `baseLinks 0` has `3`). -/
def LadderBase2_OPEN (η0 : Q') : Prop := TS779 2 η0

/-- **OPEN (b'), doubling loss from `k = 1`:** `TwoStep(2^k) a → TwoStep(2^(k+1)) (a + δ k)`. -/
def LadderDoublingFrom1_OPEN (δ : Nat → Q') : Prop :=
  ∀ (k : Nat) (a : Q'), 1 ≤ k → TS779 (2 ^ k) a → TS779 (2 ^ (k + 1)) (a + δ k)

/-- **OPEN (c'), width monotonicity from width 2:** a width `W ≥ 2` inherits the factor of any
larger width. -/
def WidthMonoFrom2_OPEN : Prop :=
  ∀ (W W' : Nat) (a : Q'), 2 ≤ W → W ≤ W' → TS779 W' a → TS779 W a

/-- Partial sums from `k = 1`: `ladderSumFrom1 δ n = Σ_{k=1}^{n} δ k`. -/
def ladderSumFrom1 (δ : Nat → Q') (n : Nat) : Q' := ladderSum (fun i => δ (i + 1)) n

/-- **Ladder from width 2 (PROVED):** `TwoStep (2^(n+1)) (η0 + Σ_{k=1}^{n} δ k)` for all `n`. -/
theorem ladder_dyadic2 (η0 : Q') (δ : Nat → Q') (hbase : LadderBase2_OPEN η0)
    (hstep : LadderDoublingFrom1_OPEN δ) :
    ∀ n : Nat, TS779 (2 ^ (n + 1)) (η0 + ladderSumFrom1 δ n) := by
  intro n
  induction n with
  | zero =>
    show TS779 2 (η0 + 0)
    rw [Q'.add_zero']; exact hbase
  | succ n ih =>
    exact TS779_mono
      (Q'.le_of_eqv (Q'.add_assoc_eqv η0 (ladderSumFrom1 δ n) (δ (n + 1))))
      (hstep (n + 1) _ (Nat.succ_le_succ (Nat.zero_le n)) ih)

private theorem le_two_pow_succ_ladder (n : Nat) : n ≤ 2 ^ (n + 1) :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))

/-- **Width-uniform factor for all widths `≥ 2` from the re-based ladder (PROVED), any `η`.**
Budget over the partial sums from `k = 1`: `η0 + Σ_{k=1}^{n} δ k ≤ η`. -/
theorem hfine_eta_of_ladder2 (η η0 : Q') (δ : Nat → Q') (hbase : LadderBase2_OPEN η0)
    (hstep : LadderDoublingFrom1_OPEN δ) (hbudget : ∀ n, η0 + ladderSumFrom1 δ n ≤ η)
    (hmono : WidthMonoFrom2_OPEN) : ∀ W : Nat, 2 ≤ W → TS779 W η := fun W hW =>
  hmono W (2 ^ (W + 1)) η hW (le_two_pow_succ_ladder W)
    (TS779_mono (hbudget W) (ladder_dyadic2 η0 δ hbase hstep W))

/-- The `1/5` specialisation (PROVED). -/
theorem T5_of_ladder2 (η0 : Q') (δ : Nat → Q') (hbase : LadderBase2_OPEN η0)
    (hstep : LadderDoublingFrom1_OPEN δ)
    (hbudget : ∀ n, η0 + ladderSumFrom1 δ n ≤ Q'.mkPos 1 5 (by decide))
    (hmono : WidthMonoFrom2_OPEN) : ∀ W : Nat, 2 ≤ W → TS779 W (Q'.mkPos 1 5 (by decide)) :=
  hfine_eta_of_ladder2 _ η0 δ hbase hstep hbudget hmono

/-- The `958/1000` specialisation (PROVED). -/
theorem hfine_eta958_of_ladder2 (η0 : Q') (δ : Nat → Q') (hbase : LadderBase2_OPEN η0)
    (hstep : LadderDoublingFrom1_OPEN δ)
    (hbudget : ∀ n, η0 + ladderSumFrom1 δ n ≤ Q'.mkPos 958 1000 (by decide))
    (hmono : WidthMonoFrom2_OPEN) :
    ∀ W : Nat, 2 ≤ W → TS779 W (Q'.mkPos 958 1000 (by decide)) :=
  hfine_eta_of_ladder2 _ η0 δ hbase hstep hbudget hmono

/-- **Exactly what is still needed at widths `0` and `1` (PROVED):** the widths `≥ 2` together with
`TS779 0 η` and `TS779 1 η` give the full head input. -/
theorem hfine_eta_of_from2 (η : Q') (h2 : ∀ W : Nat, 2 ≤ W → TS779 W η)
    (h0 : TS779 0 η) (h1 : TS779 1 η) : hfine_Tmin_779_eta_OPEN η := by
  refine (hfine_eta_iff_width η).mpr ?_
  intro W
  match W with
  | 0 => exact h0
  | 1 => exact h1
  | W + 2 => exact h2 (W + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le W)))

/-- Full composition (PROVED): re-based ladder plus the two small widths. -/
theorem hfine_eta_of_ladder2_full (η η0 : Q') (δ : Nat → Q') (hbase : LadderBase2_OPEN η0)
    (hstep : LadderDoublingFrom1_OPEN δ) (hbudget : ∀ n, η0 + ladderSumFrom1 δ n ≤ η)
    (hmono : WidthMonoFrom2_OPEN) (h0 : TS779 0 η) (h1 : TS779 1 η) :
    hfine_Tmin_779_eta_OPEN η :=
  hfine_eta_of_from2 η (hfine_eta_of_ladder2 η η0 δ hbase hstep hbudget hmono) h0 h1

/-- The original `1/5` head input from the re-based ladder plus widths `0, 1` (PROVED). -/
theorem T5_of_ladder2_full (η0 : Q') (δ : Nat → Q') (hbase : LadderBase2_OPEN η0)
    (hstep : LadderDoublingFrom1_OPEN δ)
    (hbudget : ∀ n, η0 + ladderSumFrom1 δ n ≤ Q'.mkPos 1 5 (by decide))
    (hmono : WidthMonoFrom2_OPEN) (h0 : TS779 0 (Q'.mkPos 1 5 (by decide)))
    (h1 : TS779 1 (Q'.mkPos 1 5 (by decide))) : hfine_Tmin_779_OPEN :=
  hfine_Tmin_of_eta (hfine_eta_of_ladder2_full _ η0 δ hbase hstep hbudget hmono h0 h1)

/-- The `958/1000` budget feeding `RouteG.robust3TminV_floor_width_uniform` (PROVED). -/
theorem hfine_etaV_of_ladder2_full (η0 : Q') (δ : Nat → Q') (hbase : LadderBase2_OPEN η0)
    (hstep : LadderDoublingFrom1_OPEN δ)
    (hbudget : ∀ n, η0 + ladderSumFrom1 δ n ≤ Q'.mkPos 958 1000 (by decide))
    (hmono : WidthMonoFrom2_OPEN) (h0 : TS779 0 (Q'.mkPos 958 1000 (by decide)))
    (h1 : TS779 1 (Q'.mkPos 958 1000 (by decide))) : hfine_Tmin_779_eta_OPEN etaV :=
  hfine_Tmin_eta_mono (by decide : Q'.mkPos 958 1000 (by decide) ≤ etaV)
    (hfine_eta_of_ladder2_full _ η0 δ hbase hstep hbudget hmono h0 h1)

/-- The old width-1 ladder inputs imply the re-based ones (PROVED), so the old statements are kept
and the new ones are weaker inputs on the doubling and the monotonicity. -/
theorem LadderDoublingFrom1_of_doubling {δ : Nat → Q'} (h : LadderDoubling_OPEN δ) :
    LadderDoublingFrom1_OPEN δ := fun k a _ => h k a

theorem WidthMonoFrom2_of_mono (h : WidthMono_OPEN) : WidthMonoFrom2_OPEN :=
  fun W W' a _ => h W W' a

end YMGap.RG.WidthLadder

#print axioms YMGap.RG.WidthLadder.fineAtTmin_zero_iff
#print axioms YMGap.RG.WidthLadder.TS779_mono
#print axioms YMGap.RG.WidthLadder.hfine_eta_iff_width
#print axioms YMGap.RG.WidthLadder.unit_norm_eq_RCone'
#print axioms YMGap.RG.WidthLadder.ladder_dyadic
#print axioms YMGap.RG.WidthLadder.hfine_eta_of_ladder
#print axioms YMGap.RG.WidthLadder.T5_of_ladder
#print axioms YMGap.RG.WidthLadder.hfine_eta958_of_ladder
#print axioms YMGap.RG.WidthLadder.hfine_etaV_of_ladder
#print axioms YMGap.RG.WidthLadder.hfine_eta_of_gluing
#print axioms YMGap.RG.WidthLadder.w779Q_eq_nome
#print axioms YMGap.RG.WidthLadder.w779_pow8_le_fifth
#print axioms YMGap.RG.WidthLadder.w779_pow8_not_le_twelfth
#print axioms YMGap.RG.WidthLadder.w779_pow12_le_fifth
#print axioms YMGap.RG.WidthLadder.retention34_pow4_le_fifth
#print axioms YMGap.RG.WidthLadder.retention11_pow4_le_958
#print axioms YMGap.RG.WidthLadder.retention34_le_free_curvature
#print axioms YMGap.RG.WidthLadder.TS779
#print axioms YMGap.RG.WidthLadder.LadderBase_OPEN
#print axioms YMGap.RG.WidthLadder.LadderDoubling_OPEN
#print axioms YMGap.RG.WidthLadder.WidthMono_OPEN
#print axioms YMGap.RG.WidthLadder.WidthGluing_OPEN
#print axioms YMGap.RG.WidthLadder.ladderSum
#print axioms YMGap.RG.WidthLadder.w779Q
#print axioms YMGap.RG.WidthLadder.CurvatureRetention_OPEN
#print axioms YMGap.RG.WidthLadder.TS779_of_one_le
#print axioms YMGap.RG.WidthLadder.LadderBase2_OPEN
#print axioms YMGap.RG.WidthLadder.LadderDoublingFrom1_OPEN
#print axioms YMGap.RG.WidthLadder.WidthMonoFrom2_OPEN
#print axioms YMGap.RG.WidthLadder.ladderSumFrom1
#print axioms YMGap.RG.WidthLadder.ladder_dyadic2
#print axioms YMGap.RG.WidthLadder.hfine_eta_of_ladder2
#print axioms YMGap.RG.WidthLadder.T5_of_ladder2
#print axioms YMGap.RG.WidthLadder.hfine_eta958_of_ladder2
#print axioms YMGap.RG.WidthLadder.hfine_eta_of_from2
#print axioms YMGap.RG.WidthLadder.hfine_eta_of_ladder2_full
#print axioms YMGap.RG.WidthLadder.T5_of_ladder2_full
#print axioms YMGap.RG.WidthLadder.hfine_etaV_of_ladder2_full
#print axioms YMGap.RG.WidthLadder.LadderDoublingFrom1_of_doubling
#print axioms YMGap.RG.WidthLadder.WidthMonoFrom2_of_mono
