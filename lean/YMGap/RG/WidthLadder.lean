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
open YMGap.Continuum.BF4WilsonAllNomeCompletedInner (completedInner unitState unitState_norm_one)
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
