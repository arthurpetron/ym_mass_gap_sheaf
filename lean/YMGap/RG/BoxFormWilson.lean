/-
**G3 (part 2) — the repo's literal-width Wilson form is a `FormCore`, and the
generic completion/time/two-step objects are DEFINITIONALLY the repo's.**

* `wilsonCore hw0 hw1 width : FormCore` and `wilsonTime : TimeData (wilsonCore …)`
  built from the repo's proved laws (`intrinsicForm_*`, `advance`, …).
* `wilson_completedInner`, `wilson_completedTime`, `wilson_unitState` — `rfl`.
* `wilson_twoStep_iff` / `TS779_iff_core` — `Iff.rfl`: the repo's
  `WilsonVacuumSqTwoStepFactor` / `TS779` ARE the generic `TwoStepFactor` of this
  instance.  Hence a box form `(a,b,c)` that provides its own `FormCore`/`TimeData`
  gets a `TwoStepFactor` with the same meaning, and `bridge` reduces to comparing
  two `FormCore`s at the cube.

**G4, stated (not proved):** `CubeComparison_OPEN` (form level) and
`CubeTwoStepComparison_OPEN` (factor level), U(1)-true, for any box-form family
`boxCore : Box → FormCore`.  `cubeComparison_consistent`: both are satisfied when
the cube's box core is the Wilson core itself (so they are not vacuous/contradictory).

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxFormCore
import YMGap.RG.BoxGeometry
import YMGap.RG.WidthLadder

namespace YMGap.RG.BoxForm

set_option autoImplicit false

open YMGap.Constructive
open YMGap.Constructive.CReal
open YMGap.Continuum
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonIntrinsicForm
  (IntrinsicExpression chart chart_within unit chart_unit)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonIntrinsicSeminorm (sum difference)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonPhysicalTime
  (advance advance_zero advance_add chart_advance_unit)
open YMGap.Continuum.BF4WilsonAllNomeReflectedForm
  (intrinsicForm intrinsicForm_chart intrinsicForm_symm intrinsicForm_nonnegative)
open YMGap.Continuum.BF4WilsonAllNomeFormLaws
open YMGap.Continuum.BF4WilsonAllNomeCauchySchwarz (intrinsicForm_cauchySchwarz)
open YMGap.Continuum.BF4WilsonAllNomeSeminorm (distSq seminorm)
open YMGap.Continuum.BF4WilsonAllNomeTimeContraction
  (distSq_advance_contraction intrinsicForm_advance_contraction)
open YMGap.Continuum.BF4WilsonAllNomeTimeForm
  (intrinsicForm_time_sum intrinsicForm_oneStep_nonnegative)
open YMGap.Continuum.BF4WilsonAllNomeCompletedInner
open YMGap.Continuum.BF4WilsonAllNomeCompletedTime
open YMGap.Continuum.BF4WilsonAllNomeRGStepComposition (WilsonVacuumSqTwoStepFactor)
open YMGap.RG.WidthLadder (TS779)
open YMGap.RG.Robust3ScheduleTmin

variable {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q'))

/-- The repo's literal-width all-nome Wilson form as a `FormCore`. -/
def wilsonCore (width : Nat) : FormCore where
  Carrier := IntrinsicExpression width
  sum := sum
  difference := difference
  unit := unit width
  form := intrinsicForm hw0 hw1
  formCauchy := intrinsicFormCauchy hw0 hw1
  symm := intrinsicForm_symm hw0 hw1
  nonneg := intrinsicForm_nonnegative hw0 hw1
  sum_left := intrinsicForm_sum_left hw0 hw1
  difference_left := intrinsicForm_difference_left hw0 hw1
  cauchySchwarz := intrinsicForm_cauchySchwarz hw0 hw1
  unit_unit := intrinsicForm_unit_unit hw0 hw1

private theorem advanced_unit_right {width : Nat} (n : Nat) (x : IntrinsicExpression width) :
    Equiv (intrinsicForm hw0 hw1 x (advance n (unit width))) (intrinsicForm hw0 hw1 x (unit width)) := by
  let H := x.radius + n
  have hx : x.radius ≤ H := Nat.le_add_right _ _
  have hun : (advance n (unit width)).radius ≤ H := by
    change 0 + n ≤ H
    exact Nat.add_le_add_right (Nat.zero_le _) n
  have hu : (unit width).radius ≤ H := Nat.zero_le _
  have hl := intrinsicForm_chart hw0 hw1 x (advance n (unit width)) H hx hun
  have hr := intrinsicForm_chart hw0 hw1 x (unit width) H hx hu
  exact hl.trans (by have h := hr.symm; simp only [chart_advance_unit, chart_unit] at h ⊢; exact h)

private theorem advanced_unit_left {width : Nat} (n : Nat) (x : IntrinsicExpression width) :
    Equiv (intrinsicForm hw0 hw1 (advance n (unit width)) x) (intrinsicForm hw0 hw1 (unit width) x) :=
  (intrinsicForm_symm hw0 hw1 (advance n (unit width)) x).trans
    ((advanced_unit_right hw0 hw1 n x).trans (intrinsicForm_symm hw0 hw1 x (unit width)))

private theorem sub_congr {a b c d : CReal} (ha : Equiv a b) (hc : Equiv c d) :
    Equiv (sub a c) (sub b d) := Equiv_add ha (neg_congr hc)

private theorem sub_self_eqv_zero (a : CReal) : Equiv (sub a a) czero :=
  SumOfSquares.Equiv_of_approx_eqv (fun n => Q'.add_neg_self_eqv (a.approx n))

theorem wilson_unit_null {width : Nat} (n : Nat) :
    Equiv ((wilsonCore hw0 hw1 width).distSq (advance n (unit width)) (unit width)) czero := by
  change Equiv (distSq hw0 hw1 (advance n (unit width)) (unit width)) czero
  have haa := (advanced_unit_left hw0 hw1 n (advance n (unit width))).trans
    (advanced_unit_right hw0 hw1 n (unit width))
  have hau := advanced_unit_left hw0 hw1 n (unit width)
  have hua := advanced_unit_right hw0 hw1 n (unit width)
  exact (intrinsicForm_difference_diagonal hw0 hw1 (advance n (unit width)) (unit width)).trans
    ((sub_congr (sub_congr haa hau) (sub_congr hua (Equiv.refl _))).trans (sub_self_eqv_zero _))

/-- The repo's physical time as `TimeData`. -/
def wilsonTime (width : Nat) : TimeData (wilsonCore hw0 hw1 width) where
  advance := advance
  advance_zero := advance_zero
  advance_add := fun m n x => (advance_add m n x).symm
  distSq_contraction := distSq_advance_contraction hw0 hw1
  form_contraction := intrinsicForm_advance_contraction hw0 hw1
  time_sum := intrinsicForm_time_sum hw0 hw1
  oneStep_nonnegative := intrinsicForm_oneStep_nonnegative hw0 hw1
  unit_null := wilson_unit_null hw0 hw1

theorem wilson_seminorm (width : Nat) :
    (wilsonCore hw0 hw1 width).seminorm = seminorm hw0 hw1 (width := width) := rfl

theorem wilson_completion (width : Nat) :
    (wilsonCore hw0 hw1 width).Completion = Completion hw0 hw1 width := rfl

theorem wilson_completedInner (width : Nat) :
    (wilsonCore hw0 hw1 width).completedInner = completedInner hw0 hw1 (width := width) := rfl

theorem wilson_unitState (width : Nat) :
    (wilsonCore hw0 hw1 width).unitState = unitState hw0 hw1 width := rfl

theorem wilson_completedTime (width : Nat) :
    (wilsonTime hw0 hw1 width).completedTime = completedTime hw0 hw1 (width := width) := rfl

/-- **The repo's two-step factor is the generic one of the Wilson instance.** -/
theorem wilson_twoStep_iff (width : Nat) (a : Q') :
    (wilsonTime hw0 hw1 width).TwoStepFactor a ↔ WilsonVacuumSqTwoStepFactor hw0 hw1 width a :=
  Iff.rfl

/-- **`TS779` is the generic two-step factor of the Wilson core at `w = 779/1000`.** -/
theorem TS779_iff_core (W : Nat) (a : Q') :
    TS779 W a ↔ (wilsonTime (robust3ScheduleTmin.nome_pos 1)
      (robust3ScheduleTmin.nome_lt_one 1) W).TwoStepFactor a :=
  Iff.rfl

/-! ## G4 stated: the cube comparison -/

open YMGap.RG.Box3 (Box cube)

/-- **OPEN (G4, form level; U(1)-true).**  The box form of the cube `(W,W,W)` agrees
with the repo's form on the embedded intrinsic expressions. -/
def CubeComparison_OPEN (boxCore : Box → FormCore)
    (toBox : ∀ W : Nat, IntrinsicExpression W → (boxCore (cube W)).Carrier) : Prop :=
  ∀ (W : Nat) (x y : IntrinsicExpression W),
    Equiv ((boxCore (cube W)).form (toBox W x) (toBox W y))
      (intrinsicForm (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) x y)

/-- **OPEN (G4, factor level; U(1)-true).**  What `PinnedLadderModel.bridge` needs:
the box two-step factor at the cube is `TS779`. -/
def CubeTwoStepComparison_OPEN (boxCore : Box → FormCore)
    (boxTime : ∀ B, TimeData (boxCore B)) : Prop :=
  ∀ (W : Nat) (a : Q'), (boxTime (cube W)).TwoStepFactor a ↔ TS779 W a

/-- The cube-size-indexed Wilson core (only the cube's extent is used). -/
def wilsonBoxCore (B : Box) : FormCore :=
  wilsonCore (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) B.hi.x

def wilsonBoxTime (B : Box) : TimeData (wilsonBoxCore B) :=
  wilsonTime (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) B.hi.x

/-- The identity embedding into the Wilson cube core. -/
def wilsonToBox (W : Nat) (x : IntrinsicExpression W) : (wilsonBoxCore (cube W)).Carrier := by
  unfold wilsonBoxCore wilsonCore
  exact x

/-- **Consistency:** both G4 statements hold for the Wilson core itself, so they are
satisfiable; the real G4 is to prove them for the anisotropic box Gibbs form. -/
theorem cubeComparison_consistent :
    CubeComparison_OPEN wilsonBoxCore wilsonToBox ∧
      CubeTwoStepComparison_OPEN wilsonBoxCore wilsonBoxTime :=
  ⟨fun _ _ _ => Equiv.refl _, fun _ _ => Iff.rfl⟩

end YMGap.RG.BoxForm

#check @YMGap.RG.BoxForm.wilsonCore
#check @YMGap.RG.BoxForm.wilsonTime
#check @YMGap.RG.BoxForm.wilson_completedInner
#check @YMGap.RG.BoxForm.wilson_completedTime
#check @YMGap.RG.BoxForm.wilson_twoStep_iff
#check @YMGap.RG.BoxForm.TS779_iff_core
#check @YMGap.RG.BoxForm.CubeComparison_OPEN
#check @YMGap.RG.BoxForm.CubeTwoStepComparison_OPEN
#check @YMGap.RG.BoxForm.cubeComparison_consistent
#print axioms YMGap.RG.BoxForm.wilsonCore
#print axioms YMGap.RG.BoxForm.wilsonTime
#print axioms YMGap.RG.BoxForm.wilson_seminorm
#print axioms YMGap.RG.BoxForm.wilson_completedInner
#print axioms YMGap.RG.BoxForm.wilson_completedTime
#print axioms YMGap.RG.BoxForm.wilson_twoStep_iff
#print axioms YMGap.RG.BoxForm.TS779_iff_core
#print axioms YMGap.RG.BoxForm.cubeComparison_consistent
