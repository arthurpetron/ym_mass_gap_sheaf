/-
**G4e — box time, `CubeTwoStepComparison_OPEN`, and `bridge_of_box`.**

* `boxCubeTime hw0 hw1 W : TimeData (boxCubeCore hw0 hw1 W)` — time acts on chart labels by the
  repo's `advance` (radius `+n`, expression unchanged).  On box observables this is the box time
  shift of the `toBox` observable inside the padded box window: `boxSeq_advance` shows the box form
  of `(x, advance n y)` is the limit of BOX Gibbs scalars `boxScalar` of the charts
  `chart M x`, `chart (M−n) y` (`M = max rₓ (r_y+n)`), i.e. `y` placed `n` steps later relative to
  `x` in the box window.  The `TimeData` laws are transported from the repo through
  `boxCubeForm_eqv`.
* `iso`  : `FormIsometry (wilsonCore W) (boxCubeCore W)` (identity on chart labels; form preserved
  by `boxCubeForm_eqv`), `iso'` its reverse.
* `boxTwoStep_def` — the box hypothesis, displayed (`Iff.rfl`): a statement about the completion of the
  BOX form `boxCubeForm` (pairing = limit of box Haar integrals `boxScalar`) and its completed box time.
* **`bridge_of_box W a : (boxTimeFamily (cube W)).TwoStepFactor a → TS779 W a`** — via
  `FormIsometry.twoStep_of_isometry iso`.
* `ts779_to_box`, **`cubeTwoStep : CubeTwoStepComparison_OPEN boxCoreFamily boxTimeFamily`**.

The hypothesis of `bridge_of_box` is NOT definitionally `TS779`: its completed inner product is built
from `boxCubeForm`, whose approximants are `boxScalar` = box window form `∫ Θ(toBoxC e)·toBoxC f·W_chain`
(quaternion Haar on the padded box carrier `NB N H`) times the inverse box partition; the identification
with `intrinsicForm` is the theorem `BoxChain.boxScalar_eq` (Haar transport), carried through
`FormIsometry`.  Honesty: the carrier is `IntrinsicExpression W` and the Cauchy modulus/sampling indices
of `boxCubeForm` are the repo's (`originalJointCauchy`).

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxCubeForm
import YMGap.RG.BoxFormIsometry

namespace YMGap.RG.BoxCube

set_option autoImplicit false

open YMGap.Constructive
open YMGap.Constructive.CReal
open YMGap.Continuum
open YMGap.RG.Box3 (Box cube)
open YMGap.RG.BoxForm
open YMGap.RG.BoxChain (boxScalar)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonIntrinsicForm (IntrinsicExpression chart unit)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonPhysicalTime (advance chart_advance)
open YMGap.RG.WidthLadder (TS779)
open YMGap.RG.Robust3ScheduleTmin

section Time

variable {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (W : Nat)

/-- **The repo form → box form isometry** (identity on chart labels). -/
def iso : FormIsometry (wilsonCore hw0 hw1 W) (boxCubeCore hw0 hw1 W) where
  map := fun x => x
  form_eqv := fun x y => boxCubeForm_eqv hw0 hw1 x y
  unit_null := (boxCubeCore hw0 hw1 W).distSq_refl _

/-- The reverse isometry (box form → repo form). -/
def iso' : FormIsometry (boxCubeCore hw0 hw1 W) (wilsonCore hw0 hw1 W) where
  map := fun x => x
  form_eqv := fun x y => (boxCubeForm_eqv hw0 hw1 x y).symm
  unit_null := (wilsonCore hw0 hw1 W).distSq_refl _

/-- **Box time** on the box cube core (laws transported through `boxCubeForm_eqv`). -/
def boxCubeTime : TimeData (boxCubeCore hw0 hw1 W) where
  advance := advance
  advance_zero := (wilsonTime hw0 hw1 W).advance_zero
  advance_add := (wilsonTime hw0 hw1 W).advance_add
  distSq_contraction := fun n x y => leEv_trans (leEv_of_equiv ((iso hw0 hw1 W).distSq_eqv _ _))
    (leEv_trans ((wilsonTime hw0 hw1 W).distSq_contraction n x y)
      (leEv_of_equiv ((iso hw0 hw1 W).distSq_eqv x y).symm))
  form_contraction := fun n x => leEv_trans (leEv_of_equiv (boxCubeForm_eqv hw0 hw1 _ _))
    (leEv_trans ((wilsonTime hw0 hw1 W).form_contraction n x)
      (leEv_of_equiv (boxCubeForm_eqv hw0 hw1 x x).symm))
  time_sum := fun m n x y => (boxCubeForm_eqv hw0 hw1 _ _).trans
    (((wilsonTime hw0 hw1 W).time_sum m n x y).trans (boxCubeForm_eqv hw0 hw1 _ _).symm)
  oneStep_nonnegative := fun x => leEv_trans ((wilsonTime hw0 hw1 W).oneStep_nonnegative x)
    (leEv_of_equiv (boxCubeForm_eqv hw0 hw1 _ _).symm)
  unit_null := fun n => ((iso hw0 hw1 W).distSq_eqv _ _).trans ((wilsonTime hw0 hw1 W).unit_null n)

/-- **Box time on box observables**: the box Gibbs scalars of `(x, advance n y)` are those of the
charts `chart M x`, `chart (M−n) y` — `y`'s box observable shifted `n` steps in the box window. -/
theorem boxSeq_advance {W : Nat} (x y : IntrinsicExpression W) (n s : Nat) :
    boxSeq hw0 hw1 x (advance n y) s =
      boxScalar hw0 hw1 W (max x.radius (y.radius + n)) s
        (chart (max x.radius (y.radius + n)) x) (chart (max x.radius (y.radius + n) - n) y) := by
  unfold boxSeq
  rw [chart_advance]
  rfl

end Time

/-- Box time family (cube width `B.hi.x`). -/
def boxTimeFamily (B : Box) : TimeData (boxCoreFamily B) :=
  boxCubeTime (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) B.hi.x

/-- **The box hypothesis, displayed**: the completed BOX inner product (completion of `boxCubeForm`)
of the completed BOX time step. -/
theorem boxTwoStep_def (W : Nat) (a : Q') :
    (boxTimeFamily (cube W)).TwoStepFactor a ↔
      ∀ y : TimeData.VacuumComplement (boxCoreFamily (cube W)),
        RCle ((boxCoreFamily (cube W)).completedInner ((boxTimeFamily (cube W)).completedTime 2 y.val)
            ((boxTimeFamily (cube W)).completedTime 2 y.val))
          (RCscale a ((boxCoreFamily (cube W)).completedInner y.val y.val)) :=
  Iff.rfl

/-- **G4 payoff — `bridge_of_box`**: a two-step factor of the box Gibbs form at the cube gives `TS779`. -/
theorem bridge_of_box (W : Nat) (a : Q') :
    (boxTimeFamily (cube W)).TwoStepFactor a → TS779 W a := fun h =>
  (TS779_iff_core W a).mpr
    ((iso (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) W).twoStep_of_isometry
      (wilsonTime _ _ W) (boxCubeTime _ _ W) (fun _ _ => rfl) a h)

theorem ts779_to_box (W : Nat) (a : Q') :
    TS779 W a → (boxTimeFamily (cube W)).TwoStepFactor a := fun h =>
  (iso' (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) W).twoStep_of_isometry
    (boxCubeTime _ _ W) (wilsonTime _ _ W) (fun _ _ => rfl) a ((TS779_iff_core W a).mp h)

/-- **G4 (factor level) — `CubeTwoStepComparison_OPEN` discharged** for the box Gibbs family. -/
theorem cubeTwoStep : CubeTwoStepComparison_OPEN boxCoreFamily boxTimeFamily :=
  fun W a => ⟨bridge_of_box W a, ts779_to_box W a⟩

end YMGap.RG.BoxCube

#check @YMGap.RG.BoxCube.bridge_of_box
#check @YMGap.RG.BoxCube.boxTwoStep_def
#check @YMGap.RG.BoxCube.boxSeq_advance
#check @YMGap.RG.BoxCube.cubeTwoStep
#print axioms YMGap.RG.BoxCube.iso
#print axioms YMGap.RG.BoxCube.iso'
#print axioms YMGap.RG.BoxCube.boxCubeTime
#print axioms YMGap.RG.BoxCube.boxSeq_advance
#print axioms YMGap.RG.BoxCube.boxTimeFamily
#print axioms YMGap.RG.BoxCube.boxTwoStep_def
#print axioms YMGap.RG.BoxCube.bridge_of_box
#print axioms YMGap.RG.BoxCube.ts779_to_box
#print axioms YMGap.RG.BoxCube.cubeTwoStep
