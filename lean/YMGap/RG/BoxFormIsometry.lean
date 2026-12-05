/-
**G4d — form isometries between `FormCore`s and transfer of the two-step factor.**

A `FormIsometry C₁ C₂` is a map of carriers preserving the form up to `Equiv` and sending the unit to
the unit up to null.  Generic consequences (no instance-specific input):

* `distSq_eqv` — the squared seminorm is preserved;
* `mapCauchy`, `mapClose`, `completionMap : C₁.Completion → C₂.Completion` (quotient descent);
* `completedInner_map` — `C₂.completedInner (Φx) (Φy) = C₁.completedInner x y` (same dense pairing
  stages, `Equiv_of_limit_of_equal`);
* `unitState_map`, `vacuum_map` — Φ preserves the unit state and the vacuum complement;
* `completedTime_map` — Φ intertwines the completed time steps when φ intertwines the advances;
* **`twoStep_of_isometry`** — `T₂.TwoStepFactor a → T₁.TwoStepFactor a`.

So a two-step factor proved on the TARGET form (e.g. a box Gibbs form) transfers to the SOURCE form
(e.g. the repo's `wilsonCore`, i.e. `TS779`), with no surjectivity needed.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true (no gauge-group input).
-/
import YMGap.RG.BoxFormCore
import YMGap.Constructive.CRealAbs

namespace YMGap.RG.BoxForm

set_option autoImplicit false

open YMGap.Constructive
open YMGap.Constructive.CReal
open YMGap.Continuum
open YMGap.Continuum.CRealSeminormPairingCompletion (pairSequence_converges)

private theorem sub_congr' {a b c d : CReal} (ha : Equiv a b) (hc : Equiv c d) :
    Equiv (sub a c) (sub b d) := Equiv_add ha (neg_congr hc)

theorem czero_le_ofQ'_pos {ε : Q'} (hε : (0 : Q') < ε) : leEv czero (ofQ' ε) := by
  intro δ hδ
  refine ⟨0, fun n _ => ?_⟩
  show (0 : Q') ≤ ε + δ
  exact Q'.zero_le_add _ _ (Q'.le_of_lt hε) (Q'.le_of_lt hδ)

/-- **A form isometry**: the form is preserved up to `Equiv`, the unit up to null. -/
structure FormIsometry (C₁ C₂ : FormCore) where
  map : C₁.Carrier → C₂.Carrier
  form_eqv : ∀ x y, Equiv (C₂.form (map x) (map y)) (C₁.form x y)
  unit_null : Equiv (C₂.distSq (map C₁.unit) C₂.unit) czero

namespace FormIsometry

variable {C₁ C₂ : FormCore} (φ : FormIsometry C₁ C₂)

theorem distSq_eqv (x y : C₁.Carrier) :
    Equiv (C₂.distSq (φ.map x) (φ.map y)) (C₁.distSq x y) :=
  (C₂.difference_diagonal (φ.map x) (φ.map y)).trans
    ((sub_congr' (sub_congr' (φ.form_eqv x x) (φ.form_eqv x y))
      (sub_congr' (φ.form_eqv y x) (φ.form_eqv y y))).trans
      (C₁.difference_diagonal x y).symm)

/-- Cauchy representatives are mapped termwise (same modulus). -/
def mapCauchy (X : C₁.seminorm.Cauchy) : C₂.seminorm.Cauchy where
  seq := fun n => φ.map (X.seq n)
  modulus := X.modulus
  isCauchy := fun ε hε m n hm hn =>
    leEv_trans (leEv_of_equiv (φ.distSq_eqv (X.seq m) (X.seq n))) (X.isCauchy ε hε m n hm hn)

def mapClose {X Y : C₁.seminorm.Cauchy} (h : C₁.seminorm.Close X Y) :
    C₂.seminorm.Close (φ.mapCauchy X) (φ.mapCauchy Y) where
  modulus := h.modulus
  close := fun ε hε n hn =>
    leEv_trans (leEv_of_equiv (φ.distSq_eqv (X.seq n) (Y.seq n))) (h.close ε hε n hn)

/-- **The completion map** Φ. -/
def completionMap : C₁.Completion → C₂.Completion :=
  Quotient.lift (fun X => Quotient.mk C₂.seminorm.completionSetoid (φ.mapCauchy X))
    (fun _ _ h => match h with
      | ⟨hc⟩ => Quotient.sound ⟨φ.mapClose hc⟩)

/-- **Φ is isometric for the completed inner product.** -/
theorem completedInner_map (x y : C₁.Completion) :
    C₂.completedInner (φ.completionMap x) (φ.completionMap y) = C₁.completedInner x y := by
  refine Quotient.inductionOn₂ x y (fun X Y => ?_)
  exact Quotient.sound (Equiv_of_limit_of_equal (fun n => φ.form_eqv (X.seq n) (Y.seq n))
    (pairSequence_converges _ _ _) (pairSequence_converges _ _ _))

theorem unitState_map : φ.completionMap C₁.unitState = C₂.unitState := by
  show Quotient.mk _ (φ.mapCauchy (C₁.seminorm.constant C₁.unit)) =
    Quotient.mk _ (C₂.seminorm.constant C₂.unit)
  exact Quotient.sound ⟨{ modulus := fun _ => 0
                          close := fun ε hε _ _ =>
                            leEv_trans (leEv_of_equiv φ.unit_null) (czero_le_ofQ'_pos hε) }⟩

theorem vacuum_map (y : TimeData.VacuumComplement C₁) :
    C₂.completedInner C₂.unitState (φ.completionMap y.val) = RCzero := by
  rw [← φ.unitState_map, φ.completedInner_map]
  exact y.property

/-- **Φ intertwines the completed time steps** (given intertwined advances). -/
theorem completedTime_map (T₁ : TimeData C₁) (T₂ : TimeData C₂)
    (hT : ∀ n x, φ.map (T₁.advance n x) = T₂.advance n (φ.map x)) (n : Nat) (x : C₁.Completion) :
    φ.completionMap (T₁.completedTime n x) = T₂.completedTime n (φ.completionMap x) := by
  refine Quotient.inductionOn x (fun X => ?_)
  refine Quotient.sound ⟨{ modulus := fun _ => 0, close := fun ε hε k _ => ?_ }⟩
  show leEv (C₂.distSq (φ.map (T₁.advance n (X.seq k))) (T₂.advance n (φ.map (X.seq k)))) (ofQ' ε)
  rw [hT]
  exact leEv_trans (leEv_of_equiv (C₂.distSq_refl _)) (czero_le_ofQ'_pos hε)

/-- **Two-step factor transfer**: a factor of the target form is a factor of the source form. -/
theorem twoStep_of_isometry (T₁ : TimeData C₁) (T₂ : TimeData C₂)
    (hT : ∀ n x, φ.map (T₁.advance n x) = T₂.advance n (φ.map x)) (a : Q')
    (h₂ : T₂.TwoStepFactor a) : T₁.TwoStepFactor a := by
  intro y
  have h := h₂ ⟨φ.completionMap y.val, φ.vacuum_map y⟩
  change RCle (C₂.completedInner (T₂.completedTime 2 (φ.completionMap y.val))
      (T₂.completedTime 2 (φ.completionMap y.val)))
    (RCscale a (C₂.completedInner (φ.completionMap y.val) (φ.completionMap y.val))) at h
  rw [← φ.completedTime_map T₁ T₂ hT, φ.completedInner_map, φ.completedInner_map] at h
  exact h

end FormIsometry

end YMGap.RG.BoxForm

#check @YMGap.RG.BoxForm.FormIsometry
#check @YMGap.RG.BoxForm.FormIsometry.completedInner_map
#check @YMGap.RG.BoxForm.FormIsometry.completedTime_map
#check @YMGap.RG.BoxForm.FormIsometry.twoStep_of_isometry
#print axioms YMGap.RG.BoxForm.czero_le_ofQ'_pos
#print axioms YMGap.RG.BoxForm.FormIsometry.distSq_eqv
#print axioms YMGap.RG.BoxForm.FormIsometry.mapCauchy
#print axioms YMGap.RG.BoxForm.FormIsometry.completionMap
#print axioms YMGap.RG.BoxForm.FormIsometry.completedInner_map
#print axioms YMGap.RG.BoxForm.FormIsometry.unitState_map
#print axioms YMGap.RG.BoxForm.FormIsometry.vacuum_map
#print axioms YMGap.RG.BoxForm.FormIsometry.completedTime_map
#print axioms YMGap.RG.BoxForm.FormIsometry.twoStep_of_isometry
