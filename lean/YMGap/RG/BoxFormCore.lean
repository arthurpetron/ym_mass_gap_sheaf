/-
**G3 (part 1) — box-generic form interface: seminorm, completion, completed
inner product, and the completed time step.**

The repo builds the completed carrier and completed time for ONE form, the
literal-width all-nome Wilson form (`BF4WilsonAllNomeSeminorm`,
`…PairingContinuity`, `…CompletedInner`, `…CompletedTime`).  Here the same
construction is made generic: any `FormCore` (a carrier with `sum`,
`difference`, `unit`, and a CReal pairing that is symmetric, positive,
additive, satisfies Cauchy–Schwarz and has an explicit Cauchy modulus) yields

* `seminorm C : SquaredSeminorm` (squared triangle law and null congruence derived),
* `pairingData C : PairingData` (pairing continuity derived from Cauchy–Schwarz),
* `Completion C`, `embed`, `completedInner` with symmetry, positivity,
  Cauchy–Schwarz, `unitState` of norm one;

and any `TimeData C` (an advance that is a contraction, a semigroup, balanced,
one-step positive, fixing the unit) yields

* `completedTime`, with `_zero`, `_add`, `_embed`, unit fixed, time balance,
  contraction, one-step positivity, `VacuumComplement` preserved, and
* `TwoStepFactor C T a` — the generic `WilsonVacuumSqTwoStepFactor`.

`BoxFormWilson.lean` instantiates this with the repo's own form and shows the
generic objects are DEFINITIONALLY the repo's (`TS779` included).  A box form
for an anisotropic box `(a,b,c)` then only has to supply a `FormCore` and a
`TimeData`.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true (no gauge-group input).
-/
import YMGap.Continuum.BF4WilsonAllNomeCompletedTime
import YMGap.Continuum.BF4WilsonAllNomePairingContinuity

namespace YMGap.RG.BoxForm

set_option autoImplicit false

open YMGap.Constructive
open YMGap.Constructive.CReal
open YMGap.Continuum
open YMGap.Continuum.CRealSeminormCompletion (SquaredSeminorm)
open YMGap.Continuum.CRealSeminormPairingCompletion (PairingData)
open YMGap.Continuum.BF4ExactSlabPlaquettePairingContinuity
  (smallTolerance smallTolerance_pos smallTolerance_budget signed_small_of_square
    pairingTolerance)

private theorem zero_of_square_le_zero (A : CReal)
    (h : leEv (mul A A) (ofQ' 0)) : Equiv A (ofQ' 0) := by
  intro epsilon he
  obtain ⟨index, hN⟩ := h (epsilon*epsilon) (Q'.mul_pos he he)
  refine ⟨index, fun n hn => ?_⟩
  have hs : A.approx n * A.approx n ≤ epsilon*epsilon := by
    have hs := hN n hn
    change A.approx n * A.approx n ≤ 0 + epsilon*epsilon at hs
    rwa [Q'.zero_add'] at hs
  have ha := Q'.abs_le_two_sided (Q'.abs_le_of_sq_le_sq he hs)
  constructor
  · exact Q'.le_trans' _ _ _ ha.1 (Q'.ge_of_eqv (Q'.eqv_of_eq (Q'.zero_add' _)))
  · apply Q'.le_add_of_sub_le
    change 0 + -A.approx n ≤ epsilon
    rw [Q'.zero_add']
    exact ha.2

/-- A carrier with a positive symmetric additive CReal pairing satisfying
Cauchy–Schwarz (the data every box form must supply). -/
structure FormCore where
  Carrier : Type
  sum : Carrier → Carrier → Carrier
  difference : Carrier → Carrier → Carrier
  unit : Carrier
  form : Carrier → Carrier → CReal
  formCauchy : ∀ x y, QCauchy (form x y).approx
  symm : ∀ x y, Equiv (form x y) (form y x)
  nonneg : ∀ x, leEv (ofQ' 0) (form x x)
  sum_left : ∀ x y z, Equiv (form (sum x y) z) (add (form x z) (form y z))
  difference_left : ∀ x y z, Equiv (form (difference x y) z) (sub (form x z) (form y z))
  cauchySchwarz : ∀ x y, leEv (mul (form x y) (form x y)) (mul (form x x) (form y y))
  unit_unit : Equiv (form unit unit) (ofQ' 1)

namespace FormCore

variable (C : FormCore)

local notation "F" => C.form

theorem sum_right (x y z : C.Carrier) : Equiv (F x (C.sum y z)) (add (F x y) (F x z)) :=
  (C.symm x (C.sum y z)).trans ((C.sum_left y z x).trans
    (Equiv_add (C.symm y x) (C.symm z x)))

theorem difference_right (x y z : C.Carrier) :
    Equiv (F x (C.difference y z)) (sub (F x y) (F x z)) :=
  (C.symm x (C.difference y z)).trans ((C.difference_left y z x).trans
    (Equiv_add (C.symm y x) (neg_congr (C.symm z x))))

theorem difference_diagonal (x y : C.Carrier) :
    Equiv (F (C.difference x y) (C.difference x y))
      (sub (sub (F x x) (F x y)) (sub (F y x) (F y y))) :=
  (C.difference_left x y (C.difference x y)).trans
    (Equiv_add (C.difference_right x x y) (neg_congr (C.difference_right y x y)))

theorem radical_zero (x y : C.Carrier) (hnull : Equiv (F x x) (ofQ' 0)) :
    Equiv (F x y) (ofQ' 0) :=
  zero_of_square_le_zero _ (leEv_trans (C.cauchySchwarz x y)
    (leEv_of_equiv ((Pivot2.mul_congr_left hnull).trans
      (SumOfSquares.Equiv_of_approx_eqv (fun n =>
        Q'.zero_mul_eqv ((F y y).approx n))))))

/-! ## Squared seminorm -/

def distSq (x y : C.Carrier) : CReal := F (C.difference x y) (C.difference x y)

local notation "D" => C.distSq

private theorem sub_congr {a b c d : CReal} (ha : Equiv a b) (hc : Equiv c d) :
    Equiv (sub a c) (sub b d) :=
  Equiv_add ha (neg_congr hc)

theorem distSq_refl (x : C.Carrier) : Equiv (D x x) czero :=
  (C.difference_left x x (C.difference x x)).trans
    (SumOfSquares.Equiv_of_approx_eqv
      (fun n => Q'.add_neg_self_eqv ((F x (C.difference x x)).approx n)))

theorem distSq_symm (x y : C.Carrier) : Equiv (D x y) (D y x) := by
  refine (C.difference_diagonal x y).trans
    (Equiv.trans ?_ (C.difference_diagonal y x).symm)
  apply SumOfSquares.Equiv_of_approx_eqv
  intro n
  exact RingNormaliser.poly_identity_of_normal_eq
    (.add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3)))))
    (.add (.add (.var 3) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 0)))))
    (by decide) (fun
      | 0 => (F x x).approx n
      | 1 => (F x y).approx n
      | 2 => (F y x).approx n
      | _ => (F y y).approx n)

theorem distSq_nonnegative (x y : C.Carrier) : leEv czero (D x y) :=
  C.nonneg (C.difference x y)

theorem pairing_sum_bound (x y : C.Carrier) :
    leEv (F (C.sum x y) (C.sum x y))
      (add (add (F x x) (F x x)) (add (F y y) (F y y))) := by
  have hsum := (C.sum_left x y (C.sum x y)).trans
    (Equiv_add (C.sum_right x x y) (C.sum_right y x y))
  have hpar : Equiv
      (add (F (C.sum x y) (C.sum x y)) (F (C.difference x y) (C.difference x y)))
      (add (add (F x x) (F x x)) (add (F y y) (F y y))) := by
    refine (Equiv_add hsum (C.difference_diagonal x y)).trans ?_
    apply SumOfSquares.Equiv_of_approx_eqv
    intro n
    exact RingNormaliser.poly_identity_of_normal_eq
      (.add (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (.add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3))))))
      (.add (.add (.var 0) (.var 0)) (.add (.var 3) (.var 3))) (by decide)
      (fun
        | 0 => (F x x).approx n
        | 1 => (F x y).approx n
        | 2 => (F y x).approx n
        | _ => (F y y).approx n)
  have hzero : Equiv (add (F (C.sum x y) (C.sum x y)) czero) (F (C.sum x y) (C.sum x y)) :=
    SumOfSquares.Equiv_of_approx_eqv (fun _ => QPoly.q_add_zero_eqv _)
  exact leEv_trans (leEv_of_equiv hzero.symm)
    (leEv_trans (leEv_add (leEv_refl _) (C.distSq_nonnegative x y))
      (leEv_of_equiv hpar))

private theorem difference_chain (x y z u : C.Carrier) :
    Equiv (F (C.sum (C.difference x y) (C.difference y z)) u) (F (C.difference x z) u) := by
  refine (C.sum_left (C.difference x y) (C.difference y z) u).trans
    ((Equiv_add (C.difference_left x y u) (C.difference_left y z u)).trans
        (Equiv.trans ?_ (C.difference_left x z u).symm))
  apply SumOfSquares.Equiv_of_approx_eqv
  intro n
  exact RingNormaliser.poly_identity_of_normal_eq
    (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
    (.add (.var 0) (.neg (.var 2))) (by decide)
    (fun | 0 => (F x u).approx n | 1 => (F y u).approx n | _ => (F z u).approx n)

theorem distSq_triangle (x y z : C.Carrier) :
    leEv (D x z) (add (add (D x y) (D x y)) (add (D y z) (D y z))) := by
  let s := C.sum (C.difference x y) (C.difference y z)
  let d := C.difference x z
  have hpin : Equiv (F s s) (F d d) :=
    (C.difference_chain x y z s).trans
      ((C.symm d s).trans (C.difference_chain x y z d))
  exact leEv_trans (leEv_of_equiv hpin.symm)
    (C.pairing_sum_bound (C.difference x y) (C.difference y z))

theorem pairing_null_left {x x' : C.Carrier} (hx : Equiv (D x x') czero) (y : C.Carrier) :
    Equiv (F x y) (F x' y) := by
  have hz := C.radical_zero (C.difference x x') y hx
  exact Equiv_of_sub_eqv_zero ((C.difference_left x x' y).symm.trans hz)

theorem pairing_null_congr {x x' y y' : C.Carrier}
    (hx : Equiv (D x x') czero) (hy : Equiv (D y y') czero) :
    Equiv (F x y) (F x' y') :=
  (C.pairing_null_left hx y).trans ((C.symm x' y).trans
    ((C.pairing_null_left hy x').trans (C.symm y' x')))

theorem distSq_null_congr {x x' y y' : C.Carrier}
    (hx : Equiv (D x x') czero) (hy : Equiv (D y y') czero) :
    Equiv (D x y) (D x' y') :=
  (C.difference_diagonal x y).trans
    ((sub_congr
      (sub_congr (C.pairing_null_congr hx hx) (C.pairing_null_congr hx hy))
      (sub_congr (C.pairing_null_congr hy hx) (C.pairing_null_congr hy hy))).trans
      (C.difference_diagonal x' y').symm)

/-- **The squared seminorm of a `FormCore`.** -/
def seminorm : SquaredSeminorm where
  Carrier := C.Carrier
  distSq := C.distSq
  distSq_refl := C.distSq_refl
  distSq_symm := C.distSq_symm
  distSq_nonneg := C.distSq_nonnegative
  distSq_triangle := C.distSq_triangle
  null_congr := C.distSq_null_congr

/-! ## Pairing continuity -/

private theorem mul_mono_right {G a b : CReal} (hG : leEv czero G) (hab : leEv a b) :
    leEv (mul a G) (mul b G) :=
  leEv_trans (leEv_of_equiv (CRealAlg.cmul_comm a G))
    (leEv_trans (leEv_mul_nonneg_left hG hab) (leEv_of_equiv (CRealAlg.cmul_comm G b)))

private theorem sub_add_sub (a b c : CReal) : Equiv (add (sub a b) (sub b c)) (sub a c) := by
  apply SumOfSquares.Equiv_of_approx_eqv
  intro n
  exact RingNormaliser.poly_identity_of_normal_eq
    (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
    (.add (.var 0) (.neg (.var 2))) (by decide)
    (fun | 0 => a.approx n | 1 => b.approx n | _ => c.approx n)

theorem pairing_small (x y : C.Carrier) (B : Q') (hB : (0 : Q') <= B) (r : Q') (hr : (0 : Q') < r)
    (hx : leEv (F x x) (ofQ' (smallTolerance B hB r))) (hy : leEv (F y y) (ofQ' B)) :
    leRat (F x y) r ∧ leRat (neg (F x y)) r := by
  apply signed_small_of_square _ r hr
  have hdelta : leEv czero (ofQ' (smallTolerance B hB r)) :=
    leEv_ofQ'_of_approx_ge (fun _ => Q'.le_of_lt (smallTolerance_pos B hB hr))
  have hprod := leEv_trans (mul_mono_right (C.nonneg y) hx) (leEv_mul_nonneg_left hdelta hy)
  exact leEv_trans (C.cauchySchwarz x y)
    (leEv_trans hprod (leEv_le_ofQ'_of_approx_le (fun _ => smallTolerance_budget B hB hr)))

theorem pairing_difference_split (x x' y y' : C.Carrier) :
    Equiv (sub (F x y) (F x' y'))
      (add (F (C.difference x x') y) (F (C.difference y y') x')) := by
  have hleft := C.difference_left x x' y
  have hright := (C.symm (C.difference y y') x').trans (C.difference_right x' y y')
  exact ((Equiv_add hleft hright).trans (sub_add_sub _ _ _)).symm

theorem pairing_close (x x' y y' : C.Carrier) (B : Q') (hB : (0 : Q') <= B)
    (epsilon : Q') (hepsilon : (0 : Q') < epsilon)
    (hx : leEv (D x x') (ofQ' (pairingTolerance B hB epsilon)))
    (hy : leEv (D y y') (ofQ' (pairingTolerance B hB epsilon)))
    (hynorm : leEv (F y y) (ofQ' B)) (hxnorm : leEv (F x' x') (ofQ' B)) :
    leRat (sub (F x y) (F x' y')) epsilon ∧ leRat (sub (F x' y') (F x y)) epsilon := by
  have hr := ExpNeg.half_mul_pos epsilon hepsilon
  have h1 := C.pairing_small (C.difference x x') y B hB _ hr hx hynorm
  have h2 := C.pairing_small (C.difference y y') x' B hB _ hr hy hxnorm
  have hsplit := C.pairing_difference_split x x' y y'
  have hreverse : Equiv (sub (F x' y') (F x y))
      (add (neg (F (C.difference x x') y)) (neg (F (C.difference y y') x'))) :=
    (SumOfSquares.Equiv_of_approx_eqv (fun _ => Q'.eqv_symm (Q'.neg_sub_eqv _ _))).trans
      ((CReal.neg_congr hsplit).trans
        (SumOfSquares.Equiv_of_approx_eqv (fun _ => Q'.neg_add_eqv _ _)))
  exact ⟨CReal.leRat_of_equiv hsplit
      (leRat_mono (leRat_add h1.1 h2.1) (Q'.le_of_eqv (ExpNeg.two_halves epsilon))),
    CReal.leRat_of_equiv hreverse
      (leRat_mono (leRat_add h1.2 h2.2) (Q'.le_of_eqv (ExpNeg.two_halves epsilon)))⟩

private theorem difference_add_anchor (x anchor u : C.Carrier) :
    Equiv (F (C.sum (C.difference x anchor) anchor) u) (F x u) :=
  (C.sum_left (C.difference x anchor) anchor u).trans
    ((Equiv_add (C.difference_left x anchor u) (Equiv.refl (F anchor u))).trans
        (SumOfSquares.Equiv_of_approx_eqv (fun n =>
          Q'.sub_add_cancel_eqv ((F x u).approx n) ((F anchor u).approx n))))

theorem diagonal_anchor_bound (x anchor : C.Carrier) :
    leEv (F x x) (add (add (D x anchor) (D x anchor)) (add (F anchor anchor) (F anchor anchor))) := by
  let s := C.sum (C.difference x anchor) anchor
  have hpin : Equiv (F s s) (F x x) :=
    (C.difference_add_anchor x anchor s).trans
      ((C.symm x s).trans (C.difference_add_anchor x anchor x))
  exact leEv_trans (leEv_of_equiv hpin.symm) (C.pairing_sum_bound (C.difference x anchor) anchor)

/-- **Pairing data of a `FormCore`.** -/
def pairingData : PairingData C.seminorm where
  pairing := C.form
  pairingCauchy := C.formCauchy
  diagonal_anchor_bound := C.diagonal_anchor_bound
  pairing_close := C.pairing_close

/-! ## Completion and completed inner product -/

def Completion : Type := C.seminorm.Completion

def embed (x : C.Carrier) : C.Completion := C.seminorm.embedRep x

def completedInner (x y : C.Completion) : RC :=
  CRealSeminormPairingCompletion.completedInner C.pairingData x y

theorem completedInner_embed (x y : C.Carrier) :
    C.completedInner (C.embed x) (C.embed y) = Quotient.mk crealSetoid (C.form x y) :=
  CRealSeminormPairingCompletion.completedInner_embedRep C.pairingData x y

theorem completedInner_symm (x y : C.Completion) :
    C.completedInner x y = C.completedInner y x :=
  CRealSeminormPairingCompletion.completedInner_symm C.pairingData C.symm x y

theorem completedInner_nonnegative (x : C.Completion) : RCnonneg (C.completedInner x x) :=
  CRealSeminormPairingCompletion.completedInner_nonnegative C.pairingData C.nonneg x

theorem completedInner_cauchySchwarz (x y : C.Completion) :
    RCle (RCmul (C.completedInner x y) (C.completedInner x y))
      (RCmul (C.completedInner x x) (C.completedInner y y)) :=
  CRealSeminormPairingCompletion.completedInner_cauchySchwarz C.pairingData C.cauchySchwarz x y

def unitState : C.Completion := C.embed C.unit

theorem unitState_norm_one :
    C.completedInner C.unitState C.unitState = Quotient.mk crealSetoid (ofQ' 1) :=
  CRealSeminormPairingCompletion.completedInner_unit_norm_one C.pairingData C.unit C.unit_unit

end FormCore

/-! ## Completed time step -/

/-- Time-step data on a `FormCore`: a contractive, balanced, one-step positive
semigroup on the carrier that fixes the unit up to null. -/
structure TimeData (C : FormCore) where
  advance : Nat → C.Carrier → C.Carrier
  advance_zero : ∀ x, advance 0 x = x
  advance_add : ∀ m n x, advance (m + n) x = advance m (advance n x)
  distSq_contraction : ∀ n x y, leEv (C.distSq (advance n x) (advance n y)) (C.distSq x y)
  form_contraction : ∀ n x, leEv (C.form (advance n x) (advance n x)) (C.form x x)
  time_sum : ∀ m n x y,
    Equiv (C.form (advance m x) (advance n y)) (C.form x (advance (m + n) y))
  oneStep_nonnegative : ∀ x, leEv (ofQ' 0) (C.form x (advance 1 x))
  unit_null : ∀ n, Equiv (C.distSq (advance n C.unit) C.unit) czero

namespace TimeData

variable {C : FormCore} (T : TimeData C)

def nonexpansive (n : Nat) : C.seminorm.Nonexpansive where
  toFun := T.advance n
  contraction := T.distSq_contraction n

def semigroup : C.seminorm.NonexpansiveSemigroup where
  op := T.nonexpansive
  zero_law := by
    intro x
    change Equiv (C.distSq (T.advance 0 x) x) czero
    rw [T.advance_zero]
    exact C.distSq_refl x
  add_law := by
    intro m n x
    change Equiv (C.distSq (T.advance (m + n) x) (T.advance m (T.advance n x))) czero
    rw [T.advance_add]
    exact C.distSq_refl _

/-- **The completed time step.** -/
def completedTime (n : Nat) : C.Completion → C.Completion := (T.nonexpansive n).completionMap

theorem completedTime_zero (x : C.Completion) : T.completedTime 0 x = x :=
  T.semigroup.completionMap_zero x

theorem completedTime_add (m n : Nat) (x : C.Completion) :
    T.completedTime (m + n) x = T.completedTime m (T.completedTime n x) :=
  T.semigroup.completionMap_add m n x

theorem completedTime_embed (n : Nat) (x : C.Carrier) :
    T.completedTime n (C.embed x) = C.embed (T.advance n x) := rfl

theorem completedUnit_fixed (n : Nat) : T.completedTime n C.unitState = C.unitState := by
  unfold FormCore.unitState
  rw [completedTime_embed]
  exact C.seminorm.embedRep_eq_of_null (T.unit_null n)

local notation "R" => CRealSeminormPairingCompletion.representativeInner C.pairingData

theorem representativeInner_time_sum (m n : Nat) (X Y : C.seminorm.Cauchy) :
    Equiv (R ((T.nonexpansive m).mapCauchy X) ((T.nonexpansive n).mapCauchy Y))
      (R X ((T.nonexpansive (m + n)).mapCauchy Y)) := by
  have hleft := CRealSeminormPairingCompletion.pairSequence_converges C.pairingData
    ((T.nonexpansive m).mapCauchy X) ((T.nonexpansive n).mapCauchy Y)
  have hright := CRealSeminormPairingCompletion.pairSequence_converges C.pairingData
    X ((T.nonexpansive (m + n)).mapCauchy Y)
  apply Equiv_of_limit_of_equal (hA := hleft) (hB := hright)
  intro k
  exact T.time_sum m n (X.seq k) (Y.seq k)

theorem completedInner_time_sum (m n : Nat) (x y : C.Completion) :
    C.completedInner (T.completedTime m x) (T.completedTime n y) =
      C.completedInner x (T.completedTime (m + n) y) := by
  refine Quotient.inductionOn₂ x y ?_
  intro X Y
  exact Quotient.sound (T.representativeInner_time_sum m n X Y)

theorem completedInner_time_balance (n : Nat) (x y : C.Completion) :
    C.completedInner (T.completedTime n x) y = C.completedInner x (T.completedTime n y) := by
  have h := T.completedInner_time_sum n 0 x y; simp only [completedTime_zero, Nat.add_zero] at h; exact h

theorem representativeInner_time_contraction (n : Nat) (X : C.seminorm.Cauchy) :
    leEv (R ((T.nonexpansive n).mapCauchy X) ((T.nonexpansive n).mapCauchy X)) (R X X) := by
  have hleft := CRealSeminormPairingCompletion.pairSequence_converges C.pairingData
    ((T.nonexpansive n).mapCauchy X) ((T.nonexpansive n).mapCauchy X)
  have hright := CRealSeminormPairingCompletion.pairSequence_converges C.pairingData X X
  apply leEv_of_convergesTo_le hleft hright
  intro k
  exact T.form_contraction n (X.seq k)

theorem completedInner_time_contraction (n : Nat) (x : C.Completion) :
    RCle (C.completedInner (T.completedTime n x) (T.completedTime n x)) (C.completedInner x x) := by
  refine Quotient.inductionOn x ?_
  intro X
  exact T.representativeInner_time_contraction n X

theorem representativeInner_oneStep_nonnegative (X : C.seminorm.Cauchy) :
    leEv (ofQ' 0) (R X ((T.nonexpansive 1).mapCauchy X)) := by
  apply leEv_of_convergesTo_le (convergesTo_const (ofQ' 0))
    (CRealSeminormPairingCompletion.pairSequence_converges C.pairingData X
      ((T.nonexpansive 1).mapCauchy X))
  intro k
  exact T.oneStep_nonnegative (X.seq k)

theorem completedInner_oneStep_nonnegative (x : C.Completion) :
    RCnonneg (C.completedInner x (T.completedTime 1 x)) := by
  refine Quotient.inductionOn x ?_
  intro X
  exact T.representativeInner_oneStep_nonnegative X

/-- Orthogonal complement of the unit state. -/
def VacuumComplement (C : FormCore) : Type :=
  {x : C.Completion // C.completedInner C.unitState x = RCzero}

theorem completedTime_preserves_vacuumComplement (n : Nat) (x : C.Completion)
    (hx : C.completedInner C.unitState x = RCzero) :
    C.completedInner C.unitState (T.completedTime n x) = RCzero := by
  rw [← T.completedInner_time_balance, T.completedUnit_fixed]
  exact hx

/-- **Generic two-step factor** (the box analogue of `WilsonVacuumSqTwoStepFactor`). -/
def TwoStepFactor (a : Q') : Prop :=
  ∀ y : VacuumComplement C,
    RCle (C.completedInner (T.completedTime 2 y.val) (T.completedTime 2 y.val))
      (RCscale a (C.completedInner y.val y.val))

end TimeData

end YMGap.RG.BoxForm

#check @YMGap.RG.BoxForm.FormCore.seminorm
#check @YMGap.RG.BoxForm.FormCore.pairingData
#check @YMGap.RG.BoxForm.FormCore.completedInner_symm
#check @YMGap.RG.BoxForm.FormCore.completedInner_nonnegative
#check @YMGap.RG.BoxForm.FormCore.completedInner_cauchySchwarz
#check @YMGap.RG.BoxForm.FormCore.unitState_norm_one
#check @YMGap.RG.BoxForm.TimeData.completedTime_add
#check @YMGap.RG.BoxForm.TimeData.completedUnit_fixed
#check @YMGap.RG.BoxForm.TimeData.completedInner_time_balance
#check @YMGap.RG.BoxForm.TimeData.completedInner_time_contraction
#check @YMGap.RG.BoxForm.TimeData.completedInner_oneStep_nonnegative
#check @YMGap.RG.BoxForm.TimeData.completedTime_preserves_vacuumComplement
#check @YMGap.RG.BoxForm.TimeData.TwoStepFactor
#print axioms YMGap.RG.BoxForm.FormCore.seminorm
#print axioms YMGap.RG.BoxForm.FormCore.pairingData
#print axioms YMGap.RG.BoxForm.FormCore.completedInner_symm
#print axioms YMGap.RG.BoxForm.FormCore.completedInner_nonnegative
#print axioms YMGap.RG.BoxForm.FormCore.completedInner_cauchySchwarz
#print axioms YMGap.RG.BoxForm.FormCore.unitState_norm_one
#print axioms YMGap.RG.BoxForm.TimeData.completedTime_add
#print axioms YMGap.RG.BoxForm.TimeData.completedUnit_fixed
#print axioms YMGap.RG.BoxForm.TimeData.completedInner_time_balance
#print axioms YMGap.RG.BoxForm.TimeData.completedInner_time_contraction
#print axioms YMGap.RG.BoxForm.TimeData.completedInner_oneStep_nonnegative
#print axioms YMGap.RG.BoxForm.TimeData.completedTime_preserves_vacuumComplement
