/-
**G3 (part 3) — the anisotropic time slab: box `(a,b,c)` × time window `[0,2H]`,
its Euclidean time reflection, halves and fixed face.**

The OS form of a box lives on the 4D slab `S = B × [0,2H]` (B any G1 box, so the
anisotropic boxes are included); the reflection is `t ↦ 2H − t` (temporal links
`[t,t+1] ↦ [2H−t−1, 2H−t]`).

* `SLink`, `SPlaq` (spatial objects at a time, temporal links/plaquettes), `SLIn`,
  `SPIn`, `refl`, `reflP`, `plaqLinksS`.
* `refl_refl`, `refl_in`, `reflP_reflP`, `reflP_in` — the reflection is an
  involution of the slab.
* `lower_or_upper`, `lower_upper_iff_face`, `refl_lower`, `refl_upper`,
  `refl_face` — halves `t ≤ H`, `t ≥ H`; the overlap is exactly the fixed face
  `t = H` (spatial objects only); the reflection swaps the halves.
* `plaqLinksS_in`, `plaqLinksS_lower`, `plaqLinksS_upper`, `plaqLinksS_face`,
  `refl_mem_plaqLinksS` — plaquettes keep their links in the slab / half / face,
  and the reflection maps plaquette links to links of the reflected plaquette.
* `slab_plaq_partition_perm`, `slabWeight_split` — the slab Gibbs weight factorizes
  as `W_{lower∖face} · W_{upper∖face} · W_face` (G2 pattern, time axis).

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxGibbsWeight

namespace YMGap.RG.Slab

open YMGap.RG.Box3
open YMGap.Constructive
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier

inductive SLink where
  | sp (l : Link) (t : Nat)
  | tm (v : V3) (t : Nat)
  deriving DecidableEq, Repr

inductive SPlaq where
  | sp (q : Plaq) (t : Nat)
  | tm (v : V3) (d : Ax) (t : Nat)
  deriving DecidableEq, Repr

/-- The slab `B × [0, 2H]`. -/
structure Slab where
  B : Box
  H : Nat
  deriving DecidableEq, Repr

def SLIn (S : Slab) : SLink → Prop
  | .sp l t => LIn S.B l ∧ t ≤ 2 * S.H
  | .tm v t => VIn S.B v ∧ t < 2 * S.H

def SPIn (S : Slab) : SPlaq → Prop
  | .sp q t => PIn S.B q ∧ t ≤ 2 * S.H
  | .tm v d t => LIn S.B ⟨v, d⟩ ∧ t < 2 * S.H

instance (S : Slab) (l : SLink) : Decidable (SLIn S l) := by
  cases l <;> unfold SLIn <;> exact inferInstance
instance (S : Slab) (p : SPlaq) : Decidable (SPIn S p) := by
  cases p <;> unfold SPIn <;> exact inferInstance

/-- Time reflection `t ↦ 2H − t`. -/
def refl (S : Slab) : SLink → SLink
  | .sp l t => .sp l (2 * S.H - t)
  | .tm v t => .tm v (2 * S.H - t - 1)

def reflP (S : Slab) : SPlaq → SPlaq
  | .sp q t => .sp q (2 * S.H - t)
  | .tm v d t => .tm v d (2 * S.H - t - 1)

/-- The four links of a slab plaquette. -/
def plaqLinksS : SPlaq → List SLink
  | .sp q t => (plaqLinks q).map fun l => .sp l t
  | .tm v d t => [.sp ⟨v, d⟩ t, .tm (v.bump d) t, .sp ⟨v, d⟩ (t + 1), .tm v t]

theorem refl_refl {S : Slab} : ∀ {l : SLink}, SLIn S l → refl S (refl S l) = l
  | .sp l t, ⟨_, ht⟩ => by
    show SLink.sp l (2 * S.H - (2 * S.H - t)) = .sp l t
    rw [show 2 * S.H - (2 * S.H - t) = t from Nat.sub_sub_self ht]
  | .tm v t, ⟨_, ht⟩ => by
    show SLink.tm v (2 * S.H - (2 * S.H - t - 1) - 1) = .tm v t
    rw [show 2 * S.H - (2 * S.H - t - 1) - 1 = t by rw [Nat.sub_sub (2 * S.H) t 1, Nat.sub_sub_self ht, Nat.succ_sub_one]]

theorem refl_in {S : Slab} : ∀ {l : SLink}, SLIn S l → SLIn S (refl S l)
  | .sp _ _, ⟨h, _⟩ => ⟨h, Nat.sub_le _ _⟩
  | .tm _ _, ⟨h, ht⟩ => ⟨h, Nat.lt_of_lt_of_le (Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp (Nat.sub_pos_of_lt ht))) (Nat.sub_le _ _)⟩

theorem reflP_reflP {S : Slab} : ∀ {p : SPlaq}, SPIn S p → reflP S (reflP S p) = p
  | .sp q t, ⟨_, ht⟩ => by
    show SPlaq.sp q (2 * S.H - (2 * S.H - t)) = .sp q t
    rw [show 2 * S.H - (2 * S.H - t) = t from Nat.sub_sub_self ht]
  | .tm v d t, ⟨_, ht⟩ => by
    show SPlaq.tm v d (2 * S.H - (2 * S.H - t - 1) - 1) = .tm v d t
    rw [show 2 * S.H - (2 * S.H - t - 1) - 1 = t by rw [Nat.sub_sub (2 * S.H) t 1, Nat.sub_sub_self ht, Nat.succ_sub_one]]

theorem reflP_in {S : Slab} : ∀ {p : SPlaq}, SPIn S p → SPIn S (reflP S p)
  | .sp _ _, ⟨h, _⟩ => ⟨h, Nat.sub_le _ _⟩
  | .tm _ _ _, ⟨h, ht⟩ => ⟨h, Nat.lt_of_lt_of_le (Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp (Nat.sub_pos_of_lt ht))) (Nat.sub_le _ _)⟩

/-! ## Halves and the fixed face -/

def Lower (S : Slab) : SLink → Prop
  | .sp _ t => t ≤ S.H
  | .tm _ t => t + 1 ≤ S.H

def Upper (S : Slab) : SLink → Prop
  | .sp _ t => S.H ≤ t
  | .tm _ t => S.H ≤ t

def Face (S : Slab) : SLink → Prop
  | .sp _ t => t = S.H
  | .tm _ _ => False

def PLower (S : Slab) : SPlaq → Prop
  | .sp _ t => t ≤ S.H
  | .tm _ _ t => t + 1 ≤ S.H

def PUpper (S : Slab) : SPlaq → Prop
  | .sp _ t => S.H ≤ t
  | .tm _ _ t => S.H ≤ t

def PFaceS (S : Slab) : SPlaq → Prop
  | .sp _ t => t = S.H
  | .tm _ _ _ => False

instance (S : Slab) (l : SLink) : Decidable (Lower S l) := by
  cases l <;> unfold Lower <;> exact inferInstance
instance (S : Slab) (l : SLink) : Decidable (Upper S l) := by
  cases l <;> unfold Upper <;> exact inferInstance
instance (S : Slab) (l : SLink) : Decidable (Face S l) := by
  cases l <;> unfold Face <;> exact inferInstance
instance (S : Slab) (p : SPlaq) : Decidable (PLower S p) := by
  cases p <;> unfold PLower <;> exact inferInstance
instance (S : Slab) (p : SPlaq) : Decidable (PUpper S p) := by
  cases p <;> unfold PUpper <;> exact inferInstance
instance (S : Slab) (p : SPlaq) : Decidable (PFaceS S p) := by
  cases p <;> unfold PFaceS <;> exact inferInstance

theorem lower_or_upper (S : Slab) : ∀ l : SLink, Lower S l ∨ Upper S l
  | .sp _ t => Nat.le_total t S.H
  | .tm _ t => by
    show t + 1 ≤ S.H ∨ S.H ≤ t
    by_cases h : t + 1 ≤ S.H
    · exact Or.inl h
    · exact Or.inr (Nat.le_of_lt_succ (Nat.lt_of_not_le h))

theorem lower_upper_iff_face (S : Slab) : ∀ l : SLink, Lower S l ∧ Upper S l ↔ Face S l
  | .sp _ t => ⟨fun ⟨a, b⟩ => Nat.le_antisymm a b, fun h => ⟨Nat.le_of_eq h, Nat.le_of_eq h.symm⟩⟩
  | .tm _ t => ⟨fun ⟨a, b⟩ => by
      show False
      have a' : t + 1 ≤ S.H := a
      have b' : S.H ≤ t := b
      exact Nat.not_succ_le_self t (Nat.le_trans a' b'), fun h => False.elim h⟩

theorem refl_lower {S : Slab} : ∀ {l : SLink}, SLIn S l → Lower S l → Upper S (refl S l)
  | .sp _ t, ⟨_, ht⟩, h => by
    show S.H ≤ 2 * S.H - t
    have h' : t ≤ S.H := h
    exact Nat.le_sub_of_add_le (by rw [Nat.two_mul]; exact Nat.add_le_add_left h' _)
  | .tm _ t, ⟨_, ht⟩, h => by
    show S.H ≤ 2 * S.H - t - 1
    have h' : t + 1 ≤ S.H := h
    rw [Nat.sub_sub]; exact Nat.le_sub_of_add_le (by rw [Nat.two_mul]; exact Nat.add_le_add_left h' _)

theorem refl_upper {S : Slab} : ∀ {l : SLink}, SLIn S l → Upper S l → Lower S (refl S l)
  | .sp _ t, ⟨_, ht⟩, h => by
    show 2 * S.H - t ≤ S.H
    have h' : S.H ≤ t := h
    exact Nat.sub_le_of_le_add (by rw [Nat.two_mul]; exact Nat.add_le_add_left h' _)
  | .tm _ t, ⟨_, ht⟩, h => by
    show 2 * S.H - t - 1 + 1 ≤ S.H
    have h' : S.H ≤ t := h
    rw [Nat.sub_one_add_one (Nat.pos_iff_ne_zero.mp (Nat.sub_pos_of_lt ht))]; exact Nat.sub_le_of_le_add (by rw [Nat.two_mul]; exact Nat.add_le_add_left h' _)

theorem refl_face {S : Slab} : ∀ {l : SLink}, Face S l → refl S l = l
  | .sp l t, h => by
    have h' : t = S.H := h
    show SLink.sp l (2 * S.H - t) = .sp l t
    rw [show 2 * S.H - t = t by rw [h', Nat.two_mul, Nat.add_sub_cancel]]
  | .tm _ _, h => False.elim h

theorem plower_or_pupper (S : Slab) : ∀ p : SPlaq, PLower S p ∨ PUpper S p
  | .sp _ t => Nat.le_total t S.H
  | .tm _ _ t => by
    show t + 1 ≤ S.H ∨ S.H ≤ t
    by_cases h : t + 1 ≤ S.H
    · exact Or.inl h
    · exact Or.inr (Nat.le_of_lt_succ (Nat.lt_of_not_le h))

theorem plower_pupper_iff_face (S : Slab) : ∀ p : SPlaq, PLower S p ∧ PUpper S p ↔ PFaceS S p
  | .sp _ t => ⟨fun ⟨a, b⟩ => Nat.le_antisymm a b, fun h => ⟨Nat.le_of_eq h, Nat.le_of_eq h.symm⟩⟩
  | .tm _ _ t => ⟨fun ⟨a, b⟩ => by
      show False
      have a' : t + 1 ≤ S.H := a
      have b' : S.H ≤ t := b
      exact Nat.not_succ_le_self t (Nat.le_trans a' b'), fun h => False.elim h⟩

theorem reflP_lower {S : Slab} : ∀ {p : SPlaq}, SPIn S p → PLower S p → PUpper S (reflP S p)
  | .sp _ t, ⟨_, ht⟩, h => by
    show S.H ≤ 2 * S.H - t
    have h' : t ≤ S.H := h
    exact Nat.le_sub_of_add_le (by rw [Nat.two_mul]; exact Nat.add_le_add_left h' _)
  | .tm _ _ t, ⟨_, ht⟩, h => by
    show S.H ≤ 2 * S.H - t - 1
    have h' : t + 1 ≤ S.H := h
    rw [Nat.sub_sub]; exact Nat.le_sub_of_add_le (by rw [Nat.two_mul]; exact Nat.add_le_add_left h' _)

theorem reflP_face {S : Slab} : ∀ {p : SPlaq}, PFaceS S p → reflP S p = p
  | .sp q t, h => by
    have h' : t = S.H := h
    show SPlaq.sp q (2 * S.H - t) = .sp q t
    rw [show 2 * S.H - t = t by rw [h', Nat.two_mul, Nat.add_sub_cancel]]
  | .tm _ _ _, h => False.elim h

/-! ## Plaquette links -/

/-- `v + e_d` stays in the box when the link `(v,d)` does. -/
theorem vin_bump {B : Box} {v : V3} {d : Ax} (hv : VIn B v) (hd : v.get d < B.hi.get d) :
    VIn B (v.bump d) := by
  intro i
  have hi := hv i
  have hd' := hv d
  show B.lo.get i ≤ (v.set d (v.get d + 1)).get i ∧ (v.set d (v.get d + 1)).get i ≤ B.hi.get i
  rw [V3.get_set]
  by_cases h : i = d
  · subst h; rw [if_pos rfl]; exact ⟨Nat.le_succ_of_le hd'.1, hd⟩
  · rw [if_neg h]; exact hi

theorem plaqLinksS_in {S : Slab} : ∀ {p : SPlaq}, SPIn S p → ∀ l ∈ plaqLinksS p, SLIn S l
  | .sp q t, ⟨hq, ht⟩, l, hl => by
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact ⟨plaqLinks_in hq l' hl', ht⟩
  | .tm v d t, ⟨hvd, ht⟩, l, hl => by
    simp only [plaqLinksS, List.mem_cons, List.not_mem_nil, or_false] at hl
    have hv := hvd.1
    have hd := hvd.2
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨hvd, Nat.le_of_lt ht⟩
    · exact ⟨vin_bump hv hd, ht⟩
    · exact ⟨hvd, ht⟩
    · exact ⟨hv, ht⟩

theorem plaqLinksS_lower {S : Slab} : ∀ {p : SPlaq}, PLower S p → ∀ l ∈ plaqLinksS p, Lower S l
  | .sp q t, h, l, hl => by
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
    exact h
  | .tm v d t, h, l, hl => by
    have h' : t + 1 ≤ S.H := h
    simp only [plaqLinksS, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · show t ≤ S.H; exact Nat.le_of_succ_le h'
    · exact h'
    · exact h'
    · exact h'

theorem plaqLinksS_upper {S : Slab} : ∀ {p : SPlaq}, PUpper S p → ∀ l ∈ plaqLinksS p, Upper S l
  | .sp q t, h, l, hl => by
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
    exact h
  | .tm v d t, h, l, hl => by
    have h' : S.H ≤ t := h
    simp only [plaqLinksS, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact h'
    · exact h'
    · show S.H ≤ t + 1; exact Nat.le_succ_of_le h'
    · exact h'

theorem plaqLinksS_face {S : Slab} : ∀ {p : SPlaq}, PFaceS S p → ∀ l ∈ plaqLinksS p, Face S l
  | .sp q t, h, l, hl => by
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
    exact h
  | .tm _ _ _, h, _, _ => False.elim h

/-- The reflection maps plaquette links to links of the reflected plaquette. -/
theorem refl_mem_plaqLinksS {S : Slab} : ∀ {p : SPlaq}, SPIn S p →
    ∀ l ∈ plaqLinksS p, refl S l ∈ plaqLinksS (reflP S p)
  | .sp q t, _, l, hl => by
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨l', hl', rfl⟩
  | .tm v d t, ⟨_, ht⟩, l, hl => by
    simp only [plaqLinksS, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [reflP, plaqLinksS, List.mem_cons, List.not_mem_nil, or_false]
    rcases hl with rfl | rfl | rfl | rfl
    · right; right; left
      show SLink.sp ⟨v, d⟩ (2 * S.H - t) = .sp ⟨v, d⟩ (2 * S.H - t - 1 + 1)
      rw [show 2 * S.H - t - 1 + 1 = 2 * S.H - t from Nat.sub_one_add_one (Nat.pos_iff_ne_zero.mp (Nat.sub_pos_of_lt ht))]
    · right; left; rfl
    · left
      show SLink.sp ⟨v, d⟩ (2 * S.H - (t + 1)) = .sp ⟨v, d⟩ (2 * S.H - t - 1)
      rw [show 2 * S.H - (t + 1) = 2 * S.H - t - 1 from (Nat.sub_sub _ _ _).symm]
    · right; right; right; rfl

/-! ## Weight partition across the fixed face -/

def splaqsOf (U : List SPlaq) (S : Slab) : List SPlaq := U.filter fun p => decide (SPIn S p)
def splaqsLowerOff (U : List SPlaq) (S : Slab) : List SPlaq :=
  U.filter fun p => decide (SPIn S p ∧ PLower S p ∧ ¬ PFaceS S p)
def splaqsUpperOff (U : List SPlaq) (S : Slab) : List SPlaq :=
  U.filter fun p => decide (SPIn S p ∧ PUpper S p ∧ ¬ PFaceS S p)
def splaqsFace (U : List SPlaq) (S : Slab) : List SPlaq :=
  U.filter fun p => decide (SPIn S p ∧ PFaceS S p)

theorem slab_plaq_partition_perm (S : Slab) (U : List SPlaq) :
    List.Perm (splaqsOf U S) (splaqsLowerOff U S ++ splaqsUpperOff U S ++ splaqsFace U S) := by
  apply filter_perm3
  · intro p _ hp
    have hp := of_decide_eq_true hp
    by_cases hf : PFaceS S p
    · exact Or.inr (Or.inr (decide_eq_true ⟨hp, hf⟩))
    · rcases plower_or_pupper S p with h | h
      · exact Or.inl (decide_eq_true ⟨hp, h, hf⟩)
      · exact Or.inr (Or.inl (decide_eq_true ⟨hp, h, hf⟩))
  · intro p _ h
    apply decide_eq_true
    rcases h with h | h | h
    · exact (of_decide_eq_true h).1
    · exact (of_decide_eq_true h).1
    · exact (of_decide_eq_true h).1
  · intro p _ ⟨h1, h2⟩
    have h1 := of_decide_eq_true h1
    have h2 := of_decide_eq_true h2
    exact h1.2.2 ((plower_pupper_iff_face S p).mp ⟨h1.2.1, h2.2.1⟩)
  · intro p _ ⟨h1, h2⟩
    exact (of_decide_eq_true h1).2.2 (of_decide_eq_true h2).2
  · intro p _ ⟨h1, h2⟩
    exact (of_decide_eq_true h1).2.2 (of_decide_eq_true h2).2

/-- `Π_{p∈L} w p`. -/
def slabWeight (w : SPlaq → RatPoly) : List SPlaq → RatPoly
  | [] => polyOne
  | p :: L => polyMul (w p) (slabWeight w L)

theorem eval_slabWeight (ρ : Nat → Q') (w : SPlaq → RatPoly) :
    ∀ L : List SPlaq, (evalRatPoly ρ (slabWeight w L)).eqv
      (qprod (L.map fun p => evalRatPoly ρ (w p)))
  | [] => by
    show ((1 : Q') * 1 + 0).eqv 1
    exact (by decide : ((1 : Q') * 1 + 0).eqv 1)
  | p :: L => Q'.eqv_trans _ _ _ (evalRatPoly_mul ρ (w p) (slabWeight w L))
      (Q'.mul_eqv_congr_left _ _ _ (eval_slabWeight ρ w L))

/-- **The slab Gibbs weight factorizes across the fixed face.** -/
theorem slabWeight_split (S : Slab) (U : List SPlaq) (w : SPlaq → RatPoly) :
    RatPolyEqv (slabWeight w (splaqsOf U S))
      (polyMul (polyMul (slabWeight w (splaqsLowerOff U S)) (slabWeight w (splaqsUpperOff U S)))
        (slabWeight w (splaqsFace U S))) := by
  intro ρ
  let f : SPlaq → Q' := fun p => evalRatPoly ρ (w p)
  refine Q'.eqv_trans _ _ _ (eval_slabWeight ρ w _) ?_
  refine Q'.eqv_trans _ _ _ (qprod_perm (List.Perm.map f (slab_plaq_partition_perm S U))) ?_
  rw [List.map_append, List.map_append]
  refine Q'.eqv_trans _ _ _ (qprod_append _ _) ?_
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (qprod_append _ _)) ?_
  refine Q'.eqv_symm (Q'.eqv_trans _ _ _ (evalRatPoly_mul ρ _ _) ?_)
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left _ _ _ (eval_slabWeight ρ w _)) ?_
  refine Q'.mul_eqv_congr_right _ _ _ ?_
  refine Q'.eqv_trans _ _ _ (evalRatPoly_mul ρ _ _) ?_
  exact Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (eval_slabWeight ρ w _))
    (Q'.mul_eqv_congr_left _ _ _ (eval_slabWeight ρ w _))

end YMGap.RG.Slab

#check @YMGap.RG.Slab.refl_refl
#check @YMGap.RG.Slab.refl_in
#check @YMGap.RG.Slab.reflP_reflP
#check @YMGap.RG.Slab.lower_upper_iff_face
#check @YMGap.RG.Slab.refl_lower
#check @YMGap.RG.Slab.refl_upper
#check @YMGap.RG.Slab.refl_face
#check @YMGap.RG.Slab.reflP_lower
#check @YMGap.RG.Slab.plaqLinksS_in
#check @YMGap.RG.Slab.plaqLinksS_lower
#check @YMGap.RG.Slab.plaqLinksS_face
#check @YMGap.RG.Slab.refl_mem_plaqLinksS
#check @YMGap.RG.Slab.slab_plaq_partition_perm
#check @YMGap.RG.Slab.slabWeight_split
#print axioms YMGap.RG.Slab.refl_refl
#print axioms YMGap.RG.Slab.refl_in
#print axioms YMGap.RG.Slab.reflP_reflP
#print axioms YMGap.RG.Slab.lower_upper_iff_face
#print axioms YMGap.RG.Slab.refl_lower
#print axioms YMGap.RG.Slab.refl_upper
#print axioms YMGap.RG.Slab.refl_face
#print axioms YMGap.RG.Slab.reflP_lower
#print axioms YMGap.RG.Slab.plaqLinksS_in
#print axioms YMGap.RG.Slab.plaqLinksS_lower
#print axioms YMGap.RG.Slab.plaqLinksS_upper
#print axioms YMGap.RG.Slab.plaqLinksS_face
#print axioms YMGap.RG.Slab.refl_mem_plaqLinksS
#print axioms YMGap.RG.Slab.slab_plaq_partition_perm
#print axioms YMGap.RG.Slab.slabWeight_split
