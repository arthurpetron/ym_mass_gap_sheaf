/-
**G2 — plaquette partition across the face `Σ`; the Gibbs weight factorizes.**

For a box `B` cut by `Σ = {x_i = n}` into `left`/`right` (G1):

* `plaq_partition_perm`: for ANY enumeration `U` of plaquettes,
  `U|_B  ~  U|_{left∖Σ} ++ U|_{right∖Σ} ++ U|_Σ`   (`List.Perm`),
  where `U|_P = U.filter P`.  With `U = enumPlaqs A` for an ambient box `A ⊇ B`
  (`mem_enumPlaqs`: every plaquette of `B` is listed), `U|_B` is `B`'s plaquette list.
* `gibbsWeight w L = Π_{q∈L} w q` (a `RatPoly` product of arbitrary per-plaquette
  factors, e.g. heat-kernel/character factors), and
  `gibbsWeight_split : RatPolyEqv (gibbsWeight w U|_B)
     (W_left∖Σ · W_right∖Σ · W_Σ)`   (equal as polynomial functions).

Each plaquette is counted exactly once: `Σ`-plaquettes belong to both halves
geometrically (`pin_both`) and are split off into `W_Σ`.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxGeometry
import YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier

namespace YMGap.RG.Box3

open YMGap.Constructive
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.RingNormaliser

local infix:50 " ≈ " => Q'.eqv

/-! ## A generic four-way filter permutation -/

theorem filter_perm3 {α : Type} (P Q R S : α → Bool) :
    ∀ U : List α,
      (∀ a ∈ U, P a = true → Q a = true ∨ R a = true ∨ S a = true) →
      (∀ a ∈ U, (Q a = true ∨ R a = true ∨ S a = true) → P a = true) →
      (∀ a ∈ U, ¬ (Q a = true ∧ R a = true)) →
      (∀ a ∈ U, ¬ (Q a = true ∧ S a = true)) →
      (∀ a ∈ U, ¬ (R a = true ∧ S a = true)) →
      List.Perm (U.filter P) (U.filter Q ++ U.filter R ++ U.filter S)
  | [], _, _, _, _, _ => List.Perm.refl _
  | a :: U, h1, h2, hqr, hqs, hrs => by
    have ih := filter_perm3 P Q R S U
      (fun b hb => h1 b (List.mem_cons_of_mem a hb))
      (fun b hb => h2 b (List.mem_cons_of_mem a hb))
      (fun b hb => hqr b (List.mem_cons_of_mem a hb))
      (fun b hb => hqs b (List.mem_cons_of_mem a hb))
      (fun b hb => hrs b (List.mem_cons_of_mem a hb))
    have ha := List.mem_cons_self (a := a) (l := U)
    cases hq : Q a
    · cases hr : R a
      · cases hs : S a
        · cases hp : P a
          · simp only [List.filter_cons, hp, hq, hr, hs, Bool.false_eq_true, ↓reduceIte]; exact ih
          · rcases h1 a ha hp with h | h | h
            · rw [hq] at h; cases h
            · rw [hr] at h; cases h
            · rw [hs] at h; cases h
        · have hp : P a = true := h2 a ha (Or.inr (Or.inr hs))
          simp only [List.filter_cons, hp, hq, hr, hs, Bool.false_eq_true, ↓reduceIte]
          exact List.Perm.trans (List.Perm.cons a ih) List.perm_middle.symm
      · have hs : S a = false := by
          cases hs : S a
          · rfl
          · exact absurd ⟨hr, hs⟩ (hrs a ha)
        have hp : P a = true := h2 a ha (Or.inr (Or.inl hr))
        simp only [List.filter_cons, hp, hq, hr, hs, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc, List.cons_append]
        simp only [List.append_assoc] at ih
        exact List.Perm.trans (List.Perm.cons a ih) List.perm_middle.symm
    · have hr : R a = false := by
        cases hr : R a
        · rfl
        · exact absurd ⟨hq, hr⟩ (hqr a ha)
      have hs : S a = false := by
        cases hs : S a
        · rfl
        · exact absurd ⟨hq, hs⟩ (hqs a ha)
      have hp : P a = true := h2 a ha (Or.inl hq)
      simp only [List.filter_cons, hp, hq, hr, hs, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact List.Perm.cons a ih

/-! ## Plaquette lists -/

/-- All plaquettes with base point in `[0,hi]` (an over-complete enumeration;
`plaqsOf` filters it). -/
def enumPlaqs (A : Box) : List Plaq :=
  (List.range (A.hi.x + 1)).flatMap fun x =>
    (List.range (A.hi.y + 1)).flatMap fun y =>
      (List.range (A.hi.z + 1)).flatMap fun z =>
        [Plaq.mk ⟨x, y, z⟩ .xy, Plaq.mk ⟨x, y, z⟩ .xz, Plaq.mk ⟨x, y, z⟩ .yz]

theorem mem_enumPlaqs {A : Box} {q : Plaq} (h : VIn A q.v) : q ∈ enumPlaqs A := by
  obtain ⟨⟨x, y, z⟩, p⟩ := q
  have h' := (vin_iff A _).mp h
  simp only at h'
  simp only [enumPlaqs, List.mem_flatMap, List.mem_range]
  refine ⟨x, Nat.lt_succ_of_le h'.1.2, y, Nat.lt_succ_of_le h'.2.1.2, z, Nat.lt_succ_of_le h'.2.2.2, ?_⟩
  cases p <;> simp

def plaqsOf (U : List Plaq) (B : Box) : List Plaq := U.filter fun q => decide (PIn B q)

def plaqsLeftOff (U : List Plaq) (B : Box) (i : Ax) (n : Nat) : List Plaq :=
  U.filter fun q => decide (PIn (left B i n) q ∧ ¬ PFace B i n q)

def plaqsRightOff (U : List Plaq) (B : Box) (i : Ax) (n : Nat) : List Plaq :=
  U.filter fun q => decide (PIn (right B i n) q ∧ ¬ PFace B i n q)

def plaqsFace (U : List Plaq) (B : Box) (i : Ax) (n : Nat) : List Plaq :=
  U.filter fun q => decide (PFace B i n q)

/-- **Plaquette partition across `Σ`.** -/
theorem plaq_partition_perm {B : Box} {i : Ax} {n : Nat} (hc : Cut B i n) (U : List Plaq) :
    List.Perm (plaqsOf U B)
      (plaqsLeftOff U B i n ++ plaqsRightOff U B i n ++ plaqsFace U B i n) := by
  apply filter_perm3
  · intro q _ hp
    have hp := of_decide_eq_true hp
    by_cases hf : PFace B i n q
    · exact Or.inr (Or.inr (decide_eq_true hf))
    · rcases (pin_split hc q).mp hp with h | h
      · exact Or.inl (decide_eq_true ⟨h, hf⟩)
      · exact Or.inr (Or.inl (decide_eq_true ⟨h, hf⟩))
  · intro q _ h
    apply decide_eq_true
    rcases h with h | h | h
    · exact (pin_split hc q).mpr (Or.inl (of_decide_eq_true h).1)
    · exact (pin_split hc q).mpr (Or.inr (of_decide_eq_true h).1)
    · exact (of_decide_eq_true h).1
  · intro q _ ⟨h1, h2⟩
    have h1 := of_decide_eq_true h1
    have h2 := of_decide_eq_true h2
    exact h1.2 ((pin_both q).mp ⟨h1.1, h2.1⟩)
  · intro q _ ⟨h1, h2⟩
    exact (of_decide_eq_true h1).2 (of_decide_eq_true h2)
  · intro q _ ⟨h1, h2⟩
    exact (of_decide_eq_true h1).2 (of_decide_eq_true h2)

/-! ## The Gibbs weight -/

/-- `Π_{q∈L} w q` as a `RatPoly`. -/
def gibbsWeight (w : Plaq → RatPoly) : List Plaq → RatPoly
  | [] => polyOne
  | q :: L => polyMul (w q) (gibbsWeight w L)

/-- `Q'` product. -/
def qprod : List Q' → Q'
  | [] => 1
  | a :: L => a * qprod L

theorem qprod_append : ∀ L M : List Q', qprod (L ++ M) ≈ qprod L * qprod M
  | [], M => Q'.eqv_symm (Q'.one_mul_eqv _)
  | a :: L, M => Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left a _ _ (qprod_append L M))
      (Q'.eqv_symm (Q'.mul_assoc_eqv _ _ _))

theorem mul_left_comm_eqv (a b c : Q') : a * (b * c) ≈ b * (a * c) :=
  Q'.eqv_trans _ _ _ (Q'.eqv_symm (Q'.mul_assoc_eqv a b c))
    (Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ c (Q'.mul_comm_eqv a b))
      (Q'.mul_assoc_eqv b a c))

theorem qprod_perm {L M : List Q'} (h : List.Perm L M) : qprod L ≈ qprod M := by
  induction h with
  | nil => exact Q'.eqv_refl _
  | cons a _ ih => exact Q'.mul_eqv_congr_left a _ _ ih
  | swap a b L => exact mul_left_comm_eqv b a (qprod L)
  | trans _ _ ih1 ih2 => exact Q'.eqv_trans _ _ _ ih1 ih2

theorem eval_gibbsWeight (ρ : Nat → Q') (w : Plaq → RatPoly) :
    ∀ L : List Plaq, evalRatPoly ρ (gibbsWeight w L) ≈ qprod (L.map fun q => evalRatPoly ρ (w q))
  | [] => by
    show (1 : Q') * 1 + 0 ≈ 1
    exact (by decide : (1 : Q') * 1 + 0 ≈ 1)
  | q :: L => Q'.eqv_trans _ _ _ (evalRatPoly_mul ρ (w q) (gibbsWeight w L))
      (Q'.mul_eqv_congr_left _ _ _ (eval_gibbsWeight ρ w L))

/-- **The Gibbs weight factorizes across `Σ`** (as polynomial functions):
`W_B ≡ (W_{left∖Σ} · W_{right∖Σ}) · W_Σ`. -/
theorem gibbsWeight_split {B : Box} {i : Ax} {n : Nat} (hc : Cut B i n)
    (U : List Plaq) (w : Plaq → RatPoly) :
    RatPolyEqv (gibbsWeight w (plaqsOf U B))
      (polyMul (polyMul (gibbsWeight w (plaqsLeftOff U B i n))
        (gibbsWeight w (plaqsRightOff U B i n))) (gibbsWeight w (plaqsFace U B i n))) := by
  intro ρ
  let f : Plaq → Q' := fun q => evalRatPoly ρ (w q)
  refine Q'.eqv_trans _ _ _ (eval_gibbsWeight ρ w _) ?_
  refine Q'.eqv_trans _ _ _ (qprod_perm (List.Perm.map f (plaq_partition_perm hc U))) ?_
  rw [List.map_append, List.map_append]
  refine Q'.eqv_trans _ _ _ (qprod_append _ _) ?_
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (qprod_append _ _)) ?_
  refine Q'.eqv_symm (Q'.eqv_trans _ _ _ (evalRatPoly_mul ρ _ _) ?_)
  refine Q'.mul_eqv_congr_right _ _ _ ?_ |> fun h => Q'.eqv_trans _ _ _ h
    (Q'.mul_eqv_congr_left _ _ _ (eval_gibbsWeight ρ w _))
  refine Q'.eqv_trans _ _ _ (evalRatPoly_mul ρ _ _) ?_
  exact Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (eval_gibbsWeight ρ w _))
    (Q'.mul_eqv_congr_left _ _ _ (eval_gibbsWeight ρ w _))

/-- Plaquettes off `Σ` in the left half have all four links in the left half;
`Σ`-plaquettes have all links in `Σ`. -/
theorem leftOff_links {U : List Plaq} {B : Box} {i : Ax} {n : Nat} {q : Plaq}
    (h : q ∈ plaqsLeftOff U B i n) : ∀ l ∈ plaqLinks q, LIn (left B i n) l :=
  plaqLinks_in (of_decide_eq_true (List.mem_filter.mp h).2).1

theorem rightOff_links {U : List Plaq} {B : Box} {i : Ax} {n : Nat} {q : Plaq}
    (h : q ∈ plaqsRightOff U B i n) : ∀ l ∈ plaqLinks q, LIn (right B i n) l :=
  plaqLinks_in (of_decide_eq_true (List.mem_filter.mp h).2).1

theorem face_links {U : List Plaq} {B : Box} {i : Ax} {n : Nat} {q : Plaq}
    (h : q ∈ plaqsFace U B i n) : ∀ l ∈ plaqLinks q, LFace B i n l :=
  plaqLinks_face (of_decide_eq_true (List.mem_filter.mp h).2)

/-- Sanity: the cube `(2,2,2)` has 36 plaquettes; cut at `x = 1`: 16 + 16 + 4. -/
theorem cube2_counts :
    (plaqsOf (enumPlaqs (cube 2)) (cube 2)).length = 36 ∧
    (plaqsLeftOff (enumPlaqs (cube 2)) (cube 2) .a0 1).length = 16 ∧
    (plaqsRightOff (enumPlaqs (cube 2)) (cube 2) .a0 1).length = 16 ∧
    (plaqsFace (enumPlaqs (cube 2)) (cube 2) .a0 1).length = 4 := by decide

end YMGap.RG.Box3

#check @YMGap.RG.Box3.filter_perm3
#check @YMGap.RG.Box3.mem_enumPlaqs
#check @YMGap.RG.Box3.plaq_partition_perm
#check @YMGap.RG.Box3.gibbsWeight_split
#check @YMGap.RG.Box3.leftOff_links
#check @YMGap.RG.Box3.face_links
#check @YMGap.RG.Box3.cube2_counts
#print axioms YMGap.RG.Box3.filter_perm3
#print axioms YMGap.RG.Box3.mem_enumPlaqs
#print axioms YMGap.RG.Box3.plaq_partition_perm
#print axioms YMGap.RG.Box3.gibbsWeight_split
#print axioms YMGap.RG.Box3.leftOff_links
#print axioms YMGap.RG.Box3.rightOff_links
#print axioms YMGap.RG.Box3.face_links
#print axioms YMGap.RG.Box3.cube2_counts
