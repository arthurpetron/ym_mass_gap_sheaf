/-
**G2/G6 closure — the Gibbs weight split and the conditional factorization at the
level the Haar functional sees, with no syntactic-order mismatch.**

G2 (`gibbsWeight_split`) was stated as `RatPolyEqv` (pointwise evaluation), while
G6 (`halves_independent_given_face`) is about the particular product order
`((F₁W_{L∖Σ})(F₂W_{R∖Σ}))W_Σ`; Haar invariance under `RatPolyEqv` is not available.
Here both are restated through the repo's context-stable Haar equivalence
`SU2HaarAlgebra.PE n` (`pe_haar`: equal Haar integrals; closed under products,
commutative, associative, unital):

* `te_pe` — termwise equivalence implies `PE`.
* `gibbsWeight_append_pe`, `gibbsWeight_perm_pe` — the Gibbs product is `PE`-invariant
  under list concatenation/permutation.
* `gibbsWeight_split_pe` — **G2 at Haar level**: `PE n W_B ((W_{L∖Σ}·W_{R∖Σ})·W_Σ)`.
* `pin_gibbsWeight_TE` — pinning commutes with the Gibbs product.
* `conditional_factorization_gibbs` — **G6 end-to-end**: with the face pinned by `ζ`,
  `∫ pin_ζ[(F₁F₂)·W_B] ≈ ∫ pin_ζ(F₁W_{L∖Σ}) · ∫ pin_ζ(F₂W_{R∖Σ}) · ∫ pin_ζ W_Σ`,
  for the *whole-box* weight `W_B = Π_{p∈B} w_p` in the natural order.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxHalvesIndependence
import YMGap.Continuum.SU2HaarAlgebra

namespace YMGap.RG.Box3

open YMGap.Constructive
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.BF4GeometricHaarMehlerProjection
open YMGap.Continuum.BF4CompactActionCPOrder
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionBlockLocality
open YMGap.Continuum.SU2HaarAlgebra
open YMGap.Continuum.RingNormaliser (monoMul)

local infix:50 " ≈ " => Q'.eqv

theorem te_pe (n : Nat) : ∀ {p q : RatPoly}, TE p q → PE n p q
  | [], [], _ => pe_refl n []
  | a :: p, b :: q, ⟨h1, h2, h3⟩ => fun m => by
    show a.2 * quaternionHaarMono n (monoMul m a.1) + phi n p m ≈
      b.2 * quaternionHaarMono n (monoMul m b.1) + phi n q m
    rw [h1]
    exact Q'.add_eqv_congr' (Q'.mul_eqv_congr_right _ _ _ h2) (te_pe n h3 m)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem TE_symm : ∀ {p q : RatPoly}, TE p q → TE q p
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2, h3⟩ => ⟨h1.symm, Q'.eqv_symm h2, TE_symm h3⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem pe_one_left (n : Nat) (X : RatPoly) : PE n (polyMul polyOne X) X :=
  pe_const n 1 (Q'.eqv_refl 1) X

theorem gibbsWeight_append_pe (n : Nat) (w : Plaq → RatPoly) :
    ∀ L M : List Plaq, PE n (gibbsWeight w (L ++ M)) (polyMul (gibbsWeight w L) (gibbsWeight w M))
  | [], M => pe_symm n (pe_one_left n _)
  | q :: L, M => by
    show PE n (polyMul (w q) (gibbsWeight w (L ++ M)))
      (polyMul (polyMul (w q) (gibbsWeight w L)) (gibbsWeight w M))
    exact pe_trans n (pe_mulL n (w q) (gibbsWeight_append_pe n w L M))
      (pe_symm n (pe_assoc n _ _ _))

theorem gibbsWeight_perm_pe (n : Nat) (w : Plaq → RatPoly) {L M : List Plaq}
    (h : List.Perm L M) : PE n (gibbsWeight w L) (gibbsWeight w M) := by
  induction h with
  | nil => exact pe_refl n _
  | cons q _ ih => exact pe_mulL n (w q) ih
  | swap a b L =>
    show PE n (polyMul (w b) (polyMul (w a) (gibbsWeight w L)))
      (polyMul (w a) (polyMul (w b) (gibbsWeight w L)))
    refine pe_trans n (pe_symm n (pe_assoc n _ _ _)) ?_
    exact pe_trans n (pe_mulR n _ (pe_comm n _ _)) (pe_assoc n _ _ _)
  | trans _ _ ih1 ih2 => exact pe_trans n ih1 ih2

/-- **G2 at Haar level.** -/
theorem gibbsWeight_split_pe (n : Nat) {B : Box} {i : Ax} {k : Nat} (hc : Cut B i k)
    (U : List Plaq) (w : Plaq → RatPoly) :
    PE n (gibbsWeight w (plaqsOf U B))
      (polyMul (polyMul (gibbsWeight w (plaqsLeftOff U B i k)) (gibbsWeight w (plaqsRightOff U B i k)))
        (gibbsWeight w (plaqsFace U B i k))) := by
  refine pe_trans n (gibbsWeight_perm_pe n w (plaq_partition_perm hc U)) ?_
  refine pe_trans n (gibbsWeight_append_pe n w _ _) ?_
  exact pe_mulR n _ (gibbsWeight_append_pe n w _ _)

/-- Haar integrals of the whole-box weight split accordingly. -/
theorem haar_gibbsWeight_split (n : Nat) {B : Box} {i : Ax} {k : Nat} (hc : Cut B i k)
    (U : List Plaq) (w : Plaq → RatPoly) (F : RatPoly) :
    quaternionHaar n (polyMul F (gibbsWeight w (plaqsOf U B))) ≈
      quaternionHaar n (polyMul F (polyMul (polyMul (gibbsWeight w (plaqsLeftOff U B i k))
        (gibbsWeight w (plaqsRightOff U B i k))) (gibbsWeight w (plaqsFace U B i k)))) :=
  pe_haar n (pe_mulL n F (gibbsWeight_split_pe n hc U w))

theorem pin_polyOne_TE (ζ : Nat → Option Q') : TE (pin ζ polyOne) polyOne :=
  ⟨rfl, (by decide : ((1 : Q') * 1).eqv 1), trivial⟩

theorem pin_gibbsWeight_TE (ζ : Nat → Option Q') (w : Plaq → RatPoly) :
    ∀ L : List Plaq, TE (pin ζ (gibbsWeight w L)) (gibbsWeight (fun q => pin ζ (w q)) L)
  | [] => pin_polyOne_TE ζ
  | q :: L => TE_trans (pin_polyMul_TE ζ (w q) _)
      (polyMul_TE (TE_refl _) (pin_gibbsWeight_TE ζ w L))

/-- `(ab)((cd)e) ≡ ((ac)(bd))e` under Haar. -/
theorem pe_rearrange (n : Nat) (a b c d e : RatPoly) :
    PE n (polyMul (polyMul a b) (polyMul (polyMul c d) e))
      (polyMul (polyMul (polyMul a c) (polyMul b d)) e) := by
  refine pe_trans n (pe_symm n (pe_assoc n _ _ _)) (pe_mulR n e ?_)
  refine pe_trans n (pe_assoc n _ _ _) ?_
  refine pe_trans n (pe_mulL n a (pe_symm n (pe_assoc n _ _ _))) ?_
  refine pe_trans n (pe_mulL n a (pe_mulR n d (pe_comm n b c))) ?_
  refine pe_trans n (pe_mulL n a (pe_assoc n _ _ _)) ?_
  exact pe_symm n (pe_assoc n _ _ _)

/-- Pinning, as seen by Haar, is a ring map on these products. -/
theorem pin_mul_pe (n : Nat) (ζ : Nat → Option Q') (p q : RatPoly) :
    PE n (pin ζ (polyMul p q)) (polyMul (pin ζ p) (pin ζ q)) :=
  te_pe n (pin_polyMul_TE ζ p q)

section Gibbs

variable {blocks N : Nat} {B : Box} {i : Ax} {n : Nat} {ζ : Nat → Option Q'}

/-- **G6 end-to-end.**  Whole-box Gibbs weight in its natural order; face pinned by `ζ`;
`F₁` left-local, `F₂` right-local. -/
theorem conditional_factorization_gibbs (hc : Cut B i n)
    (hpin : ∀ b, InF N B i n b → Pinned ζ b)
    (U : List Plaq) {w : Plaq → RatPoly} (hw : PlaqLocal blocks N w)
    (hws : ∀ q, SupportedQuaternionBlocks blocks (w q)) {F₁ F₂ : RatPoly}
    (hF₁s : SupportedQuaternionBlocks blocks F₁) (hF₂s : SupportedQuaternionBlocks blocks F₂)
    (hF₁ : BlockLocal blocks (InL N B i n) F₁) (hF₂ : BlockLocal blocks (InR N B i n) F₂) :
    quaternionHaar blocks (pin ζ (polyMul (polyMul F₁ F₂) (gibbsWeight w (plaqsOf U B)))) ≈
      (quaternionHaar blocks (pin ζ (polyMul F₁ (gibbsWeight w (plaqsLeftOff U B i n)))) *
        quaternionHaar blocks (pin ζ (polyMul F₂ (gibbsWeight w (plaqsRightOff U B i n))))) *
      quaternionHaar blocks (pin ζ (gibbsWeight w (plaqsFace U B i n))) := by
  refine Q'.eqv_trans _ _ _ ?_ (halves_independent_given_face hpin U hw hws hF₁s hF₂s hF₁ hF₂)
  apply pe_haar blocks
  let P := pin ζ
  let A := gibbsWeight w (plaqsLeftOff U B i n)
  let Bw := gibbsWeight w (plaqsRightOff U B i n)
  let C := gibbsWeight w (plaqsFace U B i n)
  -- left side: P((F₁F₂)W_B) ≡ (PF₁·PF₂)·P(W_B) ≡ (PF₁·PF₂)·((PA·PB)·PC)
  have hWB : PE blocks (P (gibbsWeight w (plaqsOf U B)))
      (polyMul (polyMul (P A) (P Bw)) (P C)) := by
    refine pe_trans blocks (te_pe blocks (pin_gibbsWeight_TE ζ w _)) ?_
    refine pe_trans blocks (gibbsWeight_split_pe blocks hc U _) ?_
    have hAB : PE blocks (polyMul (gibbsWeight (fun q => P (w q)) (plaqsLeftOff U B i n))
        (gibbsWeight (fun q => P (w q)) (plaqsRightOff U B i n))) (polyMul (P A) (P Bw)) :=
      pe_trans blocks (pe_mulR blocks _ (te_pe blocks (TE_symm (pin_gibbsWeight_TE ζ w _))))
        (pe_mulL blocks _ (te_pe blocks (TE_symm (pin_gibbsWeight_TE ζ w _))))
    exact pe_trans blocks (pe_mulR blocks _ hAB)
      (pe_mulL blocks _ (te_pe blocks (TE_symm (pin_gibbsWeight_TE ζ w _))))
  refine pe_trans blocks (pin_mul_pe blocks ζ _ _) ?_
  refine pe_trans blocks (pe_mulR blocks _ (pin_mul_pe blocks ζ F₁ F₂)) ?_
  refine pe_trans blocks (pe_mulL blocks _ hWB) ?_
  refine pe_trans blocks (pe_rearrange blocks (P F₁) (P F₂) (P A) (P Bw) (P C)) ?_
  -- right side: P(((F₁A)(F₂B))C) ≡ ((PF₁·PA)(PF₂·PB))·PC
  refine pe_symm blocks ?_
  refine pe_trans blocks (pin_mul_pe blocks ζ _ _) ?_
  refine pe_mulR blocks _ ?_
  refine pe_trans blocks (pin_mul_pe blocks ζ _ _) ?_
  exact pe_trans blocks (pe_mulR blocks _ (pin_mul_pe blocks ζ _ _))
    (pe_mulL blocks _ (pin_mul_pe blocks ζ _ _))

end Gibbs

end YMGap.RG.Box3

#check @YMGap.RG.Box3.te_pe
#check @YMGap.RG.Box3.gibbsWeight_append_pe
#check @YMGap.RG.Box3.gibbsWeight_perm_pe
#check @YMGap.RG.Box3.gibbsWeight_split_pe
#check @YMGap.RG.Box3.haar_gibbsWeight_split
#check @YMGap.RG.Box3.pin_gibbsWeight_TE
#check @YMGap.RG.Box3.conditional_factorization_gibbs
#print axioms YMGap.RG.Box3.te_pe
#print axioms YMGap.RG.Box3.gibbsWeight_append_pe
#print axioms YMGap.RG.Box3.gibbsWeight_perm_pe
#print axioms YMGap.RG.Box3.gibbsWeight_split_pe
#print axioms YMGap.RG.Box3.haar_gibbsWeight_split
#print axioms YMGap.RG.Box3.pin_gibbsWeight_TE
#print axioms YMGap.RG.Box3.conditional_factorization_gibbs
