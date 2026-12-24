/-
# Split UV/IR relative dissipation: kernel obstruction, split Schur bound, chain floor

**Label: conditional scalar/algebraic statement layer. NOT gap evidence and NOT a proof of the
Yang–Mills mass gap, and NOT a chart closure.**

Types follow `RelativeDissipationScaleChain.lean`: squared norms `A, B, C, F` live in the
constructive reals `RC`, coefficients (`δ`, `θ_UV`, `r`) are rationals `Q'`; the order is `RCle`.
Every analytic input is an explicit hypothesis.

1. `hschur_ker_lower_bound`: if `F ≤ δ·A + (1-δ)·C` and `C = 0`, then `F ≤ δ·A`; the rational
   ratio form `F/A ≤ δ` (for `0 < A`) is `hschur_ker_ratio_bound`.  Reading: on a vector in the
   kernel of a linear coarsening the coarse squared norm `C` vanishes, so the relative
   comparison degenerates to the fine-only bound `F ≤ δ·A`; the coarse contraction `r` cannot
   help there.  This is an algebraic remark about the comparison, not a statement about any
   particular coarsening.
2. `SplitUVIRSchur` / `contraction_of_split_uv_ir`: a split comparison
   `F ≤ θ_UV·(A-B) + δ·B + (1-δ)·C` with `B ≤ A`, `C ≤ r²·B`, `0 ≤ δ ≤ 1`,
   `θ_UV ≤ r²` and `r² ≤ 1` yields `F ≤ relativeFactor δ r · A`.
   The hypothesis `r² ≤ 1` is NOT redundant: without it the bound fails, e.g.
   `δ = 1/2`, `B = 0`, `A = 1`, `θ_UV = r² = 4`, `C = 0`, `F = 4`, while
   `relativeFactor (1/2) 2 = 1/2 + 1/2·4 = 5/2 < 4`.  It is recorded as the named
   hypothesis `hrsq1`.  The hypotheses `0 ≤ B`, `0 ≤ C` and `0 ≤ θ_UV` are not needed for the
   algebra (the UV estimate only needs `B ≤ A`, and the coarse estimate only `C ≤ r²·B`);
   they are kept as explicit hypotheses, named with a leading underscore so that the
   unused-variable linter stays silent.
3. Chain integration: `relativeRate_side_floor_split_uv_ir` takes the exact hypotheses of
   `RelativeDissipationScaleChain.relativeRate_side_floor` plus per-scale split data with
   `θ_UV n ≤ r_n²` (`r_n = relativeRate seed δ n`), and returns the unchanged floor
   together with the per-scale split bound `F n ≤ relativeFactor (δ n) r_n · A n`.  The floor
   itself depends only on `seed`, `δ` and the prefix budget, so the UV split adds no cost to it;
   the split inputs are consumed in the second conjunct.
-/

import YMGap.RG.RelativeDissipationScaleChain
import YMGap.Continuum.RCPolynomialFunctional
import YMGap.Continuum.ReconstructionCapstone
import YMGap.Continuum.BF4ExactSlabThermodynamicTimeDefectMoments
import YMGap.Constructive.RegularCRealArith

namespace YMGap.RG.SplitUVIRRelativeDissipation

set_option autoImplicit false

open YMGap.Constructive YMGap.Constructive.CReal
open YMGap.Constructive.Q' (divPos divPos_le_of_le_mul)
open YMGap.Continuum.RingNormaliser (PolyExpr normalize eval poly_identity_of_normal_eq)
open YMGap.Continuum.RCPolynomialFunctional (rc_scale_coeff_add)
open YMGap.Continuum.BF4ExactSlabThermodynamicTimeDefectMoments (sub_nonnegative)
open YMGap.Continuum.BF4WilsonAllNomeRGRelativeDissipation (relativeFactor)
open YMGap.Continuum.BF4WilsonAllNomeRGDissipationBudget (relativeRate relativeRate_bounds)
open YMGap.Continuum.BF4WilsonAllNomeRGStepComposition (latticeMarginOf)
open YMGap.RG.RelativeDissipationScaleChain (relativeRate_side_floor)

/-! ## Local `RC` bookkeeping -/

private theorem rc_add_assoc (a b c : RC) :
    RCadd (RCadd a b) c = RCadd a (RCadd b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro A B C
  exact Quotient.sound (SumOfSquares.Equiv_of_approx_eqv
    (fun n => Q'.add_assoc_eqv (A.approx n) (B.approx n) (C.approx n)))

private theorem rc_add_zero (a : RC) : RCadd a RCzero = a := by
  refine Quotient.inductionOn a ?_
  exact fun A => Quotient.sound (SumOfSquares.Equiv_of_approx_eqv
    (fun n => Q'.eqv_of_eq (Q'.add_zero' (A.approx n))))

private theorem rc_scale_zero_right (s : Q') : RCscale s RCzero = RCzero := by
  exact Quotient.sound (SumOfSquares.Equiv_of_approx_eqv
    (fun n => Q'.mul_zero_eqv s))

/-- Representative-level rebuild of an `RC` term from six rationals: slots
`0,1,2` carry coefficients (`θ, δ, r`), slots `3,4,5` carry the approximations of `A, B, C`. -/
private abbrev RB := Q' → Q' → Q' → CReal → CReal → CReal → CReal

private def envOf (p q r : Q') (a b c : CReal) (n : Nat) : Nat → Q' :=
  fun | 0 => p | 1 => q | 2 => r | 3 => a.approx n | 4 => b.approx n | 5 => c.approx n | _ => 0

/-- `RC` identity in three coefficients and three `RC` values, lifted pointwise from a `Q'`
polynomial identity. -/
private theorem rc_id6 (L R : Q' → Q' → Q' → RC → RC → RC → RC) (fL fR : RB) (eL eR : PolyExpr)
    (hL : ∀ (p q r : Q') (a b c : CReal),
      L p q r (Quotient.mk crealSetoid a) (Quotient.mk crealSetoid b) (Quotient.mk crealSetoid c) =
        Quotient.mk crealSetoid (fL p q r a b c))
    (hR : ∀ (p q r : Q') (a b c : CReal),
      R p q r (Quotient.mk crealSetoid a) (Quotient.mk crealSetoid b) (Quotient.mk crealSetoid c) =
        Quotient.mk crealSetoid (fR p q r a b c))
    (hLe : ∀ (p q r : Q') (a b c : CReal) (n : Nat),
      (fL p q r a b c).approx n = eval (envOf p q r a b c n) eL)
    (hRe : ∀ (p q r : Q') (a b c : CReal) (n : Nat),
      (fR p q r a b c).approx n = eval (envOf p q r a b c n) eR)
    (hn : normalize eL = normalize eR) (p q r : Q') (A B C : RC) : L p q r A B C = R p q r A B C := by
  refine Quotient.inductionOn A ?_
  intro a
  refine Quotient.inductionOn B ?_
  intro b
  refine Quotient.inductionOn C ?_
  intro c
  rw [hL, hR]
  exact Quotient.sound (SumOfSquares.Equiv_of_approx_eqv (fun n => by
    rw [hLe, hRe]
    exact poly_identity_of_normal_eq eL eR hn _))

/-! ## 1. Kernel obstruction -/

/-- **Kernel obstruction (PROVED).**  If the coarse squared norm vanishes (`C = 0`), the relative
comparison `F ≤ δ·A + (1-δ)·C` degenerates to `F ≤ δ·A`. -/
theorem hschur_ker_lower_bound (delta : Q') (A F C : RC) (hC : C = RCzero)
    (hrel : RCle F (RCadd (RCscale delta A) (RCscale ((1 : Q') - delta) C))) :
    RCle F (RCscale delta A) := by
  rw [hC, rc_scale_zero_right, rc_add_zero] at hrel
  exact hrel

/-- **Kernel obstruction, ratio form on `Q'` (PROVED).**  `F ≤ δ·A + (1-δ)·C`, `C = 0`, `0 < A`
give `F/A ≤ δ`, with division by the positive rational `A` via `divPos`. -/
theorem hschur_ker_ratio_bound (delta A F C : Q') (hA : (0 : Q') < A) (hC : C = 0)
    (hrel : F ≤ delta * A + ((1 : Q') - delta) * C) :
    divPos F A hA ≤ delta := by
  subst hC
  have h0 : delta * A + ((1 : Q') - delta) * (0 : Q') ≤ delta * A :=
    Q'.le_trans' _ _ _ (Q'.add_le_add_left _ _ _ (Q'.le_of_eqv (Q'.mul_zero_eqv _)))
      (Q'.le_of_eqv (Q'.eqv_of_eq (Q'.add_zero' _)))
  exact divPos_le_of_le_mul F A hA (Q'.le_trans' _ _ _ hrel h0)

/-! ## 2. Split UV/IR Schur bound -/

/-- The split UV/IR comparison `F ≤ θ_UV·(A-B) + δ·B + (1-δ)·C`. -/
def SplitUVIRSchur (thetaUV delta : Q') (A B C F : RC) : Prop :=
  RCle F (RCadd (RCadd (RCscale thetaUV (RCsub A B)) (RCscale delta B))
    (RCscale ((1 : Q') - delta) C))

/-- `r²·(A-B) + (δ + (1-δ)·r²)·B = r²·A + (δ·(1-r²))·B`. -/
private theorem regroup (delta r : Q') (A B : RC) :
    RCadd (RCscale (r * r) (RCsub A B)) (RCscale (delta + ((1 : Q') - delta) * (r * r)) B) =
      RCadd (RCscale (r * r) A) (RCscale (delta * ((1 : Q') - r * r)) B) := by
  refine rc_id6
    (fun _ q r A B _ => RCadd (RCscale (r * r) (RCsub A B))
      (RCscale (q + ((1 : Q') - q) * (r * r)) B))
    (fun _ q r A B _ => RCadd (RCscale (r * r) A) (RCscale (q * ((1 : Q') - r * r)) B))
    (fun _ q r a b _ => add (mul (ofQ' (r * r)) (add a (neg b)))
      (mul (ofQ' (q + ((1 : Q') - q) * (r * r))) b))
    (fun _ q r a b _ => add (mul (ofQ' (r * r)) a) (mul (ofQ' (q * ((1 : Q') - r * r))) b))
    (.add (.mul (.mul (.var 2) (.var 2)) (.add (.var 3) (.neg (.var 4))))
      (.mul (.add (.var 1) (.mul (.add (.const 1) (.neg (.var 1))) (.mul (.var 2) (.var 2)))) (.var 4)))
    (.add (.mul (.mul (.var 2) (.var 2)) (.var 3))
      (.mul (.mul (.var 1) (.add (.const 1) (.neg (.mul (.var 2) (.var 2))))) (.var 4)))
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (by decide) 0 delta r A B A

/-- `r²·A + k·A = (r² + k)·A`. -/
private theorem collect (r k : Q') (A : RC) :
    RCadd (RCscale (r * r) A) (RCscale k A) = RCscale (r * r + k) A :=
  (rc_scale_coeff_add (r * r) k A).symm

/-- Coefficient identity `(r² + δ·(1-r²)) ≃ relativeFactor δ r`. -/
private theorem coeff_eqv (delta r : Q') :
    (r * r + delta * ((1 : Q') - r * r)).eqv (relativeFactor delta r) :=
  poly_identity_of_normal_eq
    (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.add (.const 1) (.neg (.mul (.var 1) (.var 1))))))
    (.add (.var 0) (.mul (.add (.const 1) (.neg (.var 0))) (.mul (.var 1) (.var 1))))
    (by decide) (fun | 0 => delta | _ => r)

private theorem rc_scale_eqv {s t : Q'} (h : s.eqv t) (x : RC) : RCscale s x = RCscale t x := by
  refine Quotient.inductionOn x ?_
  intro X
  exact Quotient.sound (SumOfSquares.Equiv_of_approx_eqv
    (fun n => Q'.mul_eqv_congr_right s t (X.approx n) h))

/-- **Split UV/IR bound (PROVED, conditional on the listed hypotheses).**
`r² ≤ 1` (`hrsq1`) is required for the stated conclusion; see the file header. -/
theorem contraction_of_split_uv_ir (thetaUV delta r : Q') (A B C F : RC)
    (_hB0 : RCnonneg B) (hBA : RCle B A) (_hC0 : RCnonneg C)
    (hCB : RCle C (RCscale (r * r) B))
    (hd0 : (0 : Q') ≤ delta) (hd1 : delta ≤ (1 : Q'))
    (_ht0 : (0 : Q') ≤ thetaUV) (htr : thetaUV ≤ r * r)
    (hrsq1 : r * r ≤ (1 : Q'))
    (hsplit : SplitUVIRSchur thetaUV delta A B C F) :
    RCle F (RCscale (relativeFactor delta r) A) := by
  have hAB : RCnonneg (RCsub A B) := sub_nonnegative A B hBA
  have hd1' : (0 : Q') ≤ (1 : Q') - delta := Q'.sub_nonneg_of_le hd1
  have hk : (0 : Q') ≤ delta * ((1 : Q') - r * r) :=
    Q'.mul_nonneg _ _ hd0 (Q'.sub_nonneg_of_le hrsq1)
  -- UV part: θ·(A-B) ≤ r²·(A-B)
  have hUV : RCle (RCscale thetaUV (RCsub A B)) (RCscale (r * r) (RCsub A B)) :=
    RCscale_mono_scalar htr hAB
  -- coarse part: (1-δ)·C ≤ ((1-δ)·r²)·B
  have hIR : RCle (RCscale ((1 : Q') - delta) C)
      (RCscale (((1 : Q') - delta) * (r * r)) B) := by
    have h := RCscale_mono hd1' hCB
    rwa [RCscale_RCscale] at h
  have hsum : RCle
      (RCadd (RCadd (RCscale thetaUV (RCsub A B)) (RCscale delta B)) (RCscale ((1 : Q') - delta) C))
      (RCadd (RCadd (RCscale (r * r) (RCsub A B)) (RCscale delta B))
        (RCscale (((1 : Q') - delta) * (r * r)) B)) :=
    RCadd_le_add (RCadd_le_add hUV (RCle_refl _)) hIR
  have hcomb : RCadd (RCadd (RCscale (r * r) (RCsub A B)) (RCscale delta B))
      (RCscale (((1 : Q') - delta) * (r * r)) B) =
      RCadd (RCscale (r * r) (RCsub A B))
        (RCscale (delta + ((1 : Q') - delta) * (r * r)) B) := by
    rw [rc_add_assoc, rc_scale_coeff_add]
  rw [hcomb, regroup] at hsum
  -- k·B ≤ k·A
  have hBA' : RCle (RCscale (delta * ((1 : Q') - r * r)) B)
      (RCscale (delta * ((1 : Q') - r * r)) A) := RCscale_mono hk hBA
  have hlast : RCle (RCadd (RCscale (r * r) A) (RCscale (delta * ((1 : Q') - r * r)) B))
      (RCscale (relativeFactor delta r) A) := by
    have h := RCadd_le_add (RCle_refl (RCscale (r * r) A)) hBA'
    rw [collect] at h
    rwa [rc_scale_eqv (coeff_eqv delta r) A] at h
  exact RCle_trans hsplit (RCle_trans hsum hlast)

/-! ## 3. Chain integration -/

/-- The squared rate `r_n²` of the constructed relative-rate chain. -/
def chainRateSq (seed : Q') (delta : Nat → Q') (n : Nat) : Q' :=
  relativeRate seed delta n * relativeRate seed delta n

/-- `r_n² ≤ 1` is available from the PROVED `relativeRate_bounds` when `seed ≤ 1`. -/
theorem chainRateSq_le_one (seed : Q') (delta : Nat → Q')
    (hs0 : (0 : Q') ≤ seed) (hs1 : seed ≤ (1 : Q'))
    (hd0 : ∀ n, (0 : Q') ≤ delta n) (hd1 : ∀ n, delta n ≤ (1 : Q')) (n : Nat) :
    chainRateSq seed delta n ≤ (1 : Q') := by
  obtain ⟨h0, h1⟩ := relativeRate_bounds seed delta hs0 hs1 hd0 hd1 n
  unfold chainRateSq
  exact Q'.le_trans' _ _ _ (Q'.mul_le_mul_of_nonneg h1 h1 (by decide) h0) (by decide)

/-- **Chain floor with a split UV/IR step at every scale (PROVED, conditional).**
Hypotheses `seed, Dq, delta, hs0, hs1, hD0, hD, hd0, hd1, hprefix` are exactly those of
`RelativeDissipationScaleChain.relativeRate_side_floor`.  The additional data are, per scale `n`,
squared norms `A n, B n, C n, F n` satisfying the split UV/IR comparison with
`θ_UV n ≤ r_n²`.  The side condition `r_n² ≤ 1` is discharged from the PROVED
`relativeRate_bounds`.  Conclusion: the floor
`2^n (1 - r_n) ≥ (1-seed)(seed-Dq)` holds unchanged, and each split step obeys
`F n ≤ relativeFactor (δ n) r_n · A n`. -/
theorem relativeRate_side_floor_split_uv_ir (seed Dq : Q') (delta : Nat → Q')
    (hs0 : (0 : Q') ≤ seed) (hs1 : seed < (1 : Q')) (hD0 : (0 : Q') ≤ Dq) (hD : Dq < seed)
    (hd0 : ∀ n, (0 : Q') ≤ delta n) (hd1 : ∀ n, delta n ≤ (1 : Q'))
    (hprefix : ∀ n, YMGap.Constructive.RationalTail.finSum delta n ≤ Dq)
    (thetaUV : Nat → Q') (A B C F : Nat → RC)
    (_hB0 : ∀ n, RCnonneg (B n)) (hBA : ∀ n, RCle (B n) (A n)) (_hC0 : ∀ n, RCnonneg (C n))
    (hCB : ∀ n, RCle (C n) (RCscale (chainRateSq seed delta n) (B n)))
    (_ht0 : ∀ n, (0 : Q') ≤ thetaUV n)
    (hUV : ∀ n, thetaUV n ≤ chainRateSq seed delta n)
    (hsplit : ∀ n, SplitUVIRSchur (thetaUV n) (delta n) (A n) (B n) (C n) (F n)) (n : Nat) :
    ((1 : Q') - seed)*(seed-Dq) ≤ Q'.ofNat (2 ^ n) * latticeMarginOf (relativeRate seed delta) n ∧
      (∀ m, RCle (F m) (RCscale (relativeFactor (delta m) (relativeRate seed delta m)) (A m))) :=
  ⟨relativeRate_side_floor seed Dq delta hs0 hs1 hD0 hD hd0 hd1 hprefix n,
   fun m => contraction_of_split_uv_ir (thetaUV m) (delta m) (relativeRate seed delta m)
     (A m) (B m) (C m) (F m) (_hB0 m) (hBA m) (_hC0 m) (hCB m) (hd0 m) (hd1 m) (_ht0 m)
     (hUV m) (chainRateSq_le_one seed delta hs0 (Q'.le_of_lt hs1) hd0 hd1 m) (hsplit m)⟩

end YMGap.RG.SplitUVIRRelativeDissipation
