/-
# One-loop Schur overshoot: rational identity, lower/upper bounds, and chain integration

**Label: conditional scalar/algebraic statement layer. NOT gap evidence, NOT a proof of the
Yang–Mills mass gap, and NOT a chart closure.**

Types follow `RelativeDissipationScaleChain.lean` and `SplitUVIRRelativeDissipation.lean`:
rational scalars live in `Q'` (division by positive rationals via `Q'.divPos`), quadratic-form
values live in `RC` with order `RCle`.  Every analytic input is an explicit hypothesis.

1. **Schur overshoot identity and lower bound** (`schur_overshoot_identity`,
   `schur_overshoot_nonneg`, `schur_overshoot_pos`, `schur_overshoot_lower_bound`,
   `schur_overshoot_delta_lower_bound`, plus `RC` form `schur_overshoot_rc_identity` /
   `schur_overshoot_rc_lower_bound`):
   For `0 < θ_UV - μ` and `0 < λ - μ`,
     `w / (θ_UV - μ) - w / (λ - μ)  ≃  ((λ - θ_UV) · w) / ((θ_UV - μ) · (λ - μ))`.
   When `θ_UV < λ` and `w ≥ 0` (`w > 0`), the overshoot is nonnegative (strictly positive);
   any Schur defect `δ` that absorbs it is bounded below by this exact fraction.
2. **One-loop `g⁴` Schur reduction** (`one_loop_schur_reduction`,
   `one_loop_overshoot_upper_bound`, `one_loop_schur_reduction_rc`,
   `one_loop_overshoot_upper_bound_rc`):
   If `0 ≤ w ≤ (C · g²)² · B` and `0 < gap ≤ θ_UV - μ`, then
     `w / (θ_UV - μ) ≤ (C² / gap) · g⁴ · B`
   and the overshoot `w / (θ_UV - μ) - w / (λ - μ)` satisfies the same upper bound.
3. **Telescoping `O(1/n²)` prefix budget and chain integration**
   (`inv_prod_eq_tele`, `finSum_inv_prod_le`, `one_loop_quartic_prefix_budget`,
   `relativeRate_side_floor_one_loop_schur`, `relativeRate_side_floor_one_loop_telescoping`):
   When `g_k² ≤ K / (N₀ + k + 2)` and `δ_k ≤ (C² / gap) · g_k⁴`, the prefix sums telescope to
   `finSum δ n ≤ (C² / gap) · K² / (N₀ + 1)`, wiring directly into
   `SplitUVIRRelativeDissipation.relativeRate_side_floor_split_uv_ir` with unchanged dyadic floor
   `2^n (1 - r_n) ≥ (1 - seed)(seed - D_q)`.
-/

import YMGap.RG.SplitUVIRRelativeDissipation

namespace YMGap.RG.SchurOvershootOneLoop

set_option autoImplicit false

open YMGap.Constructive YMGap.Constructive.CReal
open YMGap.Constructive.Q' (divPos divPos_mul_eqv divPos_le_of_le_mul divPos_pos)
open YMGap.Constructive.RationalTail (finSum)
open YMGap.Continuum.RingNormaliser (poly_identity_of_normal_eq)
open YMGap.Continuum.BF4WilsonAllNomeRGRelativeDissipation (relativeFactor)
open YMGap.Continuum.BF4WilsonAllNomeRGDissipationBudget (relativeRate)
open YMGap.Continuum.BF4WilsonAllNomeRGStepComposition (latticeMarginOf)
open YMGap.RG.RelativeDissipationScaleChain (inv inv_nonneg inv_sq_le_tele finSum_le_tele)
open YMGap.RG.SplitUVIRRelativeDissipation
  (SplitUVIRSchur chainRateSq relativeRate_side_floor_split_uv_ir)

local infix:50 " ≈ " => Q'.eqv

/-! ## Local `Q'` and `RC` helpers -/

/-- `a < b → 0 < b - a` on `Q'`. -/
theorem q_sub_pos_of_lt {a b : Q'} (h : a < b) : (0 : Q') < b - a := by
  show (0 : Int) * ((b - a).den : Int) < (b - a).num * ((0 : Q').den : Int)
  rw [Int.zero_mul]
  change (0 : Int) < (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * 1
  rw [Int.mul_one, Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_pos.mpr h

/-- Right-cancellation of a positive rational factor under `Q'.eqv`. -/
private theorem q_eqv_of_mul_pos_eqv {x y d : Q'} (hd : (0 : Q') < d)
    (h : x * d ≈ y * d) : x ≈ y := by
  have hr := Q'.mul_eqv_congr_right (x * d) (y * d) (Q'.recipPos d hd) h
  have hx : (x * d) * Q'.recipPos d hd ≈ x :=
    Q'.eqv_trans _ _ _ (Q'.mul_assoc_eqv x d (Q'.recipPos d hd))
      (Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left x _ _ (Q'.mul_recipPos_eqv d hd))
        (Q'.mul_one_eqv x))
  have hy : (y * d) * Q'.recipPos d hd ≈ y :=
    Q'.eqv_trans _ _ _ (Q'.mul_assoc_eqv y d (Q'.recipPos d hd))
      (Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left y _ _ (Q'.mul_recipPos_eqv d hd))
        (Q'.mul_one_eqv y))
  exact Q'.eqv_trans _ _ _ (Q'.eqv_symm hx) (Q'.eqv_trans _ _ _ hr hy)

/-- `0 ≤ p → 0 ≤ p / q` for `0 < q`. -/
private theorem q_divPos_nonneg {p q : Q'} (hq : (0 : Q') < q) (hp : (0 : Q') ≤ p) :
    (0 : Q') ≤ divPos p q hq :=
  Q'.mul_nonneg p (Q'.recipPos q hq) hp (Q'.le_of_lt (Q'.recipPos_pos q hq))

/-- Monotonicity of `divPos`: `0 ≤ p₁ ≤ p₂` and `0 < q₂ ≤ q₁` give `p₁ / q₁ ≤ p₂ / q₂`. -/
private theorem q_divPos_le_divPos {p1 p2 q1 q2 : Q'} (hq1 : (0 : Q') < q1) (hq2 : (0 : Q') < q2)
    (hp1 : (0 : Q') ≤ p1) (hp : p1 ≤ p2) (hq : q2 ≤ q1) :
    divPos p1 q1 hq1 ≤ divPos p2 q2 hq2 := by
  apply divPos_le_of_le_mul p1 q1 hq1
  have hp2 : (0 : Q') ≤ p2 := Q'.le_trans' _ _ _ hp1 hp
  have hd2 : (0 : Q') ≤ divPos p2 q2 hq2 := q_divPos_nonneg hq2 hp2
  have hmul : divPos p2 q2 hq2 * q2 ≤ divPos p2 q2 hq2 * q1 :=
    Q'.mul_le_mul_of_nonneg_left q2 q1 (divPos p2 q2 hq2) hq hd2
  exact Q'.le_trans' _ _ _ hp
    (Q'.le_trans' _ _ _ (Q'.ge_of_eqv (divPos_mul_eqv p2 q2 hq2)) hmul)

private theorem rc_scale_eqv {s t : Q'} (h : s ≈ t) (x : RC) : RCscale s x = RCscale t x := by
  refine Quotient.inductionOn x ?_
  intro X
  exact Quotient.sound (SumOfSquares.Equiv_of_approx_eqv
    (fun n => Q'.mul_eqv_congr_right s t (X.approx n) h))

private theorem rc_scale_sub_coeff (s t : Q') (x : RC) :
    RCsub (RCscale s x) (RCscale t x) = RCscale (s - t) x := by
  refine Quotient.inductionOn x ?_
  intro X
  exact Quotient.sound (SumOfSquares.Equiv_of_approx_eqv (fun n =>
    poly_identity_of_normal_eq
      (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
      (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))
      (by decide) (fun | 0 => s | 1 => t | _ => X.approx n)))

private theorem rc_sub_nonneg_le (a b : RC) (hb : RCnonneg b) : RCle (RCsub a b) a := by
  have hneg : RCle (RCneg b) RCzero := by
    have h := YMGap.Continuum.RCSignedPairBudget.neg_mono hb
    have hz : RCneg RCzero = RCzero :=
      Quotient.sound (SumOfSquares.Equiv_of_approx_eqv (fun _ =>
        poly_identity_of_normal_eq (.neg (.const 0)) (.const 0) (by decide) (fun _ => 0)))
    rwa [hz] at h
  have hadd := RCadd_le_add (RCle_refl a) hneg
  have haz : RCadd a RCzero = a := by
    refine Quotient.inductionOn a ?_
    exact fun A => Quotient.sound (SumOfSquares.Equiv_of_approx_eqv
      (fun n => Q'.eqv_of_eq (Q'.add_zero' (A.approx n))))
  rwa [haz] at hadd

/-! ## 1. Schur overshoot identity and lower bound -/

/-- **Exact rational Schur overshoot identity (PROVED).**
For any `w` and denominators `0 < θ_UV - μ`, `0 < λ - μ`:
  `w / (θ_UV - μ) - w / (λ - μ)  ≃  ((λ - θ_UV) · w) / ((θ_UV - μ) · (λ - μ))`. -/
theorem schur_overshoot_identity (w thetaUV lam mu : Q')
    (h1 : (0 : Q') < thetaUV - mu) (h2 : (0 : Q') < lam - mu) :
    (divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2) ≈
      divPos ((lam - thetaUV) * w) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2) := by
  apply q_eqv_of_mul_pos_eqv (Q'.mul_pos h1 h2)
  have hdist :
      (divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2) * ((thetaUV - mu) * (lam - mu)) ≈
        (divPos w (thetaUV - mu) h1 * (thetaUV - mu)) * (lam - mu) +
          -((divPos w (lam - mu) h2 * (lam - mu)) * (thetaUV - mu)) :=
    poly_identity_of_normal_eq
      (.mul (.add (.var 0) (.neg (.var 1))) (.mul (.var 2) (.var 3)))
      (.add (.mul (.mul (.var 0) (.var 2)) (.var 3))
        (.neg (.mul (.mul (.var 1) (.var 3)) (.var 2))))
      (by decide)
      (fun | 0 => divPos w (thetaUV - mu) h1 | 1 => divPos w (lam - mu) h2
           | 2 => thetaUV - mu | _ => lam - mu)
  have ht1 : (divPos w (thetaUV - mu) h1 * (thetaUV - mu)) * (lam - mu) ≈ w * (lam - mu) :=
    Q'.mul_eqv_congr_right _ _ _ (divPos_mul_eqv w (thetaUV - mu) h1)
  have ht2 : -((divPos w (lam - mu) h2 * (lam - mu)) * (thetaUV - mu)) ≈ -(w * (thetaUV - mu)) :=
    Q'.neg_eqv_congr _ _ (Q'.mul_eqv_congr_right _ _ _ (divPos_mul_eqv w (lam - mu) h2))
  have hsub : w * (lam - mu) + -(w * (thetaUV - mu)) ≈ (lam - thetaUV) * w :=
    poly_identity_of_normal_eq
      (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 3))))
        (.neg (.mul (.var 0) (.add (.var 1) (.neg (.var 3))))))
      (.mul (.add (.var 2) (.neg (.var 1))) (.var 0))
      (by decide) (fun | 0 => w | 1 => thetaUV | 2 => lam | _ => mu)
  have hlhs :
      (divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2) * ((thetaUV - mu) * (lam - mu)) ≈
        (lam - thetaUV) * w :=
    Q'.eqv_trans _ _ _ hdist
      (Q'.eqv_trans _ _ _
        (Q'.eqv_trans _ _ _ (Q'.add_eqv_congr_right _ _ _ ht1) (Q'.add_eqv_congr_left _ _ _ ht2))
        hsub)
  exact Q'.eqv_trans _ _ _ hlhs
    (Q'.eqv_symm (divPos_mul_eqv ((lam - thetaUV) * w) ((thetaUV - mu) * (lam - mu))
      (Q'.mul_pos h1 h2)))

/-- **Nonnegativity of the Schur overshoot (PROVED).**
When `μ < θ_UV < λ` and `0 ≤ w`, `0 ≤ w / (θ_UV - μ) - w / (λ - μ)`. -/
theorem schur_overshoot_nonneg (w thetaUV lam mu : Q')
    (h1 : (0 : Q') < thetaUV - mu) (h2 : (0 : Q') < lam - mu)
    (hθL : thetaUV < lam) (hw : (0 : Q') ≤ w) :
    (0 : Q') ≤ divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2 := by
  have hnum : (0 : Q') ≤ (lam - thetaUV) * w :=
    Q'.mul_nonneg _ _ (Q'.le_of_lt (q_sub_pos_of_lt hθL)) hw
  have hfrac : (0 : Q') ≤
      divPos ((lam - thetaUV) * w) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2) :=
    q_divPos_nonneg (Q'.mul_pos h1 h2) hnum
  exact Q'.le_trans' _ _ _ hfrac (Q'.ge_of_eqv (schur_overshoot_identity w thetaUV lam mu h1 h2))

/-- **Strict positivity of the Schur overshoot (PROVED).**
When `μ < θ_UV < λ` and `0 < w`, `0 < w / (θ_UV - μ) - w / (λ - μ)`. -/
theorem schur_overshoot_pos (w thetaUV lam mu : Q')
    (h1 : (0 : Q') < thetaUV - mu) (h2 : (0 : Q') < lam - mu)
    (hθL : thetaUV < lam) (hw : (0 : Q') < w) :
    (0 : Q') < divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2 := by
  have hnum : (0 : Q') < (lam - thetaUV) * w :=
    Q'.mul_pos (q_sub_pos_of_lt hθL) hw
  have hfrac : (0 : Q') <
      divPos ((lam - thetaUV) * w) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2) :=
    divPos_pos _ _ (Q'.mul_pos h1 h2) hnum
  have hge := Q'.ge_of_eqv (schur_overshoot_identity w thetaUV lam mu h1 h2)
  -- 0 < x and x ≤ y implies 0 < y
  have hxpos : (0 : Int) < (divPos ((lam - thetaUV) * w) ((thetaUV - mu) * (lam - mu))
      (Q'.mul_pos h1 h2)).num := by
    have h : (0 : Int) * _ < _ * 1 := hfrac
    rw [Int.zero_mul, Int.mul_one] at h; exact h
  have hden_pos : (0 : Int) < ((divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2).den : Int) :=
    Int.ofNat_lt.mpr (Q'.den_pos _)
  have hprod : (0 : Int) < (divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2).num *
      ((divPos ((lam - thetaUV) * w) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2)).den : Int) :=
    Int.lt_of_lt_of_le (Int.mul_pos hxpos hden_pos) hge
  have hypos : (0 : Int) < (divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2).num :=
    Int.pos_of_mul_pos_left hprod (Int.ofNat_lt.mpr (Q'.den_pos _))
  show (0 : Int) * _ < _ * 1
  rw [Int.zero_mul, Int.mul_one]; exact hypos

/-- **Implied lower bound on a Schur defect `δ` absorbing the overshoot (PROVED).**
If `w / (θ_UV - μ) - w / (λ - μ) ≤ δ`, then `((λ - θ_UV) · w) / ((θ_UV - μ) · (λ - μ)) ≤ δ`. -/
theorem schur_overshoot_lower_bound (w thetaUV lam mu delta : Q')
    (h1 : (0 : Q') < thetaUV - mu) (h2 : (0 : Q') < lam - mu)
    (habs : divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2 ≤ delta) :
    divPos ((lam - thetaUV) * w) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2) ≤ delta :=
  Q'.le_trans' _ _ _ (Q'.ge_of_eqv (schur_overshoot_identity w thetaUV lam mu h1 h2)) habs

/-- **Scaled `δ · B` lower bound (PROVED).**
If `w / (θ_UV - μ) - w / (λ - μ) ≤ δ · B` and `0 < B`, then
`(((λ - θ_UV) · w) / ((θ_UV - μ) · (λ - μ))) / B ≤ δ`. -/
theorem schur_overshoot_delta_lower_bound (w thetaUV lam mu delta B : Q')
    (h1 : (0 : Q') < thetaUV - mu) (h2 : (0 : Q') < lam - mu) (hB : (0 : Q') < B)
    (habs : divPos w (thetaUV - mu) h1 - divPos w (lam - mu) h2 ≤ delta * B) :
    divPos (divPos ((lam - thetaUV) * w) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2)) B hB
      ≤ delta :=
  divPos_le_of_le_mul _ B hB
    (schur_overshoot_lower_bound w thetaUV lam mu (delta * B) h1 h2 habs)

/-- **`RC` quadratic-form Schur overshoot identity (PROVED).** -/
theorem schur_overshoot_rc_identity (thetaUV lam mu : Q')
    (h1 : (0 : Q') < thetaUV - mu) (h2 : (0 : Q') < lam - mu) (W : RC) :
    RCsub (RCscale (divPos (1 : Q') (thetaUV - mu) h1) W)
          (RCscale (divPos (1 : Q') (lam - mu) h2) W) =
      RCscale (divPos (lam - thetaUV) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2)) W := by
  rw [rc_scale_sub_coeff]
  apply rc_scale_eqv
  have hid := schur_overshoot_identity (1 : Q') thetaUV lam mu h1 h2
  have h1r : divPos ((lam - thetaUV) * (1 : Q')) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2) ≈
      divPos (lam - thetaUV) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2) := by
    unfold divPos
    exact Q'.mul_eqv_congr_right _ _ _ (Q'.mul_one_eqv (lam - thetaUV))
  exact Q'.eqv_trans _ _ _ hid h1r

/-- **`RC` quadratic-form Schur overshoot lower bound (PROVED).** -/
theorem schur_overshoot_rc_lower_bound (thetaUV lam mu delta : Q')
    (h1 : (0 : Q') < thetaUV - mu) (h2 : (0 : Q') < lam - mu) (W B : RC)
    (habs : RCle
      (RCsub (RCscale (divPos (1 : Q') (thetaUV - mu) h1) W)
             (RCscale (divPos (1 : Q') (lam - mu) h2) W))
      (RCscale delta B)) :
    RCle (RCscale (divPos (lam - thetaUV) ((thetaUV - mu) * (lam - mu)) (Q'.mul_pos h1 h2)) W)
      (RCscale delta B) := by
  rwa [schur_overshoot_rc_identity thetaUV lam mu h1 h2 W] at habs

/-! ## 2. One-loop `g⁴` Schur reduction -/

/-- Rational coefficient rearrangement:
`((C · g²) · (C · g²) · B) / gap  ≃  (C² / gap) · g⁴ · B`. -/
private theorem one_loop_coeff_eqv (C g B gap : Q') (hgap : (0 : Q') < gap) :
    divPos ((C * (g * g)) * (C * (g * g)) * B) gap hgap ≈
      divPos (C * C) gap hgap * (g * g * g * g) * B := by
  unfold divPos
  exact poly_identity_of_normal_eq
    (.mul (.mul (.mul (.mul (.var 0) (.mul (.var 1) (.var 1)))
      (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.var 2)) (.var 3))
    (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 3))
      (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1))) (.var 2))
    (by decide) (fun | 0 => C | 1 => g | 2 => B | _ => Q'.recipPos gap hgap)

/-- **One-loop `g⁴` Schur reduction on `Q'` (PROVED).**
If `0 ≤ w ≤ (C · g²)² · B` and `0 < gap ≤ θ_UV - μ`, then
`w / (θ_UV - μ) ≤ (C² / gap) · g⁴ · B`. -/
theorem one_loop_schur_reduction (w C g B gap thetaUV mu : Q')
    (hw0 : (0 : Q') ≤ w)
    (hw : w ≤ (C * (g * g)) * (C * (g * g)) * B)
    (hgap : (0 : Q') < gap) (hgap_le : gap ≤ thetaUV - mu)
    (hθμ : (0 : Q') < thetaUV - mu) :
    divPos w (thetaUV - mu) hθμ ≤ divPos (C * C) gap hgap * (g * g * g * g) * B :=
  Q'.le_trans' _ _ _
    (q_divPos_le_divPos hθμ hgap hw0 hw hgap_le)
    (Q'.le_of_eqv (one_loop_coeff_eqv C g B gap hgap))

/-- **One-loop `g⁴` upper bound on the Schur overshoot itself on `Q'` (PROVED).**
Since `w / (λ - μ) ≥ 0` for `w ≥ 0` and `λ > μ`, the overshoot is bounded by the same
`(C² / gap) · g⁴ · B`. -/
theorem one_loop_overshoot_upper_bound (w C g B gap thetaUV lam mu : Q')
    (hw0 : (0 : Q') ≤ w)
    (hw : w ≤ (C * (g * g)) * (C * (g * g)) * B)
    (hgap : (0 : Q') < gap) (hgap_le : gap ≤ thetaUV - mu)
    (hθμ : (0 : Q') < thetaUV - mu) (hLμ : (0 : Q') < lam - mu) :
    divPos w (thetaUV - mu) hθμ - divPos w (lam - mu) hLμ ≤
      divPos (C * C) gap hgap * (g * g * g * g) * B := by
  have hsub : divPos w (thetaUV - mu) hθμ - divPos w (lam - mu) hLμ ≤
      divPos w (thetaUV - mu) hθμ := by
    have hnn : (0 : Q') ≤ divPos w (lam - mu) hLμ := q_divPos_nonneg hLμ hw0
    have hneg : -(divPos w (lam - mu) hLμ) ≤ (0 : Q') := by
      rw [Q'.zero_le_iff_num_nonneg] at hnn
      change -(divPos w (lam - mu) hLμ).num * (1 : Int) ≤ (0 : Int) * _
      rw [Int.mul_one, Int.zero_mul]
      exact Int.neg_nonpos_of_nonneg hnn
    have h2 := Q'.add_le_add_left (divPos w (thetaUV - mu) hθμ)
      (-(divPos w (lam - mu) hLμ)) 0 hneg
    exact Q'.le_trans' _ _ _ h2 (Q'.le_of_eqv (Q'.eqv_of_eq (Q'.add_zero' _)))
  exact Q'.le_trans' _ _ _ hsub
    (one_loop_schur_reduction w C g B gap thetaUV mu hw0 hw hgap hgap_le hθμ)

/-- **One-loop `g⁴` Schur reduction on `RC` (PROVED).** -/
theorem one_loop_schur_reduction_rc (C g gap thetaUV mu : Q') (W B : RC)
    (hW0 : RCnonneg W)
    (hWB : RCle W (RCscale ((C * (g * g)) * (C * (g * g))) B))
    (hgap : (0 : Q') < gap) (hgap_le : gap ≤ thetaUV - mu)
    (hθμ : (0 : Q') < thetaUV - mu) :
    RCle (RCscale (divPos (1 : Q') (thetaUV - mu) hθμ) W)
      (RCscale (divPos (C * C) gap hgap * (g * g * g * g)) B) := by
  have hd_le : divPos (1 : Q') (thetaUV - mu) hθμ ≤ divPos (1 : Q') gap hgap :=
    q_divPos_le_divPos hθμ hgap (by decide : (0 : Q') ≤ 1) (by decide : (1 : Q') ≤ 1) hgap_le
  have h1 : RCle (RCscale (divPos (1 : Q') (thetaUV - mu) hθμ) W)
      (RCscale (divPos (1 : Q') gap hgap) W) :=
    RCscale_mono_scalar hd_le hW0
  have h2 : RCle (RCscale (divPos (1 : Q') gap hgap) W)
      (RCscale (divPos (1 : Q') gap hgap * ((C * (g * g)) * (C * (g * g)))) B) := by
    have h := RCscale_mono (q_divPos_nonneg hgap (by decide : (0 : Q') ≤ 1)) hWB
    rwa [RCscale_RCscale] at h
  have hcoeff : divPos (1 : Q') gap hgap * ((C * (g * g)) * (C * (g * g))) ≈
      divPos (C * C) gap hgap * (g * g * g * g) := by
    unfold divPos
    exact poly_identity_of_normal_eq
      (.mul (.mul (.const 1) (.var 2))
        (.mul (.mul (.var 0) (.mul (.var 1) (.var 1)))
          (.mul (.var 0) (.mul (.var 1) (.var 1)))))
      (.mul (.mul (.mul (.var 0) (.var 0)) (.var 2))
        (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))
      (by decide) (fun | 0 => C | 1 => g | _ => Q'.recipPos gap hgap)
  rw [rc_scale_eqv hcoeff B] at h2
  exact RCle_trans h1 h2

/-- **One-loop `g⁴` upper bound on the `RC` Schur overshoot (PROVED).** -/
theorem one_loop_overshoot_upper_bound_rc (C g gap thetaUV lam mu : Q') (W B : RC)
    (hW0 : RCnonneg W)
    (hWB : RCle W (RCscale ((C * (g * g)) * (C * (g * g))) B))
    (hgap : (0 : Q') < gap) (hgap_le : gap ≤ thetaUV - mu)
    (hθμ : (0 : Q') < thetaUV - mu) (hLμ : (0 : Q') < lam - mu) :
    RCle
      (RCsub (RCscale (divPos (1 : Q') (thetaUV - mu) hθμ) W)
             (RCscale (divPos (1 : Q') (lam - mu) hLμ) W))
      (RCscale (divPos (C * C) gap hgap * (g * g * g * g)) B) := by
  have hsub_nn : RCnonneg (RCscale (divPos (1 : Q') (lam - mu) hLμ) W) := by
    have h := RCscale_mono (q_divPos_nonneg hLμ (by decide : (0 : Q') ≤ 1)) hW0
    have hz : RCscale (divPos (1 : Q') (lam - mu) hLμ) RCzero = RCzero :=
      Quotient.sound (SumOfSquares.Equiv_of_approx_eqv (fun _ => Q'.mul_zero_eqv _))
    rwa [hz] at h
  exact RCle_trans (rc_sub_nonneg_le _ _ hsub_nn)
    (one_loop_schur_reduction_rc C g gap thetaUV mu W B hW0 hWB hgap hgap_le hθμ)

/-! ## 3. Telescoping `O(1/n²)` prefix budget and chain integration -/

/-- Partial fractions: `1 / ((m+1)(m+2)) ≃ 1/(m+1) - 1/(m+2)`. -/
theorem inv_prod_eq_tele (m : Nat) :
    (inv m * inv (m + 1)) ≈ inv m + -inv (m + 1) := by
  show (1 * 1) * ((inv m + -inv (m + 1)).den : Int) =
    (1 * ((m + 1 + 1 : Nat) : Int) + -1 * ((m + 1 : Nat) : Int)) *
      ((inv m * inv (m + 1)).den : Int)
  rw [Q'.add_den_cast, Q'.mul_den_cast]
  have h1 : (1 : Int) * ((m + 1 + 1 : Nat) : Int) + -1 * ((m + 1 : Nat) : Int) = 1 := by
    rw [Int.one_mul, Int.neg_one_mul, Int.natCast_add (m + 1) 1, Int.add_comm,
      Int.neg_add_cancel_left]
    rfl
  rw [h1, Int.one_mul, Int.one_mul, Int.one_mul]; rfl

/-- **Telescoping `finSum` bound for `1 / ((N₀+k+1)(N₀+k+2))` (PROVED).** -/
theorem finSum_inv_prod_le (N0 : Nat) (c : Q') (hc : (0 : Q') ≤ c) (delta : Nat → Q')
    (h : ∀ k, delta k ≤ c * (inv (N0 + k) * inv (N0 + k + 1))) (n : Nat) :
    finSum delta n ≤ c * inv N0 := by
  have hstep : ∀ k, delta k ≤ c * (inv (N0 + k) + -inv (N0 + (k + 1))) := fun k =>
    Q'.le_trans' _ _ _ (h k)
      (Q'.mul_le_mul_of_nonneg_left _ _ c (Q'.le_of_eqv (inv_prod_eq_tele (N0 + k))) hc)
  have htel := finSum_le_tele delta (fun k => inv (N0 + k)) c hstep n
  refine Q'.le_trans' _ _ _ htel (Q'.mul_le_mul_of_nonneg_left _ _ c ?_ hc)
  have hn := Q'.add_le_add_left (inv (N0 + 0) + -inv (N0 + n)) 0 _ (inv_nonneg (N0 + n))
  exact Q'.le_trans' _ _ _ (Q'.ge_of_eqv (Q'.eqv_of_eq (Q'.add_zero' _)))
    (Q'.le_trans' _ _ _ hn (Q'.le_of_eqv (poly_identity_of_normal_eq
      (.add (.add (.var 0) (.neg (.var 1))) (.var 1)) (.var 0) (by decide)
      (fun | 0 => inv (N0 + 0) | _ => inv (N0 + n)))))

/-- **One-loop `g⁴` telescoping prefix budget (PROVED).**
If `0 ≤ g_k` and `g_k² ≤ K / (N₀ + k + 2)` and `δ_k ≤ c · g_k⁴` (with `c, K ≥ 0`), then
`finSum δ n ≤ c · K² / (N₀ + 1)` for every `n`. -/
theorem one_loop_quartic_prefix_budget (N0 : Nat) (c K : Q') (hc : (0 : Q') ≤ c)
    (hK : (0 : Q') ≤ K) (g delta : Nat → Q')
    (hg : ∀ k, g k * g k ≤ K * inv (N0 + k + 1))
    (hδ : ∀ k, delta k ≤ c * (g k * g k * g k * g k)) (n : Nat) :
    finSum delta n ≤ c * (K * K) * inv N0 := by
  have hstep : ∀ k, delta k ≤ (c * (K * K)) * (inv (N0 + k) + -inv (N0 + (k + 1))) := by
    intro k
    have hg0 : (0 : Q') ≤ g k * g k := SumOfSquares.q_mul_self_nonneg (g k)
    have hKinv0 : (0 : Q') ≤ K * inv (N0 + k + 1) := Q'.mul_nonneg _ _ hK (inv_nonneg _)
    have hsq : (g k * g k) * (g k * g k) ≤ (K * inv (N0 + k + 1)) * (K * inv (N0 + k + 1)) :=
      Q'.mul_le_mul_of_nonneg (hg k) (hg k) hKinv0 hg0
    have h4 : g k * g k * g k * g k ≤ (K * K) * (inv (N0 + k + 1) * inv (N0 + k + 1)) :=
      Q'.le_trans' _ _ _
        (Q'.le_of_eqv (poly_identity_of_normal_eq
          (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))
          (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (by decide)
          (fun _ => g k)))
        (Q'.le_trans' _ _ _ hsq
          (Q'.le_of_eqv (poly_identity_of_normal_eq
            (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
            (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (by decide)
            (fun | 0 => K | _ => inv (N0 + k + 1)))))
    have htele : (K * K) * (inv (N0 + k + 1) * inv (N0 + k + 1)) ≤
        (K * K) * (inv (N0 + k) + -inv (N0 + (k + 1))) :=
      Q'.mul_le_mul_of_nonneg_left _ _ (K * K) (inv_sq_le_tele (N0 + k))
        (Q'.mul_nonneg _ _ hK hK)
    refine Q'.le_trans' _ _ _ (hδ k) ?_
    refine Q'.le_trans' _ _ _
      (Q'.mul_le_mul_of_nonneg_left _ _ c (Q'.le_trans' _ _ _ h4 htele) hc) ?_
    exact Q'.le_of_eqv (Q'.eqv_symm (Q'.mul_assoc_eqv _ _ _))
  have htel := finSum_le_tele delta (fun k => inv (N0 + k)) (c * (K * K)) hstep n
  refine Q'.le_trans' _ _ _ htel
    (Q'.mul_le_mul_of_nonneg_left _ _ (c * (K * K)) ?_ (Q'.mul_nonneg _ _ hc (Q'.mul_nonneg _ _ hK hK)))
  have hn := Q'.add_le_add_left (inv (N0 + 0) + -inv (N0 + n)) 0 _ (inv_nonneg (N0 + n))
  exact Q'.le_trans' _ _ _ (Q'.ge_of_eqv (Q'.eqv_of_eq (Q'.add_zero' _)))
    (Q'.le_trans' _ _ _ hn (Q'.le_of_eqv (poly_identity_of_normal_eq
      (.add (.add (.var 0) (.neg (.var 1))) (.var 1)) (.var 0) (by decide)
      (fun | 0 => inv (N0 + 0) | _ => inv (N0 + n)))))

/-- **Chain integration (direct prefix-budget form, PROVED, conditional).**
Wires one-loop `δ_n = (C² / gap) · g_n⁴` (or bounded by it) directly into
`SplitUVIRRelativeDissipation.relativeRate_side_floor_split_uv_ir`. -/
theorem relativeRate_side_floor_one_loop_schur (seed Dq : Q') (delta : Nat → Q')
    (hs0 : (0 : Q') ≤ seed) (hs1 : seed < (1 : Q')) (hD0 : (0 : Q') ≤ Dq) (hD : Dq < seed)
    (hd0 : ∀ n, (0 : Q') ≤ delta n) (hd1 : ∀ n, delta n ≤ (1 : Q'))
    (hprefix : ∀ n, finSum delta n ≤ Dq)
    (thetaUV : Nat → Q') (A B C_coarse F : Nat → RC)
    (hB0 : ∀ n, RCnonneg (B n)) (hBA : ∀ n, RCle (B n) (A n)) (hC0 : ∀ n, RCnonneg (C_coarse n))
    (hCB : ∀ n, RCle (C_coarse n) (RCscale (chainRateSq seed delta n) (B n)))
    (ht0 : ∀ n, (0 : Q') ≤ thetaUV n)
    (hUV : ∀ n, thetaUV n ≤ chainRateSq seed delta n)
    (hsplit : ∀ n, SplitUVIRSchur (thetaUV n) (delta n) (A n) (B n) (C_coarse n) (F n)) (n : Nat) :
    ((1 : Q') - seed) * (seed - Dq) ≤
        Q'.ofNat (2 ^ n) * latticeMarginOf (relativeRate seed delta) n ∧
      (∀ m, RCle (F m) (RCscale (relativeFactor (delta m) (relativeRate seed delta m)) (A m))) :=
  relativeRate_side_floor_split_uv_ir seed Dq delta hs0 hs1 hD0 hD hd0 hd1 hprefix
    thetaUV A B C_coarse F hB0 hBA hC0 hCB ht0 hUV hsplit n

/-- **Chain integration (telescoping one-loop `g⁴` form, PROVED, conditional).**
Given `g_k² ≤ K / (N₀ + k + 2)` and `δ_k ≤ (C² / gap) · g_k⁴`, with
`Dq = (C² / gap) · K² / (N₀ + 1) < seed`, wires into
`SplitUVIRRelativeDissipation.relativeRate_side_floor_split_uv_ir` with unchanged floor
`2^n (1 - r_n) ≥ (1 - seed)(seed - Dq)` and zero UV cost. -/
theorem relativeRate_side_floor_one_loop_telescoping (N0 : Nat) (seed C gap K : Q')
    (g delta : Nat → Q')
    (hs0 : (0 : Q') ≤ seed) (hs1 : seed < (1 : Q'))
    (hgap : (0 : Q') < gap) (hK : (0 : Q') ≤ K)
    (hbudget : divPos (C * C) gap hgap * (K * K) * inv N0 < seed)
    (hd0 : ∀ n, (0 : Q') ≤ delta n) (hd1 : ∀ n, delta n ≤ (1 : Q'))
    (hg : ∀ k, g k * g k ≤ K * inv (N0 + k + 1))
    (hδ : ∀ k, delta k ≤ divPos (C * C) gap hgap * (g k * g k * g k * g k))
    (thetaUV : Nat → Q') (A B C_coarse F : Nat → RC)
    (hB0 : ∀ n, RCnonneg (B n)) (hBA : ∀ n, RCle (B n) (A n)) (hC0 : ∀ n, RCnonneg (C_coarse n))
    (hCB : ∀ n, RCle (C_coarse n) (RCscale (chainRateSq seed delta n) (B n)))
    (ht0 : ∀ n, (0 : Q') ≤ thetaUV n)
    (hUV : ∀ n, thetaUV n ≤ chainRateSq seed delta n)
    (hsplit : ∀ n, SplitUVIRSchur (thetaUV n) (delta n) (A n) (B n) (C_coarse n) (F n)) (n : Nat) :
    ((1 : Q') - seed) * (seed - divPos (C * C) gap hgap * (K * K) * inv N0) ≤
        Q'.ofNat (2 ^ n) * latticeMarginOf (relativeRate seed delta) n ∧
      (∀ m, RCle (F m) (RCscale (relativeFactor (delta m) (relativeRate seed delta m)) (A m))) := by
  have hc0 : (0 : Q') ≤ divPos (C * C) gap hgap :=
    q_divPos_nonneg hgap (SumOfSquares.q_mul_self_nonneg C)
  have hD0 : (0 : Q') ≤ divPos (C * C) gap hgap * (K * K) * inv N0 :=
    Q'.mul_nonneg _ _ (Q'.mul_nonneg _ _ hc0 (Q'.mul_nonneg _ _ hK hK)) (inv_nonneg N0)
  exact relativeRate_side_floor_split_uv_ir seed _ delta hs0 hs1 hD0 hbudget hd0 hd1
    (one_loop_quartic_prefix_budget N0 (divPos (C * C) gap hgap) K hc0 hK g delta hg hδ)
    thetaUV A B C_coarse F hB0 hBA hC0 hCB ht0 hUV hsplit n

end YMGap.RG.SchurOvershootOneLoop
