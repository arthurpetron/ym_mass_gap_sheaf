/-
  YMGap.RG.C1SurplusSchur -- the A140 / A112 trilinear Schur surplus, statement layer.

  Source: `audits/P2OPP-TAIL-TRANSPORT-2026-12-04.md`, Addendum 112 sec. 1 (step 6),
  Addendum 140, Addendum 153 sec. 2.  For the decoupled chord lemma, with block
  perturbation bounds `E_PP, E_PQ, E_QQ`, `A >= m P + Lam Q` and `Lam - m > E_QQ`, the
  audit concludes `G' + L >= (m - E_PP - E_PQ^2/(Lam - m - E_QQ)) I`.  The proof
  (step 6) reduces to a 2x2 scalar form in `a = |p|`, `b = |q|`:
      (m - E_PP) a^2 - 2 E_PQ a b + (Lam - E_QQ) b^2  >=  sv (a^2 + b^2).
  This file states and proves exactly that scalar lemma over an abstract ordered ring
  (division-free: `pq` is any upper bound of `E_PQ^2/(Lam - m - E_QQ)`, i.e.
  `E_PQ^2 <= pq * (Lam - m - E_QQ)`), the perturbation shift of Addenda 152-153
  (`m, Lam -> m - X, Lam - X`, `surplus_new = surplus_old - X`, `X = 2 F delta`),
  and strict positivity.  The block norms, interpolation (Peano) estimates and the
  matrix-level reduction to `a, b` are NOT formalised here: they enter the consumers
  as explicit hypotheses (see `C1SurplusLayers`).

  Mathlib-free; constructive; no axioms.  U(1)-false chain, but this file is pure
  ring/order plumbing; it is not evidence of a mass gap and does not close any chart.
-/
import YMGap.RG.C1SurplusAlg

set_option autoImplicit false

namespace YMGap.RG.C1Surplus

variable {α : Type} [OCR α]

/-- `Lam - m - E_QQ` (the denominator of the PQ term). -/
def schurDen (m Lam eQQ : α) : α := Lam - m - eQQ

/-- `m - E_PP - pq`, with `pq` an upper bound of `E_PQ^2 / (Lam - m - E_QQ)`. -/
def schurSv (m ePP pq : α) : α := m - ePP - pq

/-- The 2x2 scalar form of A112 step 6:
`(m - E_PP) a^2 - 2 E_PQ a b + (Lam - E_QQ) b^2`. -/
def schurForm (m Lam ePP ePQ eQQ a b : α) : α :=
  (m - ePP) * (a * a) + (Lam - eQQ) * (b * b) - (ePQ + ePQ) * (a * b)

/-- Pure ring identity used to compare the two readings of the denominator. -/
theorem schurDen_eq (m Lam eQQ : α) : schurDen m Lam eQQ = (Lam - eQQ) - m := by
  unfold schurDen
  simp only [sub_eq', add_assoc', add_comm', add_left_comm']

/-- **A140 / A112 step 6 (statement layer).**  If `Lam - m - E_QQ > 0`, `E_PP >= 0` and
`E_PQ^2 <= pq (Lam - m - E_QQ)`, then for all `a, b`
`(m - E_PP - pq)(a^2 + b^2) <= (m - E_PP) a^2 - 2 E_PQ a b + (Lam - E_QQ) b^2`. -/
theorem schur_surplus_form (m Lam ePP ePQ eQQ pq a b : α)
    (hD : 0 < schurDen m Lam eQQ) (hPP : 0 ≤ ePP)
    (hpq : ePQ * ePQ ≤ pq * schurDen m Lam eQQ) :
    schurSv m ePP pq * (a * a + b * b) ≤ schurForm m Lam ePP ePQ eQQ a b := by
  generalize hDd : schurDen m Lam eQQ = D at hD hpq
  have hD0 : 0 ≤ D := OCR.le_of_lt _ _ hD
  have hpq0 : 0 ≤ pq := by
    apply OCR.nonneg_of_mul_nonneg D pq hD
    rw [mul_comm' D pq]
    exact OCR.le_trans _ _ _ (OCR.mul_self_nonneg ePQ) hpq
  have hq : 0 ≤ ePP + pq := add_nonneg' _ _ hPP hpq0
  -- X <= Y  with  X = 2 E_PQ a b,  Y = pq a^2 + (D + E_PP + pq) b^2
  have hXY : (ePQ + ePQ) * (a * b) ≤ pq * (a * a) + (D + ePP + pq) * (b * b) := by
    apply le_of_mul_le_mul_left' D _ _ hD
    have e1 : D * ((ePQ + ePQ) * (a * b)) = (ePQ * a) * (D * b) + (ePQ * a) * (D * b) := by
      simp only [mul_add', mul_comm', mul_left_comm']
    have s1 := two_mul_le' (ePQ * a) (D * b)
    have e2 : (ePQ * a) * (ePQ * a) + (D * b) * (D * b)
        = (ePQ * ePQ) * (a * a) + (D * D) * (b * b) := by
      simp only [mul_comm', mul_left_comm']
    have s2 : (ePQ * ePQ) * (a * a) ≤ (pq * D) * (a * a) :=
      mul_le_mul_of_nonneg_right' _ _ _ hpq (OCR.mul_self_nonneg a)
    have s3 : (D * D) * (b * b) ≤ (D * (D + ePP + pq)) * (b * b) := by
      apply mul_le_mul_of_nonneg_right' _ _ _ _ (OCR.mul_self_nonneg b)
      have n1 : 0 ≤ D * ePP := OCR.mul_nonneg _ _ hD0 hPP
      have n2 : 0 ≤ D * pq := OCR.mul_nonneg _ _ hD0 hpq0
      have t1 : D * D ≤ D * D + D * ePP := le_add_of_nonneg' _ _ n1
      have t2 : D * D + D * ePP ≤ (D * D + D * ePP) + D * pq := le_add_of_nonneg' _ _ n2
      have e3 : D * (D + ePP + pq) = (D * D + D * ePP) + D * pq := by
        rw [mul_add', mul_add']
      rw [e3]; exact OCR.le_trans _ _ _ t1 t2
    have e4 : D * (pq * (a * a) + (D + ePP + pq) * (b * b))
        = (pq * D) * (a * a) + (D * (D + ePP + pq)) * (b * b) := by
      simp only [mul_add', mul_comm', mul_left_comm']
    rw [e1, e4]
    refine OCR.le_trans _ _ _ s1 ?_
    rw [e2]
    exact add_le_add' _ _ _ _ s2 s3
  -- reassemble
  have hA : (m - ePP) = schurSv m ePP pq + pq := (sub_add_cancel' (m - ePP) pq).symm
  have hB : (Lam - eQQ) = schurSv m ePP pq + (D + ePP + pq) := by
    have hdb : D = (Lam - eQQ) - m := by rw [← hDd]; exact schurDen_eq m Lam eQQ
    have h1 : (D + ePP) = (Lam - eQQ) - (m - ePP) := by
      rw [hdb]; simp only [sub_eq', neg_add', neg_neg', add_assoc', add_comm', add_left_comm']
    have h2 : schurSv m ePP pq + (D + ePP + pq)
        = ((m - ePP) - pq) + (((Lam - eQQ) - (m - ePP)) + pq) := by
      unfold schurSv; rw [h1]
    rw [h2]
    have h3 : ((m - ePP) - pq) + (((Lam - eQQ) - (m - ePP)) + pq)
        = ((m - ePP) + -(m - ePP)) + (-pq + pq) + (Lam - eQQ) := by
      simp only [sub_eq', add_assoc', add_comm', add_left_comm']
    rw [h3, OCR.add_neg_cancel, neg_add_cancel', OCR.zero_add, OCR.zero_add]
  have hsum : (m - ePP) * (a * a) + (Lam - eQQ) * (b * b)
      = schurSv m ePP pq * (a * a + b * b)
        + (pq * (a * a) + (D + ePP + pq) * (b * b)) := by
    rw [hA, hB]
    simp only [add_mul', mul_add', add_assoc', add_comm', add_left_comm']
  unfold schurForm
  rw [hsum]
  apply le_sub_of_add_le'
  exact OCR.add_le_add_left _ _ _ hXY

/-- A112 step 6 as stated in the audit: if the form `H = <y, (mP + Lam Q + R) y>` is
bounded below by the scalar 2x2 form (block bounds on `R`), then `H >= sv (a^2 + b^2)`. -/
theorem schur_lower_of_block_bound (m Lam ePP ePQ eQQ pq a b H : α)
    (hD : 0 < schurDen m Lam eQQ) (hPP : 0 ≤ ePP)
    (hpq : ePQ * ePQ ≤ pq * schurDen m Lam eQQ)
    (hblock : schurForm m Lam ePP ePQ eQQ a b ≤ H) :
    schurSv m ePP pq * (a * a + b * b) ≤ H :=
  OCR.le_trans _ _ _ (schur_surplus_form m Lam ePP ePQ eQQ pq a b hD hPP hpq) hblock

/-- Strict positivity: `sv > 0` and `(a, b) != 0` (as `a^2 + b^2 > 0`) give a positive form. -/
theorem schur_form_pos (m Lam ePP ePQ eQQ pq a b : α)
    (hD : 0 < schurDen m Lam eQQ) (hPP : 0 ≤ ePP)
    (hpq : ePQ * ePQ ≤ pq * schurDen m Lam eQQ)
    (hsv : 0 < schurSv m ePP pq) (hab : 0 < a * a + b * b) :
    0 < schurForm m Lam ePP ePQ eQQ a b :=
  OCR.lt_of_lt_of_le _ _ _ (OCR.mul_pos _ _ hsv hab)
    (schur_surplus_form m Lam ePP ePQ eQQ pq a b hD hPP hpq)

/-! ### Perturbation composition (A152/A153): a shift of the whole matrix -/

/-- `X = 2 F delta` (the shift of A153 sec. 2; `F = FAC150`, `delta = delta_acc`). -/
def accShift (F δ : α) : α := (1 + 1) * (F * δ)

/-- The denominator is unchanged by shifting `m` and `Lam` by the same `X`. -/
theorem shift_den (m Lam eQQ X : α) :
    schurDen (m - X) (Lam - X) eQQ = schurDen m Lam eQQ := by
  unfold schurDen
  have h : ((Lam - X) - (m - X)) - eQQ = (Lam - m) + (-X + X) + -eQQ := by
    simp only [sub_eq', neg_add', neg_neg', add_assoc', add_comm', add_left_comm']
  rw [h, neg_add_cancel', add_zero']
  simp only [sub_eq']

/-- `surplus_new = surplus_old - X` (exactly; the denominator is unchanged). -/
theorem shift_sv (m ePP pq X : α) :
    schurSv (m - X) ePP pq = schurSv m ePP pq - X := by
  unfold schurSv
  simp only [sub_eq', add_assoc', add_comm', add_left_comm']

/-- The shifted 2x2 form equals the old form minus `X (a^2 + b^2)`:
`Delta` enters as `-X I`. -/
theorem shift_form (m Lam ePP ePQ eQQ X a b : α) :
    schurForm (m - X) (Lam - X) ePP ePQ eQQ a b
      = schurForm m Lam ePP ePQ eQQ a b - X * (a * a + b * b) := by
  unfold schurForm
  simp only [sub_eq', neg_add', add_mul', mul_add', neg_mul',
    add_assoc', add_comm', add_left_comm']

/-- **Perturbation composition (A153 sec. 2).**  With `X = 2 F delta`:
`surplus_new = surplus_old - 2 F delta`. -/
theorem surplus_compose (m ePP pq F δ : α) :
    schurSv (m - accShift F δ) ePP pq = schurSv m ePP pq - (1 + 1) * (F * δ) := by
  unfold accShift; exact shift_sv m ePP pq _

/-- The Schur lower bound survives the shift: the hypotheses are those of the unshifted
certificate and the conclusion has surplus `sv - X` for the shifted form. -/
theorem schur_surplus_form_shifted (m Lam ePP ePQ eQQ pq X a b : α)
    (hD : 0 < schurDen m Lam eQQ) (hPP : 0 ≤ ePP)
    (hpq : ePQ * ePQ ≤ pq * schurDen m Lam eQQ) :
    (schurSv m ePP pq - X) * (a * a + b * b)
      ≤ schurForm (m - X) (Lam - X) ePP ePQ eQQ a b := by
  have h := schur_surplus_form (m - X) (Lam - X) ePP ePQ eQQ pq a b
    (by rw [shift_den]; exact hD) hPP (by rw [shift_den]; exact hpq)
  rw [shift_sv] at h
  exact h

/-! ### Addendum 154 convention (f): additive perturbation of the block bound `E_PP` -/

/-- Addendum 154 sec. 2 propagates the rounding of the float-formed derived matrices as an
additive increase `e_B += dE_B` of the block bounds (all three blocks), on top of the A153
shift `X` of `m` and `Lam`.  At the scalar statement layer the part of that increase that lands
in the `PP` block is an additive increase `Y` of `ePP`; the surplus drops by exactly `Y`. -/
theorem fshift_sv (m ePP pq Y : α) :
    schurSv m (ePP + Y) pq = schurSv m ePP pq - Y := by
  unfold schurSv
  simp only [sub_eq', neg_add', add_assoc', add_comm', add_left_comm']

/-- The `PP` block bound stays nonnegative when `ePP >= 0` and `Y >= 0`. -/
theorem fshift_ePP_nonneg (ePP Y : α) (hPP : 0 ≤ ePP) (hY : 0 ≤ Y) : 0 ≤ ePP + Y :=
  add_nonneg' _ _ hPP hY

/-- **Composition of the A153 shift `X` and the (f) increase `Y` of `ePP`.**
`surplus_new = surplus_old - X - Y`. -/
theorem surplus_compose_Xf (m ePP pq X Y : α) :
    schurSv (m - X) (ePP + Y) pq = schurSv m ePP pq - X - Y := by
  rw [fshift_sv, shift_sv]

/-- The Schur lower bound after both perturbations: the unshifted certificate hypotheses give
surplus `sv - X - Y` for the form with `m`, `Lam` shifted by `X` and `ePP` increased by `Y`. -/
theorem schur_surplus_form_shifted_f (m Lam ePP ePQ eQQ pq X Y a b : α)
    (hD : 0 < schurDen m Lam eQQ) (hPP : 0 ≤ ePP) (hY : 0 ≤ Y)
    (hpq : ePQ * ePQ ≤ pq * schurDen m Lam eQQ) :
    (schurSv m ePP pq - X - Y) * (a * a + b * b)
      ≤ schurForm (m - X) (Lam - X) (ePP + Y) ePQ eQQ a b := by
  have h := schur_surplus_form_shifted m Lam (ePP + Y) ePQ eQQ pq X a b hD
    (fshift_ePP_nonneg ePP Y hPP hY) hpq
  rw [fshift_sv] at h
  have e : (schurSv m ePP pq - Y) - X = (schurSv m ePP pq - X) - Y := by
    simp only [sub_eq', add_comm', add_left_comm']
  rw [e] at h
  exact h

end YMGap.RG.C1Surplus
