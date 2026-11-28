/-
# DOB-COB: cocycle- (one-sided-) weighted Neumann bound, and the TB-DOB / step-1 weight arithmetic

**Label: finite-index combinatorial scaffolding; also true for U(1); NOT gap evidence.  No chart-closure claim.**
**Compiled on the Mac (module check and root `+YMGap:olean`, zero warnings); every declaration below has axioms
within `{propext, Quot.sound}`.  The draft's statements are unchanged; U(1)-true plumbing, not gap evidence, no chart
change.**  Additive.  Constructive: rational inequalities and finite sums only.

## Why this file exists
`DobrushinNeumann.cpow_weighted` / `cpow_resolvent` take weights `ρ ^ (d i j)` with `ρ ≥ 1`, a Nat-valued `d` and
the triangle inequality.  Such a weight is `≥ 1`, so a time chain with neighbours `i ± 1` gets row sum
`κ·ρ + κ·ρ = 2κρ`.  The one-sided weights of `steps01_uniform.md` §9 / `SLICE-AMP-DESIGN` §1.3 are
`e^{m(t_j − t_i)}`, i.e. `R` forward and `1/R` backward, row sum `κ(R + 1/R)`.  These are NOT of the form `ρ ^ (d i j)`
(they need exponents in `ℤ`, equivalently weights `< 1`), so `DobrushinNeumann` cannot express them.  The numbers
(exact, `decide` below):
* step 1 (w = 7/20): repo certificate `(12 + cE + cEi)·κ = 0.9383 < 1` (`Step1DobrushinUniform.dobrushin_W1_7_20`),
  but the symmetric form needs `(12 + 2 cE)·κ = 1.0913 > 1`;
* step 2 (w = 1/2): `κ = 216/793`, `R = 27/8`: `κ (R + 1/R) = 1` exactly, but `2 κ R = 1458/793 > 1`.
  The symmetric form only reaches `R⁴ ≥ 128` for `κ ≤ 1/(2R) ≈ 0.1486`, a factor 1.83 below the budget `0.2724`.

## What is proved (statement-level; proofs copy `DobrushinNeumann.cpow_weighted`)
Sub-multiplicative weight `W` (`W i j ≤ W i l * W l j`, `W i i ≤ 1`, `W ≥ 0`) replaces `ρ ^ (d i j)`:
* `cpow_cocycle`: `(C^k)_{ij} · W i j ≤ α^k` from the weighted row bound `Σ_l C_il W_il ≤ α`;
* `cpow_cocycle_resolvent`: for `α < 1`, `(Σ_{k<K} C^k)_{ij} · W i j ≤ 1/(1 − α)`;
* `cocycleW` := `g i * h j` with `g i * h i ≃ 1` is such a `W` (a multiplicative Čech 1-coboundary; conjugation of
  `C` by `diag h`; the best `h` is the Perron vector, Collatz–Wielandt);
* `DobrushinNeumann.cpow_weighted` is the special case `W i j = ρ ^ (d i j)` (not re-derived here).

The ANALYTIC inputs stay OPEN: SLICE-AMP (`κ ≤ 216/793`), the Föllmer/W₁ comparison, `hDobW1_OPEN`,
`hfine_T2_half_OPEN`.  This file does not touch them.

Mathlib-free; no sorry/admit/Classical/native_decide/omega/simpa/grind.
-/

import YMGap.Continuum.DobrushinNeumann

namespace YMGap.Continuum.DobrushinCocycle

set_option autoImplicit false

open YMGap.Constructive
open YMGap.Constructive.RationalTail (finSum finSum_mul_const)
open YMGap.Continuum.FiniteTransferTrace (Mat)
open YMGap.Continuum.RingNormaliser (poly_identity_of_normal_eq)
open YMGap.Continuum.DobrushinNeumann
  (cpow cpow_zero cpow_nonneg ident_diag ident_off finSum_le geom_le one_sub_pos)

/-! ## Cocycle-weighted Neumann bound -/

/-- **Sub-multiplicative-weight Neumann bound, identity-started form:**
`(C^k)_{ij} · W i j ≤ α^k` (generalises `DobrushinNeumann.cpow_weighted`, `W i j = ρ ^ (d i j)`). -/
theorem cpow_cocycle (n : Nat) (C : Mat) (W : Nat → Nat → Q') (α : Q')
    (hC : ∀ i j, (0 : Q') ≤ C i j)
    (hW0 : ∀ i j, (0 : Q') ≤ W i j)
    (hdiag : ∀ i, W i i ≤ (1 : Q'))
    (hsub : ∀ i j l, W i j ≤ W i l * W l j)
    (hα : (0 : Q') ≤ α)
    (hrow : ∀ i, i < n → finSum (fun l => C i l * W i l) n ≤ α)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    ∀ k, cpow n C k i j * W i j ≤ α ^ k
  | 0 => by
      rw [cpow_zero]
      by_cases hij : i = j
      · rw [hij, ident_diag]
        exact Q'.le_trans' _ _ _ (Q'.le_of_eqv (Q'.one_mul_eqv (W j j))) (hdiag j)
      · rw [ident_off hij]
        exact Q'.le_trans' _ _ _ (Q'.le_of_eqv (Q'.zero_mul_eqv (W i j)))
          (Q'.pow_nonneg α hα 0)
  | k + 1 => by
      let w : Nat → Q' := fun l => C i l * cpow n C k l j
      let Wij := W i j
      have hs : (finSum w n * Wij).eqv (finSum (fun l => w l * Wij) n) :=
        finSum_mul_const w Wij n
      refine Q'.le_trans' _ _ _ (Q'.le_of_eqv hs) ?_
      have hterm : ∀ l, l < n → w l * Wij ≤ (C i l * W i l) * (α ^ k) := fun l hl => by
        have hnn : (0 : Q') ≤ w l := Q'.mul_nonneg _ _ (hC i l) (cpow_nonneg n C hC k l j)
        have h1 : w l * Wij ≤ w l * (W i l * W l j) :=
          Q'.mul_le_mul_of_nonneg_left _ _ _ (hsub i j l) hnn
        have h2 : (w l * (W i l * W l j)).eqv
            ((C i l * W i l) * (cpow n C k l j * W l j)) :=
          poly_identity_of_normal_eq
            (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
            (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (by decide)
            (fun
              | 0 => C i l
              | 1 => cpow n C k l j
              | 2 => W i l
              | _ => W l j)
        have h3 : cpow n C k l j * W l j ≤ α ^ k :=
          cpow_cocycle n C W α hC hW0 hdiag hsub hα hrow hl hj k
        have hCW : (0 : Q') ≤ C i l * W i l := Q'.mul_nonneg _ _ (hC i l) (hW0 i l)
        exact Q'.le_trans' _ _ _ h1
          (Q'.le_trans' _ _ _ (Q'.le_of_eqv h2)
            (Q'.mul_le_mul_of_nonneg_left _ _ _ h3 hCW))
      refine Q'.le_trans' _ _ _ (finSum_le _ _ n hterm) ?_
      have hfactor : (finSum (fun l => (C i l * W i l) * (α ^ k)) n).eqv
          (finSum (fun l => C i l * W i l) n * (α ^ k)) :=
        Q'.eqv_symm (finSum_mul_const (fun l => C i l * W i l) (α ^ k) n)
      refine Q'.le_trans' _ _ _ (Q'.le_of_eqv hfactor) ?_
      exact Q'.mul_le_mul_of_nonneg_right _ _ _ (hrow i hi) (Q'.pow_nonneg α hα k)

/-- **Resolvent bound (cocycle weights):** for `α < 1`,
`(Σ_{k<K} C^k)_{ij} · W i j ≤ 1/(1−α)`. -/
theorem cpow_cocycle_resolvent (n : Nat) (C : Mat) (W : Nat → Nat → Q') (α : Q')
    (hC : ∀ i j, (0 : Q') ≤ C i j)
    (hW0 : ∀ i j, (0 : Q') ≤ W i j)
    (hdiag : ∀ i, W i i ≤ (1 : Q'))
    (hsub : ∀ i j l, W i j ≤ W i l * W l j)
    (hα : (0 : Q') ≤ α)
    (hrow : ∀ i, i < n → finSum (fun l => C i l * W i l) n ≤ α)
    {i j : Nat} (hi : i < n) (hj : j < n) (hα1 : α < (1 : Q')) (K : Nat) :
    finSum (fun k => cpow n C k i j) K * W i j ≤
      Q'.recipPos ((1 : Q') + -α) (one_sub_pos hα1) := by
  have hs : (finSum (fun k => cpow n C k i j) K * W i j).eqv
      (finSum (fun k => cpow n C k i j * W i j) K) :=
    finSum_mul_const (fun k => cpow n C k i j) (W i j) K
  exact Q'.le_trans' _ _ _ (Q'.le_of_eqv hs)
    (Q'.le_trans' _ _ _
      (finSum_le _ _ K fun k _ => cpow_cocycle n C W α hC hW0 hdiag hsub hα hrow hi hj k)
      (geom_le hα hα1 K))

/-! ## The coboundary weight `W i j = g i * h j` (`g i * h i ≃ 1`) -/

/-- Gauge weight: conjugation of `C` by `diag h` (with `g = h⁻¹`).  A multiplicative 1-coboundary. -/
def cocycleW (g h : Nat → Q') (i j : Nat) : Q' := g i * h j

theorem cocycleW_nonneg (g h : Nat → Q') (hg : ∀ i, (0 : Q') ≤ g i) (hh : ∀ i, (0 : Q') ≤ h i)
    (i j : Nat) : (0 : Q') ≤ cocycleW g h i j :=
  Q'.mul_nonneg _ _ (hg i) (hh j)

theorem cocycleW_diag (g h : Nat → Q') (hgh : ∀ i, (g i * h i).eqv (1 : Q')) (i : Nat) :
    cocycleW g h i i ≤ (1 : Q') :=
  Q'.le_of_eqv (hgh i)

theorem cocycleW_sub (g h : Nat → Q') (hgh : ∀ i, (g i * h i).eqv (1 : Q')) (i j l : Nat) :
    cocycleW g h i j ≤ cocycleW g h i l * cocycleW g h l j := by
  -- (g i h l)(g l h j) ≃ (g i h j)(g l h l) ≃ g i h j
  have e1 : (cocycleW g h i l * cocycleW g h l j).eqv ((g i * h j) * (g l * h l)) :=
    poly_identity_of_normal_eq
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (.mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))) (by decide)
      (fun
        | 0 => g i
        | 1 => h l
        | 2 => g l
        | _ => h j)
  have e2 : ((g i * h j) * (g l * h l)).eqv ((g i * h j) * (1 : Q')) :=
    Q'.mul_eqv_congr_left _ _ _ (hgh l)
  have e3 : ((g i * h j) * (1 : Q')).eqv (g i * h j) := Q'.mul_one_eqv _
  exact Q'.le_of_eqv
    (Q'.eqv_symm (Q'.eqv_trans _ _ _ e1 (Q'.eqv_trans _ _ _ e2 e3)))

/-- Gauge form: `(C^k)_{ij} · (g i * h j) ≤ α^k` from `Σ_l C_il g_i h_l ≤ α`. -/
theorem cpow_gauge (n : Nat) (C : Mat) (g h : Nat → Q') (α : Q')
    (hC : ∀ i j, (0 : Q') ≤ C i j)
    (hg : ∀ i, (0 : Q') ≤ g i) (hh : ∀ i, (0 : Q') ≤ h i)
    (hgh : ∀ i, (g i * h i).eqv (1 : Q'))
    (hα : (0 : Q') ≤ α)
    (hrow : ∀ i, i < n → finSum (fun l => C i l * (g i * h l)) n ≤ α)
    {i j : Nat} (hi : i < n) (hj : j < n) (k : Nat) :
    cpow n C k i j * (g i * h j) ≤ α ^ k :=
  cpow_cocycle n C (cocycleW g h) α hC (cocycleW_nonneg g h hg hh) (cocycleW_diag g h hgh)
    (cocycleW_sub g h hgh) hα hrow hi hj k

/-! ## Exact arithmetic: why the symmetric form is not enough (V3 / V2 certificates) -/

def kapT2 : Q' := Q'.mkPos 216 793 (by decide)
def rT2 : Q' := Q'.mkPos 27 8 (by decide)
def rInvT2 : Q' := Q'.mkPos 8 27 (by decide)

/-- Step 2 / TB-DOB: one-sided row sum `κ (R + 1/R) = 1` exactly (so any strictly smaller `κ` gives `α < 1`). -/
theorem tbdob_cocycle_row : (kapT2 * rT2 + kapT2 * rInvT2).eqv (1 : Q') := by decide

/-- Step 2: the symmetric (`DobrushinNeumann`) row sum `2 κ R` exceeds 1 at the budget `κ = 216/793`. -/
theorem tbdob_symmetric_row_fails : (1 : Q') < kapT2 * rT2 + kapT2 * rT2 := by decide

/-- `R = 27/8` gives the two-step rate: `R⁴ ≥ 128`. -/
theorem tbdob_rate : (128 : Q') ≤ rT2 ^ 4 := by decide

/-- Step-1 constants, copied from `Step1DobrushinUniform` (`cE`, `cKappa1`). -/
def cE1 : Q' := Q'.mkPos 2829 1000 (by decide)
def cEi1 : Q' := Q'.mkPos 354 1000 (by decide)
def cKappa1' : Q' := Q'.mkPos 618 10000 (by decide)

/-- Step 1: the one-sided product (the repo certificate) is `< 1` ... -/
theorem step1_onesided_lt_one : ((12 : Q') + cE1 + cEi1) * cKappa1' < (1 : Q') := by decide

/-- ... but the symmetric product that `DobrushinNeumann.cpow_resolvent` needs is `> 1`. -/
theorem step1_symmetric_fails : (1 : Q') < ((12 : Q') + cE1 + cE1) * cKappa1' := by decide

end YMGap.Continuum.DobrushinCocycle

#print axioms YMGap.Continuum.DobrushinCocycle.cpow_cocycle
#print axioms YMGap.Continuum.DobrushinCocycle.cpow_cocycle_resolvent
#print axioms YMGap.Continuum.DobrushinCocycle.cocycleW_nonneg
#print axioms YMGap.Continuum.DobrushinCocycle.cocycleW_diag
#print axioms YMGap.Continuum.DobrushinCocycle.cocycleW_sub
#print axioms YMGap.Continuum.DobrushinCocycle.cpow_gauge
#print axioms YMGap.Continuum.DobrushinCocycle.tbdob_cocycle_row
#print axioms YMGap.Continuum.DobrushinCocycle.tbdob_symmetric_row_fails
#print axioms YMGap.Continuum.DobrushinCocycle.tbdob_rate
#print axioms YMGap.Continuum.DobrushinCocycle.step1_onesided_lt_one
#print axioms YMGap.Continuum.DobrushinCocycle.step1_symmetric_fails
