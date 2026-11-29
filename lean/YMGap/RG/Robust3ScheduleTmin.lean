/-
# Robust3 crossover: collapsed schedule `T_min` (one crossover step) and seed monotonicity

**Label: PROVED bookkeeping reductions and exact-rational certificates from explicit OPEN inputs.
U(1)-true plumbing; NOT gap evidence; NO chart change; NOT chart closure.**  Additive; every existing
module is untouched.  Source: `audits/NEW-ROUTES-2026-11-28.md` §1.1 (E1) and §1.2 (E2).

* (1) `wilsonVacuumSqContraction_mono`: `WilsonVacuumSqContraction` is monotone in the rate
  `r ≥ 0`, so the proved seed `1/4` (`r3_seedTmin`) gives every seed in `[1/4, 1)`
  (`r3_seedTmin_ge`).
* (2) Schedule `T_min`: `r3NomeTmin 0 = 1/64`, `r3NomeTmin j = r3NomeB (j+5)` for `j ≥ 1`
  (so `r3NomeTmin 1 = 779/1000 = r3NomeB 6`); `robust3ScheduleTmin : NomeSchedule` with
  `nome_pos / nome_lt_one / nome_mono / limit` from instance B.
* (3) Budget: `etaTmin 0 = 1/5`, `etaTmin j = 0` for `j ≥ 1`; `k = 1`, AF offset `s = 5`.  Exact
  (`decide`): `1/5 + (1/10)·afA²·inv(5+1+2) < timeRate`, i.e. `E + B = 1/5 + 942841/22500000
  = 0.241904 < 1/4`; floor `(3/4)(1/4 − 1/5 − 942841/22500000) ≈ 6.07·10⁻³ > 0`.
  (The audit's sketch constants are exactly right; checked, no correction needed.)
* (4) The only crossover input is `hfine_Tmin_779_OPEN` (a width-uniform two-step factor `1/5` at the
  nome `779/1000`), a `Prop` definition, NOT an axiom, and OPEN: `hfine_T4_779_OPEN` (`1/12`) implies
  it (`hfine_Tmin_of_T4`).  It sits past the matched-U(1) transition, so any proof of it would be
  non-abelian content; no method is known.  `robust3Tmin_floor_width_uniform` mirrors
  `robust3T_floor_width_uniform` with `k = 1`, AF offset `5`, from `hupper` on AF steps only,
  `hfine_Tmin_779_OPEN`, `hafδ`, and the spacing inputs.

**Why `DyadicRGStep` and steps 2–3 do not enter** (checked in the code): the chain uses only
`scaleChain_crossover_floor_off` (generic in the `NomeSchedule`; `NomeSchedule` asks only for
`0 < w < 1`, monotonicity and `w → 1`), `schur_of_spectral` (data `f, c, δ`; no relation between the
two nomes), `floor_physical` (free positive `aHK`, free `ρ ≥ 1`) and `uniformRate_of_guards`
(seed `w₀ ≤ 1/55`).  `DyadicRGStep` has no consumer outside decidable schedule checks.  Under the
zero-RG-map convention (`c = 0` below `k`) no step below `k` needs any input other than its own fine
factor.  This is a statement about plumbing: the OPEN crossover input did not go away, it moved to
one step.  `hfine_T2_half_OPEN`, `hfine_T3_6068_OPEN`, SLICE-AMP, `hDob_OPEN`, `hDobW1_OPEN` do not
appear here; they would matter only for real (`c > 0`) crossover maps, which this module does not build.

Mathlib-free; constructive, none of the banned tactics or axioms; axioms within `propext`, `Quot.sound`.
-/

import YMGap.RG.Robust3CrossStrongTier

namespace YMGap.RG.Robust3ScheduleTmin

set_option autoImplicit false

open YMGap.Constructive YMGap.Constructive.CReal
open YMGap.Constructive.RationalTail (finSum)
open YMGap.Continuum.BF4WilsonAllNomeCompletedInner
  (completedInner completedInner_nonnegative unitState)
open YMGap.Continuum.BF4WilsonAllNomeCompletedTime (VacuumComplement completedTime)
open YMGap.Continuum.BF4WilsonAllNomeLinear (completedZero)
open YMGap.Continuum.BF4WilsonAllNomeBilinearTime (completedInner_zero_left completedInner_zero_right)
open YMGap.Continuum.BF4WilsonAllNomeExprMixRateContraction (WilsonVacuumSqContraction)
open YMGap.Continuum.BF4WilsonAllNomeRGDissipationBudget (relativeRate)
open YMGap.Continuum.BF4WilsonAllNomeRGStepComposition (latticeMarginOf WilsonVacuumSqTwoStepFactor)
open YMGap.Continuum.BF4WilsonAllNomeAFPaddedTrajectory (afGap afGap_pos afGap_lt_one afA)
open YMGap.Continuum.BF4WilsonAllNomeDyadicSmoothedTrajectory (NomeSchedule)
open YMGap.Continuum.BF4WilsonDescentUniformConnectedDecay (timeRate timeRate_positive timeRate_lt_one)
open YMGap.RG.RelativeDissipationScaleChain (SchurDecomposition inv)
open YMGap.RG.CrossoverScaleChain (crossPart crossover_floor_pos)
open YMGap.RG.StrongCouplingNomeThreshold (uniformRate_of_guards scGuards_of_le_inv55 inv55)
open YMGap.RG.UndershootPhysicalUnits (floor_physical)
open YMGap.RG.Robust3UndershootPhysicalUnits (r3Rho r3Omega r3_weight r3_omega_ge_one)
open YMGap.RG.Robust3UndershootAfScheduleW558 (robust3UndershootScheduleB r3NomeB)
open YMGap.RG.Robust3MarginDischarge (margin_nonneg_of_floor)
open YMGap.RG.Robust3SchurRankOne (SchurBudget schurSlack schur_of_spectral)
open YMGap.RG.Robust3CrossUniformW558 (twoStepFactor_congr)
open YMGap.RG.Robust3CrossResplitB (schurBudget_self_zero)
open YMGap.RG.Robust3CrossStrongTier
  (scaleChain_crossover_floor_off twoStepFactor_mono r3NomeT hfine_T4_779_OPEN fineAtT)

/-! ## (1) Seed monotonicity -/

/-- **`WilsonVacuumSqContraction` is monotone in the rate (PROVED).**  From `0 ≤ r ≤ r'`:
`r·r ≤ r'·r'` and `RCscale` is monotone in the scalar on a nonnegative `RC`. -/
theorem wilsonVacuumSqContraction_mono {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q'))
    (width : Nat) {r r' : Q'} (hr0 : (0 : Q') ≤ r) (hrr : r ≤ r')
    (h : WilsonVacuumSqContraction hw0 hw1 width r) :
    WilsonVacuumSqContraction hw0 hw1 width r' := by
  intro y
  have hr0' : (0 : Q') ≤ r' := Q'.le_trans' _ _ _ hr0 hrr
  have hsq : r * r ≤ r' * r' := Q'.mul_le_mul_of_nonneg hrr hrr hr0' hr0
  exact RCle_trans (h y) (RCscale_mono_scalar hsq (completedInner_nonnegative hw0 hw1 y.val))

/-! ## (2) Schedule `T_min` -/

/-- `T_min` nomes: `1/64`, then instance B from index `6` on (`r3NomeTmin 1 = 779/1000`). -/
def r3NomeTmin (j : Nat) : Q' := if j = 0 then Q'.mkPos 1 64 (by decide) else r3NomeB (j + 5)

theorem r3NomeTmin_zero : r3NomeTmin 0 = Q'.mkPos 1 64 (by decide) := by
  unfold r3NomeTmin; rw [if_pos rfl]

theorem r3NomeTmin_shift (j : Nat) (h : 1 ≤ j) : r3NomeTmin j = r3NomeB (j + 5) := by
  unfold r3NomeTmin; rw [if_neg (Nat.pos_iff_ne_zero.mp h)]

/-- The join: `r3NomeTmin 1 = 779/1000 = r3NomeB 6`. -/
theorem r3NomeTmin_one : r3NomeTmin 1 = Q'.mkPos 779 1000 (by decide) := by
  rw [r3NomeTmin_shift 1 (Nat.le_refl 1)]
  exact YMGap.RG.Robust3UndershootAfScheduleW558.robust3B_join.2.2

private theorem head_Tmin_mono : r3NomeTmin 0 ≤ r3NomeTmin 1 := by
  rw [r3NomeTmin_zero, r3NomeTmin_one]; decide

/-- **`T_min` is a `NomeSchedule` (PROVED; the head by decide, the tail from instance B).** -/
def robust3ScheduleTmin : NomeSchedule where
  nome := r3NomeTmin
  nome_pos := fun j => by
    by_cases h : j = 0
    · rw [h, r3NomeTmin_zero]; decide
    · rw [r3NomeTmin_shift j (Nat.pos_iff_ne_zero.mpr h)]
      exact robust3UndershootScheduleB.nome_pos (j + 5)
  nome_lt_one := fun j => by
    by_cases h : j = 0
    · rw [h, r3NomeTmin_zero]; decide
    · rw [r3NomeTmin_shift j (Nat.pos_iff_ne_zero.mpr h)]
      exact robust3UndershootScheduleB.nome_lt_one (j + 5)
  nome_mono := fun j => by
    by_cases h : j = 0
    · rw [h]; exact head_Tmin_mono
    · have h1 : 1 ≤ j := Nat.pos_iff_ne_zero.mpr h
      rw [r3NomeTmin_shift j h1, r3NomeTmin_shift (j+1) (Nat.le_succ_of_le h1)]
      exact robust3UndershootScheduleB.nome_mono (j + 5)
  limitModulus := fun eps => robust3UndershootScheduleB.limitModulus eps
  nome_limit := fun eps he j hj => by
    have h11 : 11 ≤ j := Nat.le_trans (Nat.le_add_right 11 _) hj
    rw [r3NomeTmin_shift j (Nat.le_trans (by decide : 1 ≤ 11) h11)]
    exact robust3UndershootScheduleB.nome_limit eps he (j + 5) (Nat.le_trans hj (Nat.le_add_right j 5))

/-- The seed on `T_min` (`w₀ = 1/64 ≤ 1/55`, PROVED), at the rate `timeRate = 1/4`. -/
theorem r3_seedTmin (width : Nat) :
    WilsonVacuumSqContraction (robust3ScheduleTmin.nome_pos 0)
      (robust3ScheduleTmin.nome_lt_one 0) width timeRate :=
  uniformRate_of_guards _ _
    (scGuards_of_le_inv55 (Q'.le_of_lt (robust3ScheduleTmin.nome_pos 0))
      (by
        show r3NomeTmin 0 ≤ inv55
        rw [r3NomeTmin_zero]; decide))
    width

/-- **Any seed in `[timeRate, 1)` (PROVED from the `1/4` seed and monotonicity).** -/
theorem r3_seedTmin_ge (width : Nat) {s : Q'} (hs : timeRate ≤ s) :
    WilsonVacuumSqContraction (robust3ScheduleTmin.nome_pos 0)
      (robust3ScheduleTmin.nome_lt_one 0) width s :=
  wilsonVacuumSqContraction_mono _ _ width (Q'.le_of_lt timeRate_positive) hs (r3_seedTmin width)

/-! ## (3) Budget (decide) -/

/-- `η = (1/5, 0, 0, …)`; only `n < 1` is used. -/
def etaTmin (j : Nat) : Q' := if j = 0 then Q'.mkPos 1 5 (by decide) else 0

theorem etaTmin_zero : etaTmin 0 = Q'.mkPos 1 5 (by decide) := by
  unfold etaTmin; rw [if_pos rfl]

theorem etaTmin_succ (j : Nat) : etaTmin (j + 1) = 0 := by
  unfold etaTmin; rw [if_neg (Nat.succ_ne_zero j)]

/-- `E = 1/5`. -/
def eTmin : Q' := Q'.mkPos 1 5 (by decide)

private theorem tailTmin : ∀ m, finSum (crossPart 1 etaTmin) (m+1) ≤ eTmin
  | 0 => by decide
  | m+1 => by
    have hz : crossPart 1 etaTmin (m+1) = 0 := by
      unfold crossPart
      rw [if_neg (Nat.not_lt.mpr (Nat.le_add_left 1 m))]
    show finSum (crossPart 1 etaTmin) (m+1) + crossPart 1 etaTmin (m+1) ≤ _
    rw [hz]
    exact Q'.le_trans' _ _ _ (Q'.le_of_eqv (QPoly.q_add_zero_eqv _)) (tailTmin m)

theorem etaTmin_budget (n : Nat) : finSum (crossPart 1 etaTmin) n ≤ eTmin := by
  by_cases h : n = 0
  · rw [h]; decide
  · have e : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr h)).symm
    rw [e]; exact tailTmin (n - 1)

/-- `B = (1/10)·afA²·inv(5+1+2) = 942841/22500000` (decide; the same tail as schedule T). -/
theorem afTail_Tmin_value :
    Q'.eqv (Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2))
      (Q'.mkPos 942841 22500000 (by decide)) := by decide

/-- The audit's budget inequality, exactly as sketched (decide). -/
theorem budget_Tmin_ok :
    etaTmin 0 + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2) < timeRate := by decide

theorem budget_Tmin_ok_E :
    eTmin + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2) < timeRate := by decide

/-- The floor `(3/4)(1/4 − (E + B))` with `E + B = 1/5 + 942841/22500000` is strictly positive
(`≈ 6.07·10⁻³`; PROVED from `budget_Tmin_ok_E`). -/
theorem floor_Tmin_pos :
    (0 : Q') < ((1 : Q') - timeRate) *
      (timeRate - (eTmin + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2))) :=
  crossover_floor_pos timeRate _ timeRate_lt_one budget_Tmin_ok_E

/-- Per-step cap: `η_n` for `n < 1`, else `afGap(5+n)²/10`. -/
def capDeltaTmin (n : Nat) : Q' :=
  if n < 1 then etaTmin n else Q'.mkPos 1 10 (by decide) * (afGap (5+n) * afGap (5+n))

private theorem etaTmin_nonneg (n : Nat) : (0 : Q') ≤ etaTmin n := by
  by_cases h : n = 0
  · rw [h, etaTmin_zero]; decide
  · unfold etaTmin; rw [if_neg h]; exact Q'.le_refl' _

private theorem etaTmin_le_one (n : Nat) : etaTmin n ≤ (1 : Q') := by
  by_cases h : n = 0
  · rw [h, etaTmin_zero]; decide
  · unfold etaTmin; rw [if_neg h]; decide

theorem capDeltaTmin_nonneg (n : Nat) : (0 : Q') ≤ capDeltaTmin n := by
  unfold capDeltaTmin
  by_cases h : n < 1
  · rw [if_pos h]; exact etaTmin_nonneg n
  · rw [if_neg h]
    have hg := Q'.le_of_lt (afGap_pos (5+n))
    exact Q'.mul_nonneg _ _ (by decide) (Q'.mul_nonneg _ _ hg hg)

theorem capDeltaTmin_le_one (n : Nat) : capDeltaTmin n ≤ (1 : Q') := by
  unfold capDeltaTmin
  by_cases h : n < 1
  · rw [if_pos h]; exact etaTmin_le_one n
  · rw [if_neg h]
    have hg0 := Q'.le_of_lt (afGap_pos (5+n))
    have hg1 := Q'.le_of_lt (afGap_lt_one (5+n))
    have hsq : afGap (5+n) * afGap (5+n) ≤ (1 : Q') * 1 :=
      Q'.mul_le_mul_of_nonneg hg1 hg1 (by decide) hg0
    have h2 := Q'.mul_le_mul_of_nonneg_left _ _ (Q'.mkPos 1 10 (by decide)) hsq (by decide)
    exact Q'.le_trans' _ _ _ h2 (by decide)

/-! ## (4) Interface over `T_min` -/

abbrev VCTmin (W : Nat → Nat) (j : Nat) :=
  VacuumComplement (robust3ScheduleTmin.nome_pos j) (robust3ScheduleTmin.nome_lt_one j)
    (width := W j)

abbrev PhiFamTmin := ∀ (W : Nat → Nat) (n : Nat), VCTmin W (0+n+1) → VCTmin W (0+n)

def fineAtTmin (W : Nat → Nat) (n : Nat) (f : Q') : Prop :=
  WilsonVacuumSqTwoStepFactor (robust3ScheduleTmin.nome_pos (0+n+1))
    (robust3ScheduleTmin.nome_lt_one (0+n+1)) (W (0+n+1)) f

def coarseAtTmin (W : Nat → Nat) (n : Nat) (Phi : VCTmin W (0+n+1) → VCTmin W (0+n)) (c : Q') :
    Prop :=
  ∀ y, RCle (RCscale c (completedInner (robust3ScheduleTmin.nome_pos (0+n+1))
      (robust3ScheduleTmin.nome_lt_one (0+n+1)) y.val y.val))
    (completedInner (robust3ScheduleTmin.nome_pos (0+n))
      (robust3ScheduleTmin.nome_lt_one (0+n))
      (completedTime (robust3ScheduleTmin.nome_pos (0+n))
        (robust3ScheduleTmin.nome_lt_one (0+n)) 1 (Phi y).val)
      (completedTime (robust3ScheduleTmin.nome_pos (0+n))
        (robust3ScheduleTmin.nome_lt_one (0+n)) 1 (Phi y).val))

/-- **The ONLY crossover input (OPEN; U(1)-false; not an axiom).**  A width-uniform two-step factor
`1/5` at the nome `779/1000` (`β_W ≈ 2.25`, past the matched-U(1) transition). -/
def hfine_Tmin_779_OPEN : Prop := ∀ W, fineAtTmin W 0 (Q'.mkPos 1 5 (by decide))

/-- The old step-4 input of schedule T (`1/12`) implies the new one (`1/5`) (PROVED): both are the
two-step factor at the nome `r3NomeB 6 = 779/1000`; widths are reindexed; `twoStepFactor_mono`. -/
theorem hfine_Tmin_of_T4 (h : hfine_T4_779_OPEN) : hfine_Tmin_779_OPEN := by
  intro W
  have h4 := h (fun j => W (j - 4))
  have e : r3NomeT (0 + 4 + 1) = r3NomeTmin (0 + 0 + 1) := rfl
  have hc := (twoStepFactor_congr e _ _
    (robust3ScheduleTmin.nome_pos (0+0+1)) (robust3ScheduleTmin.nome_lt_one (0+0+1))
    (W (0+0+1)) (Q'.mkPos 1 12 (by decide))).mp h4
  exact twoStepFactor_mono _ _ _ (by decide : Q'.mkPos 1 12 (by decide) ≤ Q'.mkPos 1 5 (by decide)) hc

private theorem RCscale_zeroTmin (a : RC) : RCscale (0 : Q') a = RCzero := by
  refine Quotient.inductionOn a ?_
  exact fun A => Quotient.sound (SumOfSquares.Equiv_of_approx_eqv
    (fun n => Q'.zero_mul_eqv (A.approx n)))

/-- Coarse attainment at constant `0` holds for every width, step and map (PROVED). -/
theorem coarseAtTmin_zero (W : Nat → Nat) (n : Nat)
    (Phi : VCTmin W (0 + n + 1) → VCTmin W (0 + n)) : coarseAtTmin W n Phi 0 := by
  intro y
  let hw0 := robust3ScheduleTmin.nome_pos (0 + n)
  let hw1 := robust3ScheduleTmin.nome_lt_one (0 + n)
  let hw0F := robust3ScheduleTmin.nome_pos (0 + n + 1)
  let hw1F := robust3ScheduleTmin.nome_lt_one (0 + n + 1)
  change RCle
    (RCscale (0 : Q') (completedInner hw0F hw1F y.val y.val))
    (completedInner hw0 hw1
      (completedTime hw0 hw1 1 (Phi y).val)
      (completedTime hw0 hw1 1 (Phi y).val))
  rw [RCscale_zeroTmin]
  exact completedInner_nonnegative hw0 hw1 (completedTime hw0 hw1 1 (Phi y).val)

/-- **`hafδ` on AF steps `n ≥ 1` (OPEN).**  AF steps use `afGap (5+n)`, the same allowance at the same
nome as instance B. -/
def hafδ_unifTmin (Phi : PhiFamTmin) (f c : Nat → Q') : Prop :=
  (∀ n, 1 ≤ n → SchurBudget (f n) (c n)
      (Q'.mkPos 1 10 (by decide) * (afGap (5+n) * afGap (5+n)))) ∧
    ∀ W n, 1 ≤ n → fineAtTmin W n (f n) ∧ coarseAtTmin W n (Phi W n) (c n)

/-- The zero vector of the vacuum complement on `T_min`. -/
def vcZeroTmin {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (width : Nat) :
    VacuumComplement hw0 hw1 (width := width) :=
  ⟨completedZero hw0 hw1 width, completedInner_zero_right hw0 hw1 (unitState hw0 hw1 width)⟩

/-- The RG map replaced by `0` on the step `n < 1` (the single crossover step). -/
def phiZeroBelowTmin (Phi : PhiFamTmin) : PhiFamTmin :=
  fun W n => if n < 1 then fun _ => vcZeroTmin (robust3ScheduleTmin.nome_pos (0+n))
    (robust3ScheduleTmin.nome_lt_one (0+n)) (W (0+n)) else Phi W n

/-- **`hupper` for the zeroed map from `hupper` on AF steps only (PROVED).** -/
theorem hupper_phiZeroBelowTmin (Phi : PhiFamTmin)
    (h : ∀ W n, 1 ≤ n → ∀ y : VCTmin W (0+n+1), RCle
      (completedInner (robust3ScheduleTmin.nome_pos (0+n)) (robust3ScheduleTmin.nome_lt_one (0+n))
        (Phi W n y).val (Phi W n y).val)
      (completedInner (robust3ScheduleTmin.nome_pos (0+n+1))
        (robust3ScheduleTmin.nome_lt_one (0+n+1)) y.val y.val)) :
    ∀ W n (y : VCTmin W (0+n+1)), RCle
      (completedInner (robust3ScheduleTmin.nome_pos (0+n)) (robust3ScheduleTmin.nome_lt_one (0+n))
        (phiZeroBelowTmin Phi W n y).val (phiZeroBelowTmin Phi W n y).val)
      (completedInner (robust3ScheduleTmin.nome_pos (0+n+1))
        (robust3ScheduleTmin.nome_lt_one (0+n+1)) y.val y.val) := by
  intro W n y
  by_cases hn : n < 1
  · have e : phiZeroBelowTmin Phi W n = fun _ => vcZeroTmin (robust3ScheduleTmin.nome_pos (0+n))
        (robust3ScheduleTmin.nome_lt_one (0+n)) (W (0+n)) := by
      unfold phiZeroBelowTmin; rw [if_pos hn]
    rw [e]
    show RCle (completedInner _ _ (completedZero _ _ (W (0+n))) (completedZero _ _ (W (0+n)))) _
    rw [completedInner_zero_left]
    exact completedInner_nonnegative _ _ y.val
  · have e : phiZeroBelowTmin Phi W n = Phi W n := by
      unfold phiZeroBelowTmin; rw [if_neg hn]
    rw [e]
    exact h W n (Nat.not_lt.mp hn) y

/-! ## (5) Spacing table for `T_min` (head `ρ₀` as a parameter) and the physical-units floor -/

/-- `ρ_Tmin`: the single head value `ρ₀` is a PARAMETER (the jump `1/64 → 779/1000` is not a dyadic
step); the tail is instance B's `r3Rho` shifted by five. -/
def rhoTminOf (rho0 : Q') (j : Nat) : Q' := if j < 1 then rho0 else r3Rho (j + 5)

/-- Telescoping weights for `rhoTminOf`. -/
def omegaTminOf (rho0 : Q') : Nat → Q'
  | 0 => rho0 * r3Omega 6
  | j+1 => r3Omega (j + 6)

theorem rhoTminOf_weight (rho0 : Q') :
    ∀ j, rhoTminOf rho0 j * omegaTminOf rho0 (j+1) ≤ omegaTminOf rho0 j
  | 0 => Q'.le_refl' _
  | j+1 => by
    have hn : ¬ j + 1 < 1 := Nat.not_lt.mpr (Nat.le_add_left 1 j)
    unfold rhoTminOf; rw [if_neg hn]
    exact r3_weight (j + 6)

private theorem one_le_mulTmin {a b : Q'} (ha : (1 : Q') ≤ a) (hb : (1 : Q') ≤ b) :
    (1 : Q') ≤ a * b :=
  Q'.le_trans' _ _ _ (by decide : (1 : Q') ≤ 1 * 1)
    (Q'.mul_le_mul_of_nonneg ha hb (Q'.le_trans' _ _ _ (by decide : (0 : Q') ≤ 1) ha) (by decide))

theorem omegaTminOf_ge_one (rho0 : Q') (h1 : (1 : Q') ≤ rho0) :
    ∀ j, (1 : Q') ≤ omegaTminOf rho0 j
  | 0 => one_le_mulTmin h1 (r3_omega_ge_one 6)
  | j+1 => r3_omega_ge_one (j + 6)

def hposHKTmin (aHK : Q' → Q') : Prop := ∀ j, (0 : Q') < aHK (r3NomeTmin j)

def hspacingHK_winTmin (aHK : Q' → Q') (rho : Nat → Q') (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j ≤ hi → Q'.ofNat 2 * aHK (r3NomeTmin (j+1)) ≤ rho j * aHK (r3NomeTmin j)

def hspacingHK_offTmin (aHK : Q' → Q') (rho : Nat → Q') (lo hi : Nat) : Prop :=
  ∀ j, (j < lo ∨ hi < j) → Q'.ofNat 2 * aHK (r3NomeTmin (j+1)) ≤ rho j * aHK (r3NomeTmin j)

private theorem hspacingTmin_of_HK (aHK : Q' → Q') (rho : Nat → Q') (lo hi : Nat)
    (hw : hspacingHK_winTmin aHK rho lo hi) (ho : hspacingHK_offTmin aHK rho lo hi) :
    ∀ i, Q'.ofNat 2 * (fun j => aHK (r3NomeTmin j)) (i+1)
      ≤ rho i * (fun j => aHK (r3NomeTmin j)) i := by
  intro i
  by_cases h1 : i < lo
  · exact ho i (Or.inl h1)
  · by_cases h2 : hi < i
    · exact ho i (Or.inr h2)
    · exact hw i (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2)

/-! ## (6) Width-uniform floor on `T_min` -/

/-- Step data on `T_min`: fine factor, coarse attainment, `SchurBudget` at the cap, for the zeroed map
`phiZeroBelowTmin Phi`.  Step `0` uses `hfine`, `c = 0`; steps `n ≥ 1` use `hA`. -/
private theorem hschurTmin (Phi : PhiFamTmin) (f c : Nat → Q') (hfine : hfine_Tmin_779_OPEN)
    (hA : hafδ_unifTmin Phi f c) (W : Nat → Nat) (n : Nat) :
    SchurDecomposition (robust3ScheduleTmin.nome_pos (0+n+1))
      (robust3ScheduleTmin.nome_lt_one (0+n+1))
      (robust3ScheduleTmin.nome_pos (0+n)) (robust3ScheduleTmin.nome_lt_one (0+n))
      (W (0+n+1)) (W (0+n)) (capDeltaTmin n) (phiZeroBelowTmin Phi W n)
      (schurSlack _ _ _ _ (W (0+n+1)) (W (0+n)) (capDeltaTmin n) (phiZeroBelowTmin Phi W n)) := by
  by_cases hn : n < 1
  · have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    subst hn0
    have hcap : capDeltaTmin 0 = etaTmin 0 := by unfold capDeltaTmin; rw [if_pos hn]
    have hfine0 : fineAtTmin W 0 (etaTmin 0) := by rw [etaTmin_zero]; exact hfine W
    refine schur_of_spectral _ _ _ _ _ _ (capDeltaTmin 0) (etaTmin 0) 0
      (phiZeroBelowTmin Phi W 0) (capDeltaTmin_le_one 0) hfine0
      (coarseAtTmin_zero W 0 (phiZeroBelowTmin Phi W 0)) ?_
    rw [hcap]; exact schurBudget_self_zero (etaTmin 0)
  · have h1 : 1 ≤ n := Nat.not_lt.mp hn
    have hcap : capDeltaTmin n = Q'.mkPos 1 10 (by decide) * (afGap (5+n) * afGap (5+n)) := by
      unfold capDeltaTmin; rw [if_neg hn]
    have hphi : phiZeroBelowTmin Phi W n = Phi W n := by
      unfold phiZeroBelowTmin; rw [if_neg hn]
    have hd := hA.2 W n h1
    rw [hphi]
    refine schur_of_spectral _ _ _ _ _ _ (capDeltaTmin n) (f n) (c n) (Phi W n)
      (capDeltaTmin_le_one n) hd.1 hd.2 ?_
    rw [hcap]; exact hA.1 n h1

/-- **Width-uniform floor on schedule `T_min` (PROVED reduction from explicit OPEN inputs).**
OPEN: `hupper` on AF steps `n ≥ 1` only, `hfine` (`hfine_Tmin_779_OPEN`, the single crossover input),
`hA` (`hafδ_unifTmin`), and the spacing inputs.  The head spacing value `ρ₀ ≥ 1` is a parameter;
`P = omegaTminOf ρ₀ 0 = ρ₀ · ω₆`.  Floor `(3/4)(1/4 − 1/5 − 942841/22500000) ≈ 6.07·10⁻³`
(`floor_Tmin_pos`).  U(1)-true plumbing; the OPEN `hfine` is U(1)-false.  Not gap evidence; no chart
change; not chart closure. -/
theorem robust3Tmin_floor_width_uniform (Phi : PhiFamTmin) (f c : Nat → Q')
    (hupper : ∀ W n, 1 ≤ n → ∀ y : VCTmin W (0+n+1), RCle
      (completedInner (robust3ScheduleTmin.nome_pos (0+n)) (robust3ScheduleTmin.nome_lt_one (0+n))
        (Phi W n y).val (Phi W n y).val)
      (completedInner (robust3ScheduleTmin.nome_pos (0+n+1))
        (robust3ScheduleTmin.nome_lt_one (0+n+1)) y.val y.val))
    (hfine : hfine_Tmin_779_OPEN) (hA : hafδ_unifTmin Phi f c)
    (rho0 : Q') (hrho0_ge_one : (1 : Q') ≤ rho0)
    (aHK : Q' → Q') (lo hi : Nat) (hpos : hposHKTmin aHK)
    (hwin_MC : hspacingHK_winTmin aHK (rhoTminOf rho0) lo hi)
    (hoff_OPEN : hspacingHK_offTmin aHK (rhoTminOf rho0) lo hi) :
    ∀ (W : Nat → Nat) (n : Nat),
      WilsonVacuumSqContraction (robust3ScheduleTmin.nome_pos (0+n))
          (robust3ScheduleTmin.nome_lt_one (0+n)) (W (0+n))
          (relativeRate timeRate capDeltaTmin n) ∧
      ((1 : Q') - timeRate) *
          (timeRate - (eTmin + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2)))
          * aHK (r3NomeTmin n) ≤
        (omegaTminOf rho0 0 * aHK (r3NomeTmin 0)) *
          latticeMarginOf (relativeRate timeRate capDeltaTmin) n := by
  intro W n
  have hc := scaleChain_crossover_floor_off robust3ScheduleTmin W 0 5 1 timeRate
    (Q'.mkPos 1 10 (by decide)) eTmin capDeltaTmin etaTmin (Q'.le_of_lt timeRate_positive)
    timeRate_lt_one (by decide) (by decide) capDeltaTmin_nonneg capDeltaTmin_le_one
    (fun k hk => by unfold capDeltaTmin; rw [if_pos hk]; exact Q'.le_refl' _)
    (fun k hk => by unfold capDeltaTmin; rw [if_neg (Nat.not_lt.mpr hk)]; exact Q'.le_refl' _)
    etaTmin_budget budget_Tmin_ok_E (phiZeroBelowTmin Phi W)
    (fun n => schurSlack _ _ _ _ (W (0+n+1)) (W (0+n)) (capDeltaTmin n) (phiZeroBelowTmin Phi W n))
    (hupper_phiZeroBelowTmin Phi hupper W) (hschurTmin Phi f c hfine hA W) (r3_seedTmin (W 0)) n
  refine ⟨hc.1, ?_⟩
  have hM := margin_nonneg_of_floor _ _ n floor_Tmin_pos hc.2
  exact floor_physical (fun j => aHK (r3NomeTmin j)) (rhoTminOf rho0) (omegaTminOf rho0)
    (latticeMarginOf (relativeRate timeRate capDeltaTmin)) _ (fun i => Q'.le_of_lt (hpos i))
    (omegaTminOf_ge_one rho0 hrho0_ge_one) (hspacingTmin_of_HK aHK _ lo hi hwin_MC hoff_OPEN)
    (rhoTminOf_weight rho0) n hM hc.2

end YMGap.RG.Robust3ScheduleTmin

#print axioms YMGap.RG.Robust3ScheduleTmin.wilsonVacuumSqContraction_mono
#print axioms YMGap.RG.Robust3ScheduleTmin.r3NomeTmin_zero
#print axioms YMGap.RG.Robust3ScheduleTmin.r3NomeTmin_shift
#print axioms YMGap.RG.Robust3ScheduleTmin.r3NomeTmin_one
#print axioms YMGap.RG.Robust3ScheduleTmin.robust3ScheduleTmin
#print axioms YMGap.RG.Robust3ScheduleTmin.r3_seedTmin
#print axioms YMGap.RG.Robust3ScheduleTmin.r3_seedTmin_ge
#print axioms YMGap.RG.Robust3ScheduleTmin.etaTmin_zero
#print axioms YMGap.RG.Robust3ScheduleTmin.etaTmin_succ
#print axioms YMGap.RG.Robust3ScheduleTmin.etaTmin_budget
#print axioms YMGap.RG.Robust3ScheduleTmin.afTail_Tmin_value
#print axioms YMGap.RG.Robust3ScheduleTmin.budget_Tmin_ok
#print axioms YMGap.RG.Robust3ScheduleTmin.budget_Tmin_ok_E
#print axioms YMGap.RG.Robust3ScheduleTmin.floor_Tmin_pos
#print axioms YMGap.RG.Robust3ScheduleTmin.capDeltaTmin_nonneg
#print axioms YMGap.RG.Robust3ScheduleTmin.capDeltaTmin_le_one
#print axioms YMGap.RG.Robust3ScheduleTmin.hfine_Tmin_of_T4
#print axioms YMGap.RG.Robust3ScheduleTmin.coarseAtTmin_zero
#print axioms YMGap.RG.Robust3ScheduleTmin.vcZeroTmin
#print axioms YMGap.RG.Robust3ScheduleTmin.hupper_phiZeroBelowTmin
#print axioms YMGap.RG.Robust3ScheduleTmin.rhoTminOf_weight
#print axioms YMGap.RG.Robust3ScheduleTmin.omegaTminOf_ge_one
#print axioms YMGap.RG.Robust3ScheduleTmin.robust3Tmin_floor_width_uniform
