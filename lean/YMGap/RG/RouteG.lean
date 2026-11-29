/-
# Route G plumbing: the η-variant of the `T_min` head input, the centred-decay bridge, rational certificates

**Label: PROVED bookkeeping and exact-rational arithmetic, plus NAMED OPEN hypotheses.  U(1)-true
plumbing; NOT gap evidence; NO chart change; NOT chart closure.**  Additive; every existing module is
untouched.  Source: `audits/BACKCHAIN-CLAY-2026-11-29.md` §5 (route G: Theorem G, Lemmas G1–G5), §6.2
(η-variant), §6.3 (bridge).  Machine-checked by this module: only the statements listed below.

* (A) η-variant of the OPEN head input: `hfine_Tmin_779_eta_OPEN η := ∀ W, fineAtTmin W 0 η`
  (`η = 1/5` is `hfine_Tmin_779_OPEN`, `hfine_Tmin_779_eta_of_Tmin`; monotone in `η`).
* (B) η-variant budget (decide): `etaV = 479/500`, `seedV = 19999/20000`;
  `etaV + B < seedV < 1` with `B = (1/10)·afA²·inv(5+1+2) = 942841/22500000`; floor
  `(1 − seedV)(seedV − etaV − B) = 517/225000000000 ≈ 2.30·10⁻⁹ > 0`.
  `robust3TminV_floor_width_uniform` is `robust3Tmin_floor_width_uniform` at this seed, from
  `r3_seedTmin_ge` (seed monotonicity), with the OPEN head input `hfine_Tmin_779_eta_OPEN etaV`.
* (C) Bridge: `hfine_eta_of_centredDecay`: width-uniform `CentredPowerDecayVC` at the nome index 1
  (`779/1000`) with rate `q > 0` gives `hfine_Tmin_779_eta_OPEN (q·q)`, from
  `evenDecay_of_centredPowerDecayVC` and `twoStepFactor_of_even_decay`.  (The audit draft asks only
  `0 ≤ q`; the existing lemma needs `0 < q`, which is what is assumed here.)
* (D) Arithmetic: `routeG_q_ok` (`(9787/10000)² ≤ 479/500`), and a division-free rational certificate
  `RouteGCertArith` that `q` dominates a rational lower bound of `e^{−2m}` where
  `m = γ·a/(γ + Φ)`, `Φ ≥ φ(a)`, `φ(a) = max(φ_s, φ_t)`, `φ_s(a) = 12 + 2e^{a/2} + e^a + 2e^{−a/2} + e^{−a}`
  (`φ_s ≥ φ_t` always, `φ_s − φ_t = (u + 1/u − 2)²` for `u = e^{a/2}`).  The certificate is
  instantiated at `γ = 137/1000`, `a = 12/5`, `q = 9787/10000` (`routeG_gamma137_cert`; it fails for
  `9786/10000`, `routeG_gamma137_cert_not_9786`).
  The exponentials are bounded by exact rational Taylor sums (`expLoQ`, `expUpQ`); the REAL-ANALYSIS
  facts `expLoQ x N ≤ e^x ≤ expUpQ x N` are NOT formalised here (no real exponential is used), so
  this part certifies the arithmetic of the audit's constants, not the inequality `e^{−2m} ≤ q`.
* (E) Named OPEN hypotheses (no axioms): `RouteG_BRIDGE_OPEN HG` (Theorem G's implication
  `HG(γ) ⇒ CentredPowerDecayVC … q` for certified `(γ, a, q)`); the head input `HG` itself (a uniform
  gauge-invariant spectral gap of a local reversible link dynamics) has no vocabulary in the library
  (Markov semigroups, Poisson clocks), so it enters only as the abstract predicate parameter `HG`.
  `hfine_eta_of_routeG` composes (E) with (C), (D); `routeG_floor_width_uniform` composes it with (B).

NOT done here (stated, not claimed): Lemmas G1–G3 and G5 (`girth4`), the identifications G1/G2 of
the audit, and any proof of `HG`.  Constructive, Mathlib-free, none of the banned tactics or axioms;
axioms within `propext`, `Quot.sound`.
-/

import YMGap.RG.Robust3ScheduleTmin
import YMGap.RG.Step0DobrushinUniform
import YMGap.Continuum.EvenDecayTwoStepFactor

namespace YMGap.RG.RouteG

set_option autoImplicit false

open YMGap.Constructive YMGap.Constructive.CReal
open YMGap.Constructive.RationalTail (finSum)
open YMGap.Continuum.BF4WilsonAllNomeCompletedInner (completedInner)
open YMGap.Continuum.BF4WilsonAllNomeCompletedTime (VacuumComplement)
open YMGap.Continuum.BF4WilsonAllNomeExprMixRateContraction (WilsonVacuumSqContraction)
open YMGap.Continuum.BF4WilsonAllNomeRGDissipationBudget (relativeRate)
open YMGap.Continuum.BF4WilsonAllNomeRGStepComposition (latticeMarginOf WilsonVacuumSqTwoStepFactor)
open YMGap.Continuum.BF4WilsonAllNomeAFPaddedTrajectory (afGap afGap_pos afGap_lt_one afA)
open YMGap.Continuum.BF4WilsonDescentUniformConnectedDecay (timeRate)
open YMGap.RG.RelativeDissipationScaleChain (SchurDecomposition inv)
open YMGap.RG.CrossoverScaleChain (crossPart crossover_floor_pos)
open YMGap.RG.UndershootPhysicalUnits (floor_physical)
open YMGap.RG.Robust3MarginDischarge (margin_nonneg_of_floor)
open YMGap.RG.Robust3SchurRankOne (SchurBudget schurSlack schur_of_spectral)
open YMGap.RG.Robust3CrossResplitB (schurBudget_self_zero)
open YMGap.RG.Robust3CrossStrongTier (scaleChain_crossover_floor_off twoStepFactor_mono)
open YMGap.RG.Robust3ScheduleTmin
open YMGap.RG.Step0DobrushinUniform (CentredPowerDecayVC evenDecay_of_centredPowerDecayVC)
open YMGap.Continuum.EvenDecayTwoStepFactor (twoStepFactor_of_even_decay)

/-! ## (A) The η-variant of the OPEN head input -/

/-- **OPEN head input at a general factor `η` (seed-monotone variant).**  Width-uniform two-step
factor `η` at the nome `779/1000`.  U(1)-FALSE for `η < 0.958` (the matched U(1) fails every
`η < 1` uniformly in the width; DIRECT-779).  Not an axiom. -/
def hfine_Tmin_779_eta_OPEN (η : Q') : Prop := ∀ W, fineAtTmin W 0 η

/-- Monotone in `η` (PROVED; `twoStepFactor_mono`). -/
theorem hfine_Tmin_eta_mono {η η' : Q'} (hle : η ≤ η') :
    hfine_Tmin_779_eta_OPEN η → hfine_Tmin_779_eta_OPEN η' := fun h W =>
  twoStepFactor_mono _ _ _ hle (h W)

/-- `η = 1/5` is the original input (PROVED; definitional). -/
theorem hfine_Tmin_779_eta_of_Tmin (h : hfine_Tmin_779_OPEN) :
    hfine_Tmin_779_eta_OPEN (Q'.mkPos 1 5 (by decide)) := h

theorem hfine_Tmin_of_eta (h : hfine_Tmin_779_eta_OPEN (Q'.mkPos 1 5 (by decide))) :
    hfine_Tmin_779_OPEN := h

/-! ## (B) The η-variant budget (decide) -/

def seedV : Q' := Q'.mkPos 19999 20000 (by decide)
def etaV : Q' := Q'.mkPos 479 500 (by decide)

theorem seedV_ge_timeRate : timeRate ≤ seedV := by decide

theorem budget_TminV_ok :
    etaV + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2) < seedV := by decide

theorem floor_TminV_pos :
    (0 : Q') < ((1 : Q') - seedV) *
      (seedV - (etaV + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2))) := by decide

/-- The exact floor: `(1 − s)(s − η − B) = 517/225000000000`. -/
theorem floor_TminV_value :
    Q'.eqv (((1 : Q') - seedV) *
      (seedV - (etaV + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2))))
      (Q'.mkPos 517 225000000000 (by decide)) := by decide

/-- `η = (479/500, 0, 0, …)`; only `n < 1` is used. -/
def etaTminV (j : Nat) : Q' := if j = 0 then etaV else 0

theorem etaTminV_zero : etaTminV 0 = etaV := by unfold etaTminV; rw [if_pos rfl]

private theorem tailTminV : ∀ m, finSum (crossPart 1 etaTminV) (m+1) ≤ etaV
  | 0 => by decide
  | m+1 => by
    have hz : crossPart 1 etaTminV (m+1) = 0 := by
      unfold crossPart
      rw [if_neg (Nat.not_lt.mpr (Nat.le_add_left 1 m))]
    show finSum (crossPart 1 etaTminV) (m+1) + crossPart 1 etaTminV (m+1) ≤ _
    rw [hz]
    exact Q'.le_trans' _ _ _ (Q'.le_of_eqv (QPoly.q_add_zero_eqv _)) (tailTminV m)

theorem etaTminV_budget (n : Nat) : finSum (crossPart 1 etaTminV) n ≤ etaV := by
  by_cases h : n = 0
  · rw [h]; decide
  · have e : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr h)).symm
    rw [e]; exact tailTminV (n - 1)

/-- Per-step cap: `η_n` for `n < 1`, else `afGap(5+n)²/10`. -/
def capDeltaTminV (n : Nat) : Q' :=
  if n < 1 then etaTminV n else Q'.mkPos 1 10 (by decide) * (afGap (5+n) * afGap (5+n))

private theorem etaTminV_nonneg (n : Nat) : (0 : Q') ≤ etaTminV n := by
  by_cases h : n = 0
  · rw [h, etaTminV_zero]; decide
  · unfold etaTminV; rw [if_neg h]; exact Q'.le_refl' _

private theorem etaTminV_le_one (n : Nat) : etaTminV n ≤ (1 : Q') := by
  by_cases h : n = 0
  · rw [h, etaTminV_zero]; decide
  · unfold etaTminV; rw [if_neg h]; decide

theorem capDeltaTminV_nonneg (n : Nat) : (0 : Q') ≤ capDeltaTminV n := by
  unfold capDeltaTminV
  by_cases h : n < 1
  · rw [if_pos h]; exact etaTminV_nonneg n
  · rw [if_neg h]
    have hg := Q'.le_of_lt (afGap_pos (5+n))
    exact Q'.mul_nonneg _ _ (by decide) (Q'.mul_nonneg _ _ hg hg)

theorem capDeltaTminV_le_one (n : Nat) : capDeltaTminV n ≤ (1 : Q') := by
  unfold capDeltaTminV
  by_cases h : n < 1
  · rw [if_pos h]; exact etaTminV_le_one n
  · rw [if_neg h]
    have hg0 := Q'.le_of_lt (afGap_pos (5+n))
    have hg1 := Q'.le_of_lt (afGap_lt_one (5+n))
    have hsq : afGap (5+n) * afGap (5+n) ≤ (1 : Q') * 1 :=
      Q'.mul_le_mul_of_nonneg hg1 hg1 (by decide) hg0
    have h2 := Q'.mul_le_mul_of_nonneg_left _ _ (Q'.mkPos 1 10 (by decide)) hsq (by decide)
    exact Q'.le_trans' _ _ _ h2 (by decide)

/-- Step data on `T_min` at the factor `etaV`: step `0` uses `hfine` and `c = 0`; steps `n ≥ 1` use
`hA` (the same AF input as `robust3Tmin_floor_width_uniform`). -/
private theorem hschurTminV (Phi : PhiFamTmin) (f c : Nat → Q')
    (hfine : hfine_Tmin_779_eta_OPEN etaV)
    (hA : hafδ_unifTmin Phi f c) (W : Nat → Nat) (n : Nat) :
    SchurDecomposition (robust3ScheduleTmin.nome_pos (0+n+1))
      (robust3ScheduleTmin.nome_lt_one (0+n+1))
      (robust3ScheduleTmin.nome_pos (0+n)) (robust3ScheduleTmin.nome_lt_one (0+n))
      (W (0+n+1)) (W (0+n)) (capDeltaTminV n) (phiZeroBelowTmin Phi W n)
      (schurSlack _ _ _ _ (W (0+n+1)) (W (0+n)) (capDeltaTminV n) (phiZeroBelowTmin Phi W n)) := by
  by_cases hn : n < 1
  · have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    subst hn0
    have hcap : capDeltaTminV 0 = etaV := by
      unfold capDeltaTminV; rw [if_pos hn]; exact etaTminV_zero
    have hfine0 : fineAtTmin W 0 etaV := hfine W
    refine schur_of_spectral _ _ _ _ _ _ (capDeltaTminV 0) etaV 0
      (phiZeroBelowTmin Phi W 0) (capDeltaTminV_le_one 0) hfine0
      (coarseAtTmin_zero W 0 (phiZeroBelowTmin Phi W 0)) ?_
    rw [hcap]; exact schurBudget_self_zero etaV
  · have h1 : 1 ≤ n := Nat.not_lt.mp hn
    have hcap : capDeltaTminV n = Q'.mkPos 1 10 (by decide) * (afGap (5+n) * afGap (5+n)) := by
      unfold capDeltaTminV; rw [if_neg hn]
    have hphi : phiZeroBelowTmin Phi W n = Phi W n := by
      unfold phiZeroBelowTmin; rw [if_neg hn]
    have hd := hA.2 W n h1
    rw [hphi]
    refine schur_of_spectral _ _ _ _ _ _ (capDeltaTminV n) (f n) (c n) (Phi W n)
      (capDeltaTminV_le_one n) hd.1 hd.2 ?_
    rw [hcap]; exact hA.1 n h1

/-- Spacing assembly (local clone of the private `hspacingTmin_of_HK`). -/
private theorem hspacingTminV_of_HK (aHK : Q' → Q') (rho : Nat → Q') (lo hi : Nat)
    (hw : hspacingHK_winTmin aHK rho lo hi) (ho : hspacingHK_offTmin aHK rho lo hi) :
    ∀ i, Q'.ofNat 2 * (fun j => aHK (r3NomeTmin j)) (i+1)
      ≤ rho i * (fun j => aHK (r3NomeTmin j)) i := by
  intro i
  by_cases h1 : i < lo
  · exact ho i (Or.inl h1)
  · by_cases h2 : hi < i
    · exact ho i (Or.inr h2)
    · exact hw i (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2)

/-- **Width-uniform floor on `T_min` at seed `19999/20000` and head factor `479/500` (PROVED
reduction from explicit OPEN inputs).**  OPEN: `hupper` on AF steps `n ≥ 1`, `hfine`
(`hfine_Tmin_779_eta_OPEN etaV`, the single crossover input, U(1)-FALSE), `hA` (`hafδ_unifTmin`), and
the spacing inputs.  Floor `517/225000000000 ≈ 2.30·10⁻⁹` (`floor_TminV_value`).  U(1)-true plumbing;
not gap evidence; no chart change; not chart closure. -/
theorem robust3TminV_floor_width_uniform (Phi : PhiFamTmin) (f c : Nat → Q')
    (hupper : ∀ W n, 1 ≤ n → ∀ y : VCTmin W (0+n+1), RCle
      (completedInner (robust3ScheduleTmin.nome_pos (0+n)) (robust3ScheduleTmin.nome_lt_one (0+n))
        (Phi W n y).val (Phi W n y).val)
      (completedInner (robust3ScheduleTmin.nome_pos (0+n+1))
        (robust3ScheduleTmin.nome_lt_one (0+n+1)) y.val y.val))
    (hfine : hfine_Tmin_779_eta_OPEN etaV) (hA : hafδ_unifTmin Phi f c)
    (rho0 : Q') (hrho0_ge_one : (1 : Q') ≤ rho0)
    (aHK : Q' → Q') (lo hi : Nat) (hpos : hposHKTmin aHK)
    (hwin_MC : hspacingHK_winTmin aHK (rhoTminOf rho0) lo hi)
    (hoff_OPEN : hspacingHK_offTmin aHK (rhoTminOf rho0) lo hi) :
    ∀ (W : Nat → Nat) (n : Nat),
      WilsonVacuumSqContraction (robust3ScheduleTmin.nome_pos (0+n))
          (robust3ScheduleTmin.nome_lt_one (0+n)) (W (0+n))
          (relativeRate seedV capDeltaTminV n) ∧
      ((1 : Q') - seedV) *
          (seedV - (etaV + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2)))
          * aHK (r3NomeTmin n) ≤
        (omegaTminOf rho0 0 * aHK (r3NomeTmin 0)) *
          latticeMarginOf (relativeRate seedV capDeltaTminV) n := by
  intro W n
  have hc := scaleChain_crossover_floor_off robust3ScheduleTmin W 0 5 1 seedV
    (Q'.mkPos 1 10 (by decide)) etaV capDeltaTminV etaTminV (by decide)
    (by decide) (by decide) (by decide) capDeltaTminV_nonneg capDeltaTminV_le_one
    (fun k hk => by unfold capDeltaTminV; rw [if_pos hk]; exact Q'.le_refl' _)
    (fun k hk => by unfold capDeltaTminV; rw [if_neg (Nat.not_lt.mpr hk)]; exact Q'.le_refl' _)
    etaTminV_budget budget_TminV_ok (phiZeroBelowTmin Phi W)
    (fun n => schurSlack _ _ _ _ (W (0+n+1)) (W (0+n)) (capDeltaTminV n) (phiZeroBelowTmin Phi W n))
    (hupper_phiZeroBelowTmin Phi hupper W) (hschurTminV Phi f c hfine hA W)
    (r3_seedTmin_ge (W 0) seedV_ge_timeRate) n
  refine ⟨hc.1, ?_⟩
  have hM := margin_nonneg_of_floor _ _ n floor_TminV_pos hc.2
  exact floor_physical (fun j => aHK (r3NomeTmin j)) (rhoTminOf rho0) (omegaTminOf rho0)
    (latticeMarginOf (relativeRate seedV capDeltaTminV)) _ (fun i => Q'.le_of_lt (hpos i))
    (omegaTminOf_ge_one rho0 hrho0_ge_one) (hspacingTminV_of_HK aHK _ lo hi hwin_MC hoff_OPEN)
    (rhoTminOf_weight rho0) n hM hc.2

/-! ## (C) The bridge from centred power decay -/

/-- **PROVED bridge.**  Width-uniform `CentredPowerDecayVC` at the `T_min` crossover nome (index `1`,
`779/1000`) with rate `q > 0` gives the η-variant head input at `η = q·q`.  Not gap evidence: the
hypothesis is the OPEN content. -/
theorem hfine_eta_of_centredDecay (q : Q') (hq0 : (0 : Q') < q)
    (h : ∀ W : Nat → Nat, CentredPowerDecayVC (robust3ScheduleTmin.nome_pos 1)
      (robust3ScheduleTmin.nome_lt_one 1) (W 1) q) :
    hfine_Tmin_779_eta_OPEN (q * q) := fun W =>
  twoStepFactor_of_even_decay (robust3ScheduleTmin.nome_pos (0+0+1))
    (robust3ScheduleTmin.nome_lt_one (0+0+1)) (W (0+0+1)) q
    (evenDecay_of_centredPowerDecayVC (robust3ScheduleTmin.nome_pos (0+0+1))
      (robust3ScheduleTmin.nome_lt_one (0+0+1)) q hq0 (h W))

/-! ## (D) Exact-rational arithmetic -/

/-- `(9787/10000)² ≤ 479/500`. -/
theorem routeG_q_ok :
    Q'.mkPos 9787 10000 (by decide) * Q'.mkPos 9787 10000 (by decide)
      ≤ Q'.mkPos 479 500 (by decide) := by decide

theorem routeG_q_pos : (0 : Q') < Q'.mkPos 9787 10000 (by decide) := by decide

/-- `n/d` for naturals (junk if `d = 0`). -/
def qf (n d : Nat) : Q' := Q'.mkN n (d - 1)

/-- Reciprocal of a positive rational (junk unless `num > 0`). -/
def recipQ (q : Q') : Q' := ⟨Int.ofNat q.den, q.num.toNat - 1⟩

/-- `n!` -/
def natFact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * natFact k

/-- `1/k!`. -/
def invFact (k : Nat) : Q' := Q'.mkN 1 (natFact k - 1)

/-- Taylor partial sum `Σ_{k<N} x^k/k!` (a LOWER bound for `e^x`, `x ≥ 0`). -/
def taylorLo (x : Q') : Nat → Q'
  | 0 => 0
  | k+1 => taylorLo x k + x ^ k * invFact k

/-- Lower bound for `e^{p/d}` (rational Taylor sum; the analytic inequality is NOT formalised). -/
def expLoQ (p d N : Nat) : Q' := taylorLo (qf p d) N

/-- Upper bound for `e^{p/d}` (`N` terms plus the geometric remainder
`x^N/N! · (N+1)/(N+1−x)`, valid for `x < N+1`; the analytic inequality is NOT formalised). -/
def expUpQ (p d N : Nat) : Q' :=
  taylorLo (qf p d) N + (qf p d) ^ N * invFact N * qf ((N+1) * d) ((N+1) * d - p)

/-- Rational upper bound for `φ(a) = max(φ_s, φ_t)` at `a = p/d`. -/
def phiUpQ (p d N : Nat) : Q' :=
  Q'.max'
    (12 + 2 * expUpQ p (2*d) N + expUpQ p d N + 2 * recipQ (expLoQ p (2*d) N) +
      recipQ (expLoQ p d N))
    (6 + 6 * expUpQ p (2*d) N + 6 * recipQ (expLoQ p (2*d) N))

/-- **Division-free certificate that `q ≥ 1/T₃(y)`, `y = 2γa/(γ + Φ)`**, i.e. with `Nn = γ·a`,
`D = γ + Φ`: `D³ ≤ q·(D³ + 2·Nn·D² + 2·Nn²·D + (4/3)·Nn³)`.  By `e^{y} ≥ T₃(y)` this says
`e^{−2·γa/(γ+Φ)} ≤ q`; with `Φ ≥ φ(a)` it bounds `e^{−2m(γ)}`.  Arithmetic only. -/
def RouteGCertArith (γ : Q') (p d N : Nat) (q : Q') : Prop :=
  (γ + phiUpQ p d N) ^ 3 ≤
    q * ((γ + phiUpQ p d N) ^ 3 + 2 * (γ * qf p d) * (γ + phiUpQ p d N) ^ 2 +
      2 * (γ * qf p d) ^ 2 * (γ + phiUpQ p d N) + Q'.mkN 4 2 * (γ * qf p d) ^ 3)

/-- The certified point of the audit: `γ = 137/1000`, `a = 12/5`, `q = 9787/10000`. -/
theorem routeG_gamma137_cert :
    RouteGCertArith (Q'.mkPos 137 1000 (by decide)) 12 5 14 (Q'.mkPos 9787 10000 (by decide)) := by
  unfold RouteGCertArith; decide

/-- Non-vacuity control: the certificate FAILS for the slightly smaller rate `9786/10000`
(the true value is `e^{−2m} ≈ 0.978666`, so the margin to `9787/10000` is only `≈ 3.4·10⁻⁵`). -/
theorem routeG_gamma137_cert_not_9786 :
    ¬ RouteGCertArith (Q'.mkPos 137 1000 (by decide)) 12 5 14 (Q'.mkPos 9786 10000 (by decide)) := by
  unfold RouteGCertArith; decide

/-! ## (E) Named OPEN hypotheses and the composed implication -/

/-- **OPEN bridge (Theorem G's implication; paper-PROVED, U(1)-TRUE, not formalised).**  For the
abstract head predicate `HG γ` ("the random-scan single-link dynamics has gauge-invariant spectral
gap ≥ γ on every slab", whose Markov-semigroup content has no vocabulary in this library), every
certified `(γ, a, q)` gives width-uniform centred power decay at `779/1000`.  Not an axiom. -/
def RouteG_BRIDGE_OPEN (HG : Q' → Prop) : Prop :=
  ∀ (γ : Q') (p d N : Nat) (q : Q'), HG γ → RouteGCertArith γ p d N q →
    ∀ W : Nat → Nat, CentredPowerDecayVC (robust3ScheduleTmin.nome_pos 1)
      (robust3ScheduleTmin.nome_lt_one 1) (W 1) q

/-- **Composition (PROVED).**  The OPEN bridge and the OPEN head `HG (137/1000)` give the η-variant
head input at `479/500`. -/
theorem hfine_eta_of_routeG (HG : Q' → Prop) (hB : RouteG_BRIDGE_OPEN HG)
    (hHG : HG (Q'.mkPos 137 1000 (by decide))) :
    hfine_Tmin_779_eta_OPEN etaV :=
  hfine_Tmin_eta_mono routeG_q_ok
    (hfine_eta_of_centredDecay _ routeG_q_pos
      (hB _ 12 5 14 _ hHG routeG_gamma137_cert))

/-- **The whole route-G chain at the Lean level (PROVED composition; every input OPEN).** -/
theorem routeG_floor_width_uniform (HG : Q' → Prop) (hB : RouteG_BRIDGE_OPEN HG)
    (hHG : HG (Q'.mkPos 137 1000 (by decide)))
    (Phi : PhiFamTmin) (f c : Nat → Q')
    (hupper : ∀ W n, 1 ≤ n → ∀ y : VCTmin W (0+n+1), RCle
      (completedInner (robust3ScheduleTmin.nome_pos (0+n)) (robust3ScheduleTmin.nome_lt_one (0+n))
        (Phi W n y).val (Phi W n y).val)
      (completedInner (robust3ScheduleTmin.nome_pos (0+n+1))
        (robust3ScheduleTmin.nome_lt_one (0+n+1)) y.val y.val))
    (hA : hafδ_unifTmin Phi f c)
    (rho0 : Q') (hrho0_ge_one : (1 : Q') ≤ rho0)
    (aHK : Q' → Q') (lo hi : Nat) (hpos : hposHKTmin aHK)
    (hwin_MC : hspacingHK_winTmin aHK (rhoTminOf rho0) lo hi)
    (hoff_OPEN : hspacingHK_offTmin aHK (rhoTminOf rho0) lo hi) :
    ∀ (W : Nat → Nat) (n : Nat),
      WilsonVacuumSqContraction (robust3ScheduleTmin.nome_pos (0+n))
          (robust3ScheduleTmin.nome_lt_one (0+n)) (W (0+n))
          (relativeRate seedV capDeltaTminV n) ∧
      ((1 : Q') - seedV) *
          (seedV - (etaV + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2)))
          * aHK (r3NomeTmin n) ≤
        (omegaTminOf rho0 0 * aHK (r3NomeTmin 0)) *
          latticeMarginOf (relativeRate seedV capDeltaTminV) n :=
  robust3TminV_floor_width_uniform Phi f c hupper (hfine_eta_of_routeG HG hB hHG) hA rho0
    hrho0_ge_one aHK lo hi hpos hwin_MC hoff_OPEN

end YMGap.RG.RouteG

#print axioms YMGap.RG.RouteG.hfine_Tmin_eta_mono
#print axioms YMGap.RG.RouteG.hfine_Tmin_779_eta_of_Tmin
#print axioms YMGap.RG.RouteG.hfine_Tmin_of_eta
#print axioms YMGap.RG.RouteG.seedV_ge_timeRate
#print axioms YMGap.RG.RouteG.budget_TminV_ok
#print axioms YMGap.RG.RouteG.floor_TminV_pos
#print axioms YMGap.RG.RouteG.floor_TminV_value
#print axioms YMGap.RG.RouteG.etaTminV_zero
#print axioms YMGap.RG.RouteG.etaTminV_budget
#print axioms YMGap.RG.RouteG.capDeltaTminV_nonneg
#print axioms YMGap.RG.RouteG.capDeltaTminV_le_one
#print axioms YMGap.RG.RouteG.robust3TminV_floor_width_uniform
#print axioms YMGap.RG.RouteG.hfine_eta_of_centredDecay
#print axioms YMGap.RG.RouteG.routeG_q_ok
#print axioms YMGap.RG.RouteG.routeG_q_pos
#print axioms YMGap.RG.RouteG.routeG_gamma137_cert
#print axioms YMGap.RG.RouteG.routeG_gamma137_cert_not_9786
#print axioms YMGap.RG.RouteG.hfine_eta_of_routeG
#print axioms YMGap.RG.RouteG.routeG_floor_width_uniform
#print axioms YMGap.RG.RouteG.qf
#print axioms YMGap.RG.RouteG.recipQ
#print axioms YMGap.RG.RouteG.natFact
#print axioms YMGap.RG.RouteG.invFact
#print axioms YMGap.RG.RouteG.taylorLo
#print axioms YMGap.RG.RouteG.expLoQ
#print axioms YMGap.RG.RouteG.expUpQ
#print axioms YMGap.RG.RouteG.phiUpQ
#print axioms YMGap.RG.RouteG.RouteGCertArith
#print axioms YMGap.RG.RouteG.hfine_Tmin_779_eta_OPEN
#print axioms YMGap.RG.RouteG.RouteG_BRIDGE_OPEN
#print axioms YMGap.RG.RouteG.seedV
#print axioms YMGap.RG.RouteG.etaV
#print axioms YMGap.RG.RouteG.etaTminV
#print axioms YMGap.RG.RouteG.capDeltaTminV
