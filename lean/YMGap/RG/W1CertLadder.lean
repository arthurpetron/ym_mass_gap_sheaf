/-
# Widths 0 and 1 of the width ladder: the W = 1 certificate and the W = 0 triviality, as reductions

**Label: PROVED reductions + kernel-checked exact rationals, under NAMED OPEN hypotheses (Prop defs
and one structure; no axioms).  Every result here is U(1)-TRUE (the matched U(1) also has a gapped
width-1 cube and a trivial width-0 star): this is plumbing for the ladder's small widths and is
NOT non-abelian gap evidence.  NO chart change; NOT chart closure.**  Additive.

Source: `audits/LADDER-INPUTS-2026-11-30.md` §2.2 (W = 0) and §4.2 (W = 1) on branch
`ladder-math-2026-11-30` (f0e44584); certificate `scripts/w1cert/certificate_C46_t6.json`.

## W = 1
`W1CertRational` checks, by kernel `decide`, every exact-rational step after the matrix.  The
operator side is NOT formalised (the repo has no L²(Haar)/spin-network spectral theory), so it
enters through ONE named structure `W1SpectralModel`, whose fields are exactly the unproved inputs:

* six real (`RC`) spectral values: `λ0, λ1` of `S = K^{1/2} M K^{1/2}` (same nonzero spectrum as
  `T = M^{1/2} K M^{1/2}`), of the face-truncated `S_{≤6}`, and of the low-spin block `A = P_L S_{≤6} P_L`;
* `matrix : MatrixBlock_OPEN` — `l0 ≤ λ0(A)`, `λ1(A) ≤ mu1`.  COMPUTED (exact in Python:
  Rayleigh quotient + dyadic-Cholesky/Gershgorin PSD certificates on the 322×322 float matrix `M~`),
  resting on (F) the a-priori float error bound `‖M~ − P_L M_{≤6} P_L‖ ≤ ε_M = 63650503257/5·10¹⁹
  ≈ 1.27301·10⁻⁹` (`W1Cert.epsM`; Higham bounds, not machine-checked) and on the network enumeration;
* `interlace : λ0(A) ≤ λ0(S_{≤6})` (compression / Rayleigh; standard, not formalised);
* `block : BlockSchur_OPEN` — the 2×2 block (Schur/θ) lemma with the certificate's `d`, `β`, `θ`:
  `λ1(A) ≤ m`, `m + θβ ≤ q`, `θd + β ≤ θq` give `λ1(S_{≤6}) ≤ q`.  Its operator-norm premises
  (`‖P_H S P_H‖ ≤ w^{C'}·f_{≤6}(1)⁶ ≤ d` with `C' = 48`, `‖P_L S P_H‖ ≤ √(λ0(A)·d) ≤ β`) are encoded in
  it; their RATIONAL parts (`dBlk_ge`, `Mmax_ge`, `beta_sq_ge`) are kernel-checked, `C' = 48` is not;
* `trunc1, trunc0 : FaceTrunc` — `λ1(S) ≤ λ1(S_{≤6})/(1−ρ)⁶` and `λ0(S_{≤6})/(1+ρ)⁶ ≤ λ0(S)`, from
  `(1−ρ)⁶ S ≤ S_{≤6} ≤ (1+ρ)⁶ S`, which needs `sup|f − f_{≤6}| ≤ eps_t0` (infinite character tail)
  and `f ≥ fmin` on SU(2) (grid + Lipschitz); `ρ·fmin ≥ eps_t0` and the finite tail are kernel-checked;
* `bridge : W1_G1G2_Bridge_OPEN` — **G1** (the repo's width-1 `completedInner`/`completedTime` is the
  L²(Haar) OS form with `T = M^{1/2} K M^{1/2}`, fringe links decoupled) together with **G2** (the
  intrinsic-expression carrier is dense in L²(internal links)^G), used ONLY through their consequence:
  `λ1(S) ≤ r·λ0(S)` with `0 ≤ r` implies `TS779 1 (r⁴)`.

`W1SpectralModel_OPEN := Nonempty W1SpectralModel` is the single OPEN Prop for width 1.  The RC
values are meant to be the actual spectral values; the structure makes no claim that they are.

## W = 0
`Width0VacuumNull_OPEN`: at width 0 every vacuum-complement vector of the real completion is
`B`-null.  This is exactly the repo-side "Haar backtracking identity" of LADDER-INPUTS §2.2 (three base
links form a tree, every closed word backtracks, every intrinsic expression is the constant
`c·U`, so `x − B(U,x)·U` is null).  It is NOT proved here: `intrinsicForm` is defined through the
windowed joint-Cauchy character construction, and showing that it depends only on the evaluated
function (or the backtracking cancellation at width 0) is a separate repo lemma.  From it,
`TS779 0 a` holds for EVERY `a` (PROVED, `TS779_zero_of_null`).

Mathlib-free; constructive; axioms within `propext`, `Quot.sound`.
-/

import YMGap.RG.WidthLadder
import YMGap.RG.W1CertRational
import YMGap.Continuum.RCScaleClose
import YMGap.Continuum.BoundedTransferCalculus
import YMGap.Continuum.SelfAdjointHamiltonian

namespace YMGap.RG.W1CertLadder

set_option autoImplicit false

open YMGap.Constructive YMGap.Constructive.CReal
open YMGap.Continuum.BF4WilsonAllNomeCompletedInner (completedInner Completion unitState)
open YMGap.Continuum.BF4WilsonAllNomeCompletedTime
  (completedTime VacuumComplement vacuumComplementTime)
open YMGap.RG.Robust3ScheduleTmin
open YMGap.RG.RouteG
open YMGap.RG.WidthLadder
open YMGap.RG.W1Cert

/-! ## Small RC helpers (PROVED) -/

/-- The constant real `⟦q⟧`. -/
def rq (q : Q') : RC := Quotient.mk crealSetoid (ofQ' q)

/-- Constants are ordered as the rationals are. -/
theorem rq_le {p q : Q'} (h : p ≤ q) : RCle (rq p) (rq q) := by
  intro ε hε
  exact ⟨0, fun _ _ => Q'.le_trans' _ _ _ h (Q'.add_le_self_of_nonneg q ε (Q'.le_of_lt hε))⟩

/-- `s·⟦v⟧ = ⟦s·v⟧`. -/
theorem RCscale_rq (s v : Q') : RCscale s (rq v) = rq (s * v) := by
  show RCscale s (Quotient.mk crealSetoid (ofQ' v)) = Quotient.mk crealSetoid (ofQ' (s * v))
  rw [RCscale_mk]
  exact Quotient.sound (Equiv.symm (CRealAlg.ofQ'_mul s v))

/-! ## W = 1: named OPEN inputs -/

/-- **OPEN (COMPUTED, Python-exact; float error bound (F) and `ε_M` not machine-checked):**
`l0 ≤ λ0(A)` and `λ1(A) ≤ mu1` for the low-spin block `A = P_L S_{≤6} P_L`, `L = {c ≤ 46}`. -/
def MatrixBlock_OPEN (lam0A lam1A : RC) : Prop := RCle (rq l0) lam0A ∧ RCle lam1A (rq mu1)

/-- **OPEN (operator lemma):** the block (θ-Schur) bound at the certificate's `d`, `β`, `θ`. -/
def BlockSchur_OPEN (lam1A lam1St : RC) : Prop :=
  ∀ m q : Q', RCle lam1A (rq m) → m + theta * beta ≤ q → theta * dBlk + beta ≤ theta * q →
    RCle lam1St (rq q)

/-- **OPEN (G1 + G2), the spectral bridge to the repo's carrier at width 1.** -/
def W1_G1G2_Bridge_OPEN (lam0S lam1S : RC) : Prop :=
  ∀ r : Q', (0 : Q') ≤ r → RCle lam1S (RCscale r lam0S) → TS779 1 (r * r * (r * r))

/-- **The single named OPEN package for width 1.**  Fields = the unformalised inputs (see module
docstring).  Not an axiom; nothing here asserts it is inhabited. -/
structure W1SpectralModel where
  lam0S : RC
  lam1S : RC
  lam0St : RC
  lam1St : RC
  lam0A : RC
  lam1A : RC
  matrix : MatrixBlock_OPEN lam0A lam1A
  interlace : RCle lam0A lam0St
  block : BlockSchur_OPEN lam1A lam1St
  trunc1 : RCle lam1S (RCscale cInv lam1St)
  trunc0 : RCle (RCscale pInv lam0St) lam0S
  bridge : W1_G1G2_Bridge_OPEN lam0S lam1S

/-- **OPEN:** a width-1 spectral model exists (G1, G2, (F)/`ε_M`, the matrix certificate, the block
and face-truncation lemmas). -/
def W1SpectralModel_OPEN : Prop := Nonempty W1SpectralModel

/-! ## W = 1: the chain (PROVED) -/

/-- **Spectral ratio (PROVED from the model fields + kernel-checked rationals):**
`λ1(S) ≤ ratio · λ0(S)`, `ratio = 0.24091898…`. -/
theorem w1_ratio_of_model (M : W1SpectralModel) : RCle M.lam1S (RCscale ratio M.lam0S) := by
  -- λ1(S≤) ≤ lam1St (block lemma at m = mu1, both side conditions by decide)
  have hSt : RCle M.lam1St (rq lam1St) :=
    M.block mu1 lam1St M.matrix.2 lam1St_ge_low lam1St_ge_high
  -- λ1(S) ≤ cInv·λ1(S≤) ≤ ⟦cInv·lam1St⟧ ≤ ⟦ratio·pInv·l0⟧
  have h1 : RCle M.lam1S (rq (ratio * pInv * l0)) := by
    refine RCle_trans M.trunc1 ?_
    refine RCle_trans (RCscale_mono cInv_nonneg hSt) ?_
    rw [RCscale_rq]
    exact rq_le ratio_chain_recip
  -- ⟦(ratio·pInv)·l0⟧ = (ratio·pInv)·⟦l0⟧ ≤ (ratio·pInv)·λ0(S≤) = ratio·(pInv·λ0(S≤)) ≤ ratio·λ0(S)
  have hrp : (0 : Q') ≤ ratio * pInv := Q'.mul_nonneg _ _ ratio_nonneg pInv_nonneg
  have h2 : RCle (rq (ratio * pInv * l0)) (RCscale ratio M.lam0S) := by
    rw [← RCscale_rq]
    refine RCle_trans (RCscale_mono hrp (RCle_trans M.matrix.1 M.interlace)) ?_
    rw [← RCscale_RCscale]
    exact RCscale_mono ratio_nonneg M.trunc0
  exact RCle_trans h1 h2

/-- **TS779 1 (337/100000) from a width-1 model (PROVED).** -/
theorem TS779_one_of_model (M : W1SpectralModel) : TS779 1 etaR :=
  TS779_mono ratio_pow4_le_etaR (M.bridge ratio ratio_nonneg (w1_ratio_of_model M))

/-- **TS779 1 η for every `η ≥ 337/100000`, under `W1SpectralModel_OPEN` (PROVED).** -/
theorem TS779_one_of_W1Model {η : Q'} (hη : etaR ≤ η) (h : W1SpectralModel_OPEN) : TS779 1 η :=
  match h with
  | ⟨M⟩ => TS779_mono hη (TS779_one_of_model M)

/-! ## W = 0 (PROVED reduction) -/

/-- **OPEN (repo-side Haar backtracking identity at width 0):** every vacuum-complement vector of
the real width-0 completion is `B`-null. -/
def Width0VacuumNull_OPEN : Prop :=
  ∀ y : VacuumComplement (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1)
      (width := 0),
    completedInner (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1)
      y.val y.val = RCzero

/-- **W = 0 is trivial for EVERY factor `a` (PROVED from `Width0VacuumNull_OPEN`):** both sides vanish
because `T²` preserves the vacuum complement. -/
theorem TS779_zero_of_null (h : Width0VacuumNull_OPEN) (a : Q') : TS779 0 a := fun y => by
  have hT := h (vacuumComplementTime (robust3ScheduleTmin.nome_pos 1)
    (robust3ScheduleTmin.nome_lt_one 1) 2 y)
  have hy := h y
  show RCle
    (completedInner _ _ (completedTime _ _ 2 y.val) (completedTime _ _ 2 y.val))
    (RCscale a (completedInner _ _ y.val y.val))
  rw [hy, RCscale_RCzero]
  rw [show completedInner (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1)
      (completedTime (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) 2 y.val)
      (completedTime (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) 2 y.val)
      = RCzero from hT]
  exact RCle_refl _

/-! ## Feeding `hfine_eta_of_from2` (PROVED) -/

/-- **`h1` of `hfine_eta_of_from2` from the W = 1 model, for any `η ≥ 337/100000`.** -/
theorem h1_of_W1Model {η : Q'} (hη : etaR ≤ η) (h : W1SpectralModel_OPEN) : TS779 1 η :=
  TS779_one_of_W1Model hη h

/-- **`h0` of `hfine_eta_of_from2` from the W = 0 identity, for every `η`.** -/
theorem h0_of_Width0 (η : Q') (h : Width0VacuumNull_OPEN) : TS779 0 η := TS779_zero_of_null h η

/-- **Head input from widths ≥ 2 plus the two small-width hypotheses (PROVED).** -/
theorem hfine_eta_of_from2_w01 (η : Q') (hη : etaR ≤ η) (h2 : ∀ W : Nat, 2 ≤ W → TS779 W η)
    (hW0 : Width0VacuumNull_OPEN) (hW1 : W1SpectralModel_OPEN) : hfine_Tmin_779_eta_OPEN η :=
  hfine_eta_of_from2 η h2 (h0_of_Width0 η hW0) (h1_of_W1Model hη hW1)

/-- **Full re-based ladder with the small widths discharged by the named W = 0 / W = 1 inputs.** -/
theorem hfine_eta_of_ladder2_w01 (η η0 : Q') (δ : Nat → Q') (hη : etaR ≤ η)
    (hbase : LadderBase2_OPEN η0) (hstep : LadderDoublingFrom1_OPEN δ)
    (hbudget : ∀ n, η0 + ladderSumFrom1 δ n ≤ η) (hmono : WidthMonoFrom2_OPEN)
    (hW0 : Width0VacuumNull_OPEN) (hW1 : W1SpectralModel_OPEN) : hfine_Tmin_779_eta_OPEN η :=
  hfine_eta_of_from2_w01 η hη (hfine_eta_of_ladder2 η η0 δ hbase hstep hbudget hmono) hW0 hW1

/-- `1/5` specialisation: `hfine_Tmin_779_OPEN` (PROVED, same named inputs). -/
theorem T5_of_ladder2_w01 (η0 : Q') (δ : Nat → Q') (hbase : LadderBase2_OPEN η0)
    (hstep : LadderDoublingFrom1_OPEN δ)
    (hbudget : ∀ n, η0 + ladderSumFrom1 δ n ≤ Q'.mkPos 1 5 (by decide))
    (hmono : WidthMonoFrom2_OPEN) (hW0 : Width0VacuumNull_OPEN) (hW1 : W1SpectralModel_OPEN) :
    hfine_Tmin_779_OPEN :=
  hfine_Tmin_of_eta (hfine_eta_of_ladder2_w01 _ η0 δ (Q'.le_of_lt etaR_lt_fifth) hbase hstep
    hbudget hmono hW0 hW1)

/-- `958/1000` specialisation feeding `etaV` (PROVED, same named inputs). -/
theorem hfine_etaV_of_ladder2_w01 (η0 : Q') (δ : Nat → Q') (hbase : LadderBase2_OPEN η0)
    (hstep : LadderDoublingFrom1_OPEN δ)
    (hbudget : ∀ n, η0 + ladderSumFrom1 δ n ≤ Q'.mkPos 958 1000 (by decide))
    (hmono : WidthMonoFrom2_OPEN) (hW0 : Width0VacuumNull_OPEN) (hW1 : W1SpectralModel_OPEN) :
    hfine_Tmin_779_eta_OPEN etaV :=
  hfine_Tmin_eta_mono (by decide : Q'.mkPos 958 1000 (by decide) ≤ etaV)
    (hfine_eta_of_ladder2_w01 _ η0 δ (Q'.le_of_lt etaR_lt_958) hbase hstep hbudget hmono hW0 hW1)

end YMGap.RG.W1CertLadder

#print axioms YMGap.RG.W1CertLadder.rq_le
#print axioms YMGap.RG.W1CertLadder.RCscale_rq
#print axioms YMGap.RG.W1CertLadder.MatrixBlock_OPEN
#print axioms YMGap.RG.W1CertLadder.BlockSchur_OPEN
#print axioms YMGap.RG.W1CertLadder.W1_G1G2_Bridge_OPEN
#print axioms YMGap.RG.W1CertLadder.W1SpectralModel
#print axioms YMGap.RG.W1CertLadder.W1SpectralModel_OPEN
#print axioms YMGap.RG.W1CertLadder.w1_ratio_of_model
#print axioms YMGap.RG.W1CertLadder.TS779_one_of_model
#print axioms YMGap.RG.W1CertLadder.TS779_one_of_W1Model
#print axioms YMGap.RG.W1CertLadder.Width0VacuumNull_OPEN
#print axioms YMGap.RG.W1CertLadder.TS779_zero_of_null
#print axioms YMGap.RG.W1CertLadder.h1_of_W1Model
#print axioms YMGap.RG.W1CertLadder.h0_of_Width0
#print axioms YMGap.RG.W1CertLadder.hfine_eta_of_from2_w01
#print axioms YMGap.RG.W1CertLadder.hfine_eta_of_ladder2_w01
#print axioms YMGap.RG.W1CertLadder.T5_of_ladder2_w01
#print axioms YMGap.RG.W1CertLadder.hfine_etaV_of_ladder2_w01
