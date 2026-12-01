/-
# Reduction theorem R1 (pinned-half gluing tree) over the repo's width ladder

**Label: PROVED reductions under NAMED OPEN hypotheses (one structure + Prop defs; no axioms).
The implication is group-blind and U(1)-TRUE; the interface hypothesis `OPEN_IF` is U(1)-FALSE (the
matched U(1) has pinned-box photon rate `~ c/size`); `OPEN_BASE` is U(1)-TRUE (finite box).  NOT gap
evidence; NO chart change; NOT chart closure.**  Additive.

Source: `audits/PINNED-HALF-2026-11-30.md` §4 (R1) and §5 (OPEN-IF, OPEN-BASE), branch
`pinned-half-2026-11-30` (1126f3f0).

## Why the gluing tree is abstract here
The repo's only width-indexed spectral notion is `TS779 W a` for the CUBIC width-`W` slab
(`WilsonVacuumSqTwoStepFactor` at nome index 1).  It has no anisotropic boxes `(n₁,n₂,n₃)`, no pinned
faces, no interface trajectories `ζ_Σ`, no conditional laws `E[·|ζ_Σ]`, and no pinned rates `g(B;P)` or
interface rates `m^Σ_*(B;P)`.  So R1 is phrased against ONE named structure `PinnedLadderModel` whose
fields are exactly the objects R1 talks about, stated in FACTOR form (`a = e^{-4m}`; rates `≥ m` become
factors `≤ a`, `min` of rates becomes a common factor):

* `Fac t p a` — the box of gluing tree `t`, with a nonempty pinned outer face set (`p = true`, quantified
  over all such sets and all their trajectories) or none (`p = false`, the gauge-invariant gap), has
  factor `a`;
* `IFac l r p a` — the smoothed interface rate `m^Σ_*` of the gluing `l ⊔_Σ r` has factor `a`;
* `step` — the R1 step `g(B;P) ≥ min(g(B₁;P₁∪Σ), g(B₂;P₂∪Σ), m^Σ_*(B;P))` (PROVED on paper in the
  audit from the covariance split; analysis, not formalised here; group-blind, U(1)-true);
* `halves W` — the two halves of the root gluing of `(W,W,W)` for `W ≥ 2` (binary tree, LADDER §3.3);
* `bridge` — the root's unpinned factor is the repo's `TS779 W` (a G1-type identification at width `W`).

The exponential is never used: the hypotheses are stated directly at a rational factor `a0`
(`a0 = 958/1000` ⟺ `m0 ≥ 0.01073`; `a0 = 1/5` ⟺ `m0 ≥ 0.4024`).

`OPEN_BASE M a0 := M.Fac leaf true a0` (pinned unit cube; NUMERIC static rate ≈ 1.69, not certified;
the half-square Birkhoff certificate `PinnedHalfBirkhoff` is 2+1D and does NOT discharge it).
`OPEN_IF M a0 := ∀ l r p, M.IFac l r p a0`.

The min-induction over the tree (`tree_pinned`) and the composition with `W1CertLadder`
(W = 1 certificate, W = 0 triviality) are PROVED.  No dyadic summability and no width monotonicity
are used.

Mathlib-free; constructive; axioms within `propext`, `Quot.sound`.
-/

import YMGap.RG.W1CertLadder

namespace YMGap.RG.PinnedHalfR1

set_option autoImplicit false

open YMGap.Constructive
open YMGap.RG.RouteG
open YMGap.RG.Robust3ScheduleTmin
open YMGap.RG.WidthLadder
open YMGap.RG.W1Cert (etaR etaR_lt_fifth etaR_lt_958)
open YMGap.RG.W1CertLadder

/-- Binary gluing trees (leaves = unit cubes). -/
inductive GlueTree where
  | leaf : GlueTree
  | glue : GlueTree → GlueTree → GlueTree

/-- **Named OPEN package for R1** (fields = the objects of PINNED-HALF §4; see module docstring).
Not an axiom; nothing asserts it is inhabited. -/
structure PinnedLadderModel where
  Fac : GlueTree → Bool → Q' → Prop
  IFac : GlueTree → GlueTree → Bool → Q' → Prop
  step : ∀ (l r : GlueTree) (p : Bool) (a : Q'),
    Fac l true a → Fac r true a → IFac l r p a → Fac (GlueTree.glue l r) p a
  halves : Nat → GlueTree × GlueTree
  bridge : ∀ (W : Nat) (a : Q'), 2 ≤ W →
    Fac (GlueTree.glue (halves W).1 (halves W).2) false a → TS779 W a

/-- **OPEN-BASE(a0)** (U(1)-true): the pinned unit cube has factor `a0` for every nonempty pinned face
set, uniformly over trajectories. -/
def OPEN_BASE (M : PinnedLadderModel) (a0 : Q') : Prop := M.Fac GlueTree.leaf true a0

/-- **OPEN-IF(a0)** (U(1)-FALSE; the non-abelian content): every gluing in the tree has smoothed
interface factor `a0`, for every outer pin pattern. -/
def OPEN_IF (M : PinnedLadderModel) (a0 : Q') : Prop :=
  ∀ (l r : GlueTree) (p : Bool), M.IFac l r p a0

/-- **OPEN, packaged:** some R1 model satisfies OPEN-BASE and OPEN-IF at `a0`. -/
def PinnedR1_OPEN (a0 : Q') : Prop := ∃ M : PinnedLadderModel, OPEN_BASE M a0 ∧ OPEN_IF M a0

/-! ## R1 (PROVED) -/

/-- **Min-induction on the gluing tree (PROVED, group-blind, U(1)-true as an implication):** every
pinned box of every tree has factor `a0`. -/
theorem tree_pinned (M : PinnedLadderModel) (a0 : Q') (hb : OPEN_BASE M a0) (hi : OPEN_IF M a0) :
    ∀ t : GlueTree, M.Fac t true a0
  | GlueTree.leaf => hb
  | GlueTree.glue l r =>
    M.step l r true a0 (tree_pinned M a0 hb hi l) (tree_pinned M a0 hb hi r) (hi l r true)

/-- **R1, widths `≥ 2` (PROVED):** `TS779 W a0` for every `W ≥ 2`. -/
theorem R1_ge2 (M : PinnedLadderModel) (a0 : Q') (hb : OPEN_BASE M a0) (hi : OPEN_IF M a0) :
    ∀ W : Nat, 2 ≤ W → TS779 W a0 := fun W hW =>
  M.bridge W a0 hW (M.step _ _ false a0 (tree_pinned M a0 hb hi _) (tree_pinned M a0 hb hi _)
    (hi _ _ false))

theorem R1_ge2_of_OPEN {a0 : Q'} (h : PinnedR1_OPEN a0) : ∀ W : Nat, 2 ≤ W → TS779 W a0 :=
  match h with
  | ⟨M, hb, hi⟩ => R1_ge2 M a0 hb hi

/-! ## `max'` helpers (PROVED) -/

theorem le_max'_left (p q : Q') : p ≤ Q'.max' p q := by
  unfold Q'.max'
  split
  · assumption
  · exact Q'.le_refl' p

theorem le_max'_right (p q : Q') : q ≤ Q'.max' p q := by
  unfold Q'.max'
  split
  · exact Q'.le_refl' q
  · rename_i h
    show q.num * (p.den : Int) ≤ p.num * (q.den : Int)
    exact Int.le_of_lt (Int.not_le.mp h)

/-! ## Composition with W = 0 / W = 1 (PROVED) -/

/-- **R1 at every width (PROVED):** `TS779 W (max(337/100000, a0))` for all `W`, from OPEN-BASE/IF at
`a0`, the W = 1 model and the W = 0 identity. -/
theorem R1_all {a0 : Q'} (hR1 : PinnedR1_OPEN a0) (hW0 : Width0VacuumNull_OPEN)
    (hW1 : W1SpectralModel_OPEN) : ∀ W : Nat, TS779 W (Q'.max' etaR a0)
  | 0 => h0_of_Width0 _ hW0
  | 1 => h1_of_W1Model (le_max'_left etaR a0) hW1
  | W + 2 => TS779_mono (le_max'_right etaR a0)
      (R1_ge2_of_OPEN hR1 (W + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le W))))

/-- **Head input from R1 (PROVED):** `hfine_Tmin_779_eta_OPEN (max(337/100000, a0))`. -/
theorem hfine_eta_of_R1 {a0 : Q'} (hR1 : PinnedR1_OPEN a0) (hW0 : Width0VacuumNull_OPEN)
    (hW1 : W1SpectralModel_OPEN) : hfine_Tmin_779_eta_OPEN (Q'.max' etaR a0) :=
  (hfine_eta_iff_width _).mpr (R1_all hR1 hW0 hW1)

/-- Same, through `hfine_eta_of_from2` (PROVED). -/
theorem hfine_eta_of_R1_from2 {a0 : Q'} (hR1 : PinnedR1_OPEN a0) (hW0 : Width0VacuumNull_OPEN)
    (hW1 : W1SpectralModel_OPEN) : hfine_Tmin_779_eta_OPEN (Q'.max' etaR a0) :=
  hfine_eta_of_from2 _
    (fun W hW => TS779_mono (le_max'_right etaR a0) (R1_ge2_of_OPEN hR1 W hW))
    (h0_of_Width0 _ hW0) (h1_of_W1Model (le_max'_left etaR a0) hW1)

/-- **`1/5` (m0 ≥ 0.4024): `hfine_Tmin_779_OPEN` (PROVED, named inputs).** -/
theorem T5_of_R1 (hR1 : PinnedR1_OPEN (Q'.mkPos 1 5 (by decide))) (hW0 : Width0VacuumNull_OPEN)
    (hW1 : W1SpectralModel_OPEN) : hfine_Tmin_779_OPEN :=
  hfine_Tmin_of_eta (hfine_Tmin_eta_mono
    (by decide : Q'.max' etaR (Q'.mkPos 1 5 (by decide)) ≤ Q'.mkPos 1 5 (by decide))
    (hfine_eta_of_R1 hR1 hW0 hW1))

/-- **`958/1000` (m0 ≥ 0.01073): the `etaV` head input (PROVED, named inputs).** -/
theorem etaV_of_R1 (hR1 : PinnedR1_OPEN (Q'.mkPos 958 1000 (by decide)))
    (hW0 : Width0VacuumNull_OPEN) (hW1 : W1SpectralModel_OPEN) : hfine_Tmin_779_eta_OPEN etaV :=
  hfine_Tmin_eta_mono
    (by decide : Q'.max' etaR (Q'.mkPos 958 1000 (by decide)) ≤ etaV)
    (hfine_eta_of_R1 hR1 hW0 hW1)

end YMGap.RG.PinnedHalfR1
#check @YMGap.RG.PinnedHalfR1.GlueTree
#print axioms YMGap.RG.PinnedHalfR1.GlueTree
#check @YMGap.RG.PinnedHalfR1.PinnedLadderModel
#print axioms YMGap.RG.PinnedHalfR1.PinnedLadderModel
#check @YMGap.RG.PinnedHalfR1.OPEN_BASE
#print axioms YMGap.RG.PinnedHalfR1.OPEN_BASE
#check @YMGap.RG.PinnedHalfR1.OPEN_IF
#print axioms YMGap.RG.PinnedHalfR1.OPEN_IF
#check @YMGap.RG.PinnedHalfR1.PinnedR1_OPEN
#print axioms YMGap.RG.PinnedHalfR1.PinnedR1_OPEN
#check @YMGap.RG.PinnedHalfR1.tree_pinned
#print axioms YMGap.RG.PinnedHalfR1.tree_pinned
#check @YMGap.RG.PinnedHalfR1.R1_ge2
#print axioms YMGap.RG.PinnedHalfR1.R1_ge2
#check @YMGap.RG.PinnedHalfR1.R1_ge2_of_OPEN
#print axioms YMGap.RG.PinnedHalfR1.R1_ge2_of_OPEN
#check @YMGap.RG.PinnedHalfR1.le_max'_left
#print axioms YMGap.RG.PinnedHalfR1.le_max'_left
#check @YMGap.RG.PinnedHalfR1.le_max'_right
#print axioms YMGap.RG.PinnedHalfR1.le_max'_right
#check @YMGap.RG.PinnedHalfR1.R1_all
#print axioms YMGap.RG.PinnedHalfR1.R1_all
#check @YMGap.RG.PinnedHalfR1.hfine_eta_of_R1
#print axioms YMGap.RG.PinnedHalfR1.hfine_eta_of_R1
#check @YMGap.RG.PinnedHalfR1.hfine_eta_of_R1_from2
#print axioms YMGap.RG.PinnedHalfR1.hfine_eta_of_R1_from2
#check @YMGap.RG.PinnedHalfR1.T5_of_R1
#print axioms YMGap.RG.PinnedHalfR1.T5_of_R1
#check @YMGap.RG.PinnedHalfR1.etaV_of_R1
#print axioms YMGap.RG.PinnedHalfR1.etaV_of_R1
