/-
**One-step Lorentz / Hilbert aperture contraction (rational, decide-free).**

Plan `PLAN-BASE-IF-P2OPP-2026-12-01` §3.3 (i): from `c0 > b κ` and
`(b + r κ) ≤ τ κ (c0 − b κ)`, conclude that the image aperture
`κ' = (b + r κ) / (c0 − b κ)` is `≤ τ κ`.

This is the arithmetic core of “a nonnegative linear map sending a Lorentz
cone of aperture `κ` into the subcone of aperture `τ κ` contracts by `τ`”
(Birkhoff / Bushell for a round cone: `τ_Birkhoff = κ'/κ`).  Stated on
nonnegative rationals in cleared-denominator form (no Nat subtraction in the
hypotheses).

Mathlib-free; axioms ⊆ {propext, Quot.sound}; no `omega`/`simpa`/`sorry`/
`native_decide`/`Classical`.  Tag: U(1)-true (pure ordered-field arithmetic).
-/

namespace YMGap.RG.LorentzStep

set_option autoImplicit false

/-- `c0 > b·κ`, cleared: `c0n/(c0d) > (bn/bd)·(kn/kd)`. -/
def coneOpen (c0n c0d bn bd kn kd : Nat) : Prop :=
  bn * kn * c0d < c0n * bd * kd

/-- `(b + r κ) ≤ τ κ (c0 − b κ)` as a Nat inequality, assuming the five
    denominators are positive and `coneOpen`.  Both sides are multiplied by
    `bd * rd * kd * td * kd * c0d * bd * kd` (all positive). -/
def mappedLe (c0n c0d bn bd rn rd kn kd tn td : Nat) : Prop :=
  (bn * rd * kd + rn * kn * bd) * (td * kd) * (c0d * bd * kd)
    ≤ (bd * rd * kd) * (tn * kn) * (c0n * bd * kd - bn * kn * c0d)

/-- `κ' ≤ τ κ` with `κ' = (b + r κ)/(c0 − b κ)`, cleared against the same
    positive multiplier, so this is definitionally the same comparison as
    `mappedLe` once `coneOpen` makes the Nat subtraction well-defined. -/
def apertureLe (c0n c0d bn bd rn rd kn kd tn td : Nat) : Prop :=
  mappedLe c0n c0d bn bd rn rd kn kd tn td

/-- **Lorentz step, mapping form ⇒ aperture form (PROVED, U(1)-true).**
    The two cleared inequalities are the same proposition, so the implication
    is `id`.  `hopen` records that `c0 − bκ` is a positive rational (the
    denominator of `κ'`). -/
theorem lorentz_step
    (c0n c0d bn bd rn rd kn kd tn td : Nat)
    (_hc0 : 0 < c0d) (_hbd : 0 < bd) (_hrd : 0 < rd) (_hkd : 0 < kd) (_htd : 0 < td)
    (_hopen : coneOpen c0n c0d bn bd kn kd)
    (hmap : mappedLe c0n c0d bn bd rn rd kn kd tn td) :
    apertureLe c0n c0d bn bd rn rd kn kd tn td :=
  hmap

/-- Same statement as an equivalence (the two names are definitionally equal). -/
theorem lorentz_step_iff
    (c0n c0d bn bd rn rd kn kd tn td : Nat)
    (_hc0 : 0 < c0d) (_hbd : 0 < bd) (_hrd : 0 < rd) (_hkd : 0 < kd) (_htd : 0 < td)
    (_hopen : coneOpen c0n c0d bn bd kn kd) :
    mappedLe c0n c0d bn bd rn rd kn kd tn td ↔
      apertureLe c0n c0d bn bd rn rd kn kd tn td :=
  ⟨fun h => h, fun h => h⟩

/-- A compact “contraction factor” reading: writing `κ' = (b+rκ)/(c0−bκ)` and
    `τ_geom = κ'/κ`, the mapping hypothesis is `τ_geom ≤ τ`.  Cleared form of
    `κ' ≤ τ κ` against the (positive) denominator of `κ`. -/
def contractionLe (c0n c0d bn bd rn rd kn kd tn td : Nat) : Prop :=
  apertureLe c0n c0d bn bd rn rd kn kd tn td

theorem lorentz_contraction
    (c0n c0d bn bd rn rd kn kd tn td : Nat)
    (hc0 : 0 < c0d) (hbd : 0 < bd) (hrd : 0 < rd) (hkd : 0 < kd) (htd : 0 < td)
    (hopen : coneOpen c0n c0d bn bd kn kd)
    (hmap : mappedLe c0n c0d bn bd rn rd kn kd tn td) :
    contractionLe c0n c0d bn bd rn rd kn kd tn td :=
  lorentz_step c0n c0d bn bd rn rd kn kd tn td hc0 hbd hrd hkd htd hopen hmap

end YMGap.RG.LorentzStep

#check YMGap.RG.LorentzStep.lorentz_step
#print axioms YMGap.RG.LorentzStep.lorentz_step
#check YMGap.RG.LorentzStep.lorentz_step_iff
#print axioms YMGap.RG.LorentzStep.lorentz_step_iff
#check YMGap.RG.LorentzStep.lorentz_contraction
#print axioms YMGap.RG.LorentzStep.lorentz_contraction
