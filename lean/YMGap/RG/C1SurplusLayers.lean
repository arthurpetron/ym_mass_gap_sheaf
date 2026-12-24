/- YMGap.RG.C1SurplusLayers -- per-layer closure (L1..L5) of the C1 surplus chain, with all
  numeric certificate inputs and all conventions as EXPLICIT hypotheses.

  Source: `audits/P2OPP-TAIL-TRANSPORT-2026-12-04.md`, Addenda 140, 146-154 and the
  JSONs `computations/p2opp_tail_s4_2026_12_10/a18/{a151_lmi_poly,a153_acc,a154_recomb,a155_fcert}.json`.
  Updated for Addendum 154 (commit `d21c1c9a`): the per-layer endpoints `sNew` are the A154
  surpluses with the (f) rounding term, and the (f) increase is carried explicitly as an
  additive term `Y` on `ePP` on top of the C-acc shift `X`.

  WHAT THIS FILE IS.  A statement layer: given (i) the certified per-layer Schur data
  (`LayerBlockCert`: `Lam - m - E_QQ > 0`, `E_PP >= 0`, `E_PQ^2 <= pq (Lam - m - E_QQ)`, and the
  A151 surplus lower endpoint `sA`), (ii) the C-acc shift bound (`DeltaAccFac_OPEN`), and
  (iii) the A154 (f) increase `Y` of `ePP` (`0 <= Y`, `Y <= YfMax`), the shifted Schur form with
  `ePP + Y` is bounded below by the A154 surplus endpoint `sNew` (with (f)), which is
  decided to be positive.  Rational endpoints are outward-rounded integer multiples of the unit
  `1e-13` (`Int`), taken from the JSONs; every final inequality is a `decide +kernel` check.

  WHAT THIS FILE IS NOT.  It proves nothing about the actual matrices `G'`, the corner
  LMIs, the curvature budget, the A151 surplus values or `delta_acc`: those numbers are
  certified outside Lean (verified binary64 + arb) and enter ONLY as hypotheses.  The
  conventions of Addendum 152 sec. 5 / Addendum 153 are bundled in `C1Conventions` and
  appear as named `Prop`s (`*_CONV`, `*_OPEN`), never as axioms.  No mass-gap claim, no
  chart closure; the chain is U(1)-false in the audit.

  Mathlib-free; constructive; `decide +kernel` only (no `native_decide`).
-/
import YMGap.RG.C1SurplusSchur

set_option autoImplicit false

namespace YMGap.RG.C1Surplus

/-! ### Conventions (named hypotheses, never axioms) -/

/-- The seven conventions of Addendum 152 sec. 5 (a)-(e) and Addendum 153 sec. 1 item 2 (f),
as uninterpreted propositions.  The statement layer cannot express binary64 semantics, so each
convention is a named `Prop` carried as data; the chain theorems only ever *use* them through
`C1ConventionsHold` and an explicit transfer hypothesis. -/
structure C1Conventions where
  /-- (a) stored binary64 data (T_k caches, Q, W, Pi1, kh, witnesses, Omt, acc.bin) taken exact. -/
  storedBinary64Data : Prop
  /-- (b) the binary64 transport `kop(u_left(dl))` taken exact. -/
  binary64Transport : Prop
  /-- (c) the constants `c = 0.715`, `tau`, `1e-7` as given binary64 numbers. -/
  constantsAsGiven : Prop
  /-- (d) the stored Hermitian part of `T_b` for the `G'_smooth` kernel identification. -/
  storedHermitianPartTb : Prop
  /-- (e) bitwise reproduction of the 144 non-re-run nodes (mode_fro). -/
  nodes144Bitwise : Prop
  /-- (e') bitwise reproduction of the `acc.bin` fold itself. -/
  accFoldBitwise : Prop
  /-- (f) float-formed derived matrices (ad/D^2/D^4 with Omt, AFF corner sums, rows
  `E^T M W (D^j G) W^T M^T E`) taken exact. -/
  derivedFloatMatrices : Prop

/-- Convention (a). -/
def StoredBinary64DataExact_CONV (cv : C1Conventions) : Prop := cv.storedBinary64Data
/-- Convention (b). -/
def Binary64TransportExact_CONV (cv : C1Conventions) : Prop := cv.binary64Transport
/-- Convention (c). -/
def ConstantsAsGiven_CONV (cv : C1Conventions) : Prop := cv.constantsAsGiven
/-- Convention (d). -/
def StoredHermitianPartTb_CONV (cv : C1Conventions) : Prop := cv.storedHermitianPartTb
/-- Convention (e): kept as a named hypothesis.  Discharged OUTSIDE Lean by the Addendum 154
external certificate (commit `d21c1c9a`): all 164 a130 nodes, all fields, byte-equal on
re-execution.  Not Lean-provable here. -/
def Nodes144BitwiseReproduction_OPEN (cv : C1Conventions) : Prop := cv.nodes144Bitwise
/-- Convention (e'): kept as a named hypothesis.  Discharged OUTSIDE Lean by the Addendum 154
external certificate (commit `d21c1c9a`): the full `acc.bin` (29,713,884,960 bytes) byte-equal
on re-execution.  Not Lean-provable here. -/
def AccFoldBitwiseReproduction_OPEN (cv : C1Conventions) : Prop := cv.accFoldBitwise
/-- Convention (f): kept as a named hypothesis.  Discharged OUTSIDE Lean by the Addendum 154
external certificate (commit `d21c1c9a`): derived-matrix rounding bounded a posteriori under the
`gamma_n` BLAS model with no underflow.  Not Lean-provable here. -/
def DerivedFloatMatricesExact_OPEN (cv : C1Conventions) : Prop := cv.derivedFloatMatrices

/-- The conventions accepted as modelling conventions (a)-(d). -/
def C1AcceptedConventions (cv : C1Conventions) : Prop :=
  StoredBinary64DataExact_CONV cv ∧ Binary64TransportExact_CONV cv ∧
    ConstantsAsGiven_CONV cv ∧ StoredHermitianPartTb_CONV cv

/-- The numerical-reproduction conventions (e), (e'), (f), each separately dischargeable. -/
def C1ReproductionConventions (cv : C1Conventions) : Prop :=
  Nodes144BitwiseReproduction_OPEN cv ∧ AccFoldBitwiseReproduction_OPEN cv ∧
    DerivedFloatMatricesExact_OPEN cv

/-- All conventions hold. -/
def C1ConventionsHold (cv : C1Conventions) : Prop :=
  C1AcceptedConventions cv ∧ C1ReproductionConventions cv

/-! ### Per-layer Schur data and certificate -/

/-- The scalar data of one layer's trilinear Schur step: `m`, `Lam`, the block bounds
`E_PP, E_PQ, E_QQ` and an upper bound `pq` of `E_PQ^2/(Lam - m - E_QQ)`. -/
structure SchurData (α : Type) where
  m : α
  Lam : α
  ePP : α
  ePQ : α
  eQQ : α
  pq : α

/-- What the A140/A151 certificate asserts for a layer, as scalar hypotheses:
`Lam - m - E_QQ > 0`, `E_PP >= 0`, `E_PQ^2 <= pq (Lam - m - E_QQ)` and
`s <= m - E_PP - pq` (the certified surplus lower endpoint `s`). -/
def LayerBlockCert {α : Type} [OCR α] (d : SchurData α) (s : α) : Prop :=
  0 < schurDen d.m d.Lam d.eQQ ∧ 0 ≤ d.ePP ∧
    d.ePQ * d.ePQ ≤ d.pq * schurDen d.m d.Lam d.eQQ ∧ s ≤ schurSv d.m d.ePP d.pq

/-- Generic closure of one layer: certificate `s <= sv`, shift `X <= Xmax`, and
`sNew + Xmax <= s` give `sNew (a^2 + b^2) <= (shifted form)` for all `a, b`. -/
theorem layer_closure {α : Type} [OCR α] (d : SchurData α) (s X Xmax sNew : α)
    (hcert : LayerBlockCert d s) (hX : X ≤ Xmax) (hs : sNew + Xmax ≤ s) (a b : α) :
    sNew * (a * a + b * b)
      ≤ schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b := by
  obtain ⟨hD, hPP, hpq, hsv⟩ := hcert
  have h1 : sNew + X ≤ schurSv d.m d.ePP d.pq :=
    OCR.le_trans _ _ _ (OCR.add_le_add_left _ _ sNew hX)
      (OCR.le_trans _ _ _ hs hsv)
  have h2 : sNew ≤ schurSv d.m d.ePP d.pq - X := le_sub_of_add_le' _ _ _ h1
  have hnn : 0 ≤ a * a + b * b :=
    add_nonneg' _ _ (OCR.mul_self_nonneg a) (OCR.mul_self_nonneg b)
  exact OCR.le_trans _ _ _ (mul_le_mul_of_nonneg_right' _ _ _ h2 hnn)
    (schur_surplus_form_shifted d.m d.Lam d.ePP d.ePQ d.eQQ d.pq X a b hD hPP hpq)

/-! ### The C-acc shift in units: `X = 2 F delta` with `F` in 1e-10, `delta` in 1e-13 -/

/-- Monotonicity of `X = 2 F delta` in its two nonnegative factors. -/
theorem accShift_mono {α : Type} [OCR α] (F δ Fm δm : α) (hF : F ≤ Fm) (hδ : δ ≤ δm)
    (h0 : 0 ≤ δ) (hFm : 0 ≤ Fm) (h2 : 0 ≤ (1 + 1 : α)) :
    accShift F δ ≤ accShift Fm δm := by
  unfold accShift
  have h3 : F * δ ≤ Fm * δ := mul_le_mul_of_nonneg_right' F Fm δ hF h0
  have h4 : Fm * δ ≤ Fm * δm := mul_le_mul_of_nonneg_left' δ δm Fm hδ hFm
  exact mul_le_mul_of_nonneg_left' _ _ _ (OCR.le_trans _ _ _ h3 h4) h2

/-- The C-acc input of Addendum 152/153 in units: `Fi = FAC * 1e10`, `δi = delta_acc * 1e13`.
`FAC <= 1.0000000034` (A150/A151 upper bound of the A149 factor) and
`delta_acc <= 1.48116e-8` (A152; stored value 1.4812e-8 is looser).  The bound on `delta_acc`
was conditional on bitwise reproduction of the a130 float path (`AccFoldBitwiseReproduction_OPEN`,
`Nodes144BitwiseReproduction_OPEN`), which Addendum 154 verified outside Lean; it remains an
OPEN numerical input, not proved here. -/
def DeltaAccFac_OPEN (Fi δi : Int) : Prop :=
  0 ≤ Fi ∧ Fi ≤ 10000000034 ∧ 0 ≤ δi ∧ δi ≤ 148116

/-- Pure rational check: `2 * 1.0000000034 * 1.48116e-8 <= 2.9624e-8`, in units
(`2 * 10000000034 * 148116 <= 10^10 * 296240`). -/
theorem accShift_arith : accShift (10000000034 : Int) 148116 ≤ 10000000000 * 296240 := by
  unfold accShift; decide +kernel

/-- Shift budget of Addendum 153: `X = 2 F delta_acc <= 2.9624e-8 = 296240` units of `1e-13`,
from the scaled identity `10^10 * X = 2 * Fi * δi` and `DeltaAccFac_OPEN`. -/
theorem accShift_units_le (X Fi δi : Int) (hscale : 10000000000 * X = accShift Fi δi)
    (hb : DeltaAccFac_OPEN Fi δi) : X ≤ 296240 := by
  obtain ⟨hF0, hF, hd0, hd⟩ := hb
  have h1 : accShift Fi δi ≤ accShift (10000000034 : Int) 148116 :=
    accShift_mono Fi δi 10000000034 148116 hF hd hd0 (by decide) (by decide)
  apply le_of_mul_le_mul_left' (10000000000 : Int) X 296240 (by decide)
  rw [hscale]
  exact OCR.le_trans _ _ _ h1 accShift_arith

/-! ### Layer specifications L1..L5 (outward-rounded endpoints, unit `1e-13`) -/

/-- One layer's rational endpoints: `sA` the A151 surplus lower endpoint, `sNew` the A154
lower endpoint after the C-acc shift and the (f) term, `YfMax` an upper bound of the surplus
impact of the (f) term, `mLo`/`LamLo` the certified `m`, `Lam` lower endpoints. -/
structure LayerSpec where
  sA : Int
  sNew : Int
  YfMax : Int
  mLo : Int
  LamLo : Int

/-- The shift budget `2.9624e-8` in units of `1e-13`. -/
def accShiftMaxUnits : Int := 296240

/-- The pure-rational conditions of a layer spec (all decided). -/
def LayerSpec.Numeric (sp : LayerSpec) : Prop :=
  0 < sp.sNew ∧ 0 ≤ sp.YfMax ∧ sp.sNew + accShiftMaxUnits ≤ sp.sA ∧
    sp.sA < sp.mLo ∧ sp.mLo < sp.LamLo

instance (sp : LayerSpec) : Decidable sp.Numeric := by
  unfold LayerSpec.Numeric; infer_instance

/-- Layer inputs: the A140 block certificate with surplus endpoint `sA`, and the certified
lower endpoints of `m` and `Lam`. (These are OPEN numeric certificate inputs.) -/
def LayerInputs (d : SchurData Int) (sp : LayerSpec) : Prop :=
  LayerBlockCert d sp.sA ∧ sp.mLo ≤ d.m ∧ sp.LamLo ≤ d.Lam

/-- L1: `s151 = 1.566081e-7`, A154 with (f) `1.2696877e-7`, (f) impact `<= 1.62e-11`, `m >= 5.162007e-10`, `Lam >= 4.59288688e-5`. -/
def layerSpec1 : LayerSpec := { sA := 1566081, sNew := 1269687, YfMax := 162, mLo := 5162007, LamLo := 459288688 }
/-- L2: `s151 = 1.366589e-7`, A154 with (f) `1.0701463e-7`, (f) impact `<= 2.12e-11`. -/
def layerSpec2 : LayerSpec := { sA := 1366589, sNew := 1070146, YfMax := 212, mLo := 6458362, LamLo := 474696330 }
/-- L3: `s151 = 5.32623e-8`, A154 with (f) `2.3544348e-8`, (f) impact `<= 9.49e-11`. -/
def layerSpec3 : LayerSpec := { sA := 532623, sNew := 235443, YfMax := 949, mLo := 8045051, LamLo := 474065203 }
/-- L4: `s151 = 5.15416e-8`, A154 with (f) `2.1822980e-8`, (f) impact `<= 9.56e-11`. -/
def layerSpec4 : LayerSpec := { sA := 515416, sNew := 218229, YfMax := 956, mLo := 8046054, LamLo := 470818111 }
/-- L5: `s151 = 6.37926e-8`, A154 with (f) `3.4074569e-8`, (f) impact `<= 9.50e-11`. -/
def layerSpec5 : LayerSpec := { sA := 637926, sNew := 340745, YfMax := 950, mLo := 8046461, LamLo := 452120526 }

/-- Generic per-layer closure.  Hypotheses: conventions hold; the convention-transfer
`htr` (the certificate holds when the conventions hold); the scaled shift identity; and the
C-acc bounds.  Conclusion: the sharp endpoint is positive, bounds the shifted Schur form from
below, and the shifted form is strictly positive away from the origin. -/
theorem layer_closes_of_spec (sp : LayerSpec) (hnum : sp.Numeric)
    (cv : C1Conventions) (d : SchurData Int) (X Fi δi : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d sp)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi) :
    0 < sp.sNew ∧
      (∀ a b : Int, sp.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) := by
  obtain ⟨hpos, _, hs, _, _⟩ := hnum
  have hX : X ≤ accShiftMaxUnits := accShift_units_le X Fi δi hscale hacc
  have hcl : ∀ a b : Int, sp.sNew * (a * a + b * b)
      ≤ schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b :=
    fun a b => layer_closure d sp.sA X accShiftMaxUnits sp.sNew (htr hconv).1 hX hs a b
  refine ⟨hpos, hcl, ?_⟩
  intro a b hab
  exact OCR.lt_of_lt_of_le _ _ _ (OCR.mul_pos _ _ hpos hab) (hcl a b)

/-- Layer L1 closure (statement layer; all certificate inputs and conventions are hypotheses). -/
theorem L1_closes (cv : C1Conventions) (d : SchurData Int) (X Fi δi : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec1)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi) :
    0 < layerSpec1.sNew ∧
      (∀ a b : Int, layerSpec1.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) :=
  layer_closes_of_spec layerSpec1 (by decide +kernel) cv d X Fi δi hconv htr hscale hacc

/-- Layer L2 closure (statement layer; all certificate inputs and conventions are hypotheses). -/
theorem L2_closes (cv : C1Conventions) (d : SchurData Int) (X Fi δi : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec2)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi) :
    0 < layerSpec2.sNew ∧
      (∀ a b : Int, layerSpec2.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) :=
  layer_closes_of_spec layerSpec2 (by decide +kernel) cv d X Fi δi hconv htr hscale hacc

/-- Layer L3 closure (statement layer; all certificate inputs and conventions are hypotheses). -/
theorem L3_closes (cv : C1Conventions) (d : SchurData Int) (X Fi δi : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec3)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi) :
    0 < layerSpec3.sNew ∧
      (∀ a b : Int, layerSpec3.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) :=
  layer_closes_of_spec layerSpec3 (by decide +kernel) cv d X Fi δi hconv htr hscale hacc

/-- Layer L4 closure (statement layer; all certificate inputs and conventions are hypotheses). -/
theorem L4_closes (cv : C1Conventions) (d : SchurData Int) (X Fi δi : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec4)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi) :
    0 < layerSpec4.sNew ∧
      (∀ a b : Int, layerSpec4.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) :=
  layer_closes_of_spec layerSpec4 (by decide +kernel) cv d X Fi δi hconv htr hscale hacc

/-- Layer L5 closure (statement layer; all certificate inputs and conventions are hypotheses). -/
theorem L5_closes (cv : C1Conventions) (d : SchurData Int) (X Fi δi : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec5)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi) :
    0 < layerSpec5.sNew ∧
      (∀ a b : Int, layerSpec5.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) d.ePP d.ePQ d.eQQ a b) :=
  layer_closes_of_spec layerSpec5 (by decide +kernel) cv d X Fi δi hconv htr hscale hacc

  /-! ### Addendum 154: the (f) increase made explicit, additive on `ePP`, on top of `X` -/

/-- Generic closure of one layer after the C-acc shift `X` and the (f) increase `Y` of `ePP`:
certificate `s <= sv`, `X <= Xmax`, `0 <= Y`, `Y <= Ymax`, and `sNew + Xmax + Ymax <= s` give
`sNew (a^2 + b^2) <= (form with m - X, Lam - X, ePP + Y)` for all `a, b`. -/
theorem layer_closure_f {α : Type} [OCR α] (d : SchurData α) (s X Xmax Y Ymax sNew : α)
    (hcert : LayerBlockCert d s) (hX : X ≤ Xmax) (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax)
    (hs : sNew + Xmax + Ymax ≤ s) (a b : α) :
    sNew * (a * a + b * b)
      ≤ schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b := by
  obtain ⟨hD, hPP, hpq, hsv⟩ := hcert
  have hXY : X + Y ≤ Xmax + Ymax := add_le_add' _ _ _ _ hX hY
  have h1 : sNew + (X + Y) ≤ schurSv d.m d.ePP d.pq :=
    OCR.le_trans _ _ _ (OCR.add_le_add_left _ _ sNew hXY)
      (OCR.le_trans _ _ _ (by rw [← add_assoc']; exact hs) hsv)
  have h2 : sNew + X ≤ schurSv d.m d.ePP d.pq - Y := le_sub_of_add_le' _ _ _ (by
    rw [add_assoc']; exact h1)
  have h3 : sNew ≤ (schurSv d.m d.ePP d.pq - Y) - X := le_sub_of_add_le' _ _ _ h2
  have e : (schurSv d.m d.ePP d.pq - Y) - X = schurSv d.m d.ePP d.pq - X - Y := by
    simp only [sub_eq', add_comm', add_left_comm']
  rw [e] at h3
  have hnn : 0 ≤ a * a + b * b :=
    add_nonneg' _ _ (OCR.mul_self_nonneg a) (OCR.mul_self_nonneg b)
  exact OCR.le_trans _ _ _ (mul_le_mul_of_nonneg_right' _ _ _ h3 hnn)
    (schur_surplus_form_shifted_f d.m d.Lam d.ePP d.ePQ d.eQQ d.pq X Y a b hD hPP hY0 hpq)

/-- The (f) budget hypothesis of a layer: the A154 endpoint, the C-acc budget and an upper bound
`Ymax` of the (f) increase fit under the A151 endpoint.  This is an explicit hypothesis, NOT a
decided fact: with `Xmax = 296240` and `Ymax = YfMax` (the outward-rounded A154 (f) impact) it
fails for every layer, e.g. L1 `1269687 + 296240 + 162 = 1566089 > 1566081`. -/
def LayerFBudget (sp : LayerSpec) (Ymax : Int) : Prop :=
  sp.sNew + accShiftMaxUnits + Ymax ≤ sp.sA

/-- Generic per-layer closure with the (f) increase explicit.  Same hypotheses as
`layer_closes_of_spec`, plus `0 <= Y`, `Y <= Ymax` and the (f) budget `LayerFBudget sp Ymax`.
Conclusion: the A154 endpoint is positive, bounds the form shifted by `X` with `ePP + Y` from
below, and that form is strictly positive away from the origin. -/
theorem layer_closes_of_spec_f (sp : LayerSpec) (hnum : sp.Numeric)
    (cv : C1Conventions) (d : SchurData Int) (X Fi δi Y Ymax : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d sp)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi)
    (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax) (hbud : LayerFBudget sp Ymax) :
    0 < sp.sNew ∧
      (∀ a b : Int, sp.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) := by
  obtain ⟨hpos, _, _, _, _⟩ := hnum
  have hX : X ≤ accShiftMaxUnits := accShift_units_le X Fi δi hscale hacc
  have hcl : ∀ a b : Int, sp.sNew * (a * a + b * b)
      ≤ schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b :=
    fun a b => layer_closure_f d sp.sA X accShiftMaxUnits Y Ymax sp.sNew (htr hconv).1 hX hY0 hY
      hbud a b
  refine ⟨hpos, hcl, ?_⟩
  intro a b hab
  exact OCR.lt_of_lt_of_le _ _ _ (OCR.mul_pos _ _ hpos hab) (hcl a b)

/-- Layer L1 closure with the A154 (f) increase explicit (statement layer; certificate inputs,
conventions, the (f) bound and the (f) budget are hypotheses). -/
theorem L1_closes_f (cv : C1Conventions) (d : SchurData Int) (X Fi δi Y Ymax : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec1)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi)
    (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax) (hbud : LayerFBudget layerSpec1 Ymax) :
    0 < layerSpec1.sNew ∧
      (∀ a b : Int, layerSpec1.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) :=
  layer_closes_of_spec_f layerSpec1 (by decide +kernel) cv d X Fi δi Y Ymax hconv htr hscale hacc
    hY0 hY hbud

/-- Layer L2 closure with the A154 (f) increase explicit (statement layer; certificate inputs,
conventions, the (f) bound and the (f) budget are hypotheses). -/
theorem L2_closes_f (cv : C1Conventions) (d : SchurData Int) (X Fi δi Y Ymax : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec2)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi)
    (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax) (hbud : LayerFBudget layerSpec2 Ymax) :
    0 < layerSpec2.sNew ∧
      (∀ a b : Int, layerSpec2.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) :=
  layer_closes_of_spec_f layerSpec2 (by decide +kernel) cv d X Fi δi Y Ymax hconv htr hscale hacc
    hY0 hY hbud

/-- Layer L3 closure with the A154 (f) increase explicit (statement layer; certificate inputs,
conventions, the (f) bound and the (f) budget are hypotheses). -/
theorem L3_closes_f (cv : C1Conventions) (d : SchurData Int) (X Fi δi Y Ymax : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec3)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi)
    (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax) (hbud : LayerFBudget layerSpec3 Ymax) :
    0 < layerSpec3.sNew ∧
      (∀ a b : Int, layerSpec3.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) :=
  layer_closes_of_spec_f layerSpec3 (by decide +kernel) cv d X Fi δi Y Ymax hconv htr hscale hacc
    hY0 hY hbud

/-- Layer L4 closure with the A154 (f) increase explicit (statement layer; certificate inputs,
conventions, the (f) bound and the (f) budget are hypotheses). -/
theorem L4_closes_f (cv : C1Conventions) (d : SchurData Int) (X Fi δi Y Ymax : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec4)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi)
    (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax) (hbud : LayerFBudget layerSpec4 Ymax) :
    0 < layerSpec4.sNew ∧
      (∀ a b : Int, layerSpec4.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) :=
  layer_closes_of_spec_f layerSpec4 (by decide +kernel) cv d X Fi δi Y Ymax hconv htr hscale hacc
    hY0 hY hbud

/-- Layer L5 closure with the A154 (f) increase explicit (statement layer; certificate inputs,
conventions, the (f) bound and the (f) budget are hypotheses). -/
theorem L5_closes_f (cv : C1Conventions) (d : SchurData Int) (X Fi δi Y Ymax : Int)
    (hconv : C1ConventionsHold cv)
    (htr : C1ConventionsHold cv → LayerInputs d layerSpec5)
    (hscale : 10000000000 * X = accShift Fi δi) (hacc : DeltaAccFac_OPEN Fi δi)
    (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax) (hbud : LayerFBudget layerSpec5 Ymax) :
    0 < layerSpec5.sNew ∧
      (∀ a b : Int, layerSpec5.sNew * (a * a + b * b)
        ≤ schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) ∧
      (∀ a b : Int, 0 < a * a + b * b →
        0 < schurForm (d.m - X) (d.Lam - X) (d.ePP + Y) d.ePQ d.eQQ a b) :=
  layer_closes_of_spec_f layerSpec5 (by decide +kernel) cv d X Fi δi Y Ymax hconv htr hscale hacc
    hY0 hY hbud


end YMGap.RG.C1Surplus
