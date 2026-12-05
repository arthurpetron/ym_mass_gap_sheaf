/-
**G4c — the box cube form and `CubeComparison_OPEN`.**

The box form of the cube `(W,W,W)` on chart observables:

* carrier: the repo's intrinsic expressions `IntrinsicExpression W` (= the `toBox`-image of chart
  observables; `TS779` / `intrinsicForm` only see chart observables);
* `boxSeq W x y s` — the BOX Gibbs scalar (`BoxChain.boxScalar`: box window form
  `∫ Θ(toBoxC e)·toBoxC f·W_chain` on the padded box, normalised by the box partition) of the charts
  `e = chart M x`, `f = chart M y`, `M = max radii`, at padding = cutoff index `s`; the weight is the
  heat-kernel weight of the CLIPPED repo chain (`chainIds`), not the full-box Wilson weight;
* `boxCauchy` — its Cauchy modulus, transported from the repo's `originalJointCauchy` through the
  per-`s` identity `BoxChain.boxScalar_eq` (the joint `s → ∞` limit is the repo's; no new box mixing);
* `boxCubeForm W x y := ofQ'CauchySeq (boxSeq W x y) (boxCauchy W x y)`;
* **`boxCubeForm_eqv`** — `Equiv (boxCubeForm W x y) (intrinsicForm x y)` (approximants equal up to
  `≈` at every index: same reindex `QMhat`);
* `boxCubeForm_nonneg` — box-native positivity (from `BoxChain.boxScalar_nonneg`, i.e. window RP of
  the chain weight, through the limit); the other `FormCore` laws are transported from the repo's
  via `boxCubeForm_eqv`;
* `boxCubeCore`, `boxCoreFamily`, `toBoxCube`, **`cubeComparison : CubeComparison_OPEN boxCoreFamily
  toBoxCube`** at `w = 779/1000`.

**Out of scope (named OPEN, U(1)-true):** `BoxChainMixing_OPEN` — the joint padding/cutoff limit for
ARBITRARY box-admissible (`BoxRP.BoxAdm`) observables of the reference window slab `⟨cube W, H₀⟩`
transported into the padded box by the time shift `shiftBlock`.  It is NOT used by
`cubeComparison` (chart observables get their limit from the repo).

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxChainBridge
import YMGap.RG.BoxFormWilson
import YMGap.RG.BoxRP

namespace YMGap.RG.BoxCube

set_option autoImplicit false

open YMGap.Constructive
open YMGap.Constructive.CReal
open YMGap.Continuum
open YMGap.RG.Box3 (Box cube)
open YMGap.RG.Slab
open YMGap.RG.SlabForm
open YMGap.RG.ToBox (slinkDec)
open YMGap.RG.BoxForm
open YMGap.RG.BoxChain
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier (RatPoly)
open YMGap.Continuum.SU2QuaternionHaarBlockEmbedding (BlockEmbedding)
open YMGap.Continuum.BF4ExactSlabRetainedHeatHeadComparison (headCutoff)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindow
  (WindowExpression mirror Within mirror_within within_mono)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonIntrinsicForm
  (IntrinsicExpression chart chart_within unit)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonIntrinsicSeminorm (sum difference)
open YMGap.Continuum.BF4WilsonAllNomeReflectedForm
  (intrinsicForm intrinsicForm_symm intrinsicForm_nonnegative)
open YMGap.Continuum.BF4WilsonAllNomeFormLaws
open YMGap.Continuum.BF4WilsonAllNomeCauchySchwarz (intrinsicForm_cauchySchwarz)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindowJointCauchy (originalJointCauchy)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindowTimeLimit (originalWindowScalar)
open YMGap.RG.Robust3ScheduleTmin

local infix:50 " ≈ " => YMGap.Constructive.Q'.eqv

/-! ### Generic limit helpers -/

/-- Cauchy data transported along a pointwise `≈` (same modulus). -/
def qcauchyCongr {a b : Nat → Q'} (h : ∀ s, a s ≈ b s) (c : QCauchy b) : QCauchy a where
  M := c.M
  bound := fun ε hε p q hp hq =>
    ⟨Q'.le_trans' _ _ _ (Q'.le_of_eqv (h p)) (Q'.le_trans' _ _ _ (c.bound ε hε p q hp hq).1
        (Q'.add_le_add_right _ _ ε (Q'.ge_of_eqv (h q)))),
     Q'.le_trans' _ _ _ (Q'.le_of_eqv (h q)) (Q'.le_trans' _ _ _ (c.bound ε hε p q hp hq).2
        (Q'.add_le_add_right _ _ ε (Q'.ge_of_eqv (h p))))⟩

/-- The reindex `QMhat` only depends on the modulus. -/
theorem QMhat_congr {r₁ r₂ : Nat → Q'} (c₁ : QCauchy r₁) (c₂ : QCauchy r₂)
    (h : ∀ ε, c₁.M ε = c₂.M ε) : ∀ k, QMhat r₁ c₁ k = QMhat r₂ c₂ k
  | 0 => by
    show max (c₁.M (Q'.invSucc 0)) 0 = max (c₂.M (Q'.invSucc 0)) 0
    rw [h]
  | k + 1 => by
    show max (QMhat r₁ c₁ k) (max (c₁.M (Q'.invSucc (k + 1))) (k + 1)) =
      max (QMhat r₂ c₂ k) (max (c₂.M (Q'.invSucc (k + 1))) (k + 1))
    rw [QMhat_congr c₁ c₂ h k, h]

private theorem sub_congr {a b c d : CReal} (ha : Equiv a b) (hc : Equiv c d) :
    Equiv (sub a c) (sub b d) := Equiv_add ha (neg_congr hc)

private theorem mul_congr {a b c d : CReal} (hab : Equiv a b) (hcd : Equiv c d) :
    Equiv (mul a c) (mul b d) :=
  Equiv.trans (CReal.mul_congr_left hab) (TrigSignedAdd.mul_congr_right hcd)

/-! ### The box cube form -/

section Form

variable {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) {W : Nat}

theorem joint_within (x y : IntrinsicExpression W) :
    Within (2 * max x.radius y.radius)
      (WindowExpression.mul (mirror (max x.radius y.radius) (chart (max x.radius y.radius) x))
        (chart (max x.radius y.radius) y)) :=
  ⟨mirror_within _ _, within_mono (Nat.le_mul_of_pos_left _ (by decide)) _ (chart_within _ y (Nat.le_max_right _ _))⟩

/-- The box Gibbs scalars of the charts of `x, y` (padding = cutoff index `s`). -/
def boxSeq (x y : IntrinsicExpression W) : Nat → Q' := fun s =>
  boxScalar hw0 hw1 W (max x.radius y.radius) s
    (chart (max x.radius y.radius) x) (chart (max x.radius y.radius) y)

/-- The repo's joint Cauchy datum for the same pair (the one inside `intrinsicForm`). -/
def repoCauchy (x y : IntrinsicExpression W) :=
  originalJointCauchy hw0 hw1 (2 * max x.radius y.radius)
    (WindowExpression.mul (mirror (max x.radius y.radius) (chart (max x.radius y.radius) x))
      (chart (max x.radius y.radius) y)) (joint_within x y)

theorem boxSeq_eq (x y : IntrinsicExpression W) (s : Nat) :
    boxSeq hw0 hw1 x y s ≈
      originalWindowScalar hw0 hw1 (2 * max x.radius y.radius)
        (WindowExpression.mul (mirror (max x.radius y.radius) (chart (max x.radius y.radius) x))
          (chart (max x.radius y.radius) y)) s s s :=
  boxScalar_eq hw0 hw1 W _ s _ _ (chart_within _ x (Nat.le_max_left _ _)) (joint_within x y)

def boxCauchy (x y : IntrinsicExpression W) : QCauchy (boxSeq hw0 hw1 x y) :=
  qcauchyCongr (boxSeq_eq hw0 hw1 x y) (repoCauchy hw0 hw1 x y)

/-- **The box cube form** (limit of box Gibbs scalars). -/
def boxCubeForm (x y : IntrinsicExpression W) : CReal :=
  ofQ'CauchySeq (boxSeq hw0 hw1 x y) (boxCauchy hw0 hw1 x y)

/-- **Box form = repo intrinsic form** (every approximant, up to `≈`). -/
theorem boxCubeForm_eqv (x y : IntrinsicExpression W) :
    Equiv (boxCubeForm hw0 hw1 x y) (intrinsicForm hw0 hw1 x y) := by
  apply SumOfSquares.Equiv_of_approx_eqv
  intro n
  have e1 : (boxCubeForm hw0 hw1 x y).approx n =
      boxSeq hw0 hw1 x y (QMhat _ (boxCauchy hw0 hw1 x y) n) := rfl
  have e2 : (intrinsicForm hw0 hw1 x y).approx n =
      originalWindowScalar hw0 hw1 (2 * max x.radius y.radius)
        (WindowExpression.mul (mirror (max x.radius y.radius) (chart (max x.radius y.radius) x))
          (chart (max x.radius y.radius) y))
        (QMhat _ (repoCauchy hw0 hw1 x y) n) (QMhat _ (repoCauchy hw0 hw1 x y) n)
        (QMhat _ (repoCauchy hw0 hw1 x y) n) := rfl
  rw [e1, e2, QMhat_congr (boxCauchy hw0 hw1 x y) (repoCauchy hw0 hw1 x y) (fun _ => rfl) n]
  exact boxSeq_eq hw0 hw1 x y _

/-- **Box-native positivity** (window RP of the chain weight at every padding, then the limit). -/
theorem boxCubeForm_nonneg (x : IntrinsicExpression W) :
    leEv (ofQ' 0) (boxCubeForm hw0 hw1 x x) := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show (0 : Q') ≤ boxSeq hw0 hw1 x x (QMhat _ (boxCauchy hw0 hw1 x x) n) + ε
  exact Q'.le_trans' _ _ _
    (boxScalar_nonneg hw0 hw1 W _ _ _ (chart_within _ x (Nat.le_max_left _ _)))
    (Q'.add_le_self_of_nonneg _ _ (Q'.le_of_lt hε))

/-- **The box cube `FormCore`** (carrier: chart observables; form: box Gibbs limit). -/
def boxCubeCore (width : Nat) : FormCore where
  Carrier := IntrinsicExpression width
  sum := sum
  difference := difference
  unit := unit width
  form := boxCubeForm hw0 hw1
  formCauchy := fun x y =>
    YMGap.Continuum.BoundedRationalCauchyProduct.representativeCauchy _ (boxCauchy hw0 hw1 x y)
  symm := fun x y => (boxCubeForm_eqv hw0 hw1 x y).trans
    ((intrinsicForm_symm hw0 hw1 x y).trans (boxCubeForm_eqv hw0 hw1 y x).symm)
  nonneg := boxCubeForm_nonneg hw0 hw1
  sum_left := fun x y z => (boxCubeForm_eqv hw0 hw1 _ z).trans
    ((intrinsicForm_sum_left hw0 hw1 x y z).trans
      (Equiv_add (boxCubeForm_eqv hw0 hw1 x z).symm (boxCubeForm_eqv hw0 hw1 y z).symm))
  difference_left := fun x y z => (boxCubeForm_eqv hw0 hw1 _ z).trans
    ((intrinsicForm_difference_left hw0 hw1 x y z).trans
      (sub_congr (boxCubeForm_eqv hw0 hw1 x z).symm (boxCubeForm_eqv hw0 hw1 y z).symm))
  cauchySchwarz := fun x y => leEv_trans
    (leEv_of_equiv (mul_congr (boxCubeForm_eqv hw0 hw1 x y) (boxCubeForm_eqv hw0 hw1 x y)))
    (leEv_trans (intrinsicForm_cauchySchwarz hw0 hw1 x y)
      (leEv_of_equiv (mul_congr (boxCubeForm_eqv hw0 hw1 x x).symm (boxCubeForm_eqv hw0 hw1 y y).symm)))
  unit_unit := (boxCubeForm_eqv hw0 hw1 _ _).trans (intrinsicForm_unit_unit hw0 hw1)

end Form

/-! ### G4 at `w = 779/1000`: the cube comparison -/

/-- The box-form family (the cube's spatial width `B.hi.x`; only cubes are used). -/
def boxCoreFamily (B : Box) : FormCore :=
  boxCubeCore (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) B.hi.x

/-- Chart observables into the cube box core (the carrier is literally the chart class). -/
def toBoxCube (W : Nat) (x : IntrinsicExpression W) : (boxCoreFamily (cube W)).Carrier := x

/-- **G4 (form level) — `CubeComparison_OPEN` discharged** for the box Gibbs family. -/
theorem cubeComparison : CubeComparison_OPEN boxCoreFamily toBoxCube :=
  fun _ x y => boxCubeForm_eqv (robust3ScheduleTmin.nome_pos 1) (robust3ScheduleTmin.nome_lt_one 1) x y

/-! ### Out of scope: box mixing for arbitrary box observables (named OPEN) -/

/-- Time translation of a box-slab link. -/
def tshift (d : Nat) : SLink → SLink
  | .sp l t => .sp l (t + d)
  | .tm v t => .tm v (t + d)

/-- Reference window slab `⟨cube W, H₀⟩` (`W+1` sites per side, times `0..2H₀`) → padded box at
padding `s`: decode, shift time by the window placement `W + 1 + s`, re-encode. -/
def shiftBlock (W H₀ s i : Nat) : Nat :=
  slinkIdx (chainN W s H₀) (2 * chainH W s H₀) (tshift (chainA W s) (slinkDec (W + 1) (2 * H₀) i))

/-- Box chain scalar of arbitrary box polynomials on the padded box. -/
def boxScalarPoly {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (W H₀ s : Nat)
    (F G : RatPoly) : Q' :=
  windowForm (chainN W s H₀ * chainN W s H₀ * chainN W s H₀) (chainH W s H₀)
      (chainWeight w (headCutoff w + s) W s H₀) F G *
    Q'.recipPos (boxZ w (headCutoff w + s) W s H₀)
      (boxZ_pos hw0 hw1 (headCutoff w + s) W s H₀ (Nat.le_add_right _ _))

/-- **OPEN (out of scope; U(1)-true): box mixing.**  For box-admissible observables `F, G` of the
reference window slab, transported to padding `s` by the time-shift embedding, the box chain scalars
converge jointly in padding and cutoff.  (`cubeComparison` does not use it.) -/
def BoxChainMixing_OPEN {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) : Prop :=
  ∀ (W H₀ : Nat) (F G : RatPoly),
    YMGap.RG.BoxRP.BoxAdm (W + 1) H₀ F → YMGap.RG.BoxRP.BoxAdm (W + 1) H₀ G →
    ∀ E : (s : Nat) → BlockEmbedding (NB (W + 1) H₀) (NB (chainN W s H₀) (chainH W s H₀)),
      (∀ s i, i < NB (W + 1) H₀ → (E s).block i = shiftBlock W H₀ s i) →
      Nonempty (QCauchy (fun s =>
        boxScalarPoly hw0 hw1 W H₀ s ((E s).polynomial F) ((E s).polynomial G)))

end YMGap.RG.BoxCube

#check @YMGap.RG.BoxCube.boxCubeForm_eqv
#check @YMGap.RG.BoxCube.boxCubeCore
#check @YMGap.RG.BoxCube.cubeComparison
#check @YMGap.RG.BoxCube.BoxChainMixing_OPEN
#print axioms YMGap.RG.BoxCube.qcauchyCongr
#print axioms YMGap.RG.BoxCube.QMhat_congr
#print axioms YMGap.RG.BoxCube.boxSeq_eq
#print axioms YMGap.RG.BoxCube.boxCauchy
#print axioms YMGap.RG.BoxCube.boxCubeForm_eqv
#print axioms YMGap.RG.BoxCube.boxCubeForm_nonneg
#print axioms YMGap.RG.BoxCube.boxCubeCore
#print axioms YMGap.RG.BoxCube.boxCoreFamily
#print axioms YMGap.RG.BoxCube.toBoxCube
#print axioms YMGap.RG.BoxCube.cubeComparison
#print axioms YMGap.RG.BoxCube.BoxChainMixing_OPEN
