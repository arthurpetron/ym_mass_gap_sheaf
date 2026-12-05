/-
**G4b — the box chain scalar equals the repo's original window scalar, for every padding `s`.**

For the CLIPPED chain of `BoxChainEmbed` (exactly the repo `chainIds`; the full-box Wilson weight
is NOT the target) and cutoff `K = headCutoff w + s`:

* `boxNum` — the box window form `∫ Θ(toBoxC e) · toBoxC f · W_chain` on the padded box carrier;
* `boxZ`   — the box partition `∫ W_chain`;  `boxZ_eq` (= repo `heatProductHaar`), `boxZ_pos`;
* `boxScalar s e f := boxNum · boxZ⁻¹` — the normalised BOX Gibbs expectation (its own normaliser);
* `boxNum_eq`  — `boxNum ≈` repo `numerator` of the placed `mirror e · f` (Θ ↔ repo reflection,
  `chainWeight` ↔ repo heat product, Haar transport along `ToBox.emb`);
* `boxScalar_eq_finite` — `boxScalar ≈` repo `finiteValue` on the ambient `X`;
* **`boxScalar_eq`** — `boxScalar s e f ≈ originalWindowScalar (2H₀) (mirror H₀ e · f) s s s`
  (through `windowRatio`, which is ambient-free);
* `boxScalar_nonneg` — `0 ≤ boxScalar s e e` (window RP of the chain weight, `chain_rp`).

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxChainEmbed
import YMGap.Constructive.CRealLogRatCongruence

namespace YMGap.RG.BoxChain

set_option autoImplicit false

open YMGap.Constructive
open YMGap.RG.Box3
open YMGap.RG.Slab
open YMGap.RG.SlabForm
open YMGap.RG.ToBox
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.BF4GeometricHaarMehlerProjection
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection
open YMGap.Continuum.BF4CompactActionCPOrder (supported_polyMul)
open YMGap.Continuum.SU2QuaternionHaarBlockEmbedding
open YMGap.Continuum.SU2QuaternionRatPolyDifferential (RatPolyCoeffEqv)
open YMGap.Continuum.Z4HalfTimeReflectionGeometry
open YMGap.Continuum.Z4HalfTimeReflectionFaceReindex (slabPhysicalFaceEdges)
open YMGap.Continuum.BF4ExactSlabVacuumReflection
open YMGap.Continuum.BF4ExactSlabAllExtentObservableHaarForm (faceHeatPolynomial)
open YMGap.Continuum.BF4ExactSlabAllExtentWeightedFactorization (polynomialProduct haar_of_coeff_eqv)
open YMGap.Continuum.BF4ExactSlabRetainedHeatHeadComparison (headCutoff)
open YMGap.Continuum.BF4ExactSlabFixedSpatialChainGeometry (chainIds chainIds_physical)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindow
  (WindowExpression placedPolynomial placed_supported mirror Within)
open YMGap.Continuum.BF4ExactSlabAllExtentActionLimit (heatProductHaar)
open YMGap.Continuum.BF4ExactSlabFaceLinkLocality (heatProduct_supported)
open YMGap.Continuum.BF4ExactSlabPolynomialInsertionLimit (numerator)
open YMGap.Continuum.BF4ExactSlabAllNomeFaceSetExpectation (finiteValue)
open YMGap.Continuum.BF4ExactSlabAllNomeFaceSetReciprocal
  (reciprocalTerm partitionSample partitionFloor partitionFloor_pos partition_floor partitionSample_floor)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindowTimeLimit
  (originalWindowScalar originalWindowScalar_pin windowRatio_originalFiniteValue)

local infix:50 " ≈ " => YMGap.Constructive.Q'.eqv

/-! ### Box numerator and partition -/

/-- **Box numerator**: `∫ Θ(toBoxC e) · toBoxC f · W_chain` on the padded box carrier. -/
def boxNum (w : Q') (K W s H₀ : Nat) (e f : WindowExpression W) : Q' :=
  windowForm (chainN W s H₀ * chainN W s H₀ * chainN W s H₀) (chainH W s H₀)
    (chainWeight w K W s H₀) (toBoxC W s H₀ e) (toBoxC W s H₀ f)

/-- **Box partition** `∫ W_chain`. -/
def boxZ (w : Q') (K W s H₀ : Nat) : Q' :=
  quaternionHaar (NB (chainN W s H₀) (chainH W s H₀)) (chainWeight w K W s H₀)

/-- The box partition is the repo's heat-product Haar on the ambient `X`. -/
theorem boxZ_eq (w : Q') (K W s H₀ : Nat) :
    boxZ w K W s H₀ ≈
      heatProductHaar w (boundaryCompleteSlabLinks (chainX W s H₀)).length (chainX W s H₀)
        (chainFaces W s H₀) K := by
  have h1 := (emb (chainX W s H₀) (chainH W s H₀) (chainX_eq W s H₀)).haar _
    (heatProduct_supported w K (chainX W s H₀) (chainFaces W s H₀))
  have h2 := quaternionHaar_prefixPolynomialEqv _ (weight_bridge w K W s H₀)
    ((emb _ _ (chainX_eq W s H₀)).polynomial_supported _) (chainWeight_sup w K W s H₀)
  exact Q'.eqv_trans _ _ _ (Q'.eqv_symm h2) h1

theorem boxZ_pos {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (K W s H₀ : Nat)
    (hK : headCutoff w ≤ K) : (0 : Q') < boxZ w K W s H₀ :=
  Q'.pos_of_lt_of_le (partitionFloor_pos hw0 hw1 (chainFaces W s H₀))
    (Q'.le_trans' _ _ _
      (partition_floor hw0 hw1 (chainX W s H₀) (chainFaces W s H₀) (chainFaces_physical W s H₀) K hK)
      (Q'.ge_of_eqv (boxZ_eq w K W s H₀)))

/-- **Box chain scalar** at padding = cutoff index `s`: the normalised box Gibbs expectation. -/
def boxScalar {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (W H₀ s : Nat)
    (e f : WindowExpression W) : Q' :=
  boxNum w (headCutoff w + s) W s H₀ e f *
    Q'.recipPos (boxZ w (headCutoff w + s) W s H₀)
      (boxZ_pos hw0 hw1 (headCutoff w + s) W s H₀ (Nat.le_add_right _ _))

/-! ### Numerator bridge -/

/-- **`boxNum ≈` repo numerator of the placed `mirror e · f`.** -/
theorem boxNum_eq (w : Q') (K W s H₀ : Nat) (e f : WindowExpression W) (he : Within H₀ e) :
    boxNum w K W s H₀ e f ≈
      numerator w (boundaryCompleteSlabLinks (chainX W s H₀)).length (chainX W s H₀)
        (chainFaces W s H₀) (placedPolynomial (chainX W s H₀) (chainA W s) (.mul (mirror H₀ e) f)) K := by
  let E := emb (chainX W s H₀) (chainH W s H₀) (chainX_eq W s H₀)
  let pe := placedPolynomial (chainX W s H₀) (chainA W s) e
  let pm := placedPolynomial (chainX W s H₀) (chainA W s) (mirror H₀ e)
  let pf := placedPolynomial (chainX W s H₀) (chainA W s) f
  let ht := polynomialProduct (faceHeatPolynomial w K (chainX W s H₀)) (chainFaces W s H₀)
  have hpre : QuaternionPrefixPolynomialEqv (NB (chainN W s H₀) (chainH W s H₀))
      (polyMul (polyMul (Theta (chainN W s H₀ * chainN W s H₀ * chainN W s H₀) (chainH W s H₀)
        (toBoxC W s H₀ e)) (toBoxC W s H₀ f)) (chainWeight w K W s H₀))
      (polyMul (polyMul (E.polynomial (reflectCorrectedSlabPolynomial (chainX W s H₀) pe))
        (toBoxC W s H₀ f)) (E.polynomial ht)) :=
    QuaternionPrefixPolynomialEqv.mul
      (QuaternionPrefixPolynomialEqv.mul (theta_toBoxC W s H₀ e)
        (QuaternionPrefixPolynomialEqv.refl _ _))
      (qppe_symm (weight_bridge w K W s H₀))
  have h2 := quaternionHaar_prefixPolynomialEqv _ hpre
    (supported_polyMul (supported_polyMul (Theta_supported _ _ _) (toBoxC_supported W s H₀ f))
      (chainWeight_sup w K W s H₀))
    (supported_polyMul (supported_polyMul (E.polynomial_supported _) (E.polynomial_supported _))
      (E.polynomial_supported _))
  have hco : RatPolyCoeffEqv
      (polyMul (polyMul (E.polynomial (reflectCorrectedSlabPolynomial (chainX W s H₀) pe))
        (toBoxC W s H₀ f)) (E.polynomial ht))
      (polyMul (polyMul (E.polynomial pm) (E.polynomial pf)) (E.polynomial ht)) :=
    RatPolyCoeffEqv.mul (RatPolyCoeffEqv.mul (reflect_toBoxC W s H₀ e he) (RatPolyCoeffEqv.refl _))
      (RatPolyCoeffEqv.refl _)
  have h3 := haar_of_coeff_eqv (NB (chainN W s H₀) (chainH W s H₀)) hco
  have h4 := E.haar (polyMul (polyMul pm pf) ht)
    (supported_polyMul (supported_polyMul (placed_supported _ _ _) (placed_supported _ _ _))
      (heatProduct_supported w K (chainX W s H₀) (chainFaces W s H₀)))
  rw [E.polynomial_mul, E.polynomial_mul] at h4
  exact Q'.eqv_trans _ _ _ h2 (Q'.eqv_trans _ _ _ h3 h4)

/-! ### Scalar bridge -/

/-- **`boxScalar ≈` repo `finiteValue`** on the ambient `X` (numerator and normaliser). -/
theorem boxScalar_eq_finite {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (W H₀ s : Nat)
    (e f : WindowExpression W) (he : Within H₀ e) :
    boxScalar hw0 hw1 W H₀ s e f ≈
      finiteValue w hw0 hw1 (chainX W s H₀) (chainFaces W s H₀) (chainFaces_physical W s H₀)
        (placedPolynomial (chainX W s H₀) (chainA W s) (.mul (mirror H₀ e) f)) s := by
  have hr : (Q'.recipPos (boxZ w (headCutoff w + s) W s H₀)
      (boxZ_pos hw0 hw1 (headCutoff w + s) W s H₀ (Nat.le_add_right _ _))) ≈
      reciprocalTerm w hw0 hw1 (chainX W s H₀) (chainFaces W s H₀) (chainFaces_physical W s H₀) s :=
    Q'.recipPos_eqv_congr _ (partitionSample w (chainX W s H₀) (chainFaces W s H₀) s) _
      (Q'.pos_of_lt_of_le (partitionFloor_pos hw0 hw1 (chainFaces W s H₀))
        (partitionSample_floor w hw0 hw1 (chainX W s H₀) (chainFaces W s H₀)
          (chainFaces_physical W s H₀) s))
      (boxZ_eq w (headCutoff w + s) W s H₀)
  exact Q'.eqv_trans _ _ _
    (Q'.mul_eqv_congr_right _ _ _ (boxNum_eq w (headCutoff w + s) W s H₀ e f he))
    (Q'.mul_eqv_congr_left _ _ _ hr)

/-- **The box chain scalar is the repo's original window scalar**, for every padding `s`:
`boxScalar s e f ≈ originalWindowScalar (2H₀) (mirror H₀ e · f) s s s`. -/
theorem boxScalar_eq {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (W H₀ s : Nat)
    (e f : WindowExpression W) (he : Within H₀ e)
    (hj : Within (2 * H₀) (WindowExpression.mul (mirror H₀ e) f)) :
    boxScalar hw0 hw1 W H₀ s e f ≈
      originalWindowScalar hw0 hw1 (2 * H₀) (.mul (mirror H₀ e) f) s s s := by
  have hpin := originalWindowScalar_pin hw0 hw1 (2 * H₀) (.mul (mirror H₀ e) f) hj s s s
  have hfin := windowRatio_originalFiniteValue hw0 hw1 (start := W + 1) (m := s) (L := 2 * H₀) (n := s)
    (extent := chainX W s H₀) (chain_width W s H₀) (chain_fit W s H₀) (.mul (mirror H₀ e) f) hj s
  exact Q'.eqv_trans _ _ _ (boxScalar_eq_finite hw0 hw1 W H₀ s e f he)
    (Q'.eqv_trans _ _ _ (Q'.eqv_symm hfin) (Q'.eqv_symm hpin))

/-- **Box positivity** of the diagonal chain scalar (window RP of the clipped chain weight). -/
theorem boxScalar_nonneg {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (W H₀ s : Nat)
    (e : WindowExpression W) (he : Within H₀ e) :
    (0 : Q') ≤ boxScalar hw0 hw1 W H₀ s e e :=
  Q'.mul_nonneg _ _
    (chain_rp hw0 hw1 (headCutoff w + s) W s H₀ (Nat.le_add_right _ _) _ (toBoxC_adm W s H₀ e he))
    (Q'.le_of_lt (Q'.recipPos_pos _ _))

end YMGap.RG.BoxChain

#check @YMGap.RG.BoxChain.boxScalar
#check @YMGap.RG.BoxChain.boxNum_eq
#check @YMGap.RG.BoxChain.boxScalar_eq
#check @YMGap.RG.BoxChain.boxScalar_nonneg
#print axioms YMGap.RG.BoxChain.boxZ_eq
#print axioms YMGap.RG.BoxChain.boxZ_pos
#print axioms YMGap.RG.BoxChain.boxScalar
#print axioms YMGap.RG.BoxChain.boxNum_eq
#print axioms YMGap.RG.BoxChain.boxScalar_eq_finite
#print axioms YMGap.RG.BoxChain.boxScalar_eq
#print axioms YMGap.RG.BoxChain.boxScalar_nonneg
