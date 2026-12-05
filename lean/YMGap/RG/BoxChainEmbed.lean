/-
**G4a — the repo's fixed-spatial chain inside the padded cube box slab.**

**TARGET (read first).**  The box Gibbs weight used for G4 is the heat-kernel Wilson weight on
EXACTLY the repo's CLIPPED chain face set `chainIds X W start T`
(`BF4ExactSlabFixedSpatialChainGeometry.chainIds`): plaquettes whose spatial base coordinates are
all `< W` and whose time label lies in the chain interval.  This omits the faces lying in the far
spatial boundary planes `x = W`, `y = W`, `z = W` of the cube `(W,W,W)`.  `TS779` /
`intrinsicForm` are defined through `chainIds`, so this clipped weight is the target; **the full-box
Wilson weight of the cube is NOT the target** and nothing here is claimed for it.

**Padding (fixed maximal extent per padding `s`).**  For spatial width `W`, window chart `H₀` and
padding `s` the repo ambient is the even slab `X = adjacentEvenExtent r`, `r = W + s + H₀`, so
`X = 2H`, `H = r + 1`.  The chain starts at time `W + 1`, has length `s + (2H₀ + s)` and is centred
at `H` (`chain_center`); the window chart is placed at `A = W + 1 + s`.  The repo slab embeds into
the box slab `[0,X+1]³ × [0,2H]` by the slice-e embedding `ToBox.emb` (no new embedding), and the
repo's own window value is independent of the ambient (`windowRatio_originalFiniteValue` holds for
every `extent ≥ W`, `start + T ≤ extent`), so no Haar normaliser has to be matched across extents.

* `chainFaces` (= repo `chainIds`, = `selectedIds r W (W+1) (s+H₀)`), `chainU`, `chainWeight`.
* `toBoxC` (window observable in the padded box), `theta_toBoxC` (Θ ∘ toBoxC ~ emb ∘ repo
  reflection, prefix level), `reflect_toBoxC` (repo reflection of the placed observable =
  placed mirror, coefficient level), `weight_bridge` (embedded repo heat product ~ `chainWeight`).
* `chain_rp`, `toBoxC_adm`: window reflection positivity of `chainWeight` on cube-admissible
  observables, and admissibility of `toBoxC` observables.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true (heat-kernel character weights; no
gauge-group-specific input beyond the repo's SU(2) carrier).
-/
import YMGap.RG.BoxToBoxBridge
import YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindowTimeLimit
import YMGap.Continuum.BF4ExactSlabFaceLinkLocality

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
open YMGap.Continuum.SU2QuaternionHaarBlockEmbedding
open YMGap.Continuum.SU2QuaternionRatPolyDifferential (RatPolyCoeffEqv)
open YMGap.Continuum.Z4HalfTimeReflectionGeometry
open YMGap.Continuum.Z4HalfTimeReflectionFaceReindex (slabPhysicalFaceEdges)
open YMGap.Continuum.BF4ExactSlabVacuumReflection
open YMGap.Continuum.BF4ExactSlabAllExtentObservableHaarForm (faceHeatPolynomial)
open YMGap.Continuum.BF4ExactSlabAllExtentWeightedFactorization (polynomialProduct)
open YMGap.Continuum.BF4ExactSlabRetainedHeatHeadComparison (headCutoff)
open YMGap.Continuum.Z4HalfTimeReflectionAdjacentEvenCrossPlaneGeometry (adjacentEvenExtent)
open YMGap.Continuum.BF4ExactSlabFixedSpatialChainGeometry (chainIds chainIds_physical)
open YMGap.Continuum.BF4ExactSlabFixedSpatialChainReflection (selectedIds)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindow
  (WindowExpression placedPolynomial placed_supported mirror Within)

/-! ### Padded geometry -/

/-- Ambient radius: `r = W + s + H₀`. -/
abbrev chainR (W s H₀ : Nat) : Nat := W + s + H₀
/-- Ambient even extent `X = adjacentEvenExtent r`. -/
abbrev chainX (W s H₀ : Nat) : Nat := adjacentEvenExtent (chainR W s H₀)
/-- Box half-height `H = r + 1` (reflection plane). -/
abbrev chainH (W s H₀ : Nat) : Nat := chainR W s H₀ + 1
/-- Box sites per spatial side `N = X + 2`. -/
abbrev chainN (W s H₀ : Nat) : Nat := chainX W s H₀ + 2
/-- Window placement `A = W + 1 + s`. -/
abbrev chainA (W s : Nat) : Nat := W + 1 + s
/-- Chain length `s + (2H₀ + s)` (padding, window, padding). -/
abbrev chainLen (s H₀ : Nat) : Nat := s + (2 * H₀ + s)

theorem chainX_eq (W s H₀ : Nat) : chainX W s H₀ = 2 * chainH W s H₀ := by
  show centralExtent (chainR W s H₀) + 1 = _
  unfold centralExtent
  simp only [chainH, chainR]
  simp only [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem chain_center (W s H₀ : Nat) : chainA W s + H₀ = chainR W s H₀ + 1 := by
  simp only [chainA, chainR]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem chain_width (W s H₀ : Nat) : W ≤ chainX W s H₀ := by
  rw [chainX_eq]; simp only [chainH, chainR]; exact Nat.le.intro (k := s + H₀ + 1 + (W + s + H₀ + 1)) (by simp only [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])

theorem chain_fit (W s H₀ : Nat) : (W + 1) + chainLen s H₀ ≤ chainX W s H₀ := by
  rw [chainX_eq]; simp only [chainH, chainR, chainLen]; exact Nat.le.intro (k := W + 1) (by simp only [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])

/-! ### The clipped chain face set (exactly the repo's `chainIds`) -/

/-- **The clipped chain faces**: literally the repo's `chainIds X W (W+1) (s+(2H₀+s))`. -/
def chainFaces (W s H₀ : Nat) : List Nat := chainIds (chainX W s H₀) W (W + 1) (chainLen s H₀)

theorem chainFaces_physical (W s H₀ : Nat) :
    ∀ id, id ∈ chainFaces W s H₀ → id ∈ slabPhysicalFaceEdges (chainX W s H₀) :=
  fun _ hi => chainIds_physical hi

/-- The chain is the repo's centred `selectedIds` (start + depth = r + 1). -/
theorem chainFaces_selected (W s H₀ : Nat) :
    chainFaces W s H₀ = selectedIds (chainR W s H₀) W (W + 1) (s + H₀) := by
  unfold chainFaces selectedIds
  rw [show chainLen s H₀ = 2 * (s + H₀) by simp only [chainLen]; simp only [Nat.two_mul, Nat.add_comm, Nat.add_left_comm]]

/-- Box-slab plaquettes of the chain. -/
def chainU (W s H₀ : Nat) : List SPlaq := (chainFaces W s H₀).map (cubePlaq (chainX W s H₀))

/-- **Box Gibbs weight** of the clipped chain (heat-kernel character coefficients at cutoff `K`). -/
def chainWeight (w : Q') (K W s H₀ : Nat) : RatPoly :=
  slabWilsonWeight (chainN W s H₀) (chainH W s H₀) (heatCs w K) (chainU W s H₀)

theorem chainWeight_sup (w : Q') (K W s H₀ : Nat) :
    SupportedQuaternionBlocks (NB (chainN W s H₀) (chainH W s H₀)) (chainWeight w K W s H₀) :=
  cubeWeight_sup (chainX_eq W s H₀) w K _ (chainFaces_physical W s H₀)

/-! ### Window observables in the padded box -/

/-- **`toBoxC`**: a repo window expression placed at `A = W + 1 + s`, embedded in the padded box. -/
def toBoxC (W s H₀ : Nat) (e : WindowExpression W) : RatPoly :=
  toBox (chainX W s H₀) (chainH W s H₀) (chainX_eq W s H₀) (chainA W s) e

theorem toBoxC_supported (W s H₀ : Nat) (e : WindowExpression W) :
    SupportedQuaternionBlocks (NB (chainN W s H₀) (chainH W s H₀)) (toBoxC W s H₀ e) :=
  toBox_supported _ _ _

/-- **Θ ∘ toBoxC ~ emb ∘ (repo reflection)** (prefix level). -/
theorem theta_toBoxC (W s H₀ : Nat) (e : WindowExpression W) :
    QuaternionPrefixPolynomialEqv (NB (chainN W s H₀) (chainH W s H₀))
      (Theta (chainN W s H₀ * chainN W s H₀ * chainN W s H₀) (chainH W s H₀) (toBoxC W s H₀ e))
      ((emb (chainX W s H₀) (chainH W s H₀) (chainX_eq W s H₀)).polynomial
        (reflectCorrectedSlabPolynomial (chainX W s H₀)
          (placedPolynomial (chainX W s H₀) (chainA W s) e))) :=
  theta_emb (chainX_eq W s H₀) _ (placed_supported _ _ e)

/-- **Repo reflection of the placed window = placed mirror** (coefficient level, embedded). -/
theorem reflect_toBoxC (W s H₀ : Nat) (e : WindowExpression W) (he : Within H₀ e) :
    RatPolyCoeffEqv
      ((emb (chainX W s H₀) (chainH W s H₀) (chainX_eq W s H₀)).polynomial
        (reflectCorrectedSlabPolynomial (chainX W s H₀)
          (placedPolynomial (chainX W s H₀) (chainA W s) e)))
      (toBoxC W s H₀ (mirror H₀ e)) :=
  padded_embed (emb _ _ (chainX_eq W s H₀))
    (YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindowReflection.placed_reflection
      (chain_width W s H₀) (chain_center W s H₀) e he)
    (reflectCorrectedSlabPolynomial_support _ _) (placed_supported _ _ _)

/-- **Weight bridge**: embedded repo heat product on the chain ~ `chainWeight`. -/
theorem weight_bridge (w : Q') (K W s H₀ : Nat) :
    QuaternionPrefixPolynomialEqv (NB (chainN W s H₀) (chainH W s H₀))
      ((emb (chainX W s H₀) (chainH W s H₀) (chainX_eq W s H₀)).polynomial
        (polynomialProduct (faceHeatPolynomial w K (chainX W s H₀)) (chainFaces W s H₀)))
      (chainWeight w K W s H₀) :=
  prod_bridge (chainX_eq W s H₀) w K _ (chainFaces_physical W s H₀)

/-! ### Reflection positivity input -/

/-- **Window RP of the clipped chain weight** on cube-admissible observables. -/
theorem chain_rp {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (K W s H₀ : Nat)
    (hK : headCutoff w ≤ K) :
    WindowReflectionPositivity_OPEN (chainN W s H₀ * chainN W s H₀ * chainN W s H₀) (chainH W s H₀)
      (chainWeight w K W s H₀) (CubeAdm (chainR W s H₀) (chainH W s H₀) (chainX_eq W s H₀)) := by
  unfold chainWeight chainU
  rw [chainFaces_selected]
  exact cube_window_rp_chain hw0 hw1 K (chainR W s H₀) (chainH W s H₀) W (W + 1) (s + H₀)
    (chainX_eq W s H₀) hK (by simp only [chainR]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])

theorem toBoxC_adm (W s H₀ : Nat) (e : WindowExpression W) (he : Within H₀ e) :
    CubeAdm (chainR W s H₀) (chainH W s H₀) (chainX_eq W s H₀) (toBoxC W s H₀ e) :=
  toBox_admissible (chainX_eq W s H₀) (chain_width W s H₀) (chain_center W s H₀) e he

end YMGap.RG.BoxChain

#check @YMGap.RG.BoxChain.chainFaces
#check @YMGap.RG.BoxChain.chainWeight
#check @YMGap.RG.BoxChain.theta_toBoxC
#check @YMGap.RG.BoxChain.reflect_toBoxC
#check @YMGap.RG.BoxChain.weight_bridge
#check @YMGap.RG.BoxChain.chain_rp
#print axioms YMGap.RG.BoxChain.chainX_eq
#print axioms YMGap.RG.BoxChain.chain_fit
#print axioms YMGap.RG.BoxChain.chainFaces_selected
#print axioms YMGap.RG.BoxChain.chainWeight_sup
#print axioms YMGap.RG.BoxChain.toBoxC_supported
#print axioms YMGap.RG.BoxChain.theta_toBoxC
#print axioms YMGap.RG.BoxChain.reflect_toBoxC
#print axioms YMGap.RG.BoxChain.weight_bridge
#print axioms YMGap.RG.BoxChain.chain_rp
#print axioms YMGap.RG.BoxChain.toBoxC_adm
