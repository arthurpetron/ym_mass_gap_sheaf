/-
**toBox (part 3) — integrand bridge and the cube instance of window RP.**

`plaq_bridge`: the embedded repo plaquette holonomy `correctedSlabPlaquettePolynomial`
is prefix-equivalent to the box-slab plaquette word `plaqWordS` of `convP face`
(orientation check: repo boundary `[(v,a)⁺,(v+a,b)⁺,(v+b,a)⁻,(v,b)⁻]` = box word
`false false true true`, temporal planes `p03/p13/p23` ↦ `.tm v a0/a1/a2`).
`prod_bridge`: the embedded repo heat product on any physical face list is
prefix-equivalent to the box `slabWilsonWeight` with heat-kernel character
coefficients.  `cube_window_rp`: the repo's selected-action site RP
(`selectedAction_nonnegative`) transported through `emb` gives the cube instance of
`WindowReflectionPositivity_OPEN` on the image of one-sided repo observables, including
all `toBox` window observables.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxToBox
import YMGap.Continuum.BF4ExactSlabFixedSpatialChainReflectionPositive

namespace YMGap.RG.ToBox

open YMGap.Constructive
open YMGap.RG.Box3
open YMGap.RG.Slab
open YMGap.RG.SlabForm
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.BF4GeometricHaarMehlerProjection
open YMGap.Continuum.BF4CompactActionCPOrder
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection
open YMGap.Continuum.BF4GeometricSpinNetworkMehler
open YMGap.Continuum.BF4ExactSlabSelectedFaceCanonicalWord
open YMGap.Continuum.SU2QuaternionHaarBlockEmbedding
open YMGap.Continuum.SU2QuaternionSpinTwoConditionalHaar (orientedCoordinateQuaternion)
open YMGap.Continuum.SU2QuaternionOrientedWordSelection (word)
open YMGap.Continuum.ClusterCount4DProgress (Dir4 Z4Link Z4Plaq Z4Plane addE dirsOf)
open YMGap.Continuum.Z4HalfTimeReflectionGeometry
open YMGap.Continuum.Z4HalfTimeReflectionFaceReindex
  (slabPlaquetteAt slabPhysicalFaceEdges slabPlaquetteAt_mem slabFaceReflectId)
open YMGap.Continuum.BF4ExactCorrectedSlabHaarNetwork
open YMGap.Continuum.BF4ExactSlabVacuumReflection
open YMGap.Continuum.BF4ExactSlabAllExtentObservableHaarForm (faceHeatPolynomial localFaceTerm)
open YMGap.Continuum.BF4ExactPhysicalCenteredVacuumHaarResummation (finitePolySum)
open YMGap.Continuum.BF4ExactSlabAllExtentWeightedFactorization (polynomialProduct)
open YMGap.Continuum.BF4ExactSlabSiteSelectedHeatAction
  (selectedAction_nonnegative selectedHeat selectedHeat_supported lowerFaceIds upperFaceIds)
open YMGap.Continuum.BF4ExactSlabSiteConditionalSquare (OneSided)
open YMGap.Continuum.BF4ExactSlabSiteHaarFactorization (blockCount)
open YMGap.Continuum.BF4ExactSlabRetainedHeatHeadComparison (headCutoff)
open YMGap.Continuum.SU2CharacterVacuumHaar (coeffAt)
open YMGap.Continuum.Z4FiniteBoxHeatKernelPacketState (heatKernelPacket)
open YMGap.Continuum.Z4HalfTimeReflectionAdjacentEvenCrossPlaneGeometry (adjacentEvenExtent)
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindow
  (WindowExpression placedPolynomial placed_supported Within)

local infix:50 " ≈ " => YMGap.Constructive.Q'.eqv

/-! ### Prefix-equivalence helpers -/

theorem qppe_symm {n : Nat} : ∀ {p q : RatPoly},
    QuaternionPrefixPolynomialEqv n p q → QuaternionPrefixPolynomialEqv n q p
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons ⟨Q'.eqv_symm h.coefficient, fun c hc => (h.exponent c hc).symm⟩
      (qppe_symm t)

theorem one_mul_q (n : Nat) (q : PolyQuaternion) :
    QuaternionPrefixPolyQuaternionEqv n (PolyQuaternion.mul PolyQuaternion.one q) q := by
  constructor
  · show QuaternionPrefixPolynomialEqv n (polyMul polyOne q.scalar ++ []) q.scalar
    rw [List.append_nil]
    exact YMGap.Continuum.SU2QuaternionHeadSubstitutionPrefix.prefix_one_mul n _
  · show QuaternionPrefixPolynomialEqv n (polyMul polyOne q.iPart ++ []) q.iPart
    rw [List.append_nil]
    exact YMGap.Continuum.SU2QuaternionHeadSubstitutionPrefix.prefix_one_mul n _
  · show QuaternionPrefixPolynomialEqv n (polyMul polyOne q.jPart ++ []) q.jPart
    rw [List.append_nil]
    exact YMGap.Continuum.SU2QuaternionHeadSubstitutionPrefix.prefix_one_mul n _
  · show QuaternionPrefixPolynomialEqv n (polyMul polyOne q.kPart ++ []) q.kPart
    rw [List.append_nil]
    exact YMGap.Continuum.SU2QuaternionHeadSubstitutionPrefix.prefix_one_mul n _

/-! ### Plaquette bridge (orientation check) -/

/-- Repo plaquette ↦ box-slab plaquette (`p0k` temporal ↦ `.tm v a_k`). -/
def convP : Z4Plaq → SPlaq
  | ((a, b, c, d), .p01) => .sp ⟨⟨a, b, c⟩, .xy⟩ d
  | ((a, b, c, d), .p02) => .sp ⟨⟨a, b, c⟩, .xz⟩ d
  | ((a, b, c, d), .p12) => .sp ⟨⟨a, b, c⟩, .yz⟩ d
  | ((a, b, c, d), .p03) => .tm ⟨a, b, c⟩ .a0 d
  | ((a, b, c, d), .p13) => .tm ⟨a, b, c⟩ .a1 d
  | ((a, b, c, d), .p23) => .tm ⟨a, b, c⟩ .a2 d

section Bridge
variable {X H : Nat} (hX : X = 2 * H)

theorem block_idxOf {l : Z4Link} (hl : l ∈ boundaryCompleteSlabLinks X) :
    (emb X H hX).block ((boundaryCompleteSlabLinks X).idxOf l) = pi X H l := by
  rw [emb_block (List.idxOf_lt_length_of_mem hl)]
  unfold correctedSlabLinkAt
  rw [getD_idxOf _ _ _ hl]

theorem oriented_bridge (entry : OrientedBF4Link)
    (hl : entry.link ∈ boundaryCompleteSlabLinks X) :
    QuaternionPrefixPolyQuaternionEqv (NB (X + 2) H)
      ((emb X H hX).quaternion (orientedCorrectedSlabLinkPolynomial X entry))
      (orientedCoordinateQuaternion (pi X H entry.link) entry.reverse) := by
  have hidx := List.idxOf_lt_length_of_mem hl
  unfold orientedCorrectedSlabLinkPolynomial orientedCoordinateQuaternion
  rw [correctedSlabLinkPolynomial_of_mem hl, ← block_idxOf hX hl]
  cases entry.reverse
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    exact (emb X H hX).quaternion_coordinate hidx
  · rw [if_pos rfl, if_pos rfl, (emb X H hX).quaternion_conj]
    exact ((emb X H hX).quaternion_coordinate hidx).conj

theorem quat_word (l1 l2 l3 l4 : Z4Link)
    (h : ∀ e, e ∈ [(⟨l1, false⟩ : OrientedBF4Link), ⟨l2, false⟩, ⟨l3, true⟩, ⟨l4, true⟩] →
      e.link ∈ boundaryCompleteSlabLinks X) :
    QuaternionPrefixPolyQuaternionEqv (NB (X + 2) H)
      ((emb X H hX).quaternion
        ([(⟨l1, false⟩ : OrientedBF4Link), ⟨l2, false⟩, ⟨l3, true⟩, ⟨l4, true⟩].foldl
          (fun total entry => PolyQuaternion.mul total (orientedCorrectedSlabLinkPolynomial X entry))
          PolyQuaternion.one))
      (word (pi X H l1) (pi X H l2) (pi X H l3) (pi X H l4) false false true true) := by
  show QuaternionPrefixPolyQuaternionEqv _ ((emb X H hX).quaternion
    (PolyQuaternion.mul (PolyQuaternion.mul (PolyQuaternion.mul (PolyQuaternion.mul
      PolyQuaternion.one (orientedCorrectedSlabLinkPolynomial X ⟨l1, false⟩))
      (orientedCorrectedSlabLinkPolynomial X ⟨l2, false⟩))
      (orientedCorrectedSlabLinkPolynomial X ⟨l3, true⟩))
      (orientedCorrectedSlabLinkPolynomial X ⟨l4, true⟩))) _
  rw [(emb X H hX).quaternion_mul, (emb X H hX).quaternion_mul, (emb X H hX).quaternion_mul,
    (emb X H hX).quaternion_mul]
  exact (((((emb X H hX).quaternion_one.mul (oriented_bridge hX ⟨l1, false⟩ (h _ m0))).trans
    (one_mul_q _ _)).mul (oriented_bridge hX ⟨l2, false⟩ (h _ m1))).mul
    (oriented_bridge hX ⟨l3, true⟩ (h _ m2))).mul (oriented_bridge hX ⟨l4, true⟩ (h _ m3))

/-- **Plaquette bridge / orientation check.** -/
theorem plaq_bridge {face : Z4Plaq} (hface : face ∈ boundaryCompleteSlabPlaquettes X) :
    QuaternionPrefixPolyQuaternionEqv (NB (X + 2) H)
      ((emb X H hX).quaternion (correctedSlabPlaquettePolynomial X face))
      (plaqWordS (X + 2) H (convP face)) := by
  have hm := fun e (he : e ∈ orientedPlaquetteBoundary face) =>
    orientedPlaquetteBoundary_link_mem_slab hface he
  obtain ⟨⟨a, b, c, d⟩, P⟩ := face
  cases P <;> exact quat_word hX _ _ _ _ hm

include hX in
theorem plaqWord_qsup {face : Z4Plaq} (hface : face ∈ boundaryCompleteSlabPlaquettes X) :
    QSup (NB (X + 2) H) (plaqWordS (X + 2) H (convP face)) := by
  have hm := fun e (he : e ∈ orientedPlaquetteBoundary face) =>
    pi_lt hX (orientedPlaquetteBoundary_link_mem_slab hface he)
  obtain ⟨⟨a, b, c, d⟩, P⟩ := face
  cases P <;> exact QSup.word (hm _ m0) (hm _ m1) (hm _ m2) (hm _ m3) _ _ _ _

/-! ### Heat-weight bridge -/

theorem fps_emb (f : Nat → RatPoly) : ∀ L : List Nat,
    (emb X H hX).polynomial (finitePolySum f L) =
      finitePolySum (fun s => (emb X H hX).polynomial (f s)) L
  | [] => rfl
  | h :: t => by
    show (emb X H hX).polynomial (polyAdd (f h) (finitePolySum f t)) =
      polyAdd ((emb X H hX).polynomial (f h)) (finitePolySum _ t)
    rw [(emb X H hX).polynomial_add, fps_emb f t]

end Bridge

theorem fps_prefix {n : Nat} (f g : Nat → RatPoly) : ∀ L : List Nat,
    (∀ s, s ∈ L → QuaternionPrefixPolynomialEqv n (f s) (g s)) →
    QuaternionPrefixPolynomialEqv n (finitePolySum f L) (finitePolySum g L)
  | [], _ => .nil
  | s :: L, h => QuaternionPrefixPolynomialEqv.append (h s List.mem_cons_self)
      (fps_prefix f g L fun x hx => h x (List.mem_cons_of_mem s hx))

theorem fps_charSum (c : Nat → Q') (x : RatPoly) : ∀ (n a : Nat),
    finitePolySum (fun s => polySmul (c s) (characterPolynomial x s)) (List.range' a n) =
      charSum a ((List.range' a n).map c) x
  | 0, _ => rfl
  | n + 1, a => by
    show polyAdd (polySmul (c a) (characterPolynomial x a))
        (finitePolySum (fun s => polySmul (c s) (characterPolynomial x s)) (List.range' (a + 1) n)) =
      polyAdd (polySmul (c a) (characterPolynomial x a)) (charSum (a + 1) ((List.range' (a + 1) n).map c) x)
    rw [fps_charSum c x n (a + 1)]

/-- Heat-kernel character coefficients `c_s`, `s = 0..K`. -/
def heatCs (w : Q') (K : Nat) : List Q' := (List.range (K + 1)).map (coeffAt (heatKernelPacket K w))

/-- Repo face id ↦ box-slab plaquette. -/
def cubePlaq (X id : Nat) : SPlaq := convP (slabPlaquetteAt X id)

section Heat
variable {X H : Nat} (hX : X = 2 * H)

/-- **Face heat bridge.** -/
theorem face_bridge (w : Q') (K : Nat) {id : Nat} (hid : id ∈ slabPhysicalFaceEdges X) :
    QuaternionPrefixPolynomialEqv (NB (X + 2) H)
      ((emb X H hX).polynomial (faceHeatPolynomial w K X id))
      (plaqWeightS (X + 2) H (heatCs w K) (cubePlaq X id)) := by
  have hq := plaq_bridge hX (slabPlaquetteAt_mem hid)
  show QuaternionPrefixPolynomialEqv _
    ((emb X H hX).polynomial (finitePolySum (localFaceTerm w K X id) (List.range (K + 1)))) _
  rw [fps_emb hX]
  refine QuaternionPrefixPolynomialEqv.trans (fps_prefix _ (fun s => polySmul
    (coeffAt (heatKernelPacket K w) s) (characterPolynomial (plaqWordS (X + 2) H (cubePlaq X id)).scalar s))
    _ (fun s _ => ?_)) ?_
  · show QuaternionPrefixPolynomialEqv _ ((emb X H hX).polynomial (polySmul _
      (characterPolynomial (correctedSlabPlaquettePolynomial X (slabPlaquetteAt X id)).scalar s))) _
    rw [(emb X H hX).polynomial_smul]
    exact QuaternionPrefixPolynomialEqv.smul _ ((emb X H hX).character_of_quaternion hq s)
  · show QuaternionPrefixPolynomialEqv _ _
      (charSum 0 ((List.range (K + 1)).map (coeffAt (heatKernelPacket K w)))
        (plaqWordS (X + 2) H (cubePlaq X id)).scalar)
    rw [List.range_eq_range', fps_charSum]
    exact QuaternionPrefixPolynomialEqv.refl _ _

/-- **Heat product bridge**: embedded repo heat product ~ box `slabWilsonWeight`. -/
theorem prod_bridge (w : Q') (K : Nat) : ∀ ids : List Nat,
    (∀ id, id ∈ ids → id ∈ slabPhysicalFaceEdges X) →
    QuaternionPrefixPolynomialEqv (NB (X + 2) H)
      ((emb X H hX).polynomial (polynomialProduct (faceHeatPolynomial w K X) ids))
      (slabWilsonWeight (X + 2) H (heatCs w K) (ids.map (cubePlaq X)))
  | [], _ => (emb X H hX).polynomial_one_prefix
  | id :: ids, h => by
    show QuaternionPrefixPolynomialEqv _ ((emb X H hX).polynomial
      (polyMul (faceHeatPolynomial w K X id) (polynomialProduct (faceHeatPolynomial w K X) ids)))
      (polyMul (plaqWeightS (X + 2) H (heatCs w K) (cubePlaq X id))
        (slabWilsonWeight (X + 2) H (heatCs w K) (ids.map (cubePlaq X))))
    rw [(emb X H hX).polynomial_mul]
    exact (face_bridge hX w K (h id List.mem_cons_self)).mul
      (prod_bridge w K ids fun x hx => h x (List.mem_cons_of_mem id hx))

include hX in
theorem cubeWeight_sup (w : Q') (K : Nat) (ids : List Nat)
    (hids : ∀ id, id ∈ ids → id ∈ slabPhysicalFaceEdges X) :
    SupportedQuaternionBlocks (NB (X + 2) H)
      (slabWilsonWeight (X + 2) H (heatCs w K) (ids.map (cubePlaq X))) :=
  slabWeight_sup _ _ fun q hq => by
    obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hq
    exact charSum_sup (plaqWord_qsup hX (slabPlaquetteAt_mem (hids id hid))).s 0 _

end Heat

/-! ### Cube instance of window reflection positivity -/

/-- Admissible cube observables: embeddings of one-sided supported repo polynomials. -/
def CubeAdm (radius H : Nat) (hX : adjacentEvenExtent radius = 2 * H) (F : RatPoly) : Prop :=
  ∃ p, OneSided radius p ∧ SupportedQuaternionBlocks (blockCount radius) p ∧
    F = (emb (adjacentEvenExtent radius) H hX).polynomial p

/-- **Cube window reflection positivity** (heat-kernel character weights, any physical
selected face list whose lower part reflects onto its upper part). -/
theorem cube_window_rp {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q'))
    (K radius H : Nat) (hX : adjacentEvenExtent radius = 2 * H) (hK : headCutoff w ≤ K)
    (ids : List Nat)
    (hids : ∀ id, id ∈ ids → id ∈ slabPhysicalFaceEdges (adjacentEvenExtent radius))
    (hreflection : ((lowerFaceIds radius ids).map
      (slabFaceReflectId (adjacentEvenExtent radius))).Perm (upperFaceIds radius ids)) :
    WindowReflectionPositivity_OPEN
      ((adjacentEvenExtent radius + 2) * (adjacentEvenExtent radius + 2) *
        (adjacentEvenExtent radius + 2)) H
      (slabWilsonWeight (adjacentEvenExtent radius + 2) H (heatCs w K)
        (ids.map (cubePlaq (adjacentEvenExtent radius))))
      (CubeAdm radius H hX) := by
  intro F hF
  obtain ⟨p, hp, hs, rfl⟩ := hF
  have hrep := selectedAction_nonnegative hw0 hw1 K radius hK ids hids hreflection p hp hs
  have hsupI : SupportedQuaternionBlocks (boundaryCompleteSlabLinks (adjacentEvenExtent radius)).length
      (polyMul (polyMul (reflectCorrectedSlabPolynomial (adjacentEvenExtent radius) p) p)
        (selectedHeat w K radius ids)) :=
    supported_polyMul (supported_polyMul (reflectCorrectedSlabPolynomial_support _ p) hs)
      (selectedHeat_supported w K radius ids)
  have h1 := (emb _ H hX).haar _ hsupI
  rw [(emb _ H hX).polynomial_mul, (emb _ H hX).polynomial_mul] at h1
  have hpre := QuaternionPrefixPolynomialEqv.mul
    (QuaternionPrefixPolynomialEqv.mul (theta_emb hX p hs)
      (QuaternionPrefixPolynomialEqv.refl _ ((emb _ H hX).polynomial p)))
    (qppe_symm (prod_bridge hX w K ids hids))
  have h2 := quaternionHaar_prefixPolynomialEqv _ hpre
    (supported_polyMul (supported_polyMul (Theta_supported _ _ _)
      ((emb _ H hX).polynomial_supported p)) (cubeWeight_sup hX w K ids hids))
    (supported_polyMul (supported_polyMul ((emb _ H hX).polynomial_supported _)
      ((emb _ H hX).polynomial_supported _)) ((emb _ H hX).polynomial_supported _))
  exact Q'.le_trans' _ _ _ hrep
    (Q'.le_of_eqv (Q'.eqv_trans _ _ _ (Q'.eqv_symm h1) (Q'.eqv_symm h2)))

/-- `toBox` window observables are cube-admissible. -/
theorem toBox_admissible {radius H A h width : Nat} (hX : adjacentEvenExtent radius = 2 * H)
    (hw : width ≤ adjacentEvenExtent radius) (hcenter : A + h = radius + 1)
    (e : WindowExpression width) (he : Within h e) :
    CubeAdm radius H hX (toBox _ H hX A e) :=
  ⟨_, YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindowReflection.placed_oneSided hw hcenter e he,
    placed_supported _ A e, rfl⟩

/-- **Chain corollary**: the repo's fixed spatial chain (start + depth = radius + 1). -/
theorem cube_window_rp_chain {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q'))
    (K radius H width start depth : Nat) (hX : adjacentEvenExtent radius = 2 * H)
    (hK : headCutoff w ≤ K) (hcenter : start + depth = radius + 1) :
    WindowReflectionPositivity_OPEN
      ((adjacentEvenExtent radius + 2) * (adjacentEvenExtent radius + 2) *
        (adjacentEvenExtent radius + 2)) H
      (slabWilsonWeight (adjacentEvenExtent radius + 2) H (heatCs w K)
        ((YMGap.Continuum.BF4ExactSlabFixedSpatialChainReflection.selectedIds radius width start depth).map
          (cubePlaq (adjacentEvenExtent radius))))
      (CubeAdm radius H hX) :=
  cube_window_rp hw0 hw1 K radius H hX hK _
    (fun _ hi => YMGap.Continuum.BF4ExactSlabFixedSpatialChainGeometry.chainIds_physical hi)
    (YMGap.Continuum.BF4ExactSlabFixedSpatialChainReflection.selectedLower_reflection_perm hcenter)

/-- **toBox window RP on the cube**: `0 ≤ ⟨toBox e, toBox e⟩_W`. -/
theorem cube_window_rp_toBox {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q'))
    (K radius H A h width : Nat) (hX : adjacentEvenExtent radius = 2 * H)
    (hK : headCutoff w ≤ K) (ids : List Nat)
    (hids : ∀ id, id ∈ ids → id ∈ slabPhysicalFaceEdges (adjacentEvenExtent radius))
    (hreflection : ((lowerFaceIds radius ids).map
      (slabFaceReflectId (adjacentEvenExtent radius))).Perm (upperFaceIds radius ids))
    (hw : width ≤ adjacentEvenExtent radius) (hcenter : A + h = radius + 1)
    (e : WindowExpression width) (he : Within h e) :
    (0 : Q') ≤ windowForm ((adjacentEvenExtent radius + 2) * (adjacentEvenExtent radius + 2) *
        (adjacentEvenExtent radius + 2)) H
      (slabWilsonWeight (adjacentEvenExtent radius + 2) H (heatCs w K)
        (ids.map (cubePlaq (adjacentEvenExtent radius))))
      (toBox _ H hX A e) (toBox _ H hX A e) :=
  cube_window_rp hw0 hw1 K radius H hX hK ids hids hreflection _ (toBox_admissible hX hw hcenter e he)

end YMGap.RG.ToBox

#check @YMGap.RG.ToBox.plaq_bridge
#check @YMGap.RG.ToBox.face_bridge
#check @YMGap.RG.ToBox.prod_bridge
#check @YMGap.RG.ToBox.cube_window_rp
#check @YMGap.RG.ToBox.toBox_admissible
#check @YMGap.RG.ToBox.cube_window_rp_chain
#check @YMGap.RG.ToBox.cube_window_rp_toBox
#print axioms YMGap.RG.ToBox.qppe_symm
#print axioms YMGap.RG.ToBox.one_mul_q
#print axioms YMGap.RG.ToBox.block_idxOf
#print axioms YMGap.RG.ToBox.oriented_bridge
#print axioms YMGap.RG.ToBox.quat_word
#print axioms YMGap.RG.ToBox.plaq_bridge
#print axioms YMGap.RG.ToBox.plaqWord_qsup
#print axioms YMGap.RG.ToBox.fps_emb
#print axioms YMGap.RG.ToBox.fps_prefix
#print axioms YMGap.RG.ToBox.fps_charSum
#print axioms YMGap.RG.ToBox.face_bridge
#print axioms YMGap.RG.ToBox.prod_bridge
#print axioms YMGap.RG.ToBox.cubeWeight_sup
#print axioms YMGap.RG.ToBox.cube_window_rp
#print axioms YMGap.RG.ToBox.toBox_admissible
#print axioms YMGap.RG.ToBox.cube_window_rp_chain
#print axioms YMGap.RG.ToBox.cube_window_rp_toBox
