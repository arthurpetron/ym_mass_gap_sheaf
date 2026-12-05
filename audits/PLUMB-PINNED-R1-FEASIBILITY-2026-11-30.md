# R1 feasibility (2026-11-30): what it takes to make `PinnedLadderModel.step` / `bridge` substantive

Report only; nothing here is compiled except where marked. Repo state: origin/main 51e180a7 (= 0d5242ca for `lean/`).
Math: `audits/PINNED-HALF-2026-11-30.md` §1, §4, §5. Draft Lean below is NOT compiled.

## 0. Verdict
- `bridge` can become a theorem **only via a comparison theorem** that identifies a box-generic form, instantiated at
  the cube (W,W,W), with the existing `intrinsicForm`/`completedInner`. That comparison is the main cost. It can be
  stated as one narrower OPEN Prop (`CubeComparison_OPEN`, U(1)-true).
- `step` splits into four pieces. Three are provable with existing quaternion-Haar machinery: plaquette partition
  across Σ, conditional independence of the halves, and the total-covariance identity, all in unnormalized/replica
  form. One is a narrower OPEN: the uniform decay of the conditional two-half product (`HalfProductDecay_OPEN`,
  U(1)-true, finite-dimensional linear algebra).
- Blockers:
  - (B1) The cubic-slab carrier cannot be made anisotropic without touching existing proofs; a new box-generic
    layer is needed (§2).
  - (B2) There is no map between completions of different widths (`BF4WilsonAllNomeWidthInclusionObstruction`). So
    sub-box rates must stay per-box numbers, never maps.
  - (B3) Normalized conditional expectations need division by a positive marginal, which needs `f ≥ fmin`. In
    projection form they need a located subspace, which is not available. Use the unnormalized replica form instead.
  - (B4) Trajectory-uniform sup over ζ ∈ SU(2) needs real (CReal) quaternions, or rational density plus continuity.

## 1. Reusable repo pieces (exact names / files, all under `lean/YMGap/Continuum/` unless noted)
- Geometry:
  - `ClusterCount4DProgress` (`Z4Link`, `Z4Plaq`, `Z4Vertex`, `edgesOf`, `dirsOf`, `addE`).
  - `Z4FiniteBoxExhaustion` (`boxVertices`, `boxPlaquettes`, `boxLinks`, `mem_boxVertices`; cubic `n` only).
  - `Z4HalfTimeReflectionGeometry` (`boundaryCompleteSlabPlaquettes`, `boundaryCompleteSlabLinks`,
    `plaquetteTimeAdmissible`, `boundaryCompleteSlabLinks_nodup`).
  - `BF4ExactSlabFixedSpatialTwoLayerBoundary` (`SliceLink width time link`, `BoundaryLink`; the cube bound is
    hard-coded as `link.1.1 ≤ width ∧ link.1.2.1 ≤ width ∧ link.1.2.2.1 ≤ width`).
  - `BF4ExactSlabFixedSpatialBoundaryCarrier` (`baseLinks`, `baseLinks_mem_iff`, `boundaryLinks`).
  - `BF4ExactSlabFixedSpatialFacePlacement` (`spatialFaces`, `spatialFaces_mem_iff`).
  - `BF4ExactSlabFixedSpatialFringeFaceGeometry` (`FullyActive`, `StrictSliceLink`).
- Carrier/form:
  - `BF4ExactSlabFixedSpatialWilsonProbe.SourceLoop` (loops with `physical : e.link ∈ baseLinks width`).
  - `BF4ExactSlabFixedSpatialWilsonWindow` (`WindowExpression`, `Within`, `sourcePolynomial`, `placedPolynomial`,
    `mirror`).
  - `BF4ExactSlabFixedSpatialWilsonIntrinsicForm` (`IntrinsicExpression`, `chart`, `unit`).
  - `BF4ExactSlabFixedSpatialWilsonWindowJointCauchy.originalJointCauchy`.
  - `BF4WilsonAllNomeReflectedForm` (`intrinsicForm`, `commonForm`, `intrinsicForm_chart`).
  - `BF4WilsonAllNomeCompletedInner` (`Completion`, `embed`, `completedInner`, `unitState`, `completedInner_embed`,
    `_symm`, `_nonnegative`, `_cauchySchwarz`).
  - `BF4WilsonAllNomeCompletedTime` (`completedTime`, `VacuumComplement`, `vacuumComplementTime`).
  - `BF4WilsonAllNomeRGStepComposition.WilsonVacuumSqTwoStepFactor`.
  - `RG/WidthLadder.TS779`.
  - Bilinearity of the all-nome form: `BF4WilsonAllNomeBilinearTime`. The fixed-stage analogues are
    `BF4ExactSlabFixedSpatialCompletedBilinear` (`completedInner_add_left/right`, `completedInner_smul_left`).
- Haar / factorization / conditioning, at the polynomial level, no normalization:
  - `SU2QuaternionPolynomialHaarCarrier`.
  - `SU2QuaternionBlockLocality` (syntactic block locality).
  - `SU2QuaternionHaarBlockCompression` / `SU2QuaternionHaarBlockEmbedding` (restrict to a sub-carrier with the same
    Haar integral).
  - `SU2QuaternionDisjointBlockHaarFactorization` (Fubini for disjoint blocks).
  - `SU2QuaternionProductHeatInactiveProjection` (heat factors of links outside the active set integrate out).
  - `BF4ExactSlabFixedSpatialCubeTransfer` (the 12-link cube as an exact restriction of the original transfer at width
    2; this is the template for half-box restriction).
  - `BF4ExactSlabAllExtentWeightedFactorization` (lower/fixed/upper partition of the heat weight).
  - `SU2QuaternionFamilyCovarianceReplica` (signed conditional covariance with shared exterior variables, as
    polynomials in the exterior).
  - `SU2QuaternionConditionalReplicaMarginal`.
  - `SU2QuaternionHaarMarkovContraction`.
  - `BF4PhysicalBoundaryCutoffOneCanonicalConditionedMarkovBridge` (a normalized conditional kernel at cutoff 1, i.e.
    division by a row marginal, done for one finite case).
- Already on `plumb-pinned`:
  - `RG/W1CertLadder` (`Width0VacuumNull_OPEN`, `W1SpectralModel_OPEN`, `TS779_one_of_W1Model`).
  - `RG/PinnedHalfR1` (the abstract min-induction).
  - `RG/CentreFlipChebyshev` (CF).

## 2. Blocker B1: anisotropic boxes
- Re-parameterizing `SliceLink` from `width` to a box `(a,b,c)` is invasive.
  - Inside the WidthLadder closure, 21 files mention `SliceLink`/`BoundaryLink` and 92 mention `baseLinks`; the whole
    repo has 51 files using `SliceLink`/`BoundaryLink`.
  - `BF4ExactSlabSpatialAxisSwapGeometry`, `BF4ExactSlabSpatialHeadSwapGeometry` and
    `BF4ExactSlabSpatialSignReflectionObstruction` use the cube's symmetry and would break.
  - That violates "additive / no change to existing proofs".
- A parallel copy of the ~180 width-dependent modules in the `completedTime` closure is not realistic (tens of
  thousands of lines).
- A support predicate inside the width-W carrier, with outside links integrated out (CubeTransfer pattern), is not
  enough on its own. It restricts observables, but the action still contains every plaquette of the W-cube, so it
  gives a box inside a random environment, not the box's own Gibbs measure.
- **Recommendation:** a new box-generic finite-volume layer over an explicit link list and plaquette list
  (`GibbsData`). It reuses the quaternion polynomial Haar carrier and heat-kernel factors. The cube slab becomes one
  instance, and `bridge` is one comparison theorem against `intrinsicForm`.

## 3. Pieces, estimates, provable vs OPEN

| # | piece | new defs | est. lines | status | U(1) |
|---|---|---|---|---|---|
| G1 | `Box3 := {a b c : Nat}`, `cube W`, box links/plaquettes, face Σ_i(n), halves, valid binary gluing tree of (W,W,W) with box labels | `Box3`, `boxLinks3`, `boxPlaqs3`, `face`, `split`, `GTree`, `ValidTree` | 250–400 | provable (finite geometry; omega/decide) | true |
| G2 | plaquette partition across Σ: `plaqs(B) ~ plaqs(B₁∖Σ) ++ plaqs(B₂∖Σ) ++ plaqs(Σ)` (List.Perm), hence Gibbs weight = product (RatPoly product over a Perm) | `gibbsWeight` | 200–350 | provable | true |
| G3 | box-generic form `boxForm B` (windowed Haar pairing of loop polynomials supported on `B`, with B's own action), positivity, Cauchy–Schwarz, completion, time step | `GibbsData`, `boxForm`, `BoxCompletion`, `boxTime` | 1500–3000 | provable but large (mirror of the WilsonWindow → JointCauchy → ReflectedForm → CompletedInner chain) | true |
| G4 | **comparison** `boxForm (cube W) = intrinsicForm` (so `bridge` becomes a theorem) | — | 800–2000, risky | narrower OPEN first: `CubeComparison_OPEN` | true |
| G5 | pinned operator `T₁(ζ)`: substitute fixed quaternions on Σ-links (an evaluation homomorphism on `RatPoly`); static version for rational ζ, trajectory version for `ζ : Nat → Σ → RatQuat` | `pinEval`, `pinnedForm B P ζ`, `pinnedTime` | 300–600 | defs provable; spectral content OPEN | true |
| G6 | conditional independence of the halves given ζ (unnormalized): `∫ F₁F₂ W₁W₂ dU_{¬Σ} = (∫F₁W₁)(∫F₂W₂)` | — | 300–500 | provable (`SU2QuaternionDisjointBlockHaarFactorization` + G2) | true |
| G7 | total-covariance split in replica form (`SU2QuaternionFamilyCovarianceReplica`); normalized version needs the marginal bounded below, from `f ≥ fmin` (G9) | `condCov`, `smoothedCov` | 300–600 | provable unnormalized; normalized needs G9 | true |
| G8 | uniform decay of the conditional product of two independent inhomogeneous half chains: second singular value of A⊗B ≤ max(s₁(A)s₂(B), s₂(A)s₁(B)) along every trajectory | — | 600–1200 for finite truncations | narrower OPEN: `HalfProductDecay_OPEN` | true |
| G9 | `f ≥ fmin > 0` on SU(2) as a polynomial bound on [−1,1] in `x = cos θ` (f = Σ (t+1) w^{t(t+2)} U_t(x), via `CentreFlip.cheb`), with a rational SOS/Bernstein certificate plus a tail bound | `fPoly` | 300–600 | provable (kernel-checkable certificate); also discharges part of W1 `trunc` | true |
| G10 | rational-ζ density in SU(2) plus continuity of pinned rates in ζ (or quantify over CReal quaternions) | — | 300–800 | OPEN (`PinDensity_OPEN`) unless CReal quaternions are used | true |
| G11 | `step` as a theorem from G2, G6, G7 and `HalfProductDecay_OPEN` | — | 300–500 | provable given the above | true |
| — | OPEN_BASE, OPEN_IF restated on G5/G7 objects | — | 100 | remain OPEN (content unchanged) | BASE true / IF **false** |

Total: about 5–10k lines for the full programme. The cheapest valuable slice is G1+G2+G6+G9, about 1–2k lines, all
provable, with no change to existing proofs.

## 4. Draft narrower OPEN Props (NOT compiled; names of new defs are proposals)
```lean
-- U(1)-true: the box-generic form at the cube is the repo's form (bridge)
def CubeComparison_OPEN : Prop :=
  ∀ (W : Nat) (x y : IntrinsicExpression W),
    boxForm hw0 hw1 (cube W) (toBox x) (toBox y) ≈ intrinsicForm hw0 hw1 x y
-- U(1)-true: conditional product of independent half chains decays at the slower half rate, uniformly in ζ
def HalfProductDecay_OPEN (B₁ B₂ : Box3) (P : FaceSet) (a : Q') : Prop :=
  PinnedFactor B₁ (P.left ∪ {Σ}) a → PinnedFactor B₂ (P.right ∪ {Σ}) a →
    ∀ ζ : Nat → SigmaConfig, CondCovDecay (glue B₁ B₂) P ζ a
-- U(1)-true: pinned rates are determined by rational boundary data
def PinDensity_OPEN (B : Box3) (P : FaceSet) (a : Q') : Prop :=
  (∀ ζ : Nat → RatSigmaConfig, PinnedFactorAt B P ζ a) → PinnedFactor B P a
-- unchanged content, now concrete:
def OPEN_BASE' (a0 : Q') : Prop := ∀ P : FaceSet, P ≠ ∅ → PinnedFactor (cube 1) P a0          -- U(1)-true
def OPEN_IF'   (a0 : Q') : Prop := ∀ B ∈ gluingTree, ∀ P, SmoothedInterfaceFactor B P a0     -- U(1)-FALSE
```
Then `step` becomes `step_of_half_product : HalfProductDecay_OPEN … → SmoothedInterfaceFactor B P a → PinnedFactor B P a`
(G11), and `bridge` becomes `bridge_of_comparison : CubeComparison_OPEN → Fac (cube W) false a ↔ TS779 W a`.

## 5. Recommended order
1. G1+G2 (geometry and weight partition; no blockers).
2. G9 (fmin certificate; reuses CF; also helps W=1).
3. G6+G7 unnormalized.
4. Decide G3/G4 scope with darthur: the generic layer is the big investment, and the comparison is where the risk
   sits.
