# PLUMB-PINNED (2026-11-30): pinned-half Birkhoff arithmetic and reduction R1 in Lean

Base: local `plumb-w1cert-2026-11-30` tip `19a0b281` (on origin/main 51e180a7; has `W1CertLadder`; W1Psd not needed).
Branch `plumb-pinned-2026-11-30`, not pushed. Math: `pinned-half-2026-11-30` (1126f3f0),
`audits/PINNED-HALF-2026-11-30.md` §4–§6, `scripts/pinned_half_2026_11_30/lean_ready_birkhoff.lean.txt`.

## `YMGap.RG.PinnedHalfBirkhoff` — PROVED, U(1)-TRUE (imports nothing from YMGap)
- `ph_birkhoff_R : 5000 * (phP0 + phTail) + 12051 * (phPpiOdd + phTail) ≤ 12051 * phPpiEven` — decide; no axioms
- `ph_birkhoff_eta : 7051 ^ 4 * 50000 ≤ 1463 * 17051 ^ 4` — decide; no axioms
- `ph_mono : ∀ (a b c d : Int), 0 < b → 0 < d → b ≤ a → a * d ≤ c * b → (a - b) * (c + d) ≤ (c - d) * (a + b)` — [propext, Quot.sound]
- `ph_tau_le : ∀ (a b : Int), 0 < b → b ≤ a → a * 5000 ≤ 12051 * b → (a - b) * 17051 ≤ 7051 * (a + b)` — [propext, Quot.sound]
- `ph_tau4_nat : ∀ (x y : Nat), x * 17051 ≤ 7051 * y → x ^ 4 * 50000 ≤ 1463 * y ^ 4` — [propext]
- `ph_tau4_le : ∀ (a b : Nat), 0 < b → b ≤ a → a * 5000 ≤ 12051 * b → (a - b) ^ 4 * 50000 ≤ 1463 * (a + b) ^ 4` — [propext, Quot.sound]
- `ladder_budget_base : 337 * 1000 ≤ 958 * 100000` — no axioms
- `ph_budget : 1463 * 1000 ≤ 958 * 50000 ∧ 1463 * 5 ≤ 1 * 50000` — no axioms
Not formalised: `phTail` ≥ the infinite tail, radial monotonicity of f_q on S³, Birkhoff–Hopf (P6). These give the
exact arithmetic of P7, not P7 itself. The 2+1D half-square says nothing about OPEN-BASE (3+1D pinned cube).

## `YMGap.RG.PinnedHalfR1`
Named OPEN (structure / Prop defs; not axioms):
- `structure PinnedLadderModel` — `Fac : GlueTree → Bool → Q' → Prop`, `IFac : GlueTree → GlueTree → Bool → Q' → Prop`,
  `step : ∀ l r p a, Fac l true a → Fac r true a → IFac l r p a → Fac (glue l r) p a` (R1 step, paper-PROVED, group-blind,
  U(1)-true), `halves : Nat → GlueTree × GlueTree`, `bridge : ∀ W a, 2 ≤ W → Fac (glue (halves W).1 (halves W).2) false a → TS779 W a`.
- `OPEN_BASE M a0 := M.Fac GlueTree.leaf true a0` — U(1)-true.
- `OPEN_IF M a0 := ∀ l r p, M.IFac l r p a0` — **U(1)-FALSE** (the non-abelian content).
- `PinnedR1_OPEN a0 := ∃ M, OPEN_BASE M a0 ∧ OPEN_IF M a0`.
Factor form: `a0 = e^{-4 m0}` is a rational stand-in; `a0 = 958/1000` ⟺ `m0 ≥ 0.01073`, `a0 = 1/5` ⟺ `m0 ≥ 0.4024`.

Why abstract: the repo's only width-indexed spectral notion is `TS779 W a` on cubic slabs; it has no anisotropic boxes,
pinned faces, interface trajectories, conditional laws E[·|ζ_Σ], pinned rates g(B;P) or interface rates m^Σ_*. So the
min-induction is proved against these minimal named objects; the R1 step and the root identification are the
named analytic inputs. Pinned face SETS are collapsed to a Bool (nonempty or not), with `Fac t true a` meaning "for
all nonempty pinned sets and all their trajectories".

PROVED (all U(1)-true as implications; axioms [propext, Quot.sound], `le_max'_*` [propext]):
- `tree_pinned : ∀ M a0, OPEN_BASE M a0 → OPEN_IF M a0 → ∀ t, M.Fac t true a0`
- `R1_ge2 : ∀ M a0, OPEN_BASE M a0 → OPEN_IF M a0 → ∀ W, 2 ≤ W → TS779 W a0`; `R1_ge2_of_OPEN : PinnedR1_OPEN a0 → ∀ W, 2 ≤ W → TS779 W a0`
- `le_max'_left : p ≤ p.max' q`, `le_max'_right : q ≤ p.max' q`
- `R1_all : PinnedR1_OPEN a0 → Width0VacuumNull_OPEN → W1SpectralModel_OPEN → ∀ W, TS779 W (etaR.max' a0)`
- `hfine_eta_of_R1`, `hfine_eta_of_R1_from2 : … → hfine_Tmin_779_eta_OPEN (etaR.max' a0)`
- `T5_of_R1 : PinnedR1_OPEN (1/5) → Width0VacuumNull_OPEN → W1SpectralModel_OPEN → hfine_Tmin_779_OPEN`
- `etaV_of_R1 : PinnedR1_OPEN (958/1000) → Width0VacuumNull_OPEN → W1SpectralModel_OPEN → hfine_Tmin_779_eta_OPEN etaV`
No dyadic summability, no width monotonicity, no `LadderBase2_OPEN` used.

## Build (box; Lean 4.29.1; `lean -s 65536 -M 8192 -j 1`; one process; no other lean running)
Dependency oleans: hard-link copy of the verified 0d5242ca closure (unchanged at 51e180a7: no `lean/` diff) plus the
19a0b281 W1Cert oleans. Logs in `audits/plumb_pinned_2026_11_30/`.
- `PinnedHalfBirkhoff`: wall 0.62 s, CPU 100 %, peak RSS 461 MiB.
- `PinnedHalfR1`: wall 4.49 s, CPU 99 %, peak RSS 1678 MiB.
`YMGap.lean` (two import lines) not rebuilt; no full audit.

## Addendum: centre flip (CF), `YMGap.RG.CentreFlipChebyshev` — PROVED, U(1)-true
- `cheb_neg : ∀ (s : Nat) (x : Int), cheb s (-x) = (-1) ^ s * cheb s x` — [propext]
- `cheb_eval : ∀ (s : Nat) (x : Int), cheb s x = pe (coef s) (s + 1) x` — [propext, Quot.sound]
- `coef_parity_pair`, `coef_reflect : ∀ (s : Nat), negx (coef s) = fun i => (-1) ^ s * coef s i` — [propext, Quot.sound]
- `cheb_neg_of_coef : ∀ (s : Nat) (x : Int), cheb s (-x) = (-1) ^ s * cheb s x` (via coefficients) — [propext, Quot.sound]
Build: wall 1.27 s, CPU 100 %, peak RSS 467 MiB (`lean -s 65536 -M 8192 -j 1`). R1 feasibility report:
`audits/PLUMB-PINNED-R1-FEASIBILITY-2026-11-30.md`.

## Slice c (2026-11-30, late): G9 + G1 + G2 + G6 + G3 (paused at ~1.4k lines)
New files only (plus import lines in `YMGap.lean`); no existing proof touched. All printed declarations
⊆ `[propext, Quot.sound]`; no `sorry` / `Classical` / `native_decide`. Logs (box only, gitignored): `audits/plumb_pinned_2026_11_30/<Module>.log`.
Build: box, Lean 4.29.1, `lean -s 65536 -M 8192 -j 1`, one process.

| file | piece | lines | wall | CPU | peak RSS |
|---|---|---|---|---|---|
| `RG/FminCertificate.lean` | G9 | 260 | 4.77 s | 100 % | 527 MiB |
| `RG/BoxGeometry.lean` | G1 | 425 | 8.02 s | 100 % | 622 MiB |
| `RG/BoxGibbsWeight.lean` | G2 | 235 | 1.21 s | 100 % | 855 MiB |
| `RG/BoxHalvesIndependence.lean` | G6 | 437 | 1.48 s | 100 % | 1181 MiB |
| `RG/BoxFormCore.lean` | G3.1 | 476 | 1.48 s | 100 % | 1452 MiB |
| `RG/BoxFormWilson.lean` | G3.2 | 194 | 3.10 s | 99 % | 1672 MiB |
| `RG/BoxSlabGeometry.lean` | G3.3 | 391 | 1.61 s | 100 % | 863 MiB |
| `RG/BoxSlabWindowForm.lean` | G3.4 | 349 | 1.43 s | 100 % | 1179 MiB |

- **G9** (`YMGap.RG.Fmin`, U(1)-true): `fmin_add_epsT0_le_fT` — Bernstein certificate (degree 6, one patch,
  `decide` on the ring normaliser) that `fmin + epsT0 ≤ fT x` on `[−1,1]` for the 7-term truncated character
  polynomial `fT`; `fT_neg_one_margin` (margin ≥ 1.8e-5 at `x=−1`, via CF `cheb_neg`). Named OPEN:
  `CharTailLower_OPEN f := ∀ x∈[−1,1], fT x ≤ f x + epsT0` (the same character-tail input W1Cert's truncation
  already uses); `fmin_le_f_of_tail`. Replaces the Python grid+Lipschitz provenance of `W1Cert.fmin`.
- **G1** (`YMGap.RG.Box3`, U(1)-true): boxes/faces/halves, `lin_split`, `pin_split`, `pin_left_not_right`,
  gluing tree `cubeTree_box/valid/unitLeaves`, `cubeTree_two_leaves`.
- **G2** (U(1)-true): `plaq_partition_perm`, `gibbsWeight_split` (RatPolyEqv).
- **G6** (U(1)-true): `pin_local`, `halves_independent_pinned`, `conditional_factorization`,
  `halves_independent_given_face`, `integrand_eqv`. Gap: Haar invariance under `RatPolyEqv` not proved, so G2 (function
  level) and G6 (syntactic product order) are linked only by `integrand_eqv`.
- **G3** (U(1)-true): generic `FormCore`/`TimeData` completion & time step; Wilson instance definitionally the repo's
  (`TS779_iff_core` Iff.rfl); slab `B × [0,2H]` with reflection/halves/face (`refl_refl`, `refl_lower`,
  `refl_mem_plaqLinksS`, `slabWeight_split`); block involution `timeReflBlocks`, `timeReflBlocks_slink`,
  `Theta`, `haar_Theta`, `haar_Theta_mul`, `windowForm_add_left/right`.
  Named OPEN: `CubeComparison_OPEN`, `CubeTwoStepComparison_OPEN` (G4), `WindowReflectionPositivity_OPEN`,
  `WindowSymmetry_OPEN`, hypothesis-Prop `ThetaSymmetricWeight` — all U(1)-true.
  (`cubeComparison_consistent` only shows the G4 Props are satisfiable by the repo's own cube core; it is not G4.)

## Slice d (2026-11-30, night): G2/G6 closed at PE level; G3 Θ-involution + Wilson Θ-invariance

New files only (plus import lines in `YMGap.lean`); no existing proof or file touched. All printed declarations
⊆ `[propext, Quot.sound]`; no `sorry` / `Classical` / `native_decide`. Box only, Lean 4.29.1,
`lean -s 65536 -M 8192 -j 1`, one process. 43 unmodified repo modules (closure of `SU2HaarAlgebra`, `SU2TorusRPWord`)
were compiled into the box olean cache; no source edits.

| file | piece | lines | wall | CPU | peak RSS |
|---|---|---|---|---|---|
| `RG/BoxGibbsHaarEqv.lean` | G2/G6 | 184 | 1.07 s | 100 % | 1317 MiB |
| `RG/BoxSlabThetaInvolution.lean` | G3.5 | 290 | 1.49 s | 100 % | 1329 MiB |
| `RG/BoxSlabWilsonWeight.lean` | G3.6 | 650 | 3.37 s | 100 % | 1353 MiB |

- **(1) G2/G6 gap — closed by rephrasing (U(1)-true).** Pointwise Haar invariance under `RatPolyEqv` is not
  available (functions on the sphere vs. polynomials; `pin` does not respect pointwise equality off-sphere), so G2
  is restated on the repo's Haar-moment equivalence `PE n` (`SU2HaarAlgebra`): `gibbsWeight_split_pe`
  (whole-box Gibbs weight in natural plaquette order `PE`-equals `(W_LeftOff·W_RightOff)·W_Face`), and pinning is a
  ring hom up to `TE` (`pin_gibbsWeight_TE`, `pin_mul_pe`). `conditional_factorization_gibbs` then states G6 on the
  literal `gibbsWeight w (plaqsOf U B)`: no syntactic-order mismatch remains.
- **(2) G3.** `Theta_involutive` (`Θ∘Θ` prefix-eqv id; generic `thetaGen_involutive` + `parity_reindex`).
  `thetaSymmetricWeight_holds` discharges `ThetaSymmetricWeight` (it was commutativity only). The genuine reflection
  content is `slabWilsonWeight_theta_invariant`: for every duplicate-free reflection-closed in-slab plaquette list
  (`reflP_map_perm`), and **every** finite character-sum plaquette weight `w_p = Σ c_s χ_s(Re U_p)` (covers `fT`
  and heat-kernel weights), `Θ W ~ W` in the Haar-context relation `HC` (∀ supported q, ∫qΘW ≈ ∫qW). Key steps:
  `ThQ_coord` (Θ on a link quaternion = reflected link, conjugated iff temporal), `ThQ_word`, `reflWord`
  (`Re(A B̄ C̄ D) ≅ Re(C B Ā D̄)`, so a reflected temporal plaquette has the trace of the plaquette of reflected links),
  `plaq_reflect`. `windowForm_symm_hc` + `windowSymmetry_wilson` discharge `WindowSymmetry_OPEN` for the Wilson
  weight on all supported observables (and `windowSymmetry_of_invariant` for prefix-invariant weights).
- **Not done: `WindowReflectionPositivity_OPEN` remains OPEN (U(1)-true).** Needed: `W ~ A·ΘA·F` with `A` the
  lower-off weight and `F` the face weight in RPK/SOS form `Σ c_i (G_i)²`, `c_i ≥ 0`, `G_i` polynomials in face links,
  plus partial Haar over lower blocks (template: `SU2TorusRPCore.RPK/rp_full`, `SU2TorusRPAssembly.rp_conj_assembly`;
  the slab has no crossing links, so it is simpler than the torus). Caveat: the face weight `fT(Re U_p)` is
  positive on `[−1,1]` (G9) but is not syntactically SOS in quaternion variables; temporal face plaquettes straddle
  the plane and must be handled by the character expansion `χ_s(Re(A B C̄ D̄)) = Σ` (Peter–Weyl, matrix coefficients
  of A,B vs. C,D), which the repo has only for specific spins. Estimate: 1.5–3k lines; deferred.

### Plan: `toBox : IntrinsicExpression W → RatPoly` (no code; H→∞ limit and G4 on HOLD)

*Walked defs.* `IntrinsicExpression base = {radius, expression : WindowExpression base, within}`
(`BF4ExactSlabFixedSpatialWilsonIntrinsicForm:45`); `WindowExpression` = `one | loop offset (SourceLoop width) spin |
add | mul | smul` (`…WilsonWindow:50`); the repo already has two semantics: `sourcePolynomial` (chronological blocks
`liftBoundary (offset·N width) (sourceCharacter …)`) and `placedPolynomial extent start` (literal slab word
`character extent (edges.map (shiftEntry (start+offset))) spin`, blocks = `listIndexOf` in
`boundaryCompleteSlabLinks extent` via `orientedCorrectedSlabLinkPolynomial`). `mirror h = mapOffsets (2h − ·)`.
`SourceLoop` edges are spatial `OrientedBF4Link`s in `baseLinks width` (slice-0 filter of `boundaryCompleteSlabLinks`).
`intrinsicForm` = repo `form … (max radii) (chart x) (chart y)` (a `CReal` limit — the held part).

*Definition.* `toBox N H (e) := ` structural recursion mirroring `placedPolynomial`, with each loop sent to
`charSum`-style `characterPolynomial (wordWith (fun ε => orientedCoordinateQuaternion (slinkIdx N (2H) (conv ε.link)) ε.reverse) edges').scalar spin`,
where `conv : Z4Link → SLink` maps `((a,b,c,d), x0|x1|x2)` ↦ `.sp ⟨(a,b,c), Ax⟩ d` and `((a,b,c,d), x3)` ↦ `.tm (a,b,c) d`.
Equivalently `toBox = E.polynomial ∘ placedPolynomial (2H) 0` for the block embedding
`E : BlockEmbedding |bcsl(2H)| (N³(2H+1)4)`, `E.image = bcsl.map (slinkIdx ∘ conv)` (`SU2QuaternionHaarBlockEmbedding`,
which already proves `E.haar : ∫ E.polynomial p ≈ ∫ p` for supported p).

*Reindexing lemma (core).* `π b := slinkIdx N (2H) (conv (correctedSlabLinkAt (2H) b))`; for `b ∈ correctedSlabLinkBlocks (2H)`:
(i) `π b < N³(2H+1)4` (from `slinkIdx_lt` + conv preserves box membership);
(ii) injective on blocks (`boundaryCompleteSlabLinks` nodup via eraseDups + `conv` injective);
(iii) **reflection compatibility** `π (correctedSlabLinkReflectBlock (2H) b) = (timeReflBlocks N³ H).map (π b)`, from
`getD_listIndexOf_of_mem` (`Z4HalfTimeReflectionFaceReindex:77`), `timeReflectLink_mem_boundaryCompleteSlabLinks`,
`conv (timeReflectLink (2H) l) = refl S (conv l)` (case split on the 4 directions; `extent−d` vs `2H−t`,
`extent−(d+1)` vs `2H−t−1` — the conventions agree exactly with `Slab.refl`), and `timeReflBlocks_slink`.

*Provable (est. lines).* conv + box membership + injectivity + (iii): 180–250. `E.polynomial` hom lemmas
(`add`/`smul` exact, `mul` and `character` prefix-eqv; exponent-vector merge): 120–180. `toBox_add/mul/smul/one`
(rfl/prefix): 40. `toBox_supported`: 30. `haar_toBox : ∫ toBox e ≈ ∫ placedPolynomial (2H) 0 e` (E.haar): 30.
`toBox_mirror : toBox (mirror H e) ~ Θ (toBox e)` (prefix; spatial loops ⇒ no conjugation flips; uses `ThQ_word`
generalised to lists, ~50): 120. Integrand bridge `windowForm H W (toBox x) (toBox y) ≈` the finite-N, fixed-H
integrand of repo `form` *if* the repo's slab action equals our `slabWilsonWeight` after `π` (needs
`correctedSlabPlaquettePolynomial` vs `plaqWordS` orientation check; ~200). Total ≈ 750–1000 lines.
*Not provable without the held work:* identification with `intrinsicForm` itself (spatial N→∞ / CReal limit) and any
statement uniform in H.

## Slice e (2026-11-30, night): toBox built; cube window RP transported

Files (namespace `YMGap.RG.ToBox`; imports added to `YMGap.lean` only):
- `BoxEmbedTheta.lean` (253 lines): for any `BlockEmbedding E : s ↪ t` with `τ ∘ E.block = E.block ∘ σ` and
  matching sign selections, `theta_embed : QPPE t (signSel selT (reindex τ (E p))) (E (signSel selS (reindex σ p)))`
  for supported `p`; `padded_embed` transports the repo's padded coefficient equivalence (`ReflectionImage`).
- `BoxToBox.lean` (375 lines): `cubeBox X = [0,X+1]³`, `conv : Z4Link → SLink`, `pi = slinkIdx (X+2) (2H) ∘ conv`,
  `conv_in` (needs `X = 2H`), `pi_inj` via an explicit decoder, `emb X H hX : BlockEmbedding (bcsl X).length (NB (X+2) H)`,
  `emb_refl`/`emb_sel` (reflection + time-selection compatibility), `theta_emb`, `toBox`, `haar_toBox`, `toBox_mirror`.
- `BoxToBoxBridge.lean` (350 lines): `convP` (p01/p02/p12 ↦ `.sp xy/xz/yz`, p03/p13/p23 ↦ `.tm a0/a1/a2`),
  `plaq_bridge` (orientation check: repo boundary `(v,a)⁺ (v+a,b)⁺ (v+b,a)⁻ (v,b)⁻` = box word `F F T T`),
  `face_bridge`, `prod_bridge`, `cube_window_rp`, `cube_window_rp_chain`, `cube_window_rp_toBox`.

RP-transport verdict: the repo's `selectedAction_nonnegative` (site reflection on the even slab
`adjacentEvenExtent radius = 2(radius+1)`) transports through `emb`: `cube_window_rp` proves the cube instance of
`WindowReflectionPositivity_OPEN (N³) H W CubeAdm` with `N = X+2`, `X = 2H`, `W = slabWilsonWeight N H (heatCs w K) (ids.map cubePlaq)`.
Not covered (remaining for the general / anisotropic case): (i) box shape is tied to the time extent
(`N = X+2 = 2H+2`); anisotropic `B × [0,2H]` needs a repo-side RP on slabs with independent spatial extent,
or a new RP proof on the box carrier; (ii) weights limited to heat-kernel character coefficients with
`headCutoff w ≤ K` (general nonnegative `cs` would need the repo's certified expansion for them);
(iii) admissible class = image of `emb` (observables on box links outside `pi`'s image, e.g. those on box
corner links at spatial coordinate `X+1` in the transverse directions not used by any repo plaquette, are excluded);
(iv) the face list must satisfy the repo lower→upper reflection permutation.
Axioms: every printed declaration ⊆ `[propext, Quot.sound]`; no `Classical`, `sorry`, `native_decide`.

## Slice f (2026-12-01): P4adj witness; anisotropic RP on the box carrier

- `PinnedHalfP4adj.lean` (64 lines): `p4adj_eta : 1000 * (250000 - 3903)^2 ≤ 958 * (250000 + 3903)^2` by kernel `decide`
  (no axioms). The cubature/float stage (ρ* ≥ 3903/250000, τ ≤ 0.969256 from `cert_p4/check_p4.py`) is trusted and not
  formalised; it is recorded as the named Prop `P4adjTauBound_TRUSTED`; `p4adj_eta_of_tau` derives the η-inequality from it.
- `BoxGenRP.lean` (499 lines, namespace `YMGap.RG.GenRP`): generic site reflection positivity on `SU(2)^n` for any block
  involution σ and sign selection `sel`, with blocks split by Boolean predicates `lo` (strict lower) / `fx` (clean fixed
  plane) satisfying `Geo` (disjoint; σ maps nothing from `lo ∪ fx` into `lo`; `fx` σ-fixed; `sel` off on `fx`).
  `grp`: `0 ≤ ∫ Θp · p · W` for supported `p` local to `lo ∪ fx` and supported `W` local to `fx` with a Haar square
  certificate. Proof = monomial masks (lower × boundary), `haar_product` + Haar invariance of Θ (partial Haar over the
  strict halves), boundary Θ-invariance, certificate square insertion. Generalises the repo's slab-specific
  `BF4ExactSlabSite{HaarFactorization,BoundaryReflection,ConditionalSquare,WeightedSquare}`.
- `BoxRP.lean` (535 lines, namespace `YMGap.RG.BoxRP`): specialisation to the box carrier `NB N H`, σ = `timeReflBlocks`,
  `sel = timeSel`, `boxLo` = time label `< H`, `boxFx` = spatial links at time `H` (temporal padding slot in neither);
  `boxGeo`. Weight factorisation lower × Θ(lower) × face (`slabWeight_append`, `theta_lower`), face weight SOS via the
  heat-kernel character expansion (`charSum_heat`, `plaqCert` = repo `prefixCertificate` on the plaquette word, unit norm
  and support proven), `box_window_rp_core` (lower coefficients arbitrary), `box_window_rp`, `box_window_rp_slab`.
- Not via the repo slab: no `emb`, no `selectedAction_nonnegative`; box `S.B` arbitrary inside `[0,N)³`, `S.H` arbitrary.
- Stretch (general nonnegative face coefficients): NOT done — `Σ c_s χ_s(Re U_p)` with `c_s ≥ 0` is not a nonnegative
  function in general (e.g. `χ_1 = 2 Re U`), so the face factor needs a certified positive expansion; only the heat-kernel
  one is available (`prefixCertificate`). Lower/reflected plaquettes already take arbitrary coefficients (`box_window_rp_core`).
Axioms: every printed declaration ⊆ `[propext, Quot.sound]`; no `Classical`, `sorry`, `native_decide`.

## Slice g (2026-12-01): Fmin character tail; G4 plan

- `FminTail.lean` (468 lines, namespace `YMGap.RG.FminTail`): closes `Fmin.CharTailLower_OPEN` for every heat-kernel partial
  sum `f_K x = Σ_{t≤K} (t+1) w^{t(t+2)} U_t(x)` (`w = 779/1000`, `K ≥ 6`) and for the repo packet
  `Σ_{t≤K} coeffAt (heatKernelPacket K w) t · U_t(x)` (`fPacket_eq`: they coincide).
  - Chebyshev bound: cos-free, using the Pell invariant (`inv_cheb`, ring normaliser) and two explicit SOS identities:
    `2(M−a)` and `2(a+M)` written as sums of nonnegative products (`step_bound`), then induction (`cheb_bound`).
  - Tail: `term_ratio` holds for all `t ≥ 12` (integer proof; `wpow`, `pow4`, `sq_ratio`). The invariant
    `tailSum(m+5) + 2·term(m+12) ≤ term 7+…+term 11 + 2·term 12 ≤ epsT0` (`W1Cert.epsT0_ge_tail`) gives
    `tail_le_epsT0` for all n.
  - `partial_ge`: `f_6 ≤ f_{n+6} + tailSum n`, from `coeffW t · U_t ≥ −coeffW t·(t+1) = −term t`.
  - `fT_eqv`: the certificate `fT` is `f_6`.
- Limit-level: not stated. The repo has no `f_∞` (the predicate is on `Q' → Q'`); the bound is uniform in K.

### G4 plan (no code)

## 0. What the repo objects are (read from source)
- `intrinsicForm hw0 hw1 x y` (BF4WilsonAllNomeReflectedForm:154) is
  `commonForm (max rx ry) (chart _ x) (chart _ y)`, and
  `commonForm H e f = originalJointLimit (2H) (.mul (mirror H e) f)`.
- `originalJointLimit L e he = ofQ'CauchySeq (fun s => originalWindowScalar L e s s s)`
  (WilsonWindowJointCauchy:118). `originalWindowScalar L e stage m n` (WilsonWindowTimeLimit:117) is
  `finiteValue w (width+(m+(L+n))) (chainIds E width 0 (m+(L+n))) (placedPolynomial E m e) stage`, i.e. the
  normalised heat-kernel expectation (cutoff `headCutoff w + stage`, `numerator * reciprocal`) over the chain faces:
  spatial base coordinates `< width`, time `0..m+L+n`, with the window placed at time offset `m`.
- So `intrinsicForm` is a **joint diagonal limit**: heat cutoff `K = headCutoff w + s → ∞` and time padding `m = n = s → ∞`
  on both sides of a fixed window `2H₀`, with `H₀ = max radius`. The spatial width W stays fixed.
- `intrinsicForm_chart`: any common chart `H ≥ radii` gives the same value, so the window size is not the issue.
- `TS779 W a` is `(wilsonTime … W).TwoStepFactor a` (`TS779_iff_core`, `Iff.rfl`), built on `completedInner` = the
  completion of `intrinsicForm` (`wilson_completedInner`, rfl).
- `PinnedLadderModel.bridge` (PinnedHalfR1:69) only uses the direction **box factor ⇒ `TS779 W a`**.

## 1. Is H→∞ genuinely needed?
Yes, as long as the equation targets `intrinsicForm`.
- `CubeComparison_OPEN` asks for `Equiv` with `intrinsicForm`, and `intrinsicForm` is defined as the limit over
  padding s → ∞ (and over cutoff s → ∞).
- A finite-padding box form `windowForm` on `B × [0,2(s+H₀)]` at cutoff K is only the s-th approximant
  `originalWindowScalar 2H₀ (mirror·f) s s s`. The repo proves convergence (`windowTimeModulus`, `jointTimeThreshold`,
  `originalJoint_padding`) but not stationarity in s, and finite-T correlations differ in general.
- A finite-H window form therefore does NOT suffice for the stated OPENs. The window chart can stay finite and fixed
  (chart-independence); only the ambient time padding and the heat cutoff go to the limit.
- The limit passage is cheap here, though. It does not need a new box time-limit theorem: the box scalars are proved
  equal to the repo scalars for each s, and Cauchy-ness is transported from `originalJointCauchy`.
- The alternative of restating G4 as a finite-H comparison (`∀ s, boxScalar s ≈ originalWindowScalar … s s s`) is the
  core lemma below. It is strictly weaker than the OPENs, and `bridge` needs the limit form.

## 2. Exact Lean statements (new files only)
### G4a `RG/BoxChainEmbed.lean` (~450 lines)
Block embedding of the chain links of the repo ambient slab `E = W+(s+(2H₀+s))` into the anisotropic box slab
`chainSlab W Hc := ⟨cube W, Hc⟩`, `Hc = s + H₀` (time extent `2Hc = s+2H₀+s`), with `N = W+1`.
```lean
def chainSlab (W Hc : Nat) : Slab := ⟨cube W, Hc⟩
def cconv (E : Nat) : Z4Link → SLink             -- identity on coordinates, time unchanged
def cemb (W s H₀ : Nat) : BlockEmbedding (chainLinkCount W s H₀) (NB (W+1) (s+H₀))
theorem cemb_theta (W s H₀ : Nat) (p : RatPoly) (hp : SupportedOnChain p) :
    PE (NB (W+1) (s+H₀)) (Theta ((W+1)*(W+1)*(W+1)) (s+H₀) (cembPoly p))
      (cembPoly (repoWindowMirror p))        -- reflection t ↦ 2(s+H₀) − t (spatial), −1 (temporal)
```
### G4b `RG/BoxChainBridge.lean` (~350 lines)
```lean
def chainU (W s H₀ : Nat) : List SPlaq := (chainIds E W 0 (s+(2*H₀+s))).map (cubePlaqE E)
theorem chainU_nodup … ; theorem chainU_reflClosed : ∀ p ∈ chainU …, reflP (chainSlab W (s+H₀)) p ∈ chainU …
def boxScalar (W H₀ : Nat) (e f : WindowExpression W) (he hf) (s : Nat) : Q' :=
  quaternionHaar (NB (W+1) (s+H₀)) (polyMul (polyMul (Theta … (toBoxC e)) (toBoxC f))
      (slabWilsonWeight (W+1) (s+H₀) (heatCs w (headCutoff w + s)) (splaqsOf (chainU W s H₀) (chainSlab W (s+H₀)))))
    * reciprocalTerm …                       -- same normaliser as finiteValue
theorem boxScalar_eq (s : Nat) :
    boxScalar W H₀ e f he hf s ≈ originalWindowScalar hw0 hw1 (2*H₀) (.mul (mirror H₀ e) f) _ s s s
```
Uses `prod_bridge`/`face_bridge`-style lemmas re-proved for the E-ambient chain, plus `cemb_theta`.
### G4c `RG/BoxCubeForm.lean` (~350 lines)
```lean
def boxCubeCauchy (W : Nat) (x y : IntrinsicExpression W) : QCauchy (boxScalar … x y) -- transported via boxScalar_eq
def boxCubeForm (W : Nat) (x y : IntrinsicExpression W) : CReal := ofQ'CauchySeq _ (boxCubeCauchy W x y)
theorem boxCubeForm_eqv (W) (x y) : Equiv (boxCubeForm W x y) (intrinsicForm hw0₇₇₉ hw1₇₇₉ x y)
theorem boxCubeForm_nonneg (W) (x) : leEv (ofQ' 0) (boxCubeForm W x x)   -- box-native: box_window_rp_slab at each s + limit
def boxCubeCore (W : Nat) : FormCore      -- Carrier := IntrinsicExpression W (observables = toBox image), form := boxCubeForm;
                                          -- nonneg box-native; symm/sum/difference/CS/unit transported through boxCubeForm_eqv
def boxCoreFamily (B : Box) : FormCore := boxCubeCore B.hi.x
def toBoxCube (W) : IntrinsicExpression W → (boxCoreFamily (cube W)).Carrier := id
theorem cubeComparison : CubeComparison_OPEN boxCoreFamily toBoxCube
```
### G4d `RG/BoxFormIsometry.lean` (~300 lines, generic)
```lean
structure FormIsometry (C₁ C₂ : FormCore) where
  map : C₁.Carrier → C₂.Carrier
  form_eqv : ∀ x y, Equiv (C₂.form (map x) (map y)) (C₁.form x y)
  unit_null : Equiv (C₂.distSq (map C₁.unit) C₂.unit) czero
def FormIsometry.completionMap (φ) : C₁.Completion → C₂.Completion    -- Quotient.lift on Cauchy reps
theorem completedInner_map (φ) (x y) : C₂.completedInner (φ.completionMap x) (φ.completionMap y) = C₁.completedInner x y
theorem twoStep_of_isometry (φ) (T₁ T₂) (hint : ∀ n x, Equiv (C₂.distSq (φ.map (T₁.advance n x)) (T₂.advance n (φ.map x))) czero)
    (a : Q') : T₂.TwoStepFactor a → T₁.TwoStepFactor a
theorem twoStep_iff_of_surj (φ) … (hsurj : ∀ z, ∃ x, Equiv (C₂.distSq (φ.map x) z) czero) :
    T₂.TwoStepFactor a ↔ T₁.TwoStepFactor a
```
### G4e `RG/BoxCubeTwoStep.lean` (~250 lines)
```lean
def boxCubeTime (W : Nat) : TimeData (boxCubeCore W)   -- advance := repo advance (= box time shift of toBox image,
                                                          -- theorem toBoxC_advance : PE … (toBoxC (advance n e)) (boxShift n (toBoxC e)))
def boxTimeFamily (B : Box) : TimeData (boxCoreFamily B) := boxCubeTime B.hi.x
theorem cubeTwoStep : CubeTwoStepComparison_OPEN boxCoreFamily boxTimeFamily
   -- φ = id : wilsonCore → boxCubeCore, form_eqv := boxCubeForm_eqv; surjective; twoStep_iff_of_surj + TS779_iff_core
theorem bridge_of_box (W a) : (boxTimeFamily (cube W)).TwoStepFactor a → TS779 W a
```
Total ≈ 1700–1900 lines in 5 new files, plus imports and appended ledger/audit.

## 3. Equated repo definitions
- `boxCubeForm` ≈ `intrinsicForm` (via `commonForm`, `originalJointLimit (2H₀)`, `originalWindowScalar … s s s`,
  `finiteValue`, `chainIds`, `placedPolynomial`, `heatCs`/`coeffAt (heatKernelPacket)`).
- `boxCubeCore.completedInner` = `completedInner hw0 hw1 (width := W)` through `completionMap`.
- `wilson_completedInner` (rfl); `TwoStepFactor` ↔ `WilsonVacuumSqTwoStepFactor` ↔ `TS779` (`TS779_iff_core`,
  `wilson_twoStep_iff`; the TS779 charts are `chart H x`, `intrinsicForm_chart`).
- RP input: `box_window_rp_slab` on `chainSlab W (s+H₀)` with `U = chainU` (reflection-closed, duplicate-free),
  heat cutoff `headCutoff w + s ≥ headCutoff w`.
- `box_window_rp_core` / `box_window_rp` are the same inequality for explicit lower/face lists. The chain splits as
  lower layers, their reflection and the face at time `s+H₀`, so `box_window_rp` can serve if `splaqsOf` is avoided.

## 4. Risks
- **R1 (main): the face set is half-open.** `chainIds` selects faces with spatial base `< W` in all three
  coordinates, which is NOT the full plaquette set of `cube W` (the far boundary planes are missing).
  - The honest box core therefore uses `U = chainU`, not "all plaquettes of the box".
  - If the ladder's `Fac` was meant for the full-box Wilson weight, the comparison with `TS779` is false as stated.
    The box family must be defined with the repo's clipped face set; if it is not, this needs a decision.
- **R2: the ambient extent varies with s.** The repo integrand lives on ambient `E = W + 2s + 2H₀`, with block counts
  that depend on s. `quaternionHaar` must ignore unused blocks.
  - Handle this with the existing `BlockEmbedding` Haar transport (as in `haar_toBox`), not with E-dependent carriers.
  - The normaliser (`reciprocalTerm` over chain faces) must match exactly.
- **R3: Θ centre.** The box reflection is about `t = s+H₀`, and the repo `mirror H₀` is inside the `2H₀` window
  placed at offset s. `cemb_theta` must prove that these agree. This is a re-run of `theta_emb` with a time offset;
  index arithmetic of moderate size.
- **R4: completion transport.** `Completion` is `Quotient completionSetoid` of explicit-modulus Cauchy data, and `RC`
  is a quotient. `completionMap` needs `Quotient.lift` with `Close` transport. `completedInner_map` must be proved on
  representatives via `CRealSeminormPairingCompletion` (API size unknown; ~100 lines of slack).
- **R5: the carrier choice.** `boxCubeCore` has Carrier `IntrinsicExpression W`, i.e. box observables `toBox x`.
  - A box-native carrier (all `BoxAdm` polynomials) would need a box time-limit theorem (transfer-matrix mixing),
    which is not available. It is out of scope and is the large item.
  - The Wilson `cubeComparison_consistent` is tautological; this core is not. Its form is the box Gibbs integral, and
    positivity comes from box RP. Its algebraic laws, however, are transported from the repo.
- **R6: time intertwining.** `toBoxC (advance n e)` versus a box time shift. `advance` changes radius/placement, and
  with Carrier = `IntrinsicExpression` we can take `advance` literally, so this is only needed to call it a box shift.
- **R7: heat-only coefficients.** U(1)-true; non-heat face coefficients stay excluded, as in slice f.

Axioms: every printed declaration ⊆ `[propext, Quot.sound]` (some `[propext]` or none); no `Classical`, `sorry`, `native_decide`.

## Slice h (2026-12-01): G4a–c, the box chain Gibbs form and `CubeComparison_OPEN`

- **Target (R1):** the CLIPPED repo chain `chainIds X W (W+1) (s+(2H₀+s))` (spatial base `< W`), exactly what `TS779`/
  `intrinsicForm` use; the full-box Wilson weight is NOT the target (stated at the top of `BoxChainEmbed.lean`).
- **Padding (R2/R3):** per padding `s` a fixed maximal ambient `X = adjacentEvenExtent (W+s+H₀) = 2H`, chain centred at `H`
  (start `W+1`, window at `W+1+s`). The slice-e embedding `ToBox.emb` is reused unchanged. No normaliser
  matching across extents is needed, because the repo's `windowRatio_originalFiniteValue` holds for every `extent ≥ W`, and the
  box normaliser is the box partition `∫ W_chain` (`boxZ_eq`: = repo `heatProductHaar`).
- `BoxChainEmbed.lean` (189 lines): geometry, `chainFaces = chainIds = selectedIds r W (W+1) (s+H₀)`, `chainWeight`,
  `toBoxC`, `theta_toBoxC` (via `theta_emb`), `reflect_toBoxC` (via `placed_reflection` + `padded_embed`), `weight_bridge`
  (via `prod_bridge`), `chain_rp` (via `cube_window_rp_chain`), `toBoxC_adm`.
- `BoxChainBridge.lean` (186 lines): `boxNum` (box window form), `boxZ`, `boxScalar = boxNum · boxZ⁻¹`; `boxNum_eq`
  (Θ ↔ repo reflection at prefix level, mirror at coefficient level, weight at prefix level, Haar transport `emb.haar`);
  `boxScalar_eq_finite`; `boxScalar_eq`: box scalar ≈ `originalWindowScalar (2H₀) (mirror H₀ e·f) s s s`; `boxScalar_nonneg`.
- `BoxCubeForm.lean` (243 lines): `boxCubeForm` = limit of the box scalars of the charts. Its Cauchy modulus is the repo's
  `originalJointCauchy` modulus, transported by `qcauchyCongr`; `QMhat_congr` gives equal reindexing, hence
  `boxCubeForm_eqv : Equiv (boxCubeForm x y) (intrinsicForm x y)`.
  - `boxCubeForm_nonneg` is box-native.
  - The `FormCore` laws symm/sum/difference/CS/unit are transported from the repo.
  - `cubeComparison : CubeComparison_OPEN boxCoreFamily toBoxCube` at `w = 779/1000` is fully proved.
- **R5:** the carrier is the chart class (`IntrinsicExpression W`). Box mixing for arbitrary `BoxAdm` observables is the named OPEN
  `BoxChainMixing_OPEN` (out of scope, unused).
- Paused before G4d/e (`FormIsometry`, `CubeTwoStepComparison_OPEN`).
Axioms: every printed declaration ⊆ `[propext, Quot.sound]` (`qcauchyCongr`: `[propext]`; `QMhat_congr`: none); no `Classical`,
`sorry`, `native_decide`.

#### Plumb-pinned slice h — honesty addendum (2026-12-01)

- The carrier of `boxCubeCore` / `boxCoreFamily` is `IntrinsicExpression W` (repo chart labels), and `toBoxCube` is the identity on it.
- The Cauchy modulus and sampling indices of `boxCubeForm` are the repo's (`originalJointCauchy`, transported by
  `qcauchyCongr` / `QMhat_congr`); they are not derived from the box measure.
- Hence the substantive content of `cubeComparison` is **`BoxChain.boxScalar_eq`**: at each padding `s`, the box quaternion-Haar
  window integral (normalised by the box partition) equals the repo window scalar `originalWindowScalar (2H₀) (mirror H₀ e · f) s s s`.
  `cubeComparison` itself repackages that identity through the shared modulus; it is not an independent box construction of
  the completion.

#### Plumb-pinned slice i: G4d–e — `FormIsometry`, box time, `bridge_of_box`, `CubeTwoStepComparison_OPEN` discharged (2026-12-01)

- **files**: `lean/YMGap/RG/{BoxFormIsometry,BoxCubeTwoStep}.lean`
- **proved (U(1)-true)**: `BoxForm.FormIsometry` (map with `C₂.form (φx) (φy) ≈ C₁.form x y`, unit null), `distSq_eqv`, `mapCauchy`,
  `mapClose`, `completionMap`, `completedInner_map`, `unitState_map`, `vacuum_map`, `completedTime_map`, **`twoStep_of_isometry`**
  (`T₂.TwoStepFactor a → T₁.TwoStepFactor a` for time-intertwining isometries); `BoxCube.iso`, `iso'`, `boxCubeTime`
  (box time = repo `advance` on labels; laws transported via `boxCubeForm_eqv`), `boxSeq_advance` (box scalars of
  `(x, advance n y)` = `boxScalar` of `chart M x`, `chart (M−n) y`), `boxTimeFamily`, `boxTwoStep_def`,
  **`bridge_of_box W a : (boxTimeFamily (cube W)).TwoStepFactor a → TS779 W a`**, `ts779_to_box`,
  **`cubeTwoStep : CubeTwoStepComparison_OPEN boxCoreFamily boxTimeFamily`**.
- **non-definitional check**: `fun h => h : (boxTimeFamily (cube W)).TwoStepFactor a → TS779 W a` is rejected (type mismatch);
  the bridge uses `boxScalar_eq` (via `boxCubeForm_eqv`) through `FormIsometry`. Same caveat as the slice-h addendum
  (carrier `IntrinsicExpression`, repo modulus).
- **discharged**: `BoxForm.CubeTwoStepComparison_OPEN` for the box Gibbs family.
- **still OPEN**: `BoxCube.BoxChainMixing_OPEN` (out of scope, unused), `WindowReflectionPositivity_OPEN` for non-heat face
  coefficients. Trusted Prop kept: `PinnedHalfP4adj.P4adjTauBound_TRUSTED`.
- **constructive or propositional**: no `sorry`, no `native_decide`, no `Classical`, no new axiom; every printed declaration ⊆
  `[propext, Quot.sound]` (`czero_le_ofQ'_pos`: `[propext]`).

## Slice j — de-tactic sweep (2026-12-01)

- All `omega` (211 tokens) and `simpa` (3) removed from the 28 branch-new RG modules; replaced by explicit core terms
  (`Nat.lt_of_lt_of_le`, `Nat.add_le_add`, `Nat.succ_le_succ`, div/mod lemmas, `decide` on closed goals, `simp only`
  with explicit AC lemma lists). **No statement changes**; only new `private` helpers were added
  (BoxGeometry coordinate helpers, BoxEmbedTheta `blk_*`, BoxSlabWilsonWeight `four_mul_add_lt`,
  `div_lt_of_lt_mul_c` ×3, BoxRP `lt_add_of_sub_lt_c`).
- Core `Nat.div_lt_of_lt_mul` / `Nat.sub_lt_iff_lt_add` depend on `Classical.choice`; constructive private replacements are used.
- Recheck grep: grind/aesop/`decide := true`/sorry/native_decide/simp?/simp_all/linarith/norm_num = 0.
  Remaining config: `set_option maxRecDepth` (FminCertificate, FminTail, PinnedHalfBirkhoff, W1CertRational) and
  `decide +kernel` (kernel-checked, no extra axioms) — unchanged.
- Axioms: all 392 printed declarations ⊆ `[propext, Quot.sound]`; 50 lost `Quot.sound` and/or `propext`, none gained
  (`plumb_pinned_2026_11_30/slice_j/pin_axioms.diff`). Logs and stats in `plumb_pinned_2026_11_30/slice_j/`.
