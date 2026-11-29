# BACKCHAIN-CLAY (2026-11-29): from the Clay requirements back to `hfine_Tmin_779_OPEN`, every path between, and proof outlines

Requested by darthur (t362u): *"Work backwards from the Yang Mills problem requirements to where we are now and outline the required links and then brainstorm about all of the possible paths between the two points. Then try to come up with proof outlines that would work."*

- **Base:** `origin/main` 49f38682 (NEW-ROUTES + `Robust3ScheduleTmin.lean`). Worktree `/workspace/backchain_wt`, branch `backchain-2026-11-29`. No other worktree was modified. No Lean on the box. `docs/pdf_references` untouched. No push.
- **Scripts and outputs:** `computations/backchain_2026_11_29/` (stdlib + numpy; no `.pkl`).
- **Labels.** PROVED (paper proof in this note, or already in the repo, cited), MC-LEAN (machine-checked in the repo), COMPUTED-CERT (exact rational), COMPUTED-MC (heuristic, ±σ), CONJECTURE, OPEN, NO-GO, EXTERNAL-CLAIM (proved elsewhere, not importable: Mathlib / `Classical.choice`). Every item carries **U(1)-TRUE** (the matched U(1) theory also satisfies it, so it is not non-abelian evidence) or **U(1)-FALSE**.
- **Machine-checked by this note: nothing.** Lean statements below are UNCHECKED drafts for the Prover.
- **Read for this note:** `work_plan.md` (opening goal section and four-front schedule; the file is 5.6 MB and was searched, not read line by line), `docs/PROJECT-STATUS.md` (fixed interpretation, chart, node registry), `audits/NEW-ROUTES-2026-11-28.md`, `audits/DIRECT-779-2026-11-28.md`, the three finite-box memos (`FINITE-BOX-DS-MO`, `-QUOTIENT`, `-TAIL`), `LITERATURE-COMPLETION-2026-11-28.md`, `KNOT-SKEIN-2026-11-29.md`, `Robust3ScheduleTmin.lean` (whole file), `Steps25Open.lean`, `/workspace/kitp_ym_release/assessment.md`, `/workspace/math_frontier_1124/proof_chain_map.md` (node map N0–N12), and the Clay official problem description (Jaffe–Witten, §§3–6.1, fetched to `/workspace/backchain_refs/yangmills.txt`).

---

## 0. The answer first

1. **Backward chain.** Clay = (existence of an OS/Wightman QFT on ℝ⁴ whose local fields are the gauge-invariant curvature polynomials and agree with asymptotic freedom at short distance) ∧ (spec H ⊂ {0} ∪ [Δ, ∞), 0 < Δ ≤ m < ∞) ∧ (every compact simple G). Run backwards through the standard constructive route it decomposes into 14 links (§2). In this repo the *gap content* is exactly two U(1)-FALSE statements plus one scale-setting input; everything else is existence plumbing, most of which now has an EXTERNAL-CLAIM (OpenAI/KITP release, Mathlib + choice, not importable).
2. **Minimal missing list (§3).** ML1 `hfine_Tmin` (a width-uniform 4D SU(2) lattice gap at w = 779/1000, needed only at η ≤ 0.958); ML2 the AF tail (`hafδ_unifTmin` + `hupper` on AF steps: real RG maps with relative Schur budget afGap²/10, first value 3.21·10⁻³); ML3 spacing (`hwin_MC`, `hoff_OPEN`); ML4–ML8 existence and identification links (same-theory limits with explicit moduli, OS/O(4)/fields/AF matching, m < ∞, every G, Lean identifications). **Only ML1 ∧ ML2 (∧ ML3) carry the mass gap.**
3. **Path atlas (§4).** 33 paths brainstormed; 27 are NO-GO or ≤ 1/10. The new survivor is **route G: replace the transfer-matrix head input by a uniform spectral gap of a local reversible link dynamics (a lattice Langevin/Glauber gap).**
4. **New results (§5, PROVED on paper / COMPUTED-CERT).**
   - **Theorem G (PROVED, U(1)-TRUE plumbing).** If the random-scan single-link dynamics (rate-1 clock per link, any μ-reversible single-link kernel that reads only the 18 staple links) has spectral gap ≥ γ on gauge-invariant mean-zero functions, uniformly over slabs [0,W]³ × [−T,T], then gauge-invariant temporal covariances decay at rate m(γ) = sup_a γa/(γ + φ(a)) per lattice step, with φ(a) = 12 + 2e^{a/2} + e^{a} + 2e^{−a/2} + e^{−a}. Through the repo's spectral bridge this gives `hfine_Tmin` at η = e^{−4m(γ)}.
   - **Constants (COMPUTED-CERT, exact rationals):** η = 0.958 needs **γ ≥ 0.137** (certified at a = 12/5); η = 9/10 needs γ ≥ 0.337; η = 3/4 needs γ ≥ 0.937. The naive unweighted light cone would need γ ≥ 1.43; the time-advance weighting buys 10.5×.
   - **Lemma G5 (PROVED, U(1)-TRUE):** at β = 0 the heat-bath gap on the gauge-invariant sector is exactly **4** (Hoeffding chaos of a gauge-invariant function lives on edge sets of minimum degree ≥ 2, hence of size ≥ girth = 4). For every β the plaquette test function gives γ ≤ 4, so single-link Theorem G can never reach η = 1/5 (needs γ ≥ 6.10); **its reach is η ≥ e^{−4m(4)} = 0.327, which is why seed monotonicity (E2, η up to 0.958) is essential.**
   - **η-variant budget (COMPUTED-CERT):** η = 479/500 with seed s = 19999/20000 gives η + B = 0.999904 < s < 1 and floor (1 − s)(s − η − B) = 517/225000000000 ≈ 2.30·10⁻⁹ > 0. Lean-ready draft in §6.2.
   - **Why G is better posed than the finite-box routes:** the head input HG is **U(1)-FALSE by a mechanism visible at small sizes**. A photon mode of momentum k relaxes under local dynamics at rate ∝ k̂², so U(1) must fail HG once k̂² is small. The static DS/quotient influences (finite-box memos) could not see the photon at L ≤ 8; dynamics can.
5. **Numbers (§5.6, COMPUTED-MC, heuristic; each value only an *upper bound* on the gap, so the test can falsify HG but never certify it).**
   - **U(1) control works as Theorem G predicts.** The photon probe relaxes at rate ∝ k̂²: Coulomb phase 0.29 (L 4) → 0.14 (L 6) → **0.100 ± 0.025 (L 9, open), below the threshold 0.137**. At the matched coupling the rate falls 0.29 → 0.19 → 0.13 (L 5/7/9).
   - **SU(2) at w = 0.779 is not falsified.** Every resolved open-bc slope is 0.37–0.54 (±0.08–0.10), about 3× the threshold.
   - **Caveats:** a 1.4σ downward L-trend (0.52 → 0.38) and an unresolved tail beyond t ≈ 6. The decisive run is L = 11–13 with an exact heat bath (§7).
6. **Most promising next attack (§7):** (i) extend the open-bc MC falsification test of HG to L = 11–13 and to an exact heat-bath kernel, with the U(1) control; (ii) if SU(2) stays above 0.137 while U(1) drops, hand Theorem G's interface and the η-variant to the Prover (additive module, OPEN head `HG_779`), and attack HG itself by a bc-free local-to-global spectral argument (§5.5), which is where the U(1)-false content must enter.

---

## 1. The Clay requirements, exactly

From the official problem description (Jaffe–Witten, §§3–5; read in full for this note):

- **(R1) A quantum field theory in the axiomatic sense.** "Existence includes establishing axiomatic properties at least as strong as those cited in [45, 35]": [45] = Streater–Wightman (Wightman axioms), [35] = Osterwalder–Schrader (Euclidean axioms with reflection positivity). Concretely, for the Euclidean route:
  - OS0 regularity/temperedness of the Schwinger functions, **plus the OS growth condition (OS0′)** needed to reconstruct Wightman distributions;
  - OS1 Euclidean covariance under the full E(4) (translations and **O(4) rotations**);
  - OS2 reflection positivity;
  - OS3 permutation symmetry;
  - OS4 cluster property (ergodicity ⇒ a **unique** vacuum up to phase, as required in §3 of the description).
  Wightman side (§3 of the description): a unitary positive-energy Poincaré representation, a Poincaré-invariant vacuum unique up to phase, covariant gauge-invariant local fields, locality (spacelike commutation).
- **(R2) The right theory, and non-trivial.** "Local quantum field operators in correspondence with the gauge-invariant local polynomials in the curvature F and its covariant derivatives, such as Tr F_ij F_kl(x)." "Correlation functions … should agree at short distances with the predictions of asymptotic freedom and perturbative renormalization theory," including "the existence of a stress tensor and an operator product expansion, having prescribed local singularities predicted by asymptotic freedom." (Footnote 1: the classical ↔ quantum correspondence holds dimension by dimension, up to renormalization subtleties.) This is what excludes a free or trivial theory.
- **(R3) Mass gap with finite mass.** "H has no spectrum in the interval (0, Δ) for some Δ > 0. The supremum of such Δ is the mass m, and we require m < ∞." So the theory must have spectrum above 0 (a non-empty excitation spectrum), and a gap below it.
- **(R4) Every compact simple G.**
- **Not required:** uniqueness/universality of the construction, confinement/area law, an isolated one-particle state (listed in §5 as "natural extensions").
- **Comment in §5, relevant to us:** "the existence of a uniform gap for finite-volume approximations may play a fundamental role in the proof of existence of the infinite-volume limit." Our `hfine_Tmin` is exactly a uniform finite-volume gap at one coupling.

The repo's own target (`work_plan.md`, opening) adds: constructive, Mathlib-free Lean, axioms ⊆ {propext, Quot.sound}, all components on the SAME theory.

## 2. Backward dependency DAG

Read the arrows as "is needed for". Nodes are listed from the goal down; the N-ids are those of `math_frontier_1124/proof_chain_map.md` and the chart of `docs/PROJECT-STATUS.md`.

| id | node (required link) | status in repo | where | external | U(1) |
|---|---|---|---|---|---|
| C0 | Clay statement for G = SU(2), then all G | OPEN | `ClayTargetPinned` (N11), uninhabited, D = 0 | — | — |
| C1 | Wightman theory via OS reconstruction (OS0–OS4 + OS0′ ⇒ Wightman) | OPEN in repo; fixed-spacing capstone only | `ReconstructionCapstone`, `CanonicalOSRoot` (N10) | EXTERNAL-CLAIM (OpenAI Lean `jointExistence`, per phase) | TRUE (reconstruction is group-blind) |
| C2 | OS2 reflection positivity of the lattice measure and the reflected form | **MC-LEAN** at fixed spacing (heat-kernel slab, reflected completion) | chart rows "SAME reflected completion", "Transfer + vacuum sector" (N0) | — | TRUE |
| C3 | OS1 E(4): translations (lattice) and **O(4) restoration** in the limit | OPEN; no route in repo | N10 | EXTERNAL-CLAIM (Ward identities + RP in several planes) | TRUE as a mechanism |
| C4 | OS4 / unique vacuum / clustering in the limit | follows from C5 + C8 if the gap survives | N9/N11 | EXTERNAL-CLAIM per phase only; no uniqueness | — |
| C5 | **Uniform physical gap**: lattice clustering rate m(a) ≥ Δ·a along the continuum family, uniform in volume | OPEN; reduced (MC-LEAN) to C6 ∧ C7 ∧ C9 by the floor theorem | `robust3Tmin_floor_width_uniform` (N8) | **none anywhere** (KITP assessment §8 Q3: open) | FALSE (U(1) has no 4D gap) |
| C6 | **Head (crossover) gap**: `hfine_Tmin_779_OPEN` (∀W λ₁(W)⁴ ≤ η at w = 779/1000) | **OPEN** | `Robust3ScheduleTmin.lean:252` | none | **FALSE** (photon breaks η = 1/5 at W = 7, η = 0.958 at W ≈ 293) |
| C7 | **AF tail**: `hafδ_unifTmin` + `hupper` on AF steps (real RG maps, Schur budget afGap(5+n)²/10) | **OPEN** (Bałaban-class) | `Robust3ScheduleTmin.lean:288`, `:304` (N7) | EXTERNAL-CLAIM in spirit only (non-explicit ḡ₀, different action/blocking) | **FALSE** (AF, b₀ > 0) |
| C8 | Steps 0–3 of the old head | **removed** from the chain by schedule collapse E1 (MC-LEAN at eea295b2) | `Robust3ScheduleTmin` | — | TRUE (bookkeeping) |
| C9 | Spacing / scale setting: `hposHKTmin`, `hspacingHK_winTmin` (`hwin_MC`, MC evidence), `hspacingHK_offTmin` (`hoff_OPEN`) | OPEN (window by MC only) | `Robust3ScheduleTmin.lean:358–363` (N1) | — | FALSE in spirit (AF scale) |
| C10 | Thermodynamic limit (W → ∞, open box → ℝ³) and continuum limit (a → 0) of the SAME family, **explicit Cauchy moduli** | OPEN | `ContinuumGapPersistence`, `CanonicalSchwingerLimit`, chart B04 (N9) | EXTERNAL-CLAIM: UV at fixed volume; IR only subsequential (compactness), no uniqueness | UV half FALSE (AF), IR tools TRUE |
| C11 | Nontriviality (a): **m < ∞**, one excitation survives scaling | OPEN | chart "ONE nonzero excitation survives" (A03/A05) | EXTERNAL-CLAIM (trace anomaly ≠ 0) | FALSE in the AF form |
| C12 | Nontriviality (b) / field content: Tr F² etc. as renormalized lattice limits, OPE + AF short-distance agreement | OPEN | not formalized | EXTERNAL-CLAIM (OPE, matching under review) | FALSE (AF) |
| C13 | Every compact simple G | scalar interface only | J04 (N12) | EXTERNAL-CLAIM for existence only | — |
| C14 | Lean identification gaps for the head bridges: G1 (repo B = covariance of the unique slab state), G2 (density of centred intrinsic expressions in `VacuumComplement`), G3 (gauge-quotient carrier) | OPEN, expected routine | FINITE-BOX memos §3.5 | — | TRUE |

**Already closed and on the chain (MC-LEAN):** RP/transfer/vacuum sector at fixed coupling (C2); the strict completed T² bound at fixed coupling and width; the spectral bridge `CentredPowerDecayVC ⇒ evenDecay ⇒ twoStepFactor` (`Step0DobrushinUniform.lean:449`, `EvenDecayTwoStepFactor.lean:89`); the step-2 conditional chain (132bd4fc); the T_min schedule collapse and seed monotonicity (`wilsonVacuumSqContraction_mono`, `budget_Tmin_ok`, `floor_Tmin_pos`, `robust3Tmin_floor_width_uniform`); DOB-COB (`cocycleW_sub`).
**Closed on paper only:** steps 0–1 (hDob, Lemma 5.1′); Theorem A and Theorem Â (finite-box ⇒ `hfine_Tmin`); Theorem G (this note).
**Off the chain after E1:** `hfine_T2_half_OPEN`, `hfine_T3_6068_OPEN`, `hfine_step2..5_OPEN` (`Steps25Open.lean`), SLICE-AMP, `hDob_OPEN`, `hDobW1_OPEN`, `AlignedW1LowerOPEN`. They return only if real crossover RG maps (c > 0) are built.
**r44 / r49 status:** r44 (`ScaleDependentShiftedH1Conjecture`) is not on the T_min chain (it feeds the shifted-H1 consumer, which has a uniform-rate no-go); r49's slots map to C6 (`hfine`), C7 (`hupper`, `hafδ`) and the proved seed (`hseed` = `r3_seedTmin`, now monotone).

Compact form:
```
C0 Clay(SU(2)) ── C13 every G
 └─ C1 OS⇒Wightman ── C3 O(4) ── C12 fields/AF ── C11 m<∞
     ├─ C2 RP [x]
     └─ C4 clustering/unique vacuum ── C10 same-theory limits (explicit moduli)
          └─ C5 uniform physical gap  (U(1)-FALSE)
               = floor theorem [x] ( C6 hfine_Tmin  ∧  C7 AF tail  ∧  C9 spacing )
                                     U(1)-FALSE    U(1)-FALSE      AF scale
                 C8 steps 0–3: removed [x];  C14 Lean identifications (routine)
```

## 3. Where we are, and the minimal missing links

**Position.** The whole Clay problem, along this repo's route, has been compressed to: one width-uniform lattice gap at a single crossover coupling (C6), one RG transport statement from there to the continuum (C7, with C9), and existence/identification plumbing (C10–C14). The plumbing is long, but none of it is gap content, and most of it has an external (non-importable) proof claim.

**Minimal missing links, with the exact quantitative statements:**

| # | link | exact statement needed | U(1) |
|---|---|---|---|
| ML1 | head gap | ∀ W ∈ ℕ: λ₁(T_{779/1000, W})⁴ ≤ η, where λ₁ = top of spec(T) on the vacuum complement of the infinite-time free-bc slab [0,W]³ × ℤ, heat-kernel action coeffW w s = (s+1) w^{s(s+2)}. Currently fixed at η = 1/5 in Lean; **any η < 1 − B = 0.958096 suffices** under E2 with seed s ∈ (η + B, 1), B = 942841/22500000. Equivalent to a gap m_W ≥ −(ln η)/4: **0.0107 per step at η = 0.958** (MC estimate of the true m_W: 2.4–3.1 at W ≤ 6). | FALSE |
| ML2 | AF tail | For n ≥ 1 and every width function W: `fineAtTmin W n (f n)`, `coarseAtTmin W n (Φ W n) (c n)`, ‖Φ y‖ ≤ ‖y‖ in completed norms, and f_n ≤ δ_n + (1 − δ_n) c_n with δ_n = afGap(5+n)²/10, afGap(j) = 234.982/(121 j + 51 log₂(j+1) + 484). **δ₁ = 3.21·10⁻³** (afE(6) = 1312), δ_n ≈ 0.377/n² for large n. The two-step factors f_n → 1, so Φ must be a genuine gauge-invariant RG map tracking them to relative O(g⁴). | FALSE |
| ML3 | spacing | ∀ j: 2·aHK(w_{j+1}) ≤ ρ_j·aHK(w_j), aHK > 0, with ρ the instance-B table (window lo..hi by MC: `hwin_MC`; off-window `hoff_OPEN`, flagged "probably false as stated" for the old ρ₀–ρ₄; the T_min head value ρ₀ ≥ 1 is free). | FALSE in spirit |
| ML4 | limits | same-family thermodynamic and continuum limits with explicit Cauchy moduli; boundary (tips/fringe) independence as W → ∞ | UV FALSE / IR TRUE |
| ML5 | axioms | OS0′ growth, O(4) restoration, unique vacuum in the limit | TRUE |
| ML6 | m < ∞ | one non-zero excitation survives (A03/A05) | FALSE (AF) |
| ML7 | fields/AF | renormalized Tr F² etc., OPE singularities, AF short-distance agreement | FALSE |
| ML8 | every G | J04 realizer for each compact simple G (no Z₂-centre tricks for E8/G2/F4) | — |
| ML9 | Lean identifications | G1, G2 (+ G3 for quotient routes) | TRUE |

**The gap lives in ML1 ∧ ML2 (∧ ML3).** A "conservation of difficulty" fact (PROVED as bookkeeping from the floor theorem's shape): with zero crossover maps, the physical gap at scale n is (gap at the join) × (product of AF RG contractions). Moving the join toward strong coupling (where ML1 becomes a cluster-expansion statement) moves the crossover into ML2's RG maps, and vice versa. Some statement must cover the window between the coupling where UV control ends (OpenAI: a non-explicit small ḡ₀) and the coupling where an IR gap is proved (today: only u ≪ 0.1). **That window is the Millennium problem along this route; no reformulation removes it.**

## 4. Path atlas: brainstorm, then filter

Feasibility is a 0–10 judgement of reaching a *proof* of the missing estimate in this project with current tools (0 = known no-go, 10 = routine). "Distinguishes U(1)?" asks whether the route's decisive input fails for the matched U(1) (Villain β_V = 0.667, Coulomb side).

| # | path | mechanism | exact missing estimate | distinguishes U(1)? | main obstruction | feas. |
|---|---|---|---|---|---|---|
| P1 | **Route G: lattice Glauber/Langevin gap ⇒ transfer gap (NEW, §5)** | uniform spectral gap of a local reversible link dynamics + causal-path light cone ⇒ temporal clustering ⇒ `CentredPowerDecayVC` | HG: gauge-invariant gap γ ≥ 0.137 for the rate-1 single-link dynamics on every slab, at w = 0.779 | **yes, by construction**: photon modes relax at rate ∝ k̂² → 0 | proving HG needs a volume-uniform gap at intermediate coupling (§5.5); bc-free tools are scarce | **4** |
| P2 | finite-box DS-COB / Theorem A (link metric) | path coupling with DOB-COB weights | Σ influences ≤ α|V| < |V| | yes (finite check must fail for U(1)) | static-gauge soft mode; Y_low grows 2.0 → 9.7 (K1, K3 met) | 0 |
| P3 | gauge-quotient DS-COB^pen / Theorem Â | path coupling in orbit metric | K^pen per direction < 1, sup over bc | yes in principle | no upper estimate (couplings expand); bc sup ~10³–10⁴ dims; no SU(2)/U(1) separation at L ≤ 8 (TAIL memo) | 1 (parked) |
| P4 | RP / chessboard / Fröhlich–Simon–Spencer IR bounds | positivity, replication seminorms | — | no (U(1)-TRUE) | IR bounds go the wrong way (lower bounds on correlations) | 0 |
| P5 | Bałaban / OpenAI multiscale RG with compact non-Gaussian reference | small-field/large-field, local Gaussian reference per block | for ML2: one-step stability with **explicit** ḡ₀ and L; for ML1: nothing (g² ≈ 1.8 is not small) | yes (AF) | constants non-explicit; heat-kernel vs cosine action; dyadic vs odd L; step-4 no-go (MULTISCALE-RG-SCOPE) | 2 (ML2) / 0 (ML1) |
| P6 | Bakry–Émery / LSI (SZZ, CNS, heat-kernel BE) | curvature of the link measure | Ric − Hess V ≥ κ > 0 | yes (uses Ric_SU(2) > 0) | deficits 27.06× (SZZ), 13.53× (CNS), 80.90× (heat-kernel BE) at w = 0.779 | 0 |
| P7 | Dobrushin single-link / TB-DOB / SAW | contraction of W1 influences | row sum < 1 | no | Lemma K: ≥ 2.0168 (temporal gauge), A2 Perron root ≥ 1.08, A6 0.0764 < 0.090 | 0 |
| P8 | Martinelli–Olivieri strong mixing ⇒ LSI | finite-box SM for all bc | SM(L) | yes in principle | bc sup (same as P3) | 1 |
| P9 | strong-coupling character / polymer expansion | KP convergence | activity below the KP radius at u = 0.473 | no (U(1)-TRUE at strong coupling) | u above roughening (t_R ≈ 0.40); M1 gate failed even at u = 1/8 | 0 |
| P10 | **analytic interpolation: zero-free region ⇒ SSM** (Dobrushin–Shlosman complex CA; Barvinok/Regts/Gamarnik style) | Z_Λ(β) ≠ 0 on a complex neighbourhood of [0, 2.255] uniformly in Λ and bc ⇒ analyticity ⇒ strong spatial mixing | uniform zero-free tube | **yes**: matched U(1) has its transition (β_V ≈ 0.64) inside [0, 0.667], so its zeros pinch the real axis | uniform-in-volume zero-freeness at intermediate β is as hard as the gap; the SSM implication is proved only for finite spin spaces | 1 |
| P11 | GKS / Ginibre / FKG / monotone couplings | correlation inequalities | SU(2) analogue | no (abelian tools) | none known for SU(2); 6j signs | 0 |
| P12 | continuum stochastic quantization (Chandra–Chevyrev–Hairer–Shen; Shen–Zhu–Zhu) | singular SPDE, local solution theory | — | — | 4D is critical: no subcritical regularity structure; lattice Langevin = P1 | 0 (continuum) |
| P13 | Chatterjee master loop equations / string trajectories; Cao–Chatterjee | Wilson-loop recursions | convergence at β = 2.255, N = 2 | yes (non-abelian) | strong coupling or large N only | 0 |
| P14 | Hayakawa ROL / spectral independence / local-to-global | Gram/link-walk descent | λ_max(Ψ) bounds on all pinnings | yes (spectral independence fails for photons) | all-pinning (bc) uniformity; binary-spin statements; gives n^{−η} without CLV-type entropy factorization | 2 (as a tool for HG) |
| P15 | large N, loop equations | 1/N | — | yes | N = 2 is not large | 0 |
| P16 | Lüscher finite-size spectral analysis | exponential finite-volume corrections | — | — | presupposes the gap; not a criterion | 0 |
| P17 | centre vortices / Tomboulis–Yaffe / 1-form symmetry | vortex free energy, centre symmetry | free-energy decay | yes | targets area law, not the transfer gap; f_odd/f_even = 0.99617 (no small parameter); Tomboulis argument incomplete | 1 |
| P18 | Gribov / gauge fixing | — | — | — | not rigorous; gauge fixing makes the interaction long range | 0 |
| P19 | interpolation SU(2) ↔ solvable (Villain/heat-kernel exactness, 2D convolution, Migdal–Kadanoff) | exact RG in 2D, MK bounds | 4D remainder = transverse plaquettes | partly | 4D has no convolution miracle (Piazza–Shen Lemma P = 3D LSI) | 0 |
| P20 | finite subgroups (binary icosahedral 2I) + finite-spin DS theory | DS complete analyticity is rigorous for finite spins | 2I gap ⇒ SU(2) gap comparison | yes (Z_N, N ≥ 5, has a Coulomb phase as control) | no exact limit 2I → SU(2); bc sup again | 1 |
| P21 | monotonicity of the gap in β or W | Griffiths-type | — | — | unavailable for SU(2); sup_W = lim_W anyway | 0 |
| P22 | finite-W exact transfer + finite-size theorem | exact diagonalisation (spin networks) | W = 1 certificate + criterion | no at W = 1 | W = 2 is 3⁵⁴ states; truncated kernel not PSD at w = 0.779 | 0 |
| P23 | knot / skein / spin-network small parameter | Kauffman at A = −1, character varieties | — | linking mod 2 only (U(1)/Z₂-TRUE) | no small parameter (KNOT-SKEIN) | 0 |
| P24 | Kogut–Susskind Hamiltonian carrier + Knabe/Gosset–Mozgunov finite-size criteria | frustration-free local gap thresholds | H_KS gap at intermediate g | yes | H_KS is not frustration-free; carrier change | 1 |
| P25 | **Knabe-type criterion for the Markov generator of P1** | Σ_ℓ (I − E_ℓ) is a frustration-free sum of orthogonal projections on L²(μ) (E_ℓ, E_ℓ′ commute when ℓ, ℓ′ share no plaquette) | local patch gap above a threshold, inf over the outside configuration | yes (via P1) | the local gap is an ess-inf over boundary configurations; "large-field" bc plausibly make it exponentially small in the patch size | 1–2 |
| P26 | move the join to strong coupling (head provable), push crossover into AF RG maps | conservation of difficulty (§3) | ML2 at w ≤ 0.35 (non-AF regime) | yes (AF) | the RG maps must then cross the crossover themselves | 1 |
| P27 | adopt the OpenAI existence as an external dependency | policy change | covers C1/C3/C10-UV/C12 only | — | Mathlib + choice; gives nothing for C5–C7 | 0 under current rules |
| P28 | random-surface / spin-foam positive representation | — | — | — | 6j signs (7392/34830 negative at S = 2) | 0 |
| P29 | Hastings–Koma "gap ⇒ clustering" (quantum) | — | — | — | wrong direction; the converse direction is the repo bridge | 0 |
| P30 | "Lemma P" block-Hessian (Piazza–Shen 4D) | 2-scale LSI | ‖Hess log Z_int‖ < Ric/2 on n⁴ blocks | yes | a 3D YM LSI at the same β | 0 |
| P31 | SO(3) × Z₂ split + separate SO(3) gap | centre decomposition | SO(3) gap at the same crossover | yes | same difficulty; Z₂ part unsuppressed (t = 0.996) | 0 |
| P32 | block / multi-site version of route G | gap of a block heat bath | block gap vs. light-cone velocity | yes | velocity grows like b⁴·b; single-link G is better at fixed γ | 1 |
| P33 | variational lower bound on λ₁ refuting `hfine` (falsification only) | GEVP MC | — | — | already done: m_var ≈ 2.4–3.1 ≫ 0.0107 (DIRECT-779 T2) | n/a (consistency) |

**Filter result.** Everything that is U(1)-TRUE in its decisive input (P2, P4, P7, P9, P11, P21–P23, P28, P29) cannot carry ML1. Of the U(1)-FALSE routes, P5/P13/P15/P19/P30/P31 fail on a quantitative deficit at this coupling, and P3/P8/P10/P20/P25 fail on uniformity over boundary conditions. P1 is the only route whose decisive input is (a) U(1)-false by a mechanism visible at feasible sizes and (b) a different mathematical object than the transfer gap, with its own toolbox. P5 (explicit-constant Bałaban) is the only route for ML2.

## 5. Route G: a different head input, U(1)-false by construction

### 5.1 Setting

- Λ = the links (spatial and temporal) of the slab [0,W]³ × [−T,T], free boundary. μ = μ_{W,T} = Haar ⊗ ∏_p f(U_p) / Z, heat-kernel f at w = 779/1000. No gauge fixing.
- N(ℓ) = the other links of the plaquettes containing ℓ. |N(ℓ)| ≤ 18 (6 plaquettes × 3), fewer at free faces.
- A **single-link kernel** K_ℓ is a Markov kernel that changes only U_ℓ, depends only on (U_ℓ, U_{N(ℓ)}), is μ-reversible, and is gauge-covariant. Examples: the heat bath E_ℓ (conditional expectation); k-hit Metropolis with a conjugation-invariant symmetric proposal; mixtures with overrelaxation.
- Dynamics: independent rate-1 Poisson clocks on links; at a ring of ℓ apply K_ℓ. Generator L = Σ_ℓ (K_ℓ − I), self-adjoint on L²(μ), preserving the gauge-invariant subspace. P_t = e^{tL}.
- **Head input HG(γ):** for all W, T, and all gauge-invariant f ∈ L²(μ_{W,T}): ⟨f, −L f⟩ ≥ γ·Var_μ(f).
- Time coordinate of a link: τ = t for a spatial link at time t, τ = t + ½ for the temporal link (t, t+1).

### 5.2 Theorem G (PROVED on paper; U(1)-TRUE as an implication)

**Lemma G1 (causal light cone).** For bounded f depending on links S_f, a link ℓ, and s ≥ 0:
osc_ℓ(P_s f) ≤ 2‖f‖_∞ · Σ_{k≥1} (s^k / k!) · N_k(ℓ → S_f),
where N_k(ℓ → S) counts sequences ℓ = ℓ₀, ℓ₁, …, ℓ_k with ℓ_{i+1} ∈ N(ℓ_i) and ℓ_k ∈ S.
*Proof.* Graphical construction: common clocks and common update randomness for two initial configurations differing only at ℓ. A link becomes discrepant only when it rings while a neighbour is discrepant. So the discrepancy set at time s is contained in the endpoints of causal chains from ℓ with increasing ring times, and f(σ_s) ≠ f(σ′_s) needs such a chain to end in S_f. For any fixed sequence of links (repeats allowed), the expected number of increasing ring-time tuples in [0, s] is s^k/k! (factorial moments of Poisson processes). ∎ (U(1)-TRUE.)

**Lemma G2 (time-weighted chain count).** For a ≥ 0, every chain of length k from ℓ satisfies Σ_chains e^{a(τ(ℓ) − τ(ℓ_k))} ≤ φ(a)^k with
φ(a) = max{ φ_s(a), φ_t(a) }, φ_s(a) = 12 + 2e^{a/2} + e^{a} + 2e^{−a/2} + e^{−a}, φ_t(a) = 6(1 + e^{a/2} + e^{−a/2}).
*Proof.* A spatial link at time t has 4 spatial plaquettes (12 links, Δτ = 0), an up temporal plaquette (2 temporal links Δτ = +½, 1 spatial link Δτ = +1), and a down one (mirror). A temporal link has 6 temporal plaquettes, each with one temporal link (Δτ = 0) and two spatial links (Δτ = ±½). Induct on k. Free faces only delete terms. ∎ Hence N_k(ℓ → {τ ≤ τ(ℓ) − n}) ≤ e^{−an} φ(a)^k. φ(0) = 18.

**Lemma G3 (covariance identity and bound).** Let f, g be bounded gauge-invariant functions, supp f ⊂ {τ ≤ 0}, supp g ⊂ {τ ≥ n}, with N_g = |supp g|. Then for every t, a ≥ 0:
|Cov_μ(f, g)| ≤ e^{−γt} ‖f̃‖₂ ‖g̃‖₂ + 4 ‖f‖_∞ ‖g‖_∞ N_g · e^{−an} (e^{tφ(a)} − 1)/φ(a).
*Proof.* ⟨f̃, g̃⟩ = ⟨P_t f̃, g̃⟩ − ∫₀ᵗ ⟨L P_s f̃, g̃⟩ ds. The first term is ≤ e^{−γt}‖f̃‖‖g̃‖ by HG (P_t preserves gauge-invariant mean-zero functions). For the second, self-adjointness of each K_ℓ gives ⟨L P_s f̃, g̃⟩ = Σ_{ℓ ∈ supp g} ⟨(K_ℓ − I) P_s f̃, g̃⟩, since (K_ℓ − I)g̃ = 0 for ℓ ∉ supp g. Also ‖(K_ℓ − I)h‖_∞ ≤ osc_ℓ(h) and ‖g̃‖₁ ≤ 2‖g‖_∞. A chain from ℓ ∈ supp g to supp f descends by at least n in τ, so G1 and G2 give osc_ℓ(P_s f) ≤ 2‖f‖_∞ e^{−an}(e^{sφ} − 1). Integrate in s. ∎

**Corollary G4 (rate).** Take t = an/(γ + φ(a)). Then |Cov(f,g)| ≤ C_{f,g} e^{−m n} with
**m(γ) = sup_{a>0} γa / (γ + φ(a))**,
and C_{f,g} depends only on ‖f‖_∞, ‖g‖_∞, N_g. It is uniform in W and T.

**Theorem G.** HG(γ) at w = 779/1000 ⇒ for every W, `CentredPowerDecayVC hw0 hw1 W q` for every rational q ≥ e^{−2m(γ)} ⇒ (repo, MC-LEAN: `evenDecay_of_centredPowerDecayVC`, `twoStepFactor_of_even_decay`) `fineAtTmin W 0 (q²)` for every W, i.e. `hfine_Tmin` at η = q². This holds modulo the same identifications G1 (repo B = covariance of the infinite-time slab state; the G4 bound is uniform in T, so it passes to the limit) and G2 (density of centred intrinsic expressions) as Theorems A/Â.
*Proof.* A centred intrinsic expression ψ supported at times [0, r] has Θψ supported at τ ≤ 0 and τ_{2n}ψ at τ ≥ 2n. B(ψ, T^{2n}ψ) = Cov(Θψ, τ_{2n}ψ) ≤ C_ψ e^{−2mn} ≤ C_ψ qⁿ. ∎

No reflection positivity, small coupling or boundary-condition uniformity enters the implication. **The whole non-abelian content is in HG.**

### 5.3 Constants (COMPUTED-CERT; `rate_function.py`, `eta_variant_and_mgamma.py`)

| target η | required m = −ln η/4 | required γ (float optimum, a*) | exact-rational certificate (a, γ) ⇒ m_cert | naive unweighted cone (φ ≡ 18) |
|---|---|---|---|---|
| 0.958 | 0.010727 | 0.1360 (a* = 2.30) | (12/5, 137/1000) ⇒ 0.010783 ≥ 0.010727 | γ ≥ 1.43 |
| 9/10 | 0.026340 | 0.3362 | (23/10, 337/1000) ⇒ 0.026399 | 3.50 |
| 3/4 | 0.071921 | 0.9367 | (23/10, 937/1000) ⇒ 0.071930 | 9.57 |
| 1/5 | 0.402359 | 6.103 | (3, 49/5) ⇒ 0.5726 | 53.5 |

- The certificates use rigorous rational upper bounds for e^x (Taylor with geometric remainder) and lower bounds for −ln η (series partial sums), in `fractions.Fraction`.
- Bridge rational (COMPUTED-CERT): γ = 0.137 gives e^{−2m} = 0.978621 ≤ q = 9787/10000, and q² = 95785369/10⁸ ≤ 479/500.

| γ | 0.05 | 0.1 | 0.137 | 0.2 | 0.3 | 0.5 | 1 | 2 | 4 | 8 |
|---|---|---|---|---|---|---|---|---|---|---|
| η = e^{−4m(γ)} | 0.984 | 0.969 | 0.958 | 0.939 | 0.910 | 0.856 | 0.736 | 0.552 | 0.327 | 0.134 |

**Lemma G5 (PROVED; U(1)-TRUE).** (i) For the heat bath K_ℓ = E_ℓ, γ ≤ 4 at every β: the centred plaquette character f has Dirichlet form Σ_{ℓ∈p} E[Var_ℓ f] ≤ 4 Var f. For a general single-link kernel, ⟨h, (I − K_ℓ)h⟩ ≤ 2‖h − E_ℓ h‖², so γ ≤ 8. (ii) At β = 0 the heat-bath gauge-invariant gap is exactly 4. *Proof of (ii):* under product Haar, Hoeffding gives Σ_ℓ E Var_ℓ f = Σ_S |S| ‖f_S‖². Each f_S of a gauge-invariant f is gauge-invariant, because the projections commute with link-wise Haar-preserving maps. If S had a vertex v of S-degree 1, with link ℓ, then invariance under g_v would make f_S left-invariant in U_ℓ, hence E_ℓ f_S = f_S. But E_ℓ f_S = 0 for ℓ ∈ S, so f_S = 0. Hence every S in the support has minimum degree ≥ 2, so it contains a cycle and |S| ≥ girth(ℤ⁴) = 4. The plaquette attains it. ∎
**Consequence:** single-link Theorem G with a heat bath reaches at best η = 0.327; with an arbitrary single-link kernel, 0.134. It **cannot** feed the Lean value η = 1/5 with a heat bath. It needs the seed-monotone η-variant (E2), which is why §6.2 is part of this route.

### 5.4 U(1) control (why HG is U(1)-false)

- Theorem G applies verbatim to the matched U(1). So if U(1) at β_V = 0.667 is in the Coulomb phase, **HG must fail for U(1)**. Otherwise Theorem G would give U(1) a width-uniform gap, contradicting the photon (DIRECT-779: λ₁⁴ > 0.958 from W ≈ 293).
- The mechanism is visible at small sizes, unlike for the static finite-box influences. A photon mode of lattice momentum k relaxes under any local reversible dynamics at rate ≈ D·k̂² (model-A dynamics of a massless field). So the U(1) gap upper bound falls like 1/L² and crosses 0.137 at modest L. For SU(2) (gapped, unique phase believed), a volume-uniform Glauber gap is the standard expectation (it is equivalent to strong spatial mixing for finite-spin systems; here CONJECTURE).
- Rigour of the control: CONJECTURE-level, the same as for every previous route (the Coulomb phase is rigorous only at large β_V). For a Gaussian free field, gap ∝ k̂² is exact.

### 5.5 How HG could be proved (sub-outline; all OPEN)

| step | statement | status | U(1) |
|---|---|---|---|
| H1 | Frustration-free structure: −L = Σ_ℓ (I − E_ℓ), each I − E_ℓ an orthogonal projection on L²(μ); E_ℓ E_ℓ′ = E_ℓ′ E_ℓ when ℓ, ℓ′ share no plaquette; ker = constants; a patch Hamiltonian's kernel = functions of the outside configuration | PROVED (elementary: conditional independence given the rest) | TRUE |
| H2 | A D-dimensional Knabe-type finite-size criterion for sums of projections (local patch gap above a threshold ⇒ global gap). The algebraic core (Knabe 1988; Gosset–Mozgunov; Lemm; Anshu) uses only projection identities, so it should apply to H1 | **not read in full for this note; NOT relied on** | TRUE |
| H3 | Local patch gap: ess-inf over outside configurations η of the patch dynamics' gap ≥ threshold(n) | **OPEN; main obstruction.** Adversarial "large-field" η can plausibly create near-degenerate patch states, giving gaps exponentially small in n. This is the bc-uniformity wall of the finite-box memos in a weaker (gap, not influence) form | FALSE (must fail for U(1) at large n) |
| H4 | Alternative to H2–H3 without all-bc uniformity: comparison (Diaconis–Saloff-Coste) between the single-link dynamics and a block dynamics, plus a block gap from typical-bc estimates. No known theorem avoids an inf over bc somewhere | OPEN, no candidate | — |
| H5 | Spectral independence / ROL with a Wasserstein influence on SU(2) (all pinnings; CLV-type entropy factorization for a volume-uniform gap) | OPEN; binary/finite-spin theorems only | FALSE |

*Clarification (not an erratum):* LITERATURE-COMPLETION §4 says the ROL/spectral-independence inputs need influences "< 1". ROL Corollary 6.5 as quoted there needs η_k < n − k − 1 and yields gap ≥ (1/n)∏(1 − η_k/(n−k−1)), i.e. polynomial decay ~n^{−η} for bounded η. A *volume-uniform* gap needs more (an entropy-factorization theorem of Chen–Liu–Vigoda type, finite spins). The conclusion there (no usable input at this coupling) is unchanged.

**H3, first milestone (PROVED + COMPUTED; `patch2_gap.py`).** For two links ℓ₁, ℓ₂ sharing one plaquette, the patch generator (I − E₁) + (I − E₂) on the fibre over an outside configuration η has gap exactly **1 − ρ_max(U₁, U₂ | η)**, where ρ_max is the maximal correlation. This is the standard two-projection identity: the gap of P₁ + P₂ on the complement of its kernel is 1 − ‖E₁E₂ − E₁₂‖. The conditional density is a(U₁) b(U₂) f(U₁ A U₂ B). Write r = f_min/f_max. Then the density ratio p/(p₁ ⊗ p₂) is ≥ r², so p = r²·(p₁ ⊗ p₂) + (1 − r²)·q with q having the same marginals. That gives ρ_max ≤ 1 − r², so **every 2-link patch gap ≥ r² = 3.69·10⁻⁶** (r = 0.0087555/4.55758 = 1.921·10⁻³ at w = 0.779). If a, b are flat (Haar marginals), ρ_max is the normalised spin-½ coefficient w³, so the gap is **1 − w³ = 0.527**. The rigorous all-bc bound is therefore 5 orders of magnitude below the typical value. This is the H3 obstruction in its smallest form (U(1)-TRUE at this size). The open question is whether an adversarial η (five fixed staples per link) actually drives ρ_max → 1, or whether the true worst case stays O(1). That is a finite-dimensional optimisation over (SU(2))¹⁰ staples and is the next concrete computation for H3.


### 5.6 Falsification test (COMPUTED-MC, heuristic): relaxation of gauge-invariant observables, SU(2) vs U(1)

**What is measured.** For a reversible dynamics, ρ_f(t) = ⟨f̃, P_t f̃⟩/Var f = ∫_{[γ,∞)} e^{−λt} dν_f(λ) ≤ e^{−γt} (spectral theorem; ν_f the normalized spectral measure of f̃). So **every value −ln ρ_f(t)/t is an upper bound on γ** (up to MC error), and the long-t slope approximates the slowest rate coupled to f. Small values falsify HG for the dynamics used. They cannot prove HG.

**Setup** (`glauber_relax.py` periodic L⁴; `glauber_relax_open.py` open/free-bc L⁴, no wrapped plaquettes, matching the carrier's free spatial bc):
- Dynamics: each step picks one of 8 classes (direction, site parity; same-class links share no plaquette, so they commute). Each link of the class is updated with probability ½ by K_ℓ = k Metropolis hits (symmetric, conjugation-invariant proposal; k = 4 periodic, k = 12 open). Time t = steps·½/8 = mean K_ℓ applications per link, i.e. approximately the rate-1 random-scan dynamics of §5.1.
- Observables: zero-momentum (k0) and lowest-momentum (kmin) modes of all plaquette fields: SU(2) spin-½ and spin-1 characters; U(1) cos θ_p and the signed flux sin θ_p (the photon probe). 10-bin errors.
- Couplings: SU(2) heat kernel w = 0.779; U(1) matched q = w³ = 0.4727 (β_V = 0.667) and deeper Coulomb q = e^{−1/2} (β_V = 1).
- Limits: prlimit 1 GiB, OMP_NUM_THREADS=1, python3 -P, one job at a time.

**Results** (full per-mode table: `glauber_summary.txt`, made by `summarize_glauber.py`; raw ρ(t) ± 10-bin σ in `glauber_relax_output.txt` / `glauber_relax_open_output.txt`). Entries are local slopes ln(ρ(t₁)/ρ(t₂))/(t₂ − t₁) ± 1σ, which estimate the slowest rate coupled to the mode. "unres." means ρ < 2σ (decayed into noise, roughly ρ < 0.01).

| theory | bc, kernel | L | probe (kmin unless noted) | slope(2,4) | slope(4,8) | slope(8,16) |
|---|---|---|---|---|---|---|
| SU(2) w = 0.779 | periodic, 4-hit | 4 | spin-½ / spin-1 | 0.389±0.020 / 0.405±0.020 | 0.259±0.037 / 0.241±0.040 | 0.143±0.057 / 0.151±0.044 |
| SU(2) | periodic, 4-hit | 6 | spin-½ / spin-1 | 0.317±0.022 / 0.329±0.026 | 0.175±0.019 / 0.183±0.022 | 0.131±0.029 / 0.156±0.045 |
| SU(2) | open, 12-hit | 5 | spin-½ / spin-1 | 0.515±0.079 / 0.536±0.092 | unres. | unres. |
| SU(2) | open, 12-hit | 7 | spin-½ / spin-1 | 0.485±0.099 / 0.482±0.108 | unres. | unres. |
| SU(2) | open, 12-hit | 9 | spin-½ / spin-1 | 0.379±0.075 / 0.374±0.085 | unres. | unres. |
| U(1) q = 0.4727 (β_V 0.667) | periodic, 4-hit | 4 / 6 | sin-flux | 0.306±0.018 / 0.157±0.011 | 0.291±0.027 / 0.133±0.008 | unres. / 0.117±0.013 |
| U(1) q = 0.4727 | open, 12-hit | 5 / 7 / 9 | sin-flux | 0.426±0.047 / 0.243±0.031 / 0.182±0.040 | 0.286±0.053 / 0.194±0.022 / 0.134±0.030 | unres. / 0.129±0.026 / 0.111±0.048 |
| U(1) q = 0.4727 | both | 4–9 | cos θ_p (all modes) | 0.002–0.018 (±0.11–0.21) | 0.002–0.012 (±0.06–0.11) | 0.002–0.012 (±0.03–0.06) |
| U(1) q = e^{−1/2} (β_V 1) | periodic, 4-hit | 4 / 6 | sin-flux | 0.282±0.018 / 0.144±0.010 | 0.291±0.018 / 0.139±0.008 | unres. / 0.147±0.015 |
| U(1) q = e^{−1/2} | open, 12-hit | 9 | sin-flux / cos θ_p | 0.102±0.048 / 0.073±0.024 | 0.098±0.030 / 0.064±0.015 | **0.100±0.025 / 0.054±0.013** |

**Reading (COMPUTED-MC, heuristic; nothing here is a proof).**
1. **U(1) control: works as Theorem G predicts.** In the Coulomb phase (β_V = 1) the photon probe's rate falls from 0.28–0.29 (L = 4, k̂² = 2) to 0.14 (L = 6, k̂² = 1). That is the k̂² ratio ½ within errors, i.e. model-A diffusion of a massless field. In open bc at L = 9 it reaches **0.100 ± 0.025 (sin-flux) and 0.054 ± 0.013 (cos θ_p), both below the threshold 0.137**, with flat slopes from t = 2 to 16 (a clean single slow mode). At the matched coupling β_V = 0.667 the sin-flux rate falls monotonically with L (open: 0.43 → 0.24 → 0.18 at t ∈ [2,4]; 0.29 → 0.19 → 0.13 at t ∈ [4,8]). The cos θ_p modes there are essentially frozen at every L (ρ(16) ≈ 0.96–0.99, with huge bin errors from slow drifts). That is consistent with metastability next to the Villain bulk transition (β_V,c ≈ 0.64) or with under-thermalisation. Either way it is a U(1) slow mode, but I do **not** use it as clean evidence.
2. **SU(2) at w = 0.779: no falsification at the sizes run.** With the 12-hit kernel in open bc, every resolved SU(2) slope is ≥ 0.37 ± 0.08, which is **2.7× the threshold 0.137**. Correlations fall below noise (ρ ≲ 0.01) by t ≈ 6–8, so no slow tail is visible at this statistics. Caveats:
   - (a) There is a mild downward L-trend in slope(2,4): 0.52 → 0.49 → 0.38 for L = 5 → 9. That is 1.4σ, not significant, but it is exactly what falsification test (c) watches for.
   - (b) The weak 4-hit kernel in periodic bc has a slow tail of 0.13–0.16 ± 0.03–0.05 at t ∈ [8,16]. At L = 4 this is entangled with the N_t = 4 deconfinement crossover of a 4⁴ torus. At L = 6 it is borderline (0.131 ± 0.029). That is a statement about a weaker kernel (HG needs *some* kernel), but it shows the margin is not huge.
   - (c) The unresolved tail (t > 6) is exactly where a slow mode would live.
3. **Verdict:** **GO, not certified.** HG survives its first falsification test, and the U(1) control separates as designed: U(1) drops below 0.137 at L = 9 in the Coulomb phase, while SU(2) stays ≈ 3× above it. The decisive run is §7 step 1: L = 11–13, 10× statistics, and an exact heat-bath kernel.

## 6. Proof outlines for the surviving paths

### 6.1 Outline O1 (route G; best path)

1. **G1–G4 (PROVED, §5.2)** — light cone, weighted chain count, covariance bound, rate m(γ).
2. **G5 (PROVED)** — γ ≤ 4 (heat bath), ≤ 8 (any single-link kernel); β = 0 value 4.
3. **Bridge (Lean-ready, provable now from repo lemmas):** `CentredPowerDecayVC` at w = 779/1000 for every width with q = 9787/10000 ⇒ `hfine_Tmin` at η = q² ≤ 479/500 (draft §6.3).
4. **η-variant (Lean-ready, exact arithmetic):** §6.2.
5. **HG_779 (OPEN, U(1)-FALSE):** gauge-invariant gap γ ≥ 137/1000 of a single-link reversible dynamics, all slabs. Key estimate and its slack: e.g. 0.137 vs the β = 0 value 4. The MC upper bounds in §5.6 are the falsification test.
6. **G1/G2 identifications (OPEN, routine; Prover):** as for Theorems A/Â.
7. **Falsification tests:** (a) SU(2) MC upper bounds below 0.137 at growing L, for the best available kernel (exact heat bath, or heat bath + overrelaxation mixtures, which can raise γ up to 8): kills HG for that kernel family. (b) U(1) bounds *not* falling with L: kills the U(1) control (the photon would have to be absent). (c) Any SU(2) slow mode whose rate falls like 1/L²: kills the route.

### 6.2 Outline O2: the η-variant of T_min (Lean-ready; COMPUTED-CERT)

Seed monotonicity (`r3_seedTmin_ge`) allows any seed s ∈ [1/4, 1). The budget needs η + B < s < 1 with B = 942841/22500000 = 0.0419040444.

| η | seed s | η + B | floor (1 − s)(s − η − B) |
|---|---|---|---|
| 1/5 (current Lean) | 1/4 | 0.241904 | 182159/30000000 ≈ 6.07·10⁻³ |
| 3/4 | 9/10 | 0.791904 | 2432159/225000000 ≈ 1.08·10⁻² |
| 9/10 | 99/100 | 0.941904 | 1082159/2250000000 ≈ 4.81·10⁻⁴ |
| **479/500 = 0.958** | **19999/20000** | **0.999904** | **517/225000000000 ≈ 2.30·10⁻⁹** |

Draft (UNCHECKED; additive module after `Robust3ScheduleTmin`):
```lean
/-- OPEN head input at a general factor η (seed-monotone variant). U(1)-FALSE for η < 0.958. -/
def hfine_Tmin_779_eta_OPEN (η : Q') : Prop := ∀ W, fineAtTmin W 0 η

/-- Monotone in η (from `twoStepFactor_mono`). -/
theorem hfine_Tmin_eta_mono {η η' : Q'} (h0 : (0:Q') ≤ η) (hle : η ≤ η') :
    hfine_Tmin_779_eta_OPEN η → hfine_Tmin_779_eta_OPEN η' := by
  intro h W; exact twoStepFactor_mono _ _ _ h0 hle (h W)   -- adapt argument order

def seedV : Q' := Q'.mkPos 19999 20000 (by decide)
def etaV  : Q' := Q'.mkPos 479 500 (by decide)

theorem budget_TminV_ok :
    etaV + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2) < seedV := by decide
theorem floor_TminV_pos :
    (0 : Q') < ((1 : Q') - seedV) *
      (seedV - (etaV + Q'.mkPos 1 10 (by decide) * (afA * afA) * inv (5 + 1 + 2))) := by decide

/-- As `robust3Tmin_floor_width_uniform`, with seed `seedV` (via `r3_seedTmin_ge`, `timeRate ≤ seedV`)
and head input `hfine_Tmin_779_eta_OPEN etaV`. Prover: check the seed slot of
`scaleChain_crossover_floor_off` and the first argument of `relativeRate` / `capDeltaTmin`. -/
theorem robust3TminV_floor_width_uniform : ... := ...
```
U(1)-TRUE bookkeeping. Cost: one additive module on the Mac. It moves the Lean head demand from a gap of 0.402 per step to 0.0107 per step. This is the only η that route G can feed.

### 6.3 Outline O1-bridge: a Lean lemma provable today

```lean
/-- PROVABLE from `evenDecay_of_centredPowerDecayVC` (RG/Step0DobrushinUniform.lean:449) and
`twoStepFactor_of_even_decay` (Continuum/EvenDecayTwoStepFactor.lean:89).
Width-uniform centred power decay at the T_min crossover nome feeds the η-variant head. -/
theorem hfine_eta_of_centredDecay (q : Q') (hq0 : (0:Q') ≤ q)
    (h : ∀ W : Nat → Nat, CentredPowerDecayVC (robust3ScheduleTmin.nome_pos 1)
           (robust3ScheduleTmin.nome_lt_one 1) (W 1) q) :
    hfine_Tmin_779_eta_OPEN (q * q)

/-- Arithmetic for route G at γ = 137/1000: q = 9787/10000, q² ≤ 479/500. -/
theorem routeG_q_ok : Q'.mkPos 9787 10000 (by decide) * Q'.mkPos 9787 10000 (by decide)
    ≤ Q'.mkPos 479 500 (by decide) := by decide
```
(Check the nome index: `fineAtTmin W 0` uses nome index 0+0+1 = 1 = 779/1000.) Theorem G itself (Markov semigroups, Poisson clocks) is outside the repo's current vocabulary. It enters Lean as a named OPEN bridge `RouteG_BRIDGE_OPEN : HG_779 → ∀ W, CentredPowerDecayVC … q`, like `KPToFineAt_BRIDGE`, until a measure-free formulation exists.

Lemma G5's combinatorial core is decidable on bounded boxes:
```lean
/-- Every nonempty finite set of lattice links of ℤ⁴ whose touched vertices all have degree ≥ 2
has at least 4 links (girth of the hypercubic lattice). -/
theorem girth4 (S : List Link4) (hne : S ≠ []) (hdeg : ∀ v ∈ verts S, 2 ≤ degIn S v) : 4 ≤ S.length
```

### 6.4 Outline O3: the AF tail (ML2), explicit-constant RG (the only route for ML2)

1. **B1 (OPEN, research):** a one-step RG stability bound for the heat-kernel action with dyadic gauge-covariant blocking and *explicit* constants. Template: OpenAI Part I Thm 7.1, ‖E′‖ ≤ (C/L + ε_L(g)) ĝ^{11/5} + R_new(g) (non-explicit, odd L, cosine action).
2. **B2 (OPEN):** a block map Φ with ‖Φy‖ ≤ ‖y‖ in the completed reflected norms (`hupper`). Candidate: conditional expectation onto block-measurable observables. Its compatibility with the reflected form is unproved.
3. **B3 (OPEN):** coarse attainment: f_n ≤ δ_n + (1 − δ_n)c_n with δ₁ = 3.21·10⁻³, i.e. the blocked two-step factor tracks the fine one to relative O(g⁴).
4. **B4 (matching window):** B1's ḡ₀ must reach the join, i.e. AF control from the continuum down to the nome of step 1 of T_min. If ḡ₀ is smaller, the window [join, ḡ₀] must be covered by ML1-type gaps at more couplings.
5. **Falsification:** N7(a) MC: measure (f − c)/(1 − c) for a concrete 2×2 blocking at two adjacent AF nomes and compare with afGap²/10.
6. U(1)-FALSE (b₀ > 0). Feasibility 2.

### 6.5 Outline O4: analytic interpolation (P10), U(1)-false by construction

1. Z_{Λ,bc}(β) ≠ 0 for β in a complex tube around [0, 2.255], uniformly in Λ and boundary conditions (OPEN).
2. ⇒ strong spatial mixing (PROVED in the literature for finite spin spaces, as I recall; not read for this note; compact SU(2) OPEN).
3. ⇒ uniform clustering ⇒ `CentredPowerDecayVC` (as in Theorem A4).
4. U(1) control: the matched U(1) has its Coulomb transition at β_V ≈ 0.64 < 0.667, so its zeros approach the real segment: step 1 is U(1)-FALSE by construction.
5. Obstruction: step 1 is a uniform statement at intermediate coupling. Cluster expansion gives it only near β = 0. Feasibility 1.

### 6.6 Outline O5 (parked): gauge-quotient finite box (Theorem Â)

Kept as PROVED plumbing (U(1)-TRUE). Kill criteria K1–K3 are met at L, τ ≤ 8 (FINITE-BOX-QUOTIENT/TAIL). Reopen only with a bc-sup reduction or an ℓ¹ Helffer–Sjöstrand resolvent bound.

## 7. The single most promising next attack

**Route G, in this order:**
1. **Falsification first (box, ≤ 2 CPU-h; brief W1):** rerun §5.6 with an exact heat-bath kernel for the heat-kernel action (or a heat-bath/overrelaxation mixture, which can raise γ up to 8), in open bc at L = 9–13, with the matched U(1) control at the same sizes. Fit long-time slopes per mode. Go/no-go: SU(2) slowest-mode rate stays ≥ 0.137 with no downward L-trend, *and* U(1) falls with L.
2. **If go:** the Prover adds the additive η-variant module (§6.2), the bridge lemma (§6.3) and `RouteG_BRIDGE_OPEN`. That makes the chart's head input HG_779 (U(1)-FALSE, dynamic), with the transfer-matrix statement derived from it.
3. **Math:** attack HG by H2 + H3. First milestone, started in §5.5: the 2-link patch gap is 1 − ρ_max(η) ∈ [3.69·10⁻⁶, 1] for all η, and 0.527 at flat marginals. Next, maximise ρ_max over the 10 outside staples. A worst case → 1 kills H3 for small patches and redirects to H4/H5; a worst case ≥ 0.3 gives a usable local threshold to feed a Knabe-type criterion (H2).
4. ML2 (O3) in parallel only as reading/extraction (explicit ḡ₀), since it does not affect ML1.

## 8. Compute and resources

All jobs ran sequentially (one heavy job at a time), with prlimit --as = 1 GiB, OMP_NUM_THREADS = 1, python3 -P. Free memory (MemAvailable) was logged before each job.

| script | runs | CPU | peak RSS | notes |
|---|---|---|---|---|
| `rate_function.py` | 1 | 6.6 s | 11 MiB | exact-rational certificates (Fraction + interval checks) |
| `eta_variant_and_mgamma.py` | 1 | < 1 s | < 15 MiB | budget floors, m(γ)→η table, bridge check |
| `patch2_gap.py` | 1 | < 0.1 s | < 10 MiB | two-link patch gap bounds (§5.5) |
| `glauber_relax.py` (periodic, 4-hit) | 6 (L = 4, 6) | 984 s | 69.0 MiB | periodic L = 8 started and then killed after ~10 s by the queue (time budget; no output) |
| `glauber_relax_open.py` (open, 12-hit) | 7 (L = 5, 7, 9) | 2711 s | 51.0 MiB | queue finished 12:44 PM PST |
| `summarize_glauber.py` | — | < 1 s | — | → `glauber_summary.txt` |
| **total** | | **≈ 3700 s ≈ 1.03 CPU-h** | **69 MiB** | per job ≤ 556 s ≪ 2 CPU-h |

Free RAM at job starts was 3482–12953 MiB (it fluctuated because of other processes on the box). Load was 1.2–2.6. The runs took 11:23 AM–12:44 PM PST.

## 9. Worker briefs (one self-contained paragraph per top path)

**W1 — Route G falsification, decisive run (box compute; U(1)-FALSE test).** Lattice SU(2) in 4D, heat-kernel plaquette weight f(U) = Σ_s (s+1) w^{s(s+2)} χ_s(U) at w = 0.779, open (free) boundary on an L⁴ box. Implement the rate-1 random-scan single-link dynamics with an **exact heat-bath kernel** for this action, i.e. sample each link from its conditional law given the 6 staples. A Kennedy–Pendleton-type rejection sampler against the Wilson-like envelope, or inverse-CDF on the class angle after diagonalising the staple sum of the character-weighted staples, both work; verify detailed balance numerically on one link. Use the existing harness `computations/backchain_2026_11_29/glauber_relax_open.py` (observables: zero- and lowest-momentum modes of spin-½ and spin-1 plaquette characters; ρ(t) at t = 0.25–16 in units of mean updates per link; 10-bin errors) and `summarize_glauber.py`. Run L = 9, 11, 13 with ≥ 10× the current statistics. Run the matched U(1) control (Villain q = w³ = 0.4727 and q = e^{−1/2}, sin-flux probe) at the same L. Limits: ≤ 1 GiB, 1 thread, ≤ 2 CPU-h per job, one job at a time. **Go** if every SU(2) long-time slope stays ≥ 0.137 with no significant downward L-trend while U(1) stays below 0.137 at L ≥ 9. **Kill** if any SU(2) mode's rate falls like 1/L² or drops below 0.137. Current data: SU(2) 0.37–0.54 (±0.08) at L 5–9 (12-hit Metropolis); U(1) Coulomb 0.100 ± 0.025 at L 9.

**W2 — Route G Lean plumbing (Prover; Mathlib-free, axioms ⊆ {propext, Quot.sound}, no sorry).** Rebase onto current `origin/main` (419a2ac2). Add an additive module after `Robust3ScheduleTmin.lean` with:
- (i) `hfine_Tmin_779_eta_OPEN (η) := ∀ W, fineAtTmin W 0 η` and its monotonicity from `twoStepFactor_mono`;
- (ii) seed `19999/20000`, η = `479/500` and `budget_TminV_ok`, `floor_TminV_pos` by `decide` (floor = 517/225000000000);
- (iii) `robust3TminV_floor_width_uniform`, i.e. the T_min floor theorem with that seed via `r3_seedTmin_ge`;
- (iv) `hfine_eta_of_centredDecay`: width-uniform `CentredPowerDecayVC` at nome index 1 (w = 779/1000) with decay q ⇒ `hfine_Tmin_779_eta_OPEN (q*q)`, from `evenDecay_of_centredPowerDecayVC` (Step0DobrushinUniform.lean:449) and `twoStepFactor_of_even_decay` (EvenDecayTwoStepFactor.lean:89);
- (v) `routeG_q_ok : 9787/10000 * 9787/10000 ≤ 479/500`;
- (vi) a named OPEN bridge `RouteG_BRIDGE_OPEN : HG_779 → ∀ W, CentredPowerDecayVC … (9787/10000)`, with HG_779 stated as an opaque OPEN Prop.

Drafts are in §6.2–6.3 of this note. Nothing in it is gap content (U(1)-TRUE plumbing). It moves the Lean head demand from a gap of 0.402 to 0.0107 per step.

**W3 — HG analysis, local patch gaps (paper + small exact computations; H3 of §5.5).** Setting: the single-link heat-bath generator −L = Σ_ℓ (I − E_ℓ) on L²(μ) for 4D SU(2) at w = 0.779, a sum of commuting-when-disjoint projections (frustration-free). Goal: decide whether the gap of a fixed small patch (2, 3, 4 links, then a plaquette's 4 links plus neighbours) is bounded below uniformly over outside configurations η. Proved so far: the 2-link patch gap equals 1 − ρ_max(U₁,U₂|η), is ≥ r² = 3.69·10⁻⁶ for all η (r = f_min/f_max), and equals 1 − w³ = 0.527 for flat marginals. Task:
- (a) numerically maximise ρ_max over the 10 outside staples (discretise SU(2) by a fine grid or use a spectral basis of spin ≤ 4; the maximal correlation is the second singular value of the normalised joint density);
- (b) if the worst case stays ≥ 0.3, state and try to prove an explicit lower bound and move to 4-link patches;
- (c) if the worst case → 0, exhibit the bad η and assess whether it has positive μ-probability in a way that blocks a typical-bc argument.

Then read a Knabe-type finite-size criterion in full (Knabe 1988; Gosset–Mozgunov 2016; Lemm–Mozgunov 2019) and state what local threshold it needs for this D = 4 projection sum. The ROL/spectral-independence theorems need care: ROL Cor. 6.5 gives only polynomial gaps. Tag everything U(1)-TRUE/FALSE. U(1) must fail at large patches (photon), so any proved uniform bound must use a non-abelian input.

**W4 — AF tail ML2 (reading + extraction; U(1)-FALSE).** The repo's T_min floor theorem needs, on every AF step n ≥ 1, a norm-nonexpanding block map Φ (`hupper`) and coarse attainment f_n ≤ δ_n + (1 − δ_n)c_n with δ_n = afGap(5+n)²/10, afGap(j) = 234.982/(121 j + 51·Nat.log2(j+1) + 484), first value δ₁ = 3.21·10⁻³. Read in full the OpenAI/KITP Part I RG stability theorem (Thm 7.1, ‖E′‖ ≤ (C/L + ε_L(g)) ĝ^{11/5} + R_new(g)) and Bałaban's small-field/large-field papers it relies on. Extract every constant needed to make the one-step bound explicit for the heat-kernel action with dyadic blocking. Report the resulting ḡ₀ (the largest coupling where UV control holds) and compare it with the T_min join coupling (w = 0.779 at step 0; the AF nomes of steps n ≥ 1). Also design the N7(a) Monte Carlo test: measure (f − c)/(1 − c) for a concrete 2×2 blocking at two adjacent AF nomes and compare with afGap²/10. Do not rely on any cited result without reading it in full. Mark choice/Mathlib dependencies.

**W5 — Analytic interpolation P10 (paper; U(1)-FALSE by construction; low feasibility).** Question: is Z_{Λ,bc}(β) zero-free in a complex neighbourhood of the real segment β ∈ [0, 2.255] (4D SU(2) heat-kernel action, w ∈ [0, 0.779]) uniformly in finite boxes Λ and boundary conditions? If yes, then by Barvinok/Patel–Regts-type interpolation plus a zero-free ⇒ strong-spatial-mixing theorem (read in full and check whether it extends from finite to compact spin spaces), one gets uniform clustering and hence `CentredPowerDecayVC`. Deliverables:
- the largest |β| disc where a polymer/cluster expansion gives zero-freeness with explicit constants (expected far below 2.255);
- a numerical scan of Lee–Yang-type zeros of small-box partition functions (character-expansion truncation) to see whether zeros approach the real axis below β = 2.255;
- the matched U(1) control at Villain β_V ≈ 0.64–0.67, where zeros must approach.

## 10. Integration note

This branch is based on 49f38682. `origin/main` has since moved to 419a2ac2, so **the Prover must cherry-pick** the single commit of this branch onto current main; do not merge the stale base. The commit only adds new files (`audits/BACKCHAIN-CLAY-2026-11-29.md`, `computations/backchain_2026_11_29/*`), so no conflicts are expected. No existing audit, Lean file or `docs/pdf_references` was changed.

## Errata and Lean status (2026-11-29, Prover; original text above is unchanged)

The drafts of §6.2 and §6.3 were checked in `lean/YMGap/RG/RouteG.lean` (Mac build, zero warnings, every new declaration's axioms within {propext, Quot.sound}; local commit, not pushed). Line 8 ("machine-checked by this note: nothing") remains true of the note itself; the module checks the following.

**Confirmed as written (arithmetic):** `budget_TminV_ok` (`η = 479/500`, `s = 19999/20000`, `η + B < s`), `floor_TminV_pos`, and the exact floor `(1 − s)(s − η − B) = 517/225000000000` (`floor_TminV_value`), all by `decide`; `routeG_q_ok` (`(9787/10000)² ≤ 479/500`).

**Corrections to the drafts:**
1. §6.3 `hfine_eta_of_centredDecay`: the hypothesis must be `0 < q`, not `0 ≤ q`. `evenDecay_of_centredPowerDecayVC` requires `0 < q`, and it cannot be dropped, because `q = 0` would need `η = 0`. The module states it with `0 < q`. The lemma's `hw0`/`hw1` arguments are explicit (nome index `0+0+1`, definitionally `1`).
2. §6.2 `hfine_Tmin_eta_mono`: `twoStepFactor_mono` takes no `0 ≤ η` argument (signature `(hw0 hw1 width) {f f'} (h : f ≤ f')`), so `h0` is unnecessary and `hfine_Tmin_eta_mono` needs only `η ≤ η'`.
3. §6.2 `robust3TminV_floor_width_uniform` (left as `...` in the draft) is proved, not by instantiating `robust3Tmin_floor_width_uniform` (which is fixed at `η = 1/5`, `etaTmin`, `capDeltaTmin`, `eTmin`, seed `timeRate`), but by a parallel version `etaTminV`, `capDeltaTminV`; step data and `scaleChain_crossover_floor_off` are the same, the seed comes from `r3_seedTmin_ge` and `seedV_ge_timeRate`.

**Additions (not in the note):**
- §5.2 Lemma G2: `φ_s − φ_t = (u + 1/u − 2)² ≥ 0` for `u = e^{a/2}`, so `max{φ_s, φ_t} = φ_s`, i.e. `φ(a) = 12 + 2e^{a/2} + e^{a} + 2e^{−a/2} + e^{−a}` as in the headline. The module uses `max` of the two rational upper bounds anyway.
- §5.3 bridge rational: a division-free rational certificate `RouteGCertArith γ a q` (with `Nn = γa`, `D = γ + Φ`, `Φ ≥ φ(a)` from exact rational Taylor sums): `D³ ≤ q (D³ + 2 Nn D² + 2 Nn² D + (4/3) Nn³)`. It holds at `(137/1000, 12/5, 9787/10000)` and **fails** at `q = 9786/10000`: the true `e^{−2m} = 0.978666`, so the margin to the certified `q` is `3.4·10⁻⁵`. The exponential bounds (`expLoQ x ≤ e^x ≤ expUpQ x`) are exact rational arithmetic in Lean but the real-analysis inequalities themselves are not formalised (no real exponential used).
- `RouteG_BRIDGE_OPEN HG` takes the head `HG` as an abstract predicate; Theorem G's content (Markov semigroup, Poisson clocks, light cone) has no vocabulary in the library. `hfine_eta_of_routeG` and `routeG_floor_width_uniform` compose the OPEN bridge and OPEN head with the proved pieces.

**Not done:** `girth4` (Lemma G5 combinatorics), Lemmas G1–G3, and the identifications G1/G2. The `girth4` draft in §6.3 is unchecked.
