# Backchain, second pass: Clay → current frontier (Dec 1 2026)

Base: local branch `backchain-2026-12-01` (from 60268dd7); frontier state = origin/main 19a0b281 + `pinned-half-2026-11-30`
(3a2b7743, /workspace/ladder_wt). Plumber Lean branch `plumb-pinned-2026-11-30` (667c34b7) is on darthur's Mac and is
**not verified here**; items sourced only from it are tagged "(plumber, unverified)". Supersedes nothing: the Nov 29 note
`audits/BACKCHAIN-CLAY-2026-11-29.md` stays as is. Prover: cherry-pick this commit onto 19a0b281 if wanted.

Tags: PROVED-LEAN (kernel-checked, Mathlib-free, axioms ⊆ {propext, Quot.sound}), PROVED-PAPER (written proof, not
formalised), CERTIFIED-NUMERIC (rigorous rational/interval certificate), NUMERIC (floating evidence), OPEN, KNOWN-HARD
(open in the literature). U(1)-true = statement also holds for U(1) (so it cannot by itself carry the non-abelian physics);
U(1)-false = fails for U(1) (so any proof must use non-abelian input).

---------------------------------------------------------------------------------------------------------------------
## 1. The backward chain (ledger)

| id | link | needs | tag | U(1) |
|---|---|---|---|---|
| C0 | Clay: ∀ compact simple G, quantum YM on ℝ⁴ satisfying OS/Wightman, Δ>0 | C1, C2 | KNOWN-HARD | — |
| C1 | pass from SU(2) to every compact simple G | group-blind lemmas transfer; base certificates per G; IF per G | OPEN | — |
| C2 | SU(2): OS axioms, nontrivial, local gauge-invariant fields with AF short-distance behaviour, spec ⊂ {0}∪[Δ,∞) | C3 + OS reconstruction | KNOWN-HARD | U(1)-false |
| C3 | continuum limit a→0 with gap in physical units: m_latt(β) ≥ c·a(β)·Λ_YM uniformly as β→∞ | ML2 (uniform-in-β, RG), ML3 (spacing/limits), ML1 at some β | KNOWN-HARD | U(1)-false |
| ML2 | UV: Bałaban-type multiscale RG with explicit constants, from β=∞ down to an intermediate coupling β_*; output = effective action in a neighbourhood N(β_*) of a reference lattice action | — | KNOWN-HARD (Bałaban: UV stability on finite tori, no explicit constants) | U(1)-true for UV part |
| J | JOIN: a fixed-coupling infinite-volume gap that is ROBUST on N(β_*) (all effective actions RG can hand over), not just at one action | ML1-robust | OPEN | U(1)-false |
| ML1 | infinite-volume lattice gap at ONE coupling (heat-kernel action, nome w=0.779): TS779 ∀W | R1 | OPEN | U(1)-false |
| SC | strong-coupling lattice gap (small β), cluster expansion / Bakry–Émery | — | PROVED-PAPER (OS-type; Shen–Zhu–Zhu stochastic-analysis version recalled, not re-read this pass) | U(1)-true (!) |
| F0 | `hfine_Tmin_779_eta_OPEN η ⇔ ∀w, TS779 w η`; any η<0.958 ⇔ m≥0.01073/step (0.4024 for η=1/5) | — | PROVED-LEAN (origin/main) | — |
| F1 | W0: `TS779 0 a` from `Width0VacuumNull_OPEN` | — | OPEN (Lean placeholder) | — |
| F2 | W1: `TS779 1 (337/100000)` from W1SpectralModel (MatrixBlock, interlace, BlockSchur, FaceTrunc, G1/G2) | W1CertRational | OPEN structure; W1CertRational PROVED-LEAN (C' ≥ 48); 322×322 PSD cert kernel-checked with float/Frobenius/Courant–Fischer gaps (plumber, unverified) | U(1)-true |
| R1 | g(B;P) ≥ min(g(B₁;P₁∪Σ), g(B₂;P₂∪Σ), m^Σ_*) ⇒ TS779 W max(337e-5, e^{−4m0}) from BASE(m0)∧IF(m0) | BASE, IF | PROVED-PAPER (group-blind); box split / bridge ts779_to_box (plumber, unverified) | U(1)-true |
| BASE | pinned unit cube, every nonempty pinned-face pattern P, trajectory-uniform, rate ≥ m0=0.01073 | patterns | partly CERTIFIED | U(1)-true |
| B∅ | P∅ | — | CERTIFIED-NUMERIC m ≥ 1.42 | U(1)-true |
| B4a | P4adj | — | CERTIFIED-NUMERIC m ≥ 0.01561 (η ≤ 0.939457, ρ*=3903/250000); Lean wrapper P4adjTauBound_TRUSTED (plumber) | U(1)-true |
| B7 | P7 half-square | — | CERTIFIED-NUMERIC | U(1)-true |
| B2o | P2opp | — | OPEN: Birkhoff 2-step ~3e-5, 8-step ceiling ~0.06 (sampled), L² trajectory rate ≥0.136 (numeric, steering); slow mode = Stab gauge direction (proved); unavoidable in gluing trees (proved) | U(1)-true |
| B3U | P3U | — | OPEN: 2-step 0.0076 (numeric, fails) | U(1)-true |
| Bx | P3corner, P2adj, P1 (interior vertices) | — | OPEN | U(1)-true |
| CAP | A3: certificates valid for ARBITRARY reweights are capped at τ_B(K)=tanh(Δ/4) (P4adj cap rate 0.00384 < 0.01073); sup of maximal correlation over reweights = Birkhoff; Birkhoff extensive in #links | — | PROVED-PAPER | — |
| IF | interface covariance decay of E[F|ζ_Σ], E[G_t|ζ_Σ], uniform over trajectories, all boxes of the gluing tree, rate m0 | — | OPEN (non-abelian core) | U(1)-false, but only for W ≳ 293 |

### Where the lattice route stops
Even a complete proof of ML1 (TS779 ∀W) gives: a positive transfer-matrix gap, uniform in the spatial width, at ONE coupling
(nome w=0.779, i.e. one fixed lattice spacing in units of Λ_YM). That is a statement about one lattice theory, not a QFT
on ℝ⁴. The continuum (C3) requires the gap at all β→∞ in physical units, which is a multiscale RG statement (ML2) plus a
JOIN (J): the fixed-coupling theorem must hold on the whole neighbourhood N(β_*) of actions the RG can deliver at the
handover scale. Hence the honest decomposition is C0 ⇐ C1 ∧ OS ∧ ML2 ∧ J, and our frontier only addresses ML1 ⊂ J.
Two consequences: (i) every BASE/IF certificate should be stated for an action neighbourhood (sup over a box of
character coefficients), not a point; (ii) ML2 is required on any route — no lattice-only path reaches Clay.

---------------------------------------------------------------------------------------------------------------------
## 2. Path brainstorm (ranked by p(success) × progress per effort)

Scores are subjective; p = probability the route closes ITS OWN link within months; v = fraction of the remaining
Clay distance it removes.

| # | route | closes | p | v | score | no-go it hits |
|---|---|---|---|---|---|---|
| A | R1 ladder, BASE via Lipschitz-cone L² maximal correlation (NEW) | BASE | 0.45 | low-mid (BASE is U(1)-true, so "easy half") | 1st | CAP theorem is avoided only if Doob reweights' Lipschitz structure is used; still polynomially extensive (§4); residual Stab gauge zero modes must be quotiented |
| B | R1 ladder, IF via multiscale finite-size bootstrap with a U(1)-failing threshold (vortex/centre input) | IF ⇒ ML1 | 0.08 | high | 2nd | conservation of difficulty: no certificate at W ≲ 293 can separate SU(2) from U(1); needs a scale-recursive inequality whose fixed point fails for U(1) |
| C | Annealed R1 + large deviations of interface process, rate from twist free energy | IF | 0.05 | high | 3rd | B2: no known "vortex free energy ⇒ gap"; Kovács–Tomboulis is sufficiency for confinement only; F_tw→0 under confinement weakens the twist adversary but no theorem |
| D | Dimensional induction: induced 3D interface model with exponentially decaying interactions | IF | 0.05 | high | 4th | U(1) induced action long-range (photon); Göpfert–Mack does not transfer; needs input that halves are gapped (circular unless inductive in W) |
| E | ML2: explicit-constant Bałaban/RG + robust join J | ML2, J | 0.03 | essential | 5th (necessary anyway) | KNOWN-HARD; size of N(β_*) must overlap a certifiable region |
| F | Gauge-invariant Dobrushin–Shlosman / Martinelli–Olivieri finite-size criterion | ML1 | 0.04 | high | 6th | criterion unproved for gauge theories; residual temporal-gauge zero modes |
| G | Route G (Glauber dynamic gap γ≥0.137 ⇒ η) | ML1 | 0.02 | high | demoted | W1 heat-bath marginal (E1 0.13–0.22); Knabe needs n≳14 (tesseract ≤0.41<0.5) |
| H | Strong coupling + continuation in β | ML1 at small β only | 0.9 / 0.01 | low | — | strong-coupling results are U(1)-true ⇒ cannot cross a phase boundary for U(1); for SU(2) no transition expected but no analyticity tool |
| I | Chessboard / reflection-positivity estimates on vortex events (Fröhlich–Israel–Lieb–Simon style) feeding IF | IF | 0.03 | mid | unconventional | chessboard controls "bad" events at strong/weak extremes; intermediate β gives no small parameter |
| J' | Random-surface / Peter–Weyl representation (positive heat-kernel character coefficients) and disagreement percolation | IF or ML1 | 0.02 | mid | unconventional | known results (Chatterjee–Jafarov, Cao–Park–Sheffield) are strong-coupling / large-N |
| K | Stochastic quantisation (Chandra–Chevyrev–Hairer–Shen) | C2 | ~0 | — | — | 4D is critical, not subcritical |
| L | Adopt an external existence result (e.g. the OpenAI/Bałaban programme) | ML2 | policy | — | — | not ours to cite until written and read in full |
| M | Whole box treated as a time-Markov chain with Lipschitz reweights (Route A at n≈3W³) | ML1 | 0 | — | — | MUST fail: group-blind ⇒ would prove a U(1) gap. Sanity check that Route A's lemma has to be extensive in n (it is: §4) |

Varying assumptions (high-perplexity generation): change the coupling (H), the group (SO(3)/centre-free: vortex mechanism
differs, IF's non-abelian input would be centre-blind — useful test case), the dimension (D), the norm (L² vs Hilbert
projective: A), the observable class (gauge-invariant only: A's gauge caveat, F), the measure (annealed vs quenched: C),
the dynamics (G, K), the representation (J'). Only A changes the BASE picture; nothing changes the IF/ML2 picture.

---------------------------------------------------------------------------------------------------------------------
## 3. Proof outlines

### O-1 (top). BASE from Lipschitz-cone maximal correlation  [group-blind, U(1)-true]
Setting: pinned unit cube with pattern P, n_P dynamic links per time slice, trajectory ζ on the pinned faces, heat-kernel
step k (nome q = w³ = 0.472729139), plaquette weights D_u (contain ζ_u).

- L1 (Markov structure). Conditional on ζ and the pinned boundary, the slice process X_u is a time-inhomogeneous Markov
  chain with one-step joint law p_u(x,y) ∝ A_u(x) K(x,y) B_{u+1}(y), A_u = D_u·(Kᵀ A_{u−1}), B_u = D_u·(K B_{u+1}).
  PROVED-PAPER (standard transfer-matrix algebra); Lean-certifiable (finite products, no analysis).
- L2 (Lipschitz propagation). With d₁ = Σ_links geodesic distance, log A_u, log B_u are d₁-Lipschitz with constant
  Λ = L_K + L_D, L_K = sup|∂ log k| (U(1): 1.4230 at q), L_D = (#plaquettes per link)·sup|∂ S_pl|. Proof: log of a mixture
  of L_K-log-Lipschitz kernels is L_K-Lipschitz; multiplying by D adds L_D. Independent of u, ζ, n. PROVED-PAPER; Lean-able
  given a Lipschitz bound for log k (rational character sum + tail).
- L3 (submultiplicativity). For a Markov chain X_0→…→X_t, ρ(X_0,X_t) ≤ ∏ ρ(X_u,X_{u+1}) (Rényi/Witsenhausen maximal
  correlation), hence |Cov(F(X_0),G(X_t)|ζ)| ≤ (ρ*)^t ‖F‖₂‖G‖₂ with ρ* := sup_u ρ(X_u,X_{u+1}). PROVED-PAPER (classical).
- L4 (core). ρ*(P,Λ) := sup{ρ_max(αKβ) : log α, log β Λ-Lipschitz, Stab_P-invariant} ≤ e^{−m0} = 0.989328 (m0 = 0.01073),
  for every open pattern (P2opp, P3U, P3corner, P2adj, P1). OPEN — the hardest step of O-1.
- L5 (assembly). L1–L4 ⇒ BASE(m0) uniformly in trajectories ⇒ with R1 and IF: TS779. PROVED-PAPER given L4.

Why this escapes the CAP theorem: CAP's extremal reweights are 2-point / infinitely sharp; L2 shows the actual Doob reweights
are Λ-Lipschitz, so the relevant sup is over a much smaller cone. The Hilbert projective metric on Lipschitz cones (Liverani)
remains extensive (sup/inf ~ e^{Λπ n}); the L² maximal correlation is the right object because it tensorises.

Hardest step, stated precisely (LCMC conjecture): there is c(Λ) > 0 with
    1 − ρ*(P,Λ) ≥ c(Λ)/n_P     for all patterns, Λ ≤ 3 L_K,
and for the BASE patterns (n_P ≤ 12) c(Λ)/n_P ≥ 1 − e^{−0.01073} ≈ 0.01067, i.e. c ≥ 0.128 suffices.
Numeric (U(1), §4): the gradient reweight gives n(1−ρ) ≈ 0.64–0.92, i.e. c ≈ 0.68 at Λ = 3L_K — margin ≈ 5×.
Polynomial (not exponential) degradation is FORCED: route M shows any n-uniform bound would prove a U(1) gap.
Gauge caveat: the gradient extremiser's slow mode is the collective rotation; where that is a residual Stab gauge direction
(P2opp) it must be quotiented, which can only help (restricting to invariant σ-algebras lowers ρ).
Candidate rigorous tools for L4: (a) Poincaré inequality for e^{−V} with V Lipschitz on SU(2)^n using positive Ricci
curvature and a localisation (Bakry–Émery + bounded perturbation on balls of radius √s only); (b) block-decomposition of
the two-step Dirichlet form (collective mode vs. differences) — the 1/n is the collective mode's step size; (c) for n_P ≤ 12
a computer-assisted bound via a finite family of test-reweights + Lipschitz-continuity of ρ in (α,β) — needs a compactness
modulus, open.

### O-2. IF by a multiscale bootstrap with a U(1)-failing threshold  [U(1)-false]
- M1 (finite-size seed). At width L0, the conditional interface covariance ε(L0) := sup_ζ |Cov(E[F|ζ_Σ],E[G_t|ζ_Σ])|·e^{m0 t}
  ≤ ε_* — CERTIFIED-NUMERIC candidate; U(1)-true at L0 ≲ 100 (photon breaks only at W≈293).
- M2 (non-abelian input). Twist free energy F_tw(L0) ≥ F_* (centre vortex suppression), certifiable by MC + rigorous
  reweighting bounds; U(1)-false.
- M3 (recursion). ε(2L) ≤ C·ε(L)² + C·e^{−F_tw(L)} and F_tw(2L) ≥ 2F_tw(L) − C' (renormalisation-type inequality). OPEN;
  must FAIL for U(1) (F_tw ≡ 0) — this is the built-in group test.
- M4 ⇒ IF(m0) for all W. Hardest step: M3, specifically proving that vortex suppression controls the interface conditional
  expectation (this is B2/B3, the vortex/DS-mixing conjecture). No-go: no known implication VF ⇒ gap.

### O-3. JOIN: robust ML1 + ML2  [required for Clay]
- J1: restate BASE/IF/W1 certificates on a box N of character coefficients around the heat-kernel point (all certificates are
  continuous in coefficients; CERTIFIED-NUMERIC with interval arithmetic). Cheap upgrade, do now.
- J2: ML2 with explicit constants landing in N. KNOWN-HARD.
- J3: OS reconstruction + fields + Δ in physical units. KNOWN-HARD but "standard" after J2.

### O-4 (fallback for IF). Dimensional induction
- D1: integrate out the two gapped halves (BASE + induction hypothesis at width W/2) ⇒ induced 3D interface model with
  interactions decaying at rate ≥ m0. D2: if induced interactions are short-range-dominated (U(1)-false), gap of 3D model by
  cluster expansion. Hardest step: D2's dominance, equivalent in difficulty to O-2 M3.

---------------------------------------------------------------------------------------------------------------------
## 4. Computations (cheap, ≤20 CPU-min, ≤1 GiB, OMP_NUM_THREADS=1, python3 -P)

`computations/backchain_2026_12_01/lipschitz_cap.py` (random search + hill-climb over McShane-cone reweights, U(1)^n, q=0.472729139):

| n | Λ | max ρ found | rate | Birkhoff cap τ (rate) |
|---|---|---|---|---|
| 1 | 1·L_K | 0.6520 | 0.4277 | 0.8617 (0.1488) |
| 1 | 3·L_K | 0.8060 | 0.2157 | 0.8617 (0.1488) |
| 2 | 1·L_K | 0.7068 | 0.3469 | 0.989029 (0.01103) |
| 2 | 3·L_K | 0.8089 | 0.2120 | 0.989029 (0.01103) |
| 3 | 1·L_K | 0.7067 | 0.3472 | 0.999181 (0.00082) |
| 3 | 3·L_K | 0.7469 | 0.2918 | 0.999181 (0.00082) |
(584 s CPU, 160 MiB, free RAM 10.6 GB at start.)

`lipschitz_gradient.py` (alignment reweight −Λ_g Σ_ring d(z_a,z_b), Lipschitz constant Λ per link):

| Λ | n=1 | n=2 | n=3 | n=4 | n(1−ρ) at n=4 |
|---|---|---|---|---|---|
| 1·L_K | 0.4727 | 0.6534 | 0.7287 | 0.7694 | 0.922 |
| 3·L_K | 0.4727 | 0.6817 | 0.7764 | 0.8289 | 0.684 |
(40.5 s CPU, 556 MiB; grids N=64/32/16/7, n=4 coarse.)

Reading (honest):
1. The random-search result "no growth with n" was WRONG as a statement about the sup: the structured gradient reweight beats it
   at n=3 (0.7287 > 0.7067 at Λ=L_K) and grows with n.
2. Growth is polynomial: n(1−ρ) ≈ 0.68 roughly constant at Λ=3L_K (n=2..4), i.e. ρ ≈ 1 − 0.68/n, versus Birkhoff 1−τ ≈ e^{−cn}.
3. At n=12 the polynomial law predicts rate ≈ 0.057 ≫ 0.01073 (U(1)); Birkhoff gives < 1e-8. This is the quantitative content of
   Route A. All values are lower bounds on the sup (heuristic search); SU(2) untested; gauge quotient not applied.

Next cheap computations (in order): (i) SU(2) version of the gradient reweight at n=2,3 (Peter–Weyl truncation j≤3/2);
(ii) gradient + McShane hybrid search at n=4,5 to look for super-polynomial growth; (iii) P2opp with Stab quotient.

---------------------------------------------------------------------------------------------------------------------
## 5. What is new vs Nov 29
- Ledger now ends at R1 = BASE ∧ IF (pinned-half work), with CAP theorem explaining why reweight-uniform certificates stall.
- NEW: Lipschitz-cone L² maximal-correlation route for BASE (L1–L5), with the hardest step reduced to one inequality (LCMC,
  c ≥ 0.128 suffices for n_P ≤ 12) and numeric c ≈ 0.68 (U(1)).
- NEW: forced polynomial extensivity (route M sanity check) — any BASE lemma that is n-uniform is false.
- IF is U(1)-false only asymptotically (W≈293): finite certificates cannot separate groups ⇒ IF must be a recursion whose
  fixed point fails for U(1) (O-2 M3); "conservation of difficulty".
- JOIN made explicit: ML1 must be robust on an action neighbourhood; J1 is a cheap upgrade of all existing certificates.
- Route G demoted (W1 marginal, Knabe n≳14).
