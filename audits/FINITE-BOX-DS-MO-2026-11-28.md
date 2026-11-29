# FINITE-BOX-DS-MO: a Dobrushin–Shlosman / Martinelli–Olivieri finite-box criterion for `hfine_Tmin_779_OPEN` (2026-11-28)

Requested by darthur (t358u: "move forward with this"; t359u: "I want to move the math forward").
- Base: `origin/main` b4b81977. This note does not depend on the Prover's local `eea295b2`.
- Box only, no Lean on the box. Lean-ready statements are in `audits/FINITE-BOX-DS-MO-lean-draft.md` (markdown) for the Prover.
- Scripts: `computations/finite_box_2026_11_28/`.
- "DIRECT-779" means `audits/DIRECT-779-2026-11-28.md` on local branch `direct-779-2026-11-28` (a0f49447). It is not in this branch's tree.
- Status labels: **PROVED** (paper proof in this note, or already in the repo, cited), **COMPUTED-CERT** (exact rational), **COMPUTED-MC** (heuristic, ±σ), **CONJECTURE**, **OPEN**.
- Every lemma carries a U(1) tag: U(1)-TRUE (holds verbatim for the matched U(1), so it is not non-abelian content) or U(1)-FALSE.

## 0. Verdict

1. **The missing implication is now PROVED** (paper level, §3, Theorem A).
   - A finite-box condition DS-COB(V, R, α) on the temporal-gauge slab, using DOB-COB one-sided cocycle weights W_xy = R^{t_x−t_y} = g_x h_y, implies `hfine_Tmin` at η = R⁻⁴, for every width W.
   - The proof is self-contained: path coupling for the random-translate block heat bath, a boundary comparison, the Markov property, and the repo's spectral bridge (`evenDecay_of_centredPowerDecayVC`, `twoStepFactor_of_even_decay`), plus a closure step.
   - It needs neither reflection positivity nor any small coupling.
   - Two Lean-side identification gaps (G1, G2, §3.5) are flagged for the Prover.
   - Theorem A is **U(1)-TRUE**: it is sound plumbing, not non-abelian content.
2. **The finite condition itself is OPEN, and at every block size we could test it fails.**
   - Exact rational (COMPUTED-CERT): any single-link block has DS sum ≥ (14/6)·m₁ = **2.0168** for SU(2) in temporal gauge. Here m₁ = E_{f⁶}[½ tr U] = 0.8643623676, and k₁ = m₁/6 holds exactly. The full 4D formulation gives ≥ 3m₁ = 2.5931. U(1): 2.0592 / 2.6476.
   - MC (COMPUTED-MC) gives lower bounds on the DS sum with identity boundary for blocks [0,L]³ × τ. They **grow** with block size: SU(2) Y_low = 2.05 (L=0) → 2.44 (L=1, τ=1) → 3.08 (τ=2) → 4.10 (τ=4) → 3.61 (L=2, τ=1) → 5.26 (L=2, τ=2) → 8.6 (L=2, τ=4) → 9.73 (L=3, τ=2) (table §5).
   - U(1) gives equal (single link) or *smaller* numbers (L=3, τ=2: 4.13 vs SU(2) 9.73). The functional separates the groups only in the **wrong** direction: SU(2) looks harder, not easier, consistent with its 3-dimensional static-gauge mode versus 1 for U(1). There is no separation in the direction a non-abelian gap proof would need.
   - Mechanism (PROVED structure, §4): the residual static gauge symmetry of temporal gauge. A boundary rotation at a spatial vertex x is fed in through two time-copies but drags the whole τ-column at x, and the identity boundary pins the block into an ordered, small-field state.
3. **U(1) control** (§6):
   - Theorem A applies verbatim to U(1). Hence, if matched U(1) (Villain β_V = 0.667) is in the Coulomb phase, DS-COB must FAIL for U(1) at every finite block and every R > 1. That is the U(1)-FALSE content, and it sits entirely in the finite condition.
   - The Coulomb phase at β_V = 0.667 is numerically established but rigorous only at large β_V (Guth, Fröhlich–Spencer), so this is a CONJECTURE-level control.
   - The expected U(1) failure (photon, λ₁⁴ > 1/5 from W = 7 and > 0.958 from W ≈ 293) is a long-distance effect, invisible at certifiable block sizes.
4. **Feasibility** (§7): a rigorous certificate needs a sup over boundary data of dimension 3·|∂V| (≥ 42 already for one link), together with W1 couplings. Brute force is infeasible on the box and on the Mac at every block size, and an analytic sup-reduction lemma does not exist.
5. **Kill criteria K1 and K3 (§8) are met for the temporal-gauge link-metric form of the criterion.** The route survives only through a reformulation that removes the static-gauge soft mode (§9). That reformulation is the next math step, and it is OPEN.

## 1. Target (from the Lean; see DIRECT-779 §1)

- `fineAt(W, w = 0.779, η)` ⇔ ∀ y ∈ VacuumComplement: B(T²y, T²y) ≤ η·B(y,y) ⇔ λ₁(W)⁴ ≤ η.
  - λ₁(W) is the top of the spectrum, on the vacuum complement, of the positive self-adjoint transfer operator.
  - The operator acts on the OS space of gauge-invariant Wilson-loop polynomials of 4D SU(2) heat-kernel LGT (`coeffW w s = (s+1) w^{s(s+2)}`) on the free-bc spatial box [0,W]³, with infinite time.
- Equivalently, m_W := −log λ₁(W) ≥ −(log η)/4: **0.402 at η = 1/5, 0.0107 at η = 0.958.** η = 0.958 is the weakest demand.
- Repo bridge (**PROVED in repo**): `CentredPowerDecayVC hw0 hw1 width q` (∀ y ∃ C ∀ n, B(y, T^{2n} y) ≤ C·qⁿ) ⇒ `WilsonVacuumSqTwoStepFactor … (q·q)`. The route is `evenDecay_of_centredPowerDecayVC` (`RG/Step0DobrushinUniform.lean:449`), then `twoStepFactor_of_even_decay` (`Continuum/EvenDecayTwoStepFactor.lean:89`).
  - So per-lattice-step covariance decay R⁻ⁿ gives q = R⁻² and η = R⁻⁴.
  - **η = 0.958 ⇔ R = 0.958^{−1/4} = 1.01079.** η = 1/5 ⇔ R = 5^{1/4} = 1.49535.
- The prefactor C may depend on y and on W. Only the rate must be W-uniform. This is what makes a finite-box criterion sufficient.

## 2. The finite-box condition DS-COB(V, R, α)

**Spin system.** Temporal gauge on the slab Λ = [0,W]³ × [−T, T] with free spatial bc.
- Variables: the spatial links σ_x ∈ SU(2), metric d = geodesic on S³, diameter π.
- Weight: Π_{spatial p} f(U_p) · Π_{ℓ,t} f(U_ℓ(t) U_ℓ(t+1)⁻¹), with f = Σ_s (s+1) w^{s(s+2)} χ_s.
- The interaction is finite range: each link lies in ≤ 4 spatial plaquettes plus 2 kinetic ones.
- Temporal gauge on a finite slab is an exact rewriting for gauge-invariant observables. It is the repo's own carrier (TB-DOB / SLICE-AMP).

**Weights (DOB-COB).** w_x = R^{t_x}, and W_xy = w_x/w_y = R^{t_x−t_y} = g_x·h_y with g = R^{t}, h = R^{−t}, g·h = 1 on the diagonal. This is exactly `DobrushinCocycle.cocycleW`, and it is sub-multiplicative (`cocycleW_sub`).

**Blocks.** Fix a box shape V ⊂ ℤ³ × ℤ: the spatial links of a closed spatial box [0,L]³ at times 0..τ−1 (L = 0: a single spatial link per time).
- 𝒱 is the finite family of all truncations (V + a) ∩ Λ′, where Λ′ ranges over the slab and its time half-slabs.
- This family is finite and independent of W for W ≥ 2L+1. Smaller W add finitely many further shapes.

**Influence.** For a truncated block B ∈ 𝒱, a link z ∉ B sharing a plaquette with B, and boundary data η, η′ outside B differing only at z:

> K_B(z) := sup_{η,η′} W1_{ρ_w}( μ_B^η , μ_B^{η′} ) / ( w_z · d(η_z, η′_z) ),  ρ_w(σ,σ′) = Σ_{x∈B} w_x d(σ_x, σ′_x).

μ_B^η is the conditional (heat-bath) law on B. The ratio w_x/w_z = R^{t_x−t_z} penalises influence travelling forward in time.

**DS-COB(V, R, α).** For every link y of every slab (or half-slab) Λ′:

> Σ_{a : y ∉ B_a, B_a adjacent to y} K_{B_a}(y) ≤ α·|V|,  with α < 1.

- In the bulk this is the classical Dobrushin–Shlosman form Σ_{z∈∂V} K_V(z) ≤ α|V|.
- Near free faces and time cuts it is the same sum over the finitely many truncated shapes.

This is a **finite** condition: finitely many block shapes, finitely many boundary positions z, and a sup over a compact finite-dimensional space of boundary data. The sup is taken over **all** boundary data, which is what makes it a complete-analyticity / strong-mixing type condition rather than a typical-case one.

## 3. Theorem A (PROVED, paper proof): DS-COB(V, R, α) ⇒ `hfine_Tmin` at η = R⁻⁴, for every W

Fix W and T. Let A be the set of translates with (V+a) ∩ Λ ≠ ∅, and B_a := (V+a) ∩ Λ. Each link lies in exactly |V| of the B_a.

**A1 (path-coupling contraction).** Let P be the random-translate block heat bath: pick a ∈ A uniformly, then resample B_a from μ(· | outside B_a). Then for all σ, σ′:
W1_{ρ_w}(P(σ,·), P(σ′,·)) ≤ c·ρ_w(σ,σ′), with c = 1 − (1−α)|V|/|A| < 1.

*Proof.*
- ρ_w is additive over sites, and W1 obeys the triangle inequality, so it suffices to treat σ, σ′ differing only at one site y.
- For a uniformly chosen a:
  - if y ∈ B_a, both chains resample B_a from the same law, so the identical coupling gives distance 0;
  - if B_a is not adjacent to y, the laws are equal and the distance stays w_y d_y;
  - otherwise an optimal coupling (it exists by compactness) gives ≤ w_y d_y·(1 + K_{B_a}(y)).
- Averaging: E ρ_w′ ≤ w_y d_y [1 − |V|/|A| + Σ_a K_{B_a}(y)/|A|] ≤ c·w_y d_y. ∎

**A2 (boundary comparison).** Let Λ₊ = links at times ≥ 1, with past data b or b′ at time 0 (the spatial links at t = 0, which interact with Λ₊ only through kinetic plaquettes). Run the chains P_b and P_{b′} on Λ₊ with the truncated blocks. A1 applies to each. Moreover:
- for the same σ, W1(P_b(σ,·), P_{b′}(σ,·)) ≤ |A|⁻¹ Σ_{y∈slice 0} Σ_a K_{B_a}(y) w_y d(b_y, b′_y);
- hence, at stationarity, W1_{ρ_w}(μ^b, μ^{b′}) ≤ (α/(1−α)) Σ_{y∈slice 0} w_y d(b_y,b′_y) ≤ (α/(1−α))·π·N₀(W), where N₀(W) = 3W(W+1)² and w_y = 1. ∎

**A3 (covariance decay).** Let ψ be an intrinsic (Wilson-loop polynomial) expression supported in times [0, r], with per-link Lipschitz constants summing to L_ψ. Θ is the time reflection and τ_n the shift.
- By the Markov property of the temporal-gauge slab, the conditional law of Λ₊ given 𝓕_{≤0} depends only on the slice-0 data b.
- By A2, with w_x ≥ Rⁿ on supp τ_nψ: |E[τ_nψ | b] − E[τ_nψ | b′]| ≤ L_ψ·R⁻ⁿ·(α/(1−α))·π·N₀(W).
- Therefore |Cov(Θψ, τ_nψ)| ≤ 2‖ψ‖_∞·L_ψ·(α/(1−α))·π·N₀(W)·R⁻ⁿ.
- The bounds are uniform in T. A1 with b ↦ μ^b gives uniqueness, so the infinite-time limit exists and inherits them. ∎

**A4 (spectral bridge plus closure).** For a centred ψ (ψ − ⟨ψ⟩U, the repo's `centeredExcitation`), B(ψ, T^{2n}ψ) = Cov(Θψ, τ_{2n}ψ) ≤ C_{ψ,W}·(R⁻²)ⁿ. This is `EvenDecay` with q = R⁻². `twoStepFactor_of_even_decay_centeredExcitation` then gives B(T²ψ, T²ψ) ≤ R⁻⁴ B(ψ,ψ).
- The set {y : B(T²y,T²y) ≤ η B(y,y)} is closed: both sides are continuous, and T² is nonexpansive (`timeNonexpansive`).
- Centred intrinsic expressions are dense in `VacuumComplement`.
- So `WilsonVacuumSqTwoStepFactor … W (R⁻⁴)` holds for every W, i.e. `hfine_Tmin` at η = R⁻⁴. ∎

### 3.5 Hypotheses check for SU(2) at w = 779/1000

| hypothesis | status | U(1) |
|---|---|---|
| compact metric single-spin space (S³, geodesic) | holds | TRUE |
| finite range (≤ 6 plaquettes per link; Markov in time in temporal gauge) | holds | TRUE |
| strictly positive continuous weights (min f / f(1) = 1.92e-3; only qualitative use: regular conditional laws, optimal couplings exist) | holds (COMPUTED-CERT, DIRECT-779) | TRUE |
| reflection positivity | **not needed** for A1–A3; used only by the repo's already-proved OS carrier | — |
| ellipticity / Doeblin of the single-link law | holds qualitatively; quantitatively useless (mixRate ≥ 1 − 2.5e-33) | TRUE |
| intrinsic expressions are Lipschitz (polynomials in matrix entries) | holds | TRUE |
| **G1**: repo B ("original joint cutoff/time limit") = covariance of the unique temporal-gauge slab state | OPEN (Lean; expected easy from A1 uniqueness, needs the repo's limit definition) | — |
| **G2**: centred intrinsic expressions dense in `VacuumComplement` (completion) | OPEN (Lean; classical) | — |
| **DS-COB(V, R, α) itself** | **OPEN**; fails for every block tested (§4–5) | FALSE expected (§6) |

**Literature status of the implication.**
- Single-site Dobrushin (Vasershtein form) for general metric spins: Dobrushin 1968/70.
- Translate-averaged block form: Dobrushin–Shlosman 1985. I am quoting from memory: I believe it is stated for general compact spin spaces with a Vasershtein-type condition, but it is not in `docs/pdf_references` and I could not re-check it.
- So A1–A4 are proved here directly. The conclusion I use (a time-direction rate with W-dependent prefactors) is weaker than DS's complete analyticity, and the self-contained proof is short.
- Martinelli–Olivieri: finite-range, mostly finite single-spin space; strong mixing in finite boxes ⇒ log-Sobolev for Glauber dynamics. It needs no RP. Gauge fields fit as link spin systems, but MO's input (strong mixing over all boundary conditions) is exactly what fails here (§4). MO adds nothing beyond A1–A3 for our purpose.
- The DS equivalence "finite-box criterion ⇔ complete analyticity" (DS 1987) is, I believe, for finite single-spin spaces; for compact continuous spins it is CONJECTURE / not checked.

## 4. Gauge lemmas: why the condition fails for small and medium blocks (PROVED; U(1)-TRUE)

**Lemma G (static-gauge sum rule, temporal gauge).** Let x be a spatial vertex of the block's spatial box, and Out(x) the outside links that rotate under a static gauge rotation at x: spatial out-links at x at block times, plus the time-copies at t₀−1 and t₀+τ of the block links at x. Let n be a unit vector and g = exp(εn).
- Then μ_B^{g_x η} = g_x·μ_B^η, i.e. rotating Out(x) rotates every block link at x for all block times.
- Hence Σ_{z∈Out(x)} w_z K_B(z) ≥ Σ_{ℓ∈B, ℓ∋x} w_ℓ |E^η_B[½ tr U_ℓ]| for every η.
- *Proof:* path-couple through the |Out(x)| single-link rotations. For the lower bound, take marginals and the 1-Lipschitz test function ⟨n, u⃗⟩, using d/dε E_{gν}⟨n,u⃗⟩|₀ = E_ν[u₀]. ∎
- In the non-gauge-fixed 4D formulation the same lemma holds, but links with an interior endpoint have E[U_ℓ] = 0 (interior gauge average), so only face links contribute.

**Lemma K (single-link linear response; COMPUTED-CERT).** For a single link with identity staples (law ∝ f⁶), rotating one neighbour by ε shifts E⟨n,u⃗⟩ by ε·k₁ + O(ε²), where
k₁ = (1/3) E_{f⁶}[(1−x²) f′/f] = m₁/6 exactly (sum rule over the 6 staples; checked in exact rationals, difference 0).
- Each neighbour z has K(z) ≥ k₁. The neighbour count is 14 in temporal gauge (4 spatial plaquettes × 3 links + 2 kinetic copies) and 18 in full 4D.
- Exact values at w = 779/1000 (`single_link_exact.py`; truncation S = 8 and S = 11 agree, tail ≤ 1.0e-16):

| | m₁ = E_{f⁶}[½ tr U] | k₁ | temporal-gauge DS sum ≥ 14k₁ | full-4D ≥ 18k₁ = 3m₁ |
|---|---|---|---|---|
| SU(2) | 0.8643623676 | 0.1440603946 | **2.0168** | 2.5931 |
| U(1), q = w³ | 0.8825182943 | 0.1470863824 | 2.0592 | 2.6476 |

So **every single-link Dobrushin / DS certificate is impossible at w = 0.779** (needs ≤ α < 1). This holds for SU(2) and U(1) alike: U(1)-TRUE, not evidence.

**Mechanism for larger blocks.**
- In temporal gauge the residual static gauge symmetry is a zero mode of the kinetic term. A boundary rotation entering through the two time-copies twists the whole τ-column at x.
- The identity boundary, a legal choice inside the sup, pins the block into an ordered small-field state (block magnetisation m ≈ 0.82–0.86, §5). The response spreads coherently over the block, so Σ_z K(z)/|V| *grows* with τ and L at these sizes.
- In the 4D non-fixed formulation the analogous necessary condition is 2 Σ_{face ℓ} m_ℓ ≤ α|V|. That forces L ≳ 12·m_face ≈ 10 for hypercubic blocks (face links ≈ 24L³, |V| ≈ 4L⁴), before any non-gauge influence is even counted.

## 5. Computation: MC lower bounds on the DS sum for blocks (COMPUTED-MC)

`block_ds_lower.py` (series `run_blocks.sh` → `block_ds_lower_output.txt`, summary `summarize.py`):
- Setup: temporal gauge, identity boundary everywhere, R = 1.0108 (η = 0.958; the η = 1/5 column uses R = 5^{1/4}).
- Statistic: Y_low = (1/|V|) Σ_z K_low(z), where K_low(z) = Σ_ℓ (w_ℓ/w_z)·⟨n_ℓ, ∂_z E u⃗_ℓ⟩. The n_ℓ are fixed from one half of the samples and the value is read from the other half, so it is an unbiased estimate of a valid lower-bound functional.
- Derivatives are estimated as covariances with D_z = Σ_{p∋z} (f′/f)(x_p)·∂_ε x_p.
- **Validation** against the exact single-link values: 6 independent L = 0 runs (20 000 sweeps) give SU(2) Y_low = 2.05 ± 0.03 (exact 2.0168) and m = 0.864 ± 0.002 (exact 0.8644); U(1) gives 2.08 ± 0.02 (exact 2.0592).
- Two seeds per row, 6000 sweeps. Seed spread ≈ ±0.04, which serves as the error estimate.

```
group L tau |V| |dV| | m(mean) | Y_low(eta=0.958) per seed | Y_low(eta=1/5) per seed | cpu s / maxrss MiB
su2  0 1 1    14   | 0.862 0.867 | 2.089 2.012 | 2.113 2.036 | 4.6/33 4.3/33
u1   0 1 1    14   | 0.879 0.880 | 2.110 2.103 | 2.134 2.128 | 3.5/33 3.5/33
su2  1 1 12   72   | 0.840 0.838 | 2.406 2.471 | 2.460 2.525 | 18.6/34 18.1/34
u1   1 1 12   72   | 0.864 0.865 | 2.383 2.312 | 2.437 2.364 | 13.8/33 14.0/33
su2  1 2 24   120  | 0.829 0.827 | 3.063 3.105 | 3.193 3.238 | 22.2/35 22.2/35
u1   1 2 24   120  | 0.858 0.857 | 2.782 2.776 | 2.886 2.877 | 17.2/34 17.4/34
su2  1 4 48   216  | 0.821 0.821 | 4.114 4.081 | 4.664 4.636 | 24.5/39 24.3/39
u1   1 4 48   216  | 0.851 0.852 | 3.259 3.264 | 3.471 3.483 | 19.5/34 19.6/34
su2  2 1 54   234  | 0.821 0.820 | 3.622 3.607 | 3.738 3.724 | 21.0/41 21.8/41
u1   2 1 54   234  | 0.852 0.853 | 2.524 2.458 | 2.608 2.538 | 26.7/35 18.1/35
su2  2 2 108  360  | 0.804 0.804 | 5.266 5.262 | 5.638 5.632 | 30.6/53 30.2/53
u1   2 2 108  360  | 0.840 0.842 | 3.201 3.191 | 3.397 3.381 | 25.9/38 25.1/37
su2  2 4 216  612  | 0.787 0.785 | 8.439 8.729 | 10.341 10.711 | 38.8/98 39.0/98
u1   2 4 216  612  | 0.828 0.829 | 4.265 4.232 | 4.888 4.839 | 33.5/45 34.0/45
su2  3 2 288  768  | 0.788 0.787 | 9.727 9.739 | 10.599 10.617 | 46.5/141 46.5/141
u1   3 2 288  768  | 0.829 0.828 | 4.111 4.156 | 4.439 4.486 | 38.5/51 47.9/51
```

- |V| = number of block links (spatial links of [0,L]³ × τ time-copies); |dV| = boundary links.
- Resources: 16 runs, total **771 s CPU** (single thread, OMP_NUM_THREADS=1), peak **141 MiB** RSS (L=3, τ=2), all under `prlimit --as=1GiB`, run strictly sequentially.

**Reading (COMPUTED-MC, heuristic).**
- Y_low > 1 for every block tested, and it **increases** with τ and L: the static-gauge soft mode of §4.
- Necessary condition: certification needs Y ≤ α < 1. With Y ≥ Y_low, DS-COB **fails for every tested block** ((L,τ) ∈ {(0,1),(1,1),(1,2),(1,4),(2,1),(2,2),(2,4),(3,2)}).
- No downturn is visible yet; growth is roughly linear in τ at fixed L (SU(2), L=2: 3.6, 5.3, 8.6 for τ=1,2,4) and in L at fixed τ. A downturn is expected only once τ and L exceed the decay length of temporal-gauge link correlations: ⟨U_ℓ(0)U_ℓ(t)†⟩ ~ 1×t Wilson loop ~ e^{−V(1)t}, with aV(1) ~ 0.5 expected (literature scale, from memory). That points to τ, L of order 10 and up.
- SU(2) sits at or above U(1), and the gap widens with size (L = 1, τ = 4: 4.10 vs 3.26; L = 2, τ = 4: 8.6 vs 4.25; L = 3, τ = 2: 9.73 vs 4.13). **No separation in the non-abelian-favourable direction** at feasible sizes: kill criterion K3.
- Caveat (honesty): Y_low is a *lower* bound from one projection choice. It proves nothing rigorous; it is a heuristic necessary-condition check. A larger SU(2) Y_low reflects the larger static-gauge orbit, not a statement about the true mass gap.

## 6. U(1) control (Villain β_V = 0.667, q = w³ = 0.4727)

- Theorem A, Lemma G and Lemma K are U(1)-TRUE: they hold verbatim with f_U(1) = Σ q^{n²} e^{inθ}.
- Hence: **if** matched U(1) is in the Coulomb phase (λ₁(W) → 1; CONJECTURE-level, numerically established, rigorous only at large β_V), **then DS-COB(V, R, α) fails for U(1) for every finite V, every R > 1 and every α < 1.** Otherwise Theorem A would give U(1) a uniform gap.
  - Free-photon estimate (DIRECT-779): U(1) λ₁⁴ > 1/5 from W = 7 and > 0.958 from W ≈ 293.
- So the criterion is "U(1)-false in its finite check", as required. But the check also fails for SU(2) at every testable size, and the U(1) failure mechanism (massless photon) only bites at long distance. **Feasible block computations therefore cannot exhibit the non-abelian difference.**

## 7. Finite certificates a future computation would need (not run), with feasibility

| # | certificate | box size | rigour | feasibility (1 GiB box / Mac) |
|---|---|---|---|---|
| F1 | upper bound on K_B(z) for each z ∈ ∂V and each truncation type, i.e. a sup over η ∈ SU(2)^{|∂V|} of W1 between conditional laws on SU(2)^{|V|} | V with Y < 1 needs L, τ ≳ 10 (from §5's trend and §4's face count) | exact/interval: a W1 upper bound (explicit coupling) plus sup via Lipschitz net or analytic reduction | **Infeasible.** A Lipschitz net is (π/δ)^{3|∂V|}, already 42 dims for one link and ≥ 10³ dims at L ≈ 10. Needs a new analytic sup-reduction lemma (OPEN) |
| F2 | weighted DS sum ≤ α < 1 with R = 1.0108 (η = 0.958) | same | exact rational sum of F1 | trivial once F1 exists |
| F3 | G1 / G2 Lean identifications | — | Lean | Prover (Mac); expected routine |
| F4 | U(1) negative control: F1-style lower bounds showing U(1) fails where SU(2) passes | same blocks | MC is enough for the control | MC feasible at L, τ ≤ 4 on the box (done: no favourable separation; SU(2) ≥ U(1)); L ≈ 10 is a multi-CPU-day MC with a smarter coupling; not certifiable |

## 8. Kill criteria

- **K1** Y_low ≥ 1 at all MC-feasible sizes, with a non-decreasing trend. **MET** for the temporal-gauge link-metric form (§5).
- **K2** No analytic reduction of the boundary sup below about 10 effective dimensions per block. **MET by default** (no candidate known).
- **K3** At feasible sizes SU(2) lower bounds do not fall below U(1)'s. **MET** (§5; SU(2) is above U(1)).
- **K4** (would kill the whole finite-box idea) A proof that complete analyticity fails for SU(2) at w = 0.779 for some boundary class. Not met; CONJECTURE that it holds for very large blocks.

## 9. What survives, and the next math step

- Theorem A stands (PROVED; U(1)-TRUE). Any condition implying the A1-type contraction with a time rate R ≥ 1.0108 closes `hfine_Tmin` at η = 0.958, uniformly in W.
- The link-metric DS-COB is killed by the static-gauge soft mode. **Next math step (OPEN):** a *gauge-quotient* finite-box criterion. Replace ρ_w by a metric on configurations modulo static gauge, e.g. ρ̃(σ,σ′) = inf_{g static on the block} Σ_x w_x d(σ_x, (gσ′)_x), or holonomy coordinates on a maximal tree. Then:
  1. re-prove A1 for a gauge-covariant chain with ρ̃. Path coupling then needs ρ̃ to be a length metric with single-site decompositions; that is the technical point;
  2. re-run the §5 lower-bound functional in the quotient metric, where Lemma G no longer applies;
  3. compare with U(1).
- Only if (2) shows Y_low dropping below 1 at L, τ ≤ 6 for SU(2) and not for U(1) is a certificate track (F1) worth designing.

## 10. Errata / clarifications found in earlier docs (not edited here; other branches untouched)

1. **"vortex activity ≈ 0.996" / "t = 0.996"** (audits/SCOPE-SLAB-CURVATURE-2026-11-27.md §5 item 1; audits/MULTISCALE-RG-SCOPE-2026-11-28.md and work_plan.md YB-16 verdict).
   - The number is the ratio f_odd(1)/f_even(1) = 0.99617 of the odd-spin and even-spin parts of the heat-kernel weight at w = 0.779 (recomputed here).
   - The centre-flipped single-plaquette weight is f(−1)/f(1) = (f_even − f_odd)/(f_even + f_odd) = 1.92e-3, as SCOPE-SLAB already says in the same sentence.
   - The two numbers measure different things. The docs do not define "vortex activity", so 0.996 next to 0.00192 reads as a contradiction. **Clarification needed:** define t := f_odd(1)/f_even(1) (Z₂-twist free-energy proxy; t → 1 means vortices are unsuppressed). No conclusion changes.
2. **`hfine_Tmin` is undocumented on b4b81977.** `hfine_Tmin_779_OPEN` appears in no status doc (only `hfine_T4` in SCOPE-SLAB-CURVATURE, POLYMER-SLICE, MULTISCALE-RG-SCOPE). The status entry and YB-16d added on this branch record that it is a quantitative 4D SU(2) mass-gap statement (λ₁⁴ ≤ η, m ≥ −ln η / 4 per step).
3. **Doeblin mixRate.** No earlier doc states it, but the existing Doeblin/`mixRate` route cannot give any η ≤ 0.958: mixRate ≥ 1 − 2.5e-33 already at W = 1, so mixRate⁴ > 0.958 for every W (DIRECT-779, T3). Recorded in the YB-16d entry. Not an error in an earlier doc; an omission.
