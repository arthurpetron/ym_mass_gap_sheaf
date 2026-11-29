# FINITE-BOX-QUOTIENT: gauge-quotient finite-box criterion for `hfine_Tmin_779_OPEN` (2026-11-29)

Requested by darthur (t361u: "keep on with pursuing the finite-box criterion"). Follows `audits/FINITE-BOX-DS-MO-2026-11-28.md` (§9 next step).
- Base `origin/main` b4b81977, branch `finite-box-memo-2026-11-28`. No dependence on `eea295b2`. No Lean on the box; drafts are in `audits/FINITE-BOX-DS-MO-lean-draft.md` §D6–D8.
- Scripts: `computations/finite_box_quotient_2026_11_29/`.
- Labels: **PROVED** (paper), **COMPUTED-MC** (heuristic ±σ), **CONJECTURE**, **OPEN**. Every item carries a U(1) tag.

## 0. Verdict

1. **PROVED (paper, U(1)-TRUE): Theorem Â.** Path coupling, boundary comparison and the Markov step all go through in the gauge-orbit metric ρ̂(σ,σ′) = inf_g ρ_w(σ, gσ′) on the *non-gauge-fixed* slab.
   - The finite condition becomes DS-COB^pen, in which a block's influence is measured in a **boundary-penalised quotient metric**: gauge is free at box-interior vertices and costs c_u·d(1,g_u) at box-boundary vertices.
   - There are two weaker sufficient forms: DS-COB^pen ⇐ DS-COB^int ⇐ DS-COB (4D link metric).
   - One new Lean-side gap, **G3**: the non-gauge-fixed transfer structure must be identified with the repo's carrier (standard Gauss-law projection).
   - The temporal-gauge static soft mode (Lemma G of the 2026-11-28 audit) is gone: it is now a gauge direction.
2. **The interior-only quotient does not help.** COMPUTED-MC lower bounds on the DS-COB^int sum, taking the max over tested boundary classes (which is what the sup needs), are ≥ 1.59 at every size for both groups (L6τ6: SU(2) 1.79 ± 0.28, U(1) 1.94 ± 0.39). Raw face-link responses dominate.
3. **The boundary-penalised quotient does help geometrically.**
   - Lower bounds on the DS-COB^pen sum fall with block size as Y_PEN ≈ k·|∂B|/|B|, with k = K_PEN ≈ 0.4–0.9 roughly independent of size, group and bc. Typical bc: 2.17 (L2τ3) → 1.51 (L3τ4) → 0.88 (L4τ4) → 0.85 (L5τ5) → 0.86 (L6τ6).
   - The criterion needs the sup over boundary conditions, so the relevant number is the **max over tested bc classes** (typ/id/Haar):

     | block | SU(2) | U(1) |
     |---|---|---|
     | L3τ4 | 1.77 ± 0.27 (Haar) | 1.72 ± 0.22 (Haar) |
     | L4τ4 | 1.46 ± 0.18 (Haar) | 1.15 ± 0.10 (id) |
     | L5τ5 | 1.27 ± 0.22 (Haar) | 1.14 ± 0.17 (typ) |
     | L6τ6 | 0.86 ± 0.10 (typ) | 0.88 ± 0.22 (typ) |

   - Taking a max of noisy estimates biases upward by about 1σ.
   - **These are lower bounds only.** A value below 1 means the necessary-condition test no longer rules the criterion out. It is *not* evidence that the criterion holds.
4. **SU(2) vs U(1): no separation.** SU(2) and matched U(1) agree within errors at every size (e.g. L6τ6, max over bcs: 0.86 ± 0.10 vs 0.88 ± 0.22). The answer to "does it drop below 1 for SU(2) while U(1) does not?" is **no, not at L, τ ≤ 6**. The gauge-invariant (closed-loop) part Y_GI is within the noise floor for both groups. The identity-bc calibration, where Y_GI = 0 exactly by Lemma Q6, gave values up to 0.145 because the 24 z share samples, so the naive σ is an underestimate. The U(1) excess at typ bc (pooled 0.14 vs 0.06) is therefore not significant.
5. **No upper estimate is available.** Synchronous coupled block dynamics are unstable at w = 0.779. A one-link boundary difference ε triggers, with probability ∝ ε, a complete decorrelation of the two block chains, and even without such events the coupled upper estimate is ≫ 1 (§4). This is the single-site Dobrushin/curvature failure, so local couplings cannot give upper bounds on K^pen. Certifying the criterion stays **OPEN** and needs a non-local coupling or a different proof of the block estimate.

6. **Cheapest soft-mode fixes (darthur's item 3), tested:**
   - (a) *Gauge-invariant-observable metric.* Done as ρ̂, whose Kantorovich dual is exactly the gauge-invariant Lipschitz observables. The pure closed-loop part is within the noise floor. The plaquette-angle metric is U(1)-only (§3).
   - (b) *Non-identity boundary.* Haar and typical bcs: identity is not the worst case in the quotient (Lemma Q6). Haar is the worst tested class up to L5τ5.
   - (c) *"Free bc with gauge-fixed centre".* Realised as the boundary-penalised quotient. It is the variant that removes the soft mode, and it is the one with lower bounds falling like |∂B|/|B|.
7. **Resources.** 22 + 6 lower-bound runs (1436 s + 439 s CPU) plus about 200 s of coupling/validation tests: **≈ 35 CPU-min total, peak RSS 168 MiB.** Every run used prlimit 1 GiB, OMP_NUM_THREADS=1 and python3 -P, run one at a time on 1 CPU.

## 1. Setting change: non-gauge-fixed slab, orbit metric

- **State.** All links of the slab (spatial and temporal); action = heat-kernel plaquette weights F (SU(2): Σ(s+1)w^{s(s+2)}χ_s; U(1): Σ q^{n²}e^{inθ}). No gauge fixing.
- **Metric.** ρ_w(σ,σ′) = Σ_l w_l d(σ_l,σ′_l), with d the bi-invariant geodesic angle and w_l = R^{t_l} (a temporal link (t,t+1) has weight R^t).
- **Orbit metric.** ρ̂(σ,σ′) = inf_{g∈𝒢} ρ_w(σ, gσ′), where (gσ)_{xy} = g_x σ_{xy} g_y^{-1}.
  - For the half-slab Λ₊ (spatial links at t ≥ 1, temporal links (t,t+1) for t ≥ 0, slice-0 data η fixed), 𝒢 = 𝒢₊ = gauge at vertices with t ≥ 1. These are exactly the transformations that fix η.
- **Lemma Q1 (PROVED, U(1)-TRUE).** 𝒢 acts by ρ_w-isometries, because d is bi-invariant and each link's weight depends only on the link. So ρ̂ is a pseudometric on orbits (triangle inequality: ρ̂(a,c) ≤ ρ_w(a, g₁b) + ρ_w(g₁b, g₁g₂c) for any g₁, g₂). On a finite volume 𝒢 is compact and the inf is attained.
- **Lemma Q2 (PROVED, U(1)-TRUE; geodesic decomposition).**
  - Let g* attain ρ̂(σ,σ″). Change σ into g*σ″ one link at a time along geodesics in each factor. This gives a chain σ = σ₀, …, σ_m = g*σ″ in which consecutive states differ at one link and Σ ρ_w(σ_i,σ_{i+1}) = ρ̂(σ,σ″).
  - Each step can be subdivided arbitrarily finely.
- **Lemma Q3 (PROVED, U(1)-TRUE; covariance).** The block heat-bath kernel P_B satisfies P_B(gσ, ·) = g_# P_B(σ, ·) for g ∈ 𝒢₊, because the conditional law is built from F(U_p) with F a class function. Hence W1_ρ̂(P_Bσ, P_B gσ) = 0.

## 2. Theorem Â (PROVED on paper; U(1)-TRUE)

**Influences.** Fix a block family 𝒜 (translates of the vertex box [0,L]³×[0,τ−1] with all its links, plus finitely many truncations). For a block B, a link z ∉ B sharing a plaquette with B, and boundary data η, η′ that differ only at z, define:
- K^pen_B(z) = sup W1_{ρ_pen}(μ_B^η, μ_B^{η′}) / (w_z d(η_z,η′_z)), with ρ_pen(σ_B,σ′_B) = inf_{g on box vertices} [ρ_B(σ_B, gσ′_B) + Σ_{u ∈ ∂-vertices} c_u d(1,g_u)] and c_u = Σ_{links l ∉ B at u} w_l (z included);
- K^int_B(z): the same with g restricted to box-interior vertices, so there is no penalty;
- K_B(z): the same with g ≡ 1 (plain 4D link metric).
- Since ρ_pen ≤ ρ_int ≤ ρ_B, we have K^pen ≤ K^int ≤ K.

**Condition DS-COB^pen(V, R, α), α < 1.** For every link z (every direction class) of every slab or half-slab:
Σ_{a ∈ 𝒜 : z ∉ B_a, B_a ~ z} K^pen_{B_a}(z) ≤ α·N_{dir(z)},
where N_μ is the number of blocks containing a link of direction μ. By translation invariance the left side equals Σ_{z′∈∂B, z′≅z} K^pen_B(z′). The aggregate Y = (1/|B|) Σ_{z∈∂B} K(z) is a weighted mean of the per-direction ratios, so **Y ≥ 1 already implies failure**; showing the condition holds needs every per-direction ratio below α.

**Theorem Â.** DS-COB^pen(V,R,α) ⇒ `hfine_Tmin` at η = R⁻⁴ for every width W (modulo G1–G3). The DS-COB^int and DS-COB forms follow a fortiori.

**Proof.**
- **Â1 (path coupling in ρ̂).**
  - Take σ, σ′ differing only at z by ε along a geodesic, and run one step of the random-block heat bath.
  - If the chosen block contains z, couple identically: distance 0.
  - If it is not adjacent to z, the distance stays ≤ w_z ε.
  - If it is adjacent: couple the two block laws optimally for ρ_pen and use the optimal g on box vertices. Then ρ̂(after) ≤ w_z ε + ρ_B(σ_B, gσ′_B) + Σ_u c_u d(1,g_u). This holds because g_u at a boundary vertex moves each outside link at u by d(1,g_u), z included, by bi-invariance and the triangle inequality, and interior g touches no outside link.
  - Taking expectations, E ρ̂(after) ≤ w_z ε·[1 − (1/|𝒜|)(N_z − Σ_{adj} K^pen)] ≤ (1 − (1−α)N/|𝒜|)·w_z ε.
  - Lemma Q2 (decomposition along a ρ̂-geodesic), Lemma Q3 (W1_ρ̂(P g*σ″, P σ″) = 0) and the triangle inequality for W1_ρ̂ give W1_ρ̂(Pσ, Pσ″) ≤ c·ρ̂(σ,σ″) with c = 1 − (1−α)N/|𝒜| < 1.
- **Â2 (boundary comparison).**
  - Two half-slab chains with slice-0 data η, η′ have stationary laws satisfying W1_ρ̂(μ₊^η, μ₊^{η′}) ≤ (α/(1−α))·Σ_{y∈slice 0} w_y d(η_y, η′_y). This is the same algebra as A2, with slice-0 links counted as z's.
  - New refinement: for gauge h at slice-0 vertices, μ₊^{hη′} = h_# μ₊^{η′} (h acts on the temporal (0,1) links), and gauge-invariant ψ has E^{hη′}ψ = E^{η′}ψ. So the slice-0 sum may be replaced by inf_h Σ w_y d(η_y, (hη′)_y).
- **Â3 (Markov step).**
  - The slice-0 spatial links separate past from future: every plaquette lies entirely in {spatial t ≤ 0, temporal (t,t+1) with t < 0} or in {spatial t ≥ 0, temporal t ≥ 0}.
  - A gauge-invariant local ψ at times [n, n+r] is ρ_w-Lipschitz and invariant, so |τ_nψ(σ) − τ_nψ(σ′)| ≤ L_ψ R^{-n} ρ̂(σ,σ′).
  - Hence |B(ψ, Tⁿψ)| ≤ C_ψ(W)·R^{-n}, and therefore `CentredPowerDecayVC` with q = R^{-2}.
- **Â4.** `evenDecay_of_centredPowerDecayVC` → `twoStepFactor_of_even_decay` gives two-step factor R⁻⁴, then G2 (density) as in Theorem A. ∎

**What changed compared with Theorem A**
- A1 now contracts in the orbit metric. The step length is still the link length w_z ε (geodesic steps are gauge-incompressible by Lemma Q2), and only the post-update distance is quotiented.
- A2 gains the slice-0 gauge infimum.
- A3 uses gauge invariance of ψ instead of temporal gauge.
- **New gap G3 (OPEN, Prover).** The non-gauge-fixed slab measure restricted to gauge-invariant spatial Wilson-loop polynomials has the same OS form B and transfer map `completedTime` as the repo's carrier. Standard: the temporal-gauge transfer matrix projected onto Gauss-law-invariant states (Osterwalder–Seiler).
- G1 and G2 remain.
- Still needed: the sup over *all* boundary data, because path coupling visits every configuration. A typical-boundary version would need a bad-block/disagreement-percolation multiscale layer (CONJECTURE-level; not attempted).

## 3. Kantorovich dual classes (PROVED; U(1)-TRUE) and two side results

- **Lemma Q5 (dual classes).** W1 in each metric is bounded below by |E f − E′ f| for the following function classes.
  - (GI) f = Σ_p a_p s_p θ_p over plaquettes inside B, with θ_p = d(U_p,1) and Σ_{p∋l} a_p ≤ w_l. These are closed loops: invariant under all gauge on B and ρ_B-Lipschitz, so they are 1-Lipschitz for ρ_pen, ρ_int and ρ_B.
  - (INT) GI plus Σ b_l⟨n_l, u_l⟩ over **face links** (both endpoints on box-boundary vertices), with |n_l| = 1 and the link budget shared. These are invariant under interior gauge, so 1-Lipschitz for ρ_int.
  - (PEN) INT plus the vertex budget Σ_{face l ∋ u} b_l ≤ c_u. Under g, ⟨n,u_l⟩ moves by at most d(1,g_u) + d(1,g_v), so |f(σ) − f(gσ′)| ≤ ρ_B(σ, gσ′)·1 + Σ_u c_u d(1,g_u). Hence 1-Lipschitz for ρ_pen.
- **Lemma Q6 (PROVED, U(1)-TRUE; identity bc is first-order silent for GI).**
  - At η ≡ 1 there is a constant gauge h with h X h⁻¹ = −X (SU(2): rotation by π about an axis ⊥ X; U(1): charge conjugation). It fixes η ≡ 1 and maps the perturbation e^{εX} to e^{−εX}.
  - So every observable invariant under h (all GI functionals) has an even response in ε: first-order GI influence is exactly 0 at identity bc.
  - MC check (L3τ4, L4τ4, L6τ6): Y_GI(id) = 0.09, −0.07, 0.15 (SU(2)) and 0.06, −0.01, 0.09 (U(1)). Mostly consistent with 0; the SU(2) L6τ6 value at a naive 3σ shows that the z-sampling σ underestimates the error (the z share samples).
  - So in the quotient the identity boundary is no longer the worst case, unlike the temporal-gauge Lemma G.
- **Side remark: the plaquette-angle metric (darthur's suggestion (3)).** A metric on plaquette class angles alone, Σ_p w_p |θ_p − θ′_p|, is **U(1)-only**.
  - For U(1), Stokes' theorem makes Wilson loops Lipschitz in plaquette phases (constant ∝ area), so A3 survives.
  - For SU(2), Wilson loops are not functions of plaquette angles, so A3 fails. **U(1)-FALSE as a route, i.e. unusable for SU(2).**
  - The correct gauge-invariant-observable version is ρ̂ itself. By Kantorovich duality, W1_ρ̂ = sup over gauge-invariant ρ_w-Lipschitz f, which is exactly "influence measured on Wilson-loop observables".

### 3.1 Relation to the spin-network basis (`knot_wt/audits/KNOT-SKEIN-2026-11-29.md`, read-only)

- The KNOT-SKEIN audit proposes the Haar-ON spin-network basis as the explicit gauge quotient. The two pictures agree:
  - gauge-invariant L² functions on block links are spanned by spin networks;
  - W1_ρ̂ is the Kantorovich dual of gauge-invariant ρ_w-Lipschitz functions;
  - the GI class here (plaquette angles θ_p = closed loops) is a Lipschitz sub-class of spin-network observables.
- A larger lower-bound class would use truncated spin networks inside B (spin ≤ S) with explicit Lipschitz constants (|∂χ_s| ≤ s(s+2)/3-type bounds). That is a strict improvement of GI. It is not run here, because GI is already within the noise floor and cannot be what makes the criterion fail.
- KNOT-SKEIN's Hilbert-metric influence K_V(F) is a different, L²-type quantity. Path coupling needs a length metric, so it does not substitute for ρ̂ in Â1. Its W=1 exact transfer does not separate SU(2) from U(1) either (consistent with §5).

## 4. Upper estimates by coupled dynamics fail (COMPUTED-MC; diagnostic)

- `quotient_ds.py`: two block chains, synchronous coupling (same proposals and uniforms), boundary differing at one link z by ε. Measured E ρ_B/(w_z ε) and E ρ̂/(w_z ε), with ρ̂ from a numerical gauge minimisation (IRLS; validated: it recovers a random gauge transform to cost 2e-6).
- Two samplers were tried: random-walk Metropolis, and a frame-covariant independence MH (exact, acceptance 0.89). The ε scan at L1τ2 with typ bc (`coupling_upper_attempt.txt`, same 4 z per ε):
  - At ε = 0.01 the pairs stay coupled: per-z ratios 1.2–3.6, an upper estimate Y_up ≈ 11.5 ± 2.3. That is useless here, because |∂B|/|B| = 5.
  - At ε = 0.05, 3 of the 4 z show *decorrelation events*: per-z ratios 116–168, i.e. absolute distance ≈ 6–8, the same as fully independent chains.
  - At ε = 0.2 all four z decorrelate.
  - An earlier run with a different z had absolute distance ≈ 6 at both ε = 0.01 and ε = 0.05.
  - Gauge alignment does not prevent this (E_quot ≈ E_link).
- So the coupled pair is unstable: a single accept/reject mismatch, with probability ∝ ε, triggers an O(1) separation that never re-merges. The ratio E ρ/ε is not ε-linear, and the coupling does not contract.
- Interpretation: single-site couplings expand at w = 0.779 (Dobrushin/Bakry–Émery fail; cf. K = −160 in SCOPE-SLAB-CURVATURE). Local couplings cannot produce upper bounds on K^pen; only lower bounds are measurable.

## 5. Lower-bound MC in the quotient metrics (COMPUTED-MC)

`quotient_lower.py` (series `run_quotient.sh` → `quotient_lower_output.txt`; supplement `run_quotient2.sh` → `quotient_lower_output2.txt`; table by `summarize_q.py`):
- Block: all links of the vertex box [0,L]³×[0,τ−1]. n_z = 24 boundary links sampled uniformly from ∂B, each with a random direction X. Two halves of 600 measurements (400 for L ≥ 5) taken every 2 sweeps of an exact frame-covariant independence-MH sampler (acceptance 0.87–0.92 typ/id, 0.71 Haar).
- Response: d/dε E f = Cov(f, D_z), with D_z the derivative of the plaquette log-weights through z.
- Estimator: candidates within distance 3 of z (geometric, not noise-selected); greedy packing of the Lipschitz budgets on half A, evaluated on half B, and vice versa. This is unbiased for a valid lower bound.
- Y = (|∂B|/|B|)·mean_z K_low(z); errors are from z-sampling (±1σ).
- Boundary classes: typ (halo of an equilibrated periodic lattice), id, Haar.
- All runs used `prlimit --as=1GiB`, OMP_NUM_THREADS=1, python3 -P, strictly sequential, with a guard that waits while another user python job holds the CPU.

### 5.1 Main series (typ), and id/Haar at L3τ4, L4τ4

| group | L | tau | bc | B | dB | dB/B | Y_GI | Y_INT | Y_PEN | K_PEN=Y_PEN*B/dB | cpu s | RSS MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| su2 | 2 | 3 | typ | 216 | 648 | 3.00 | 0.0901 ± 0.0612 | 3.7267 ± 0.5713 | 2.1702 ± 0.2393 | 0.72 | 36 | 42 |
| u1 | 2 | 3 | typ | 216 | 648 | 3.00 | 0.3110 ± 0.0904 | 3.2206 ± 0.5513 | 2.0591 ± 0.3059 | 0.69 | 52 | 42 |
| su2 | 3 | 3 | typ | 560 | 1328 | 2.37 | -0.0444 ± 0.0934 | 2.6381 ± 0.4742 | 1.5826 ± 0.2727 | 0.67 | 37 | 53 |
| u1 | 3 | 3 | typ | 560 | 1328 | 2.37 | 0.1042 ± 0.1026 | 2.8334 ± 0.3662 | 1.6005 ± 0.1501 | 0.67 | 52 | 54 |
| su2 | 3 | 4 | typ | 768 | 1664 | 2.17 | 0.1164 ± 0.0724 | 2.5785 ± 0.3995 | 1.5074 ± 0.2077 | 0.70 | 37 | 60 |
| u1 | 3 | 4 | typ | 768 | 1664 | 2.17 | 0.0116 ± 0.0944 | 2.9542 ± 0.4015 | 1.5799 ± 0.2284 | 0.73 | 52 | 60 |
| su2 | 4 | 4 | typ | 1575 | 2860 | 1.82 | 0.0565 ± 0.0515 | 1.7344 ± 0.4663 | 0.8845 ± 0.1333 | 0.49 | 58 | 86 |
| u1 | 4 | 4 | typ | 1575 | 2860 | 1.82 | 0.1696 ± 0.0747 | 2.1437 ± 0.3698 | 1.0654 ± 0.1139 | 0.59 | 98 | 85 |
| su2 | 4 | 6 | typ | 2425 | 3940 | 1.62 | 0.0810 ± 0.0774 | 2.0487 ± 0.3320 | 1.0125 ± 0.0976 | 0.62 | 62 | 97 |
| u1 | 4 | 6 | typ | 2425 | 3940 | 1.62 | 0.0764 ± 0.0832 | 1.9418 ± 0.3986 | 0.9496 ± 0.1711 | 0.58 | 110 | 97 |
| su2 | 5 | 5 | typ | 3564 | 5256 | 1.47 | 0.0485 ± 0.0654 | 2.0484 ± 0.4520 | 0.8523 ± 0.0875 | 0.58 | 56 | 107 |
| u1 | 5 | 5 | typ | 3564 | 5256 | 1.47 | 0.1457 ± 0.0727 | 2.3340 ± 0.4279 | 1.1404 ± 0.1659 | 0.77 | 97 | 107 |
| su2 | 6 | 6 | typ | 7007 | 8708 | 1.24 | 0.0379 ± 0.0660 | 1.5947 ± 0.2256 | 0.8639 ± 0.1019 | 0.70 | 96 | 168 |
| u1 | 6 | 6 | typ | 7007 | 8708 | 1.24 | -0.0462 ± 0.0803 | 1.9446 ± 0.3941 | 0.8806 ± 0.2161 | 0.71 | 173 | 168 |
| su2 | 3 | 4 | id | 768 | 1664 | 2.17 | 0.0931 ± 0.0957 | 2.3083 ± 0.3583 | 0.9106 ± 0.1877 | 0.42 | 33 | 60 |
| u1 | 3 | 4 | id | 768 | 1664 | 2.17 | 0.0580 ± 0.0565 | 3.2682 ± 0.5381 | 1.3769 ± 0.1777 | 0.64 | 40 | 60 |
| su2 | 4 | 4 | id | 1575 | 2860 | 1.82 | -0.0740 ± 0.1156 | 2.4134 ± 0.3396 | 1.0733 ± 0.1572 | 0.59 | 53 | 86 |
| u1 | 4 | 4 | id | 1575 | 2860 | 1.82 | -0.0059 ± 0.0778 | 2.6795 ± 0.2715 | 1.1538 ± 0.1010 | 0.64 | 72 | 85 |
| su2 | 3 | 4 | haar | 768 | 1664 | 2.17 | 0.0633 ± 0.0758 | 2.3309 ± 0.3880 | 1.7711 ± 0.2680 | 0.82 | 32 | 60 |
| u1 | 3 | 4 | haar | 768 | 1664 | 2.17 | 0.1087 ± 0.0759 | 2.3882 ± 0.3789 | 1.7160 ± 0.2224 | 0.79 | 46 | 60 |
| su2 | 4 | 4 | haar | 1575 | 2860 | 1.82 | 0.1015 ± 0.0882 | 2.5178 ± 0.4259 | 1.4585 ± 0.1762 | 0.80 | 54 | 85 |
| u1 | 4 | 4 | haar | 1575 | 2860 | 1.82 | 0.0905 ± 0.1013 | 1.7249 ± 0.3968 | 1.1498 ± 0.2082 | 0.63 | 90 | 85 |

Total CPU 1436 s (23.9 min), peak RSS 168 MiB.

### 5.2 Supplement: Haar and identity bc at the largest blocks

| group | L | tau | bc | B | dB | dB/B | Y_GI | Y_INT | Y_PEN | K_PEN=Y_PEN*B/dB | cpu s | RSS MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| su2 | 5 | 5 | haar | 3564 | 5256 | 1.47 | 0.0639 ± 0.0714 | 2.0354 ± 0.4527 | 1.2742 ± 0.2179 | 0.86 | 47 | 107 |
| u1 | 5 | 5 | haar | 3564 | 5256 | 1.47 | -0.0534 ± 0.1103 | 1.6872 ± 0.5051 | 1.0153 ± 0.2766 | 0.69 | 81 | 107 |
| su2 | 6 | 6 | haar | 7007 | 8708 | 1.24 | -0.0606 ± 0.0914 | 1.7867 ± 0.2767 | 0.7067 ± 0.1842 | 0.57 | 80 | 168 |
| u1 | 6 | 6 | haar | 7007 | 8708 | 1.24 | -0.1518 ± 0.1223 | 0.9600 ± 0.3502 | 0.4374 ± 0.1542 | 0.35 | 148 | 168 |
| su2 | 6 | 6 | id | 7007 | 8708 | 1.24 | 0.1452 ± 0.0467 | 1.5642 ± 0.2461 | 0.7192 ± 0.0831 | 0.58 | 84 | 168 |
| u1 | 6 | 6 | id | 7007 | 8708 | 1.24 | 0.0940 ± 0.1011 | 1.8016 ± 0.2413 | 0.8588 ± 0.1233 | 0.69 | 122 | 168 |

Total CPU 561 s (9.4 min), peak RSS 168 MiB.

### 5.3 Reading

- **INT (interior quotient): fails at every size.** The max over bcs of Y_INT is ≥ 1.59 everywhere, and at L6τ6 it is 1.79 ± 0.28 (SU(2)) and 1.94 ± 0.39 (U(1)). Single bcs can be lower (U(1) Haar L6τ6: 0.96), but the sup is what counts. The non-quotiented face links carry raw O(1) responses. DS-COB^int is excluded at L, τ ≤ 6 (heuristic MC, lower bound, valid for the sup).
- **PEN (penalised quotient):**
  - K_PEN(z) = Y_PEN·|B|/|∂B| is about constant (0.42–0.82) across sizes, groups and bcs, so Y_PEN falls only because of the geometric factor |∂B|/|B| (3.0 → 1.24).
  - At typ bc the lower bound hovers around 1 for L = 4–5 (0.85–1.14) and is 0.86 / 0.88 at L6τ6, for **both** groups.
  - At Haar bc it is higher up to L5τ5 (SU(2) 1.46 at L4τ4, 1.27 at L5τ5). At L6τ6 every bc class gives < 1 for both groups: SU(2) 0.86/0.71/0.72 and U(1) 0.88/0.44/0.86 (typ/Haar/id).
  - For the sup over bcs, the binding lower bound is the maximum over classes.
- **GI part:** |Y_GI| ≤ 0.31 everywhere. The identity-bc null calibration (exact 0) reaches 0.145, so the noise floor is ≈ 0.15 and no group difference is resolved.
- **Scaling.** If K_PEN stays O(1), the lower bound behaves like k·|∂B|/|B| ≈ k·(3/L + 1/τ)·const and goes to 0 for **both** groups. A lower bound with this scaling cannot separate SU(2) from U(1). Separation must come from the true sup-influence (which we cannot upper-bound) or from long-range tails beyond L = 6.

## 6. U(1) control

- Theorem Â is U(1)-TRUE. So if matched U(1) at β_V = 0.667 is Coulomb (CONJECTURE-level; it sits just above the Villain transition β_V ≈ 0.64), **DS-COB^pen must fail for U(1) at every finite block**, and the true U(1) sup-influence must stay ≥ 1 even where our lower bound is below 1.
- Heuristic (CONJECTURE): the U(1) failure lives in (i) the sup over boundary data and (ii) the dipole tail of the photon response. Influence on GI data decays like r⁻³ in 4D, so the integrated response over a box grows like L and the per-z influence k(L) ∝ L, giving Y ~ const instead of ~1/L.
- For gapped SU(2), k(L) → const and Y → 0.
- At L ≤ 6 with radius-3 test functions this tail is invisible. The U(1)-FALSE content therefore still sits entirely in quantities we can't measure (the sup, and the tails).

## 7. Status table

| item | status | U(1) |
|---|---|---|
| Lemmas Q1–Q3 (orbit metric, geodesic decomposition, covariance) | PROVED | TRUE |
| Theorem Â (DS-COB^pen ⇒ `hfine_Tmin` at η = R⁻⁴, all W), modulo G1–G3 | PROVED (paper) | TRUE |
| G3 (non-gauge-fixed carrier = repo carrier) | OPEN (Prover; standard) | TRUE |
| Lemma Q5 (dual classes GI/INT/PEN) | PROVED | TRUE |
| Lemma Q6 (identity bc: first-order GI influence 0) | PROVED; MC-consistent | TRUE |
| Plaquette-angle metric route | works for U(1) only | FALSE for SU(2) |
| DS-COB^int fails at L, τ ≤ 6 | COMPUTED-MC (lower bound > 1) | both groups |
| DS-COB^pen lower bound (max over bcs) > 1 up to L5τ5 and < 1 at L6τ6, both groups | COMPUTED-MC | no separation |
| DS-COB^pen holds for SU(2) at some finite block | OPEN (no upper estimate exists) | must be FALSE for U(1) if Coulomb |
| Local coupled dynamics expand at w = 0.779 | COMPUTED-MC (diagnostic) | both |

## 8. Next math step

The bottleneck is now the **upper** bound on K^pen. The lower-bound side no longer kills the criterion at L = τ = 6 for any tested boundary class. Options:
1. **Non-local block coupling.** Couple the two block laws through a *gauge-covariant multiscale* map (e.g. a Wilson-flow/heat-kernel-smoothed coupling, or an optimal-transport coupling computed in Fourier/character space for the small-field part). Estimate W1_pen by MC with that coupling. This is a heuristic upper estimate, the first that could show Y < 1.
2. **Boundary-sup reduction.** Prove that the sup over η of K^pen is attained (or bounded) on a finite-dimensional class, e.g. η modulo boundary gauge = holonomies of the boundary plaquettes. That would address F1 and kill criterion K2 of the 2026-11-28 audit.
3. **Tail test for the U(1) control.** Extend the test-function radius (3 → 6) at L = 6–8 to look for k(L) growth in U(1) (r⁻³ tail) against saturation in SU(2). This is the cheapest box job that could show a group difference. Estimate ≈ 1 CPU-h, one job.
