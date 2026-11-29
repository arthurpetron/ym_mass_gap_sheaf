# FINITE-BOX-TAIL: tail test, upper-bound theory, boundary-sup reduction; kill/continue (2026-11-29)

Requested by darthur (t361u, standing: "keep on with pursuing the finite-box criterion"). Executes options 3, 1 and 2 of `audits/FINITE-BOX-QUOTIENT-2026-11-29.md` §8.
- Branch `finite-box-memo-2026-11-28` (base b4b81977). No Lean; nothing machine-checked.
- Scripts: `computations/finite_box_quotient_2026_11_29/quotient_tail.py`, `run_tail.sh` → `quotient_tail_output.txt`.
- Labels as before. Every item carries a U(1) tag.

## 0. Verdict

- **Option 3 (tail test, COMPUTED-MC): no robust group difference.**
  - The per-link influence lower bound k = K_PEN at radius 3 does **not grow with L** for either group: SU(2) 0.63 / 0.56 / 0.56 and U(1) 0.73 / 0.60 / 0.62 at L = 6 / 7 / 8.
  - Its radius dependence is flat within errors for both groups.
  - The closed-loop (GI) part is at the noise level for both. There are 2σ upticks at radius 6 in *SU(2)* (0.23 ± 0.09 at L7, 0.28 ± 0.16 at L8), which shows that radius-6 values are noise-dominated.
  - The only growing quantity is the U(1)-only signed-flux bound at L = 8: K_SGN = 0.13, 0.22, 0.38, 0.57 (± 0.04, 0.06, 0.07, 0.15) at radius 2, 3, 4, 6. Its shape is ∝ R, as a photon tail predicts. But it is not reproduced at L = 6 (0.16 → 0.22) or L = 7 (0.15 → 0.24), and it has no SU(2) counterpart observable.
  - At best a weak (~3σ, single-size) U(1) negative-control signal. **Not SU(2)-specific evidence.**
  - Cost: 6 runs, 1985 s CPU (33 min), peak RSS 552 MiB (L = 8), all ≤ 1 GiB.

- **Option 1 (upper estimate):**
  - PROVED reformulation: the infinitesimal DS-COB^pen influence is bounded above by a weighted-ℓ¹ norm, modulo gauge, of the Helffer–Sjöstrand field ∇(−𝓛)⁻¹D_z (§2).
  - Any upper estimate is therefore a block-scale ℓ¹ decay statement for the Helffer–Sjöstrand / Witten 1-form resolvent. That is mass-gap content at block scale.
  - No feasible scheme computes or bounds it at w = 0.779:
    - local couplings expand (measured);
    - global entropy–transport (T₁) bounds grow like √|B| (PROVED);
    - Polchinski / multiscale Bakry–Émery needs a Gaussian reference decomposition, which compact SU(2) at β_W ≈ 2.25 lacks, and multiscale convexity, which is the step-4 RG no-go of MULTISCALE-RG-SCOPE.
  - **OPEN, with no candidate.**
- **Option 2 (sup reduction):**
  - PROVED: the block law depends on the boundary only through one external parallel transporter ℓ_{f,ν} ∈ G per (face link, outward normal), entering as Π F(U_f ℓ_{f,ν}⁻¹). K^pen is invariant under the full gauge group acting on (σ_B, ℓ). So the sup runs over [ℓ] ∈ G^{F}/G^{V_∂}, which is determined by the surface plaquette holonomies (the surface is S³, simply connected); identity bc = the flat class.
  - This halves the dimension (≈ 6N_∂ instead of 12N_∂ real dimensions, N_∂ = number of box-boundary vertices), but it is still 10³–10⁴ at L = 4–6.
  - No monotonicity principle locates the sup for SU(2). Ginibre/Griffiths-type inequalities exist for U(1) with positive-Fourier weights (**U(1)-only tool**).
  - **Certification of the sup: OPEN, infeasible** (kill criterion K2 of the 2026-11-28 audit stays met).
- **Could any outcome here be SU(2)-specific (U(1)-false) evidence?**
  - Option 3: no outcome could be positive SU(2) evidence. Our test functions give *lower* bounds, so SU(2) saturation would only mean that this test class does not grow. A U(1) growth would be a valid *negative control*: the criterion failing for U(1), as it must if U(1) is Coulomb. Also, the signed-flux observable exists only for U(1) (SU(2) class functions are even in the field), so part of any difference would be a test-class artefact.
  - Options 1 and 2 are U(1)-TRUE plumbing. The only U(1)-false content is the ℓ¹ Helffer–Sjöstrand decay itself, i.e. the gap.
- **Recommendation: PARK (kill as a proof route at w = 0.779).** Keep Theorem A/Â as proved plumbing. Reopen only with a genuinely new idea for block-scale ℓ¹ resolvent bounds in a compact non-abelian theory (§4).

## 1. Option 3: tail test (COMPUTED-MC)

**Design.**
- Blocks L = 6, 7, 8 at τ = 6, typical bc, 16 boundary links z, 1000 measurements (two halves of 500).
- Lower bounds at test-function radius 2, 3, 4, 6, for:
  - GI (plaquette class angles, both groups);
  - PEN (GI plus face links with boundary-vertex budget);
  - SGN (U(1) only): the *signed* plaquette angle arg U_p, gauge invariant for U(1) and 1-Lipschitz, the observable a photon couples to linearly.
- Split-half response profiles S(r) = mean_z Σ_{p in shell r} r_p^A r_p^B (unbiased for Σ r_p²).
- Predictions:
  - free photon: plaquette response ∝ r⁻³ in 4D, so S(r) ∝ r³·r⁻⁶ = r⁻³ and the radius-R ℓ¹ sum Σ|r_p| ∝ R;
  - gapped theory: S(r) ∝ e^{−2mr} and saturation in R.
- Caveat known beforehand: at linear order, a class angle θ_p = |F_p| responds to a field shift only through the background ⟨sign F_p⟩, so GI is nearly blind to a Gaussian (photon) tail. SGN is the right U(1) probe.

**Results** (typ bc, τ = 6, 16 z, 1000 measurements; K = per-z lower bound, ±1σ over z; Y = K·|∂B|/|B| with |∂B|/|B| = 1.24, 1.13, 1.04 at L = 6, 7, 8):

| group | L | K_GI r=2 / 3 / 4 / 6 | K_PEN r=2 / 3 / 4 / 6 | K_SGN r=2 / 3 / 4 / 6 (U(1) only) | Y_PEN(r=3) | cpu s | RSS MiB |
|---|---|---|---|---|---|---|---|
| SU(2) | 6 | .00 / .02 / .10 / −.05 (±.01/.04/.07/.19) | .69 / .63 / .72 / .57 (±.09/.09/.13/.19) | — | 0.78 ± 0.11 | 182 | 306 |
| U(1) | 6 | .07 / .04 / .01 / .00 (±.03/.03/.04/.07) | .74 / .73 / .78 / .81 (±.11/.10/.11/.14) | .16 / .24 / .26 / .22 (±.06/.08/.10/.18) | 0.91 ± 0.13 | 343 | 307 |
| SU(2) | 7 | .04 / .06 / .13 / .23 (±.03/.04/.06/.09) | .57 / .56 / .51 / .53 (±.07/.09/.10/.12) | — | 0.63 ± 0.10 | 201 | 430 |
| U(1) | 7 | .07 / .05 / .01 / −.03 (±.02/.04/.05/.05) | .61 / .60 / .61 / .67 (±.07/.10/.09/.14) | .15 / .13 / .18 / .24 (±.02/.04/.10/.17) | 0.67 ± 0.11 | 347 | 431 |
| SU(2) | 8 | −.01 / −.02 / .00 / .28 (±.03/.03/.04/.16) | .56 / .56 / .67 / .91 (±.06/.07/.13/.27) | — | 0.58 ± 0.07 | 316 | 551 |
| U(1) | 8 | .07 / .05 / .09 / −.06 (±.03/.04/.12/.15) | .54 / .62 / .56 / .38 (±.04/.08/.10/.24) | .13 / .22 / .38 / .57 (±.04/.06/.07/.15) | 0.64 ± 0.09 | 596 | 552 |

Split-half profiles S(r) (raw values in `quotient_tail_output.txt`):
- SU(2) θ: fluctuates in sign at the ±1–2·10⁻² level at every r and L.
- U(1) θ: the same.
- U(1) signed: mostly positive. Shells r = 1–5: 0.004–0.039 at L6; 0.002–0.047 at L7, with one negative shell (r = 5, −0.022); 0.021–0.039 at L8. Large-r shells scatter in sign.
- No shell-wise error bars were computed. The noise scale read off the θ profiles (≈ 10⁻²) makes the signed excess suggestive at most.

**Reading.**
- (i) No observable available for *both* groups separates them. PEN and GI agree within errors at every L and radius, and k(L) is flat, so the predicted U(1) growth k ∝ L is not seen in the gauge-invariant class common to both groups.
- (ii) The photon tail is visible, weakly, only through the U(1)-specific signed flux: the L = 8 radius growth looks like ∝ R, but it is not stable across L. Even if it firms up, it shows the U(1) control behaving as Theorem Â requires (criterion failing for U(1)). It says nothing about SU(2) passing, because all numbers are lower bounds.
- (iii) Therefore **no outcome of this test is SU(2)-specific positive evidence**, and none was possible by design. Lower bounds can only show failure; SU(2) has no linear gauge-invariant local observable, so its class can't see a linear tail even if one existed.

## 2. Option 1: what an upper estimate must control (PROVED reformulation; U(1)-TRUE)

Let μ = μ_B^η, with η_z perturbed by e^{εX}, and D_z = ∂_ε log density. Let 𝓛 be the μ-reversible Langevin generator on the block (Laplace–Beltrami on G^{B} plus drift ∇log μ).

1. **KR identity.** W1_pen(μ, μ_ε) = ε·sup_{f ∈ Lip_pen(1)} E_μ[(f + explicit) D_z] + o(ε). W1 is the Kantorovich–Rubinstein norm, and the class Lip_pen(1) is gauge invariant (Lemma Q5).
2. **Transport upper bound.**
   - Let u = (−𝓛)⁻¹(D_z − E D_z). It exists because the finite block has a spectral gap. Then E[f D_z] = E⟨∇f, ∇u⟩.
   - For gauge-invariant f, ∇f ⊥ vertical (gauge) directions; and |∂_l f| ≤ w_l on links, with the penalty structure at boundary vertices.
   - Hence the per-z excess satisfies K^pen(z) ≤ E_μ[ min_λ ( Σ_l w_l |∇_l u − (dλ)_l| + Σ_u c_u |λ_u| ) ] / w_z + (explicit part ≤ 1). Here λ is an infinitesimal gauge field, free at interior vertices and penalised at the boundary.
   - By Helffer–Sjöstrand intertwining, ∇u = (−𝓛₁)⁻¹∇D_z, with 𝓛₁ the Witten Laplacian on 1-forms.
3. **Consequence.** An upper estimate of the criterion is exactly a weighted, gauge-quotiented **ℓ¹ decay bound for the 1-form resolvent (−𝓛₁)⁻¹ applied to a local source.**
   - For U(1) in the Coulomb phase, ∇u has the photon dipole tail, so the ℓ¹ norm grows ∝ L and the criterion fails (consistent with Theorem Â).
   - For SU(2), boundedness at some finite L is equivalent to a block-scale exponential decay statement. **This is where the mass gap sits; the finite-box criterion only localises it.**
4. **Routes checked and why they fail:**
   - (a) *Synchronous / local couplings* (Bakry–Émery or Dobrushin at single-site level): the curvature of the single-link conditional is negative (K = −160, SCOPE-SLAB). Measured: coupled block chains decorrelate (FINITE-BOX-QUOTIENT §4). Dead.
   - (b) *Global entropy–transport (Marton/T₁).* W1(μ_ε, μ) ≤ √(2C·KL) with KL = ½ε²Var(D_z) + o(ε²). For an ℓ¹ metric on |B| sites, C ≥ Σ_l w_l²·c₀ ∝ |B| (product lower bound). So K ≲ √(|B|·Var D_z), and Y ≲ |∂B|√|B|/|B| ∝ L. PROVED too weak by a factor of about L².
   - (c) *Polchinski flow / multiscale Bakry–Émery* (Bauerschmidt–Bodineau–Dagallier type; recalled from memory, not re-read). It needs a Gaussian reference decomposition of the action and λ_t-convexity of the renormalised potentials with ∫λ_t bounded. Compact SU(2) at β_W ≈ 2.25 has no Gaussian decomposition (the same obstruction noted for Li–Lu). Multiscale convexity at the crossover is the step-4 RG no-go (MULTISCALE-RG-SCOPE). Not available.
   - (d) *Gauge-covariant smoothing (Wilson-flow) transport map.* A deterministic map Φ with Φ_#μ = μ_ε must solve the same continuity equation. Its cost is again E|∇u|_{quot}. No gain.
   - (e) *Spin-network / character Galerkin* (KNOT-SKEIN). Block dimensions are 10⁵ already at W = 1, S = 4, and the compressed SU(2) product is not PSD at w = 0.779. A block of L ≥ 4 is far out of reach.
5. **Status:** the upper estimate is OPEN with no candidate method. The reformulation (items 2–3) is PROVED and U(1)-TRUE; its U(1)-false content is exactly the ℓ¹ resolvent decay.

## 3. Option 2: reducing the boundary sup (PROVED parts; U(1)-TRUE)

- **Lemma T1 (geometry).** For a vertex box, a plaquette containing a block link has either all four vertices in the box (so all its links are in B), or exactly two. In the second case it is (face link f) + 2 sticking-out links + 1 parallel-outer link. The plaquette set of a box is convex.
- **Lemma T2 (external-field form).**
  - Gauge-fix every sticking-out link to 1 using gauge at the outer vertices; each outer vertex adjacent to the box has exactly one sticking-out link. This leaves the block law unchanged, since outer gauge does not touch B.
  - Then μ_B^η ∝ Π_{p ⊂ B} F(U_p) · Π_{(f,ν)} F(U_f ℓ_{f,ν}⁻¹), where ℓ_{f,ν} = (outer parallel transporter around f in normal direction ν) ∈ G.
  - So η enters only through ℓ = (ℓ_{f,ν}).
- **Lemma T3 (invariance).**
  - Outer gauge leaves (μ^η, μ^{η′}) unchanged and keeps d(η_z, η′_z).
  - Box-boundary gauge h pushes both laws by h, and ρ_pen is h-invariant (conjugation invariance of the penalty).
  - Hence K^pen_B(z) is a function of the joint class [ℓ, ℓ′] modulo the full gauge group. For a single sup it depends only on [ℓ] ∈ G^{F_∂}/G^{V_∂}.
  - The box surface is a cubical S³, simply connected, so [ℓ] is trivial iff every surface plaquette holonomy of ℓ is 1. This is the identity-bc class, where first-order GI influence vanishes (Lemma Q6).
- **Dimension count.** dim [ℓ] ≈ 3·(#(f,ν) − N_∂) ≈ 6N_∂, against 12N_∂ for raw η: a factor ≈ 2. At L = 4, τ = 4 (N_∂ ≈ 500) that is ≈ 3·10³ dimensions; at L = 6, about 7·10³.
- **What would be needed and is missing:** a principle locating the sup.
  - For U(1) with positive Fourier coefficients (heat kernel, Villain), Ginibre inequalities give monotonicity of correlations in suitably signed boundary fields. That is **U(1)-only**.
  - For SU(2) no Griffiths/FKG analogue is known for gauge fields. The MC data (FINITE-BOX-QUOTIENT §5) show that the worst class changes with size (Haar at L ≤ 5, typ/id at L = 6).
  - So the reduction to boundary plaquette holonomies is **PROVED but not finite**. A Lipschitz net over [ℓ] needs (π/δ)^{~6N_∂} points: infeasible.

## 4. Kill / continue

- **Kill criteria from 2026-11-28 §8, updated:**
  - K1 (link metric): met. Quotient: lower bounds < 1 at L6τ6, so it is *not* met for the quotient form, but that is lower-bound information only.
  - K2 (no finite sup reduction): **met** (§3).
  - K3 (no SU(2)/U(1) separation at feasible sizes): **met** (FINITE-BOX-QUOTIENT §5 and §1 here).
  - New **K5** (no upper-estimate method): **met** (§2).
- **Recommendation: PARK the finite-box route as a proof strategy at w = 0.779.**
  - Keep Theorem A/Â, Lemmas Q1–Q6 and T1–T3 as proved plumbing; they hold equally for U(1).
  - The remaining content is a block-scale ℓ¹ Helffer–Sjöstrand decay estimate. It is mass-gap content at block scale, and no known method certifies it for compact non-abelian groups at this coupling.
- **Reopen trigger.** Any one of:
  - (i) a Gaussian-reference or multiscale convexity method for compact SU(2) at intermediate coupling;
  - (ii) a non-abelian correlation inequality locating the boundary sup;
  - (iii) a matrix-free certified transfer at W ≥ 2 with a PSD-preserving compression (KNOT-SKEIN §5 direction), which would give independent block data.
