# KNOT-SKEIN: knot type, spin-network gluing, and a W=1 transfer in this basis (2026-11-29)

Requested by darthur (t361u): explore whether knot-theory ideas help the finite-box attack on `hfine_Tmin_779_OPEN`. The parent brief asked for a test of three claims, not an assumption of them: (1) classical Kauffman/Jones data is invisible at SU(2) Wilson loops, and whether knot type of vortex loops/surfaces supplies a small parameter; (2) the constructive gluing formula in the spin-network basis and a formulation of the finite-box influence Y(L₀) with DOB-COB weights; (3) an exact (not Monte Carlo) transfer operator on the smallest 4D boxes, SU(2) versus matched U(1), with a rigorous truncation error.

**Base:** `origin/main` 49f38682aa2bc2805a476373a0df076610888bd8. Worktree `/workspace/knot_wt`, branch `knot-skein-2026-11-29`. Other worktrees (`memo_wt`, `lit_wt`, `d779_wt`, `nr_wt`) were not modified. No Lean on the box. No change to `docs/pdf_references`. No push.

**Status labels.** PROVED (paper proof in this note, or already in the repo, cited). COMPUTED-CERT (exact rational, or a Fraction enclosure). COMPUTED-NUM (float64 / numpy.linalg, identities checked). CONJECTURE. OPEN. NO-GO. Every item is tagged U(1)-TRUE or U(1)-FALSE.

**Machine-checked:** nothing new. **Computed:** `computations/knot_skein_2026_11_29/`. Limits: `prlimit --as=1GiB`, `OMP_NUM_THREADS=1`, `python3 -P`, one heavy job at a time. A finite-box Monte Carlo (`block_ds_lower.py`) was running when this work started; theory and the light scripts were done first, and the transfer job was started only after that process had finished (`ps`).

---

## 0. Verdict

1. **There is no small parameter from the knot type of vortex loops or surfaces.** (NO, §1.) Classical Kauffman/Jones data of an embedded curve is invisible to SU(2) Wilson loops: the Mandelstam skein is the Kauffman relation at A=−1, which is crossing-symmetric; the Jones polynomial at t=1 depends only on the number of components; and (Bullock) the Kauffman bracket skein module of a 3-manifold at A=−1, modulo nilradical, is the coordinate ring of the SL(2,ℂ) character variety of π₁, hence depends on free homotopy classes, not on knot type beyond homotopy. The only knot-theoretic invariant that enters the standard centre-vortex contribution to a fundamental Wilson loop is the linking number of the loop with a vortex surface, reduced modulo 2. That is U(1)/ℤ₂-true. Vortex weights in that picture depend on area (and surface density), not on knot type; any residual knot-type effect is entropic, not a small Boltzmann factor. The project's own even/odd (centre) ratio is f_odd(1)/f_even(1) = 0.996165210164 (COMPUTED-CERT, tail < 10⁻²⁸⁹). That is not a small parameter.

2. **The gluing formula and the spin-network transfer are the right gauge-quotient language for Y(L₀), but they do not discharge `hfine_Tmin`.** (§2–§4.) On a closed trivalent spatial graph the Haar-ON spin-network basis is orthogonal with a diagonal Gram G_{jj}=1 (after the √d normalisation used here). For a 4D box split as B₁ ∪_Σ B₂ one has Z(B₁ ∪ B₂) = ⟨Z₁ | Z₂⟩ in that ON basis, or Z(B₁ ∪ B₂) = ⟨Z₁ | G⁻¹ | Z₂⟩ in a bare (non-ON) basis. This is Peter–Weyl / Schur orthogonality (PROVED, §2; U(1)-TRUE plumbing). The finite-box memo (`FINITE-BOX-DS-MO-2026-11-28`, not modified here) already proved a link-metric implication DS-COB ⇒ `hfine_Tmin` (Theorem A, U(1)-TRUE) and killed that form of the criterion by a static-gauge soft mode, recommending a gauge-quotient reformulation. The spin-network basis *is* that quotient. The missing piece is the path-coupling / A1 step in the Gram metric (OPEN, as in that memo §9). U(1) control sits entirely in the finite check: the same construction with charge networks and a trivial Gram must fail for matched Villain U(1) at β_V = 0.667 once the box is larger than the photon threshold (W ≳ 7 at η=1/5; W ≈ 293 at η=0.958, free-photon heuristic).

3. **Exact transfer on the smallest 4D box (free-bc cube, W=1) is computable, and it does not separate SU(2) from U(1).** (§5.) In the spin-network basis of the cube graph (12 edges, 8 trivalent vertices): dim = 1, 32, 1013, 14879, 148678 at S=0,1,2,3,4. Plaquette operators were calibrated so that χ₀ = I (max error 2·10⁻¹⁶), they are Hermitian, opposite faces commute, and the SU(2) fusion ring holds on the external-zero sector whenever fusion outputs stay inside the cutoff. At the comfortable nomes w=0.35 and w=1/2 the magnetic operator is PSD, λ₀=1 to six digits, and the gap proxy is the 4-edge spatial plaquette cost u₁⁴ = w¹², with only a small magnetic correction, equally for SU(2) and matched U(1):

   | w | SU(2) λ₁/λ₀ (S=SK=2) | U(1) λ₁/λ₀ (N=NK=2 or 3) | w¹² |
   |---|---|---|---|
   | 0.35 | 3.3568·10⁻⁶ | 3.3793·10⁻⁶ | 3.3792·10⁻⁶ |
   | 1/2 | 2.3249·10⁻⁴ | 2.4439·10⁻⁴ | 2.4414·10⁻⁴ |

   (λ₁/λ₀)⁴ is ~10⁻²² and ~10⁻¹⁵, far below η=0.958, as expected at W=1. At the physical nome w=779/1000 the truncated character expansion of the heat kernel is *not* a positive function at every SK (it is negative at SK=1 and SK=3; positive at SK≥4, and also at SK=2 as a function). Worse, the face-by-face compressed product ∏_p (P K_p P) is not the Galerkin compression P(∏_p K_p)P, and it fails to be PSD at every (S,SK) tried (S≤2). So M^{1/2} is not defined and there is no certified SU(2) transfer at w=0.779 in this approximation. A Hermitian proxy T'=K^{1/2} M K^{1/2} exists and gives λ₁/λ₀ ≈ 0.040, but that number is not a transfer-matrix eigenvalue of the true theory. Matched U(1) at w=0.779, N=3, *is* PSD and gives λ₁/λ₀ = 0.06227, (λ₁/λ₀)⁴ = 1.50·10⁻⁵, again a W=1 number, not the large-W photon. **W=1 cannot exhibit the U(1)-FALSE content.** S=3 already has dimension 14879 (a dense matrix is 1.8 GiB, over the box cap); S≥4 is the positivity threshold of the kernel and is not storable densely.

4. **Recommendation.** Do not chase knot polynomials, skein modules, or vortex knot type as a source of a small parameter. Do use the spin-network / charge-network basis as the gauge-quotient language for Y(L₀), as the finite-box memo already indicated. The next math step is still the one in that memo §9: re-prove the A1 contraction for a length metric on gauge-invariant (spin-network) data, with an explicit U(1) control. A W=1 transfer certificate, even a perfect one, cannot close `hfine_Tmin`. A rigorous SU(2) transfer at w=0.779 needs the Galerkin compression of the *product* of plaquette kernels (or a high enough SK and S that the compressed product stays PSD), which on the box is a matrix-free / sparse problem starting at S=3 and is not a width-uniform argument. No Monte Carlo of signed spin-foam amplitudes: SU(2) 6j symbols are signed (at S=2, 7392 of 34830 nonzero recouplings are negative).

---

## 1. Is there a small parameter from knot type?  NO

### 1.1 What classical knot polynomials can see at SU(2) Wilson loops

**Mandelstam / SU(2) trace identity (PROVED, elementary; U(1)-TRUE as an identity of traces, but the identity is special to 2×2, det=1).** For A,B ∈ SU(2), Cayley–Hamilton gives B + B⁻¹ = (Tr B) I, hence

Tr(A) Tr(B) = Tr(A(B+B⁻¹)) = Tr(AB) + Tr(AB⁻¹).

This is the skein of a crossing versus its two smoothings, with the two crossings L₊ (AB) and L₋ (AB⁻¹) entering *symmetrically as a sum*.

**Kauffman bracket at A=−1 is crossing-symmetric (PROVED, axiom + exact state sum; U(1)-TRUE as a formal identity of the skein).** The Kauffman skein is ⟨L₊⟩ = A ⟨L₀⟩ + A⁻¹ ⟨L_∞⟩, and likewise with A ↔ A⁻¹ for L₋. Hence ⟨L₊⟩ − ⟨L₋⟩ = (A − A⁻¹)(⟨L₀⟩ − ⟨L_∞⟩). The prefactor A − A⁻¹ vanishes at A=±1 (COMPUTED-CERT: the Laurent polynomial A − A⁻¹ evaluates to 0 at A=−1 and at A=1, and to 2i at A=i). The loop value is δ = −A² − A⁻², which is −2 at A=±1 and +2 at A=i. A framed unknot of writhe ±1 has bracket −A^{±3}, and the two kinks (a crossing change) are equal at A=−1 (both evaluate to 1) and unequal at A=i (+i versus −i). So A=i, which is the point with loop value +2 = dim(fundamental), is *not* crossing-symmetric; the classical SU(2) trace identity is the A=−1 (or A=1) skein, with loop value −2, matching the sign convention of the character map below.

**Jones at t=1 is trivial (PROVED, from the skein + computation; U(1)-TRUE as a formal identity).** The Jones skein t⁻¹ V(L₊) − t V(L₋) = (t^{1/2} − t^{-1/2}) V(L₀) becomes V(L₊) − V(L₋) = 0 at t=1, and the coefficient of V(L₀) also vanishes. Crossing change is a null move, so V(·, t=1) depends only on the number of components. The unlink formula V(unlink_n) = (−t^{1/2} − t^{-1/2})^{n−1} gives V(t=1) = (−2)^{n−1}. This was confirmed by exact state sums (COMPUTED-CERT): writhe-normalised unknot V(1)=1; positive Hopf (2 components) V(1)=−2, equal to the 2-unlink; right-handed trefoil PD with the standard bracket A⁷ − A³ − A⁻⁵, writhe ±3, V(1)=1. (The leftover t-exponents in the Jones polynomial of the trefoil depend on the t ↔ t⁻¹ convention; only the specialisation t=1 is used.)

**Skein module at A=−1 is the character ring (PROVED in the literature, read; U(1)-FALSE in the sense that the ring is of SL(2) characters, not U(1) characters).** I read Bullock, q-alg/9604014, through the main theorems (not every trace-identity calculation in §§3–4). The Kauffman bracket skein module specialised at A=−1 is denoted V(M). The map Φ: V(M) → R(M) is Φ(K)(χ_ρ) = −χ_ρ(K), with χ_ρ = Tr ∘ ρ for ρ: π₁(M) → SL(2,ℂ). The skein relation is sent to the trace identity Tr(AB)+Tr(AB⁻¹)=Tr(A)Tr(B); the framing relation is sent to −Tr(I)+2=0. Theorem 3: Φ is a well-defined surjection of algebras. Theorem 10(4): Φ induces an isomorphism V(M)/√0 ≅ R(M), the coordinate ring of the SL(2,ℂ) character variety of π₁(M). (Przytycki–Sikora, q-alg/9705011, was opened for the matching statement and the A=−1 specialisation; I did not re-read every section.)

**What knotting information can and cannot appear.**

- *Cannot appear, for a single Wilson loop in a simply-connected region:* the Jones/Kauffman polynomial of the embedding, or any other isotopy invariant that is trivial on free homotopy. On a spatial 3-manifold M, a Wilson loop in a representation of π₁(M) depends on the conjugacy class of the based loop, i.e. on the free homotopy class. The trefoil and the unknot, both null-homotopic in S³, give the same character, Tr(I)=2 (or −2 in Bullock's sign). This is the content of the isomorphism above: the algebra of Wilson loops, modulo Mandelstam, *is* the character ring, and the character ring does not see knot type beyond homotopy.
- *Can appear, but not as a small parameter:* (i) homotopy classes of loops, including winding around the spatial torus, as coordinates on the character variety; (ii) joint functions of several loops, including non-abelian holonomy of a link group — Milnor μ-invariants and Massey products can be detected by representations π₁(S³ \ L) → SU(2) when meridians fail to commute (e.g. a Hopf link versus an unlink has a relation in the character variety; a Borromean link is the standard Massey/μ(123) example). These are still functions on a character variety, i.e. algebraic constraints, not a Boltzmann small parameter; (iii) *centre-vortex linking.* In 4D a Wilson loop links a closed 2-surface. For SU(2), the centre is ℤ₂, and a thin centre vortex multiplies the holonomy by z ∈ {±1} according to the linking number reduced modulo 2 (Greensite, hep-lat/0301023, §§2–3 and the summary on p. 94: "The number of vortices mod 2, linked to a large Wilson loop in SU(2) lattice gauge theory, is found to be strongly correlated with the sign of the Wilson loop"). This is U(1)/ℤ₂-true in structure.

### 1.2 Vortex weights, entropy, and the even/odd ratio

I read Greensite hep-lat/0301023 on the mechanism (the linking discussion, the area-law argument in §6.4, and the concluding summary; I did not re-read every Monte Carlo section). The area law is argued from *statistically independent piercings of the minimal area* of a planar loop by percolating vortex surfaces. The weight of a vortex is carried by its worldsheet (excess plaquette action, a surface density that scales, a tension); there is no Boltzmann factor for the knot type of the worldsheet. If two vortex surfaces have the same area, one knotted and one unknotted, the standard effective description assigns them the same action; any difference is an entropy of embeddings, of order one, not a small parameter e^{−σ Area}. Moreover, a bound on vortex extension is argued to produce at most a *perimeter* law (§6.4): the area law itself comes from percolating surfaces and piercing statistics, not from knotting.

The even/odd split of the heat kernel at the identity is the natural "vortex activity" in this project's conventions (odd characters change sign under the centre, U ↦ −U):

f_even(1) = Σ_{s even} (s+1)² w^{s(s+2)}, f_odd(1) = Σ_{s odd} (s+1)² w^{s(s+2)}.

At w=779/1000, with nmax=50 and a geometric tail bound < 3.7·10⁻²⁹⁰ (COMPUTED-CERT, `coeffs_and_truncation.py`, agreeing with DIRECT-779 / LITERATURE-COMPLETION / `check3_vortex.py` to all reported digits):

- f_odd(1)/f_even(1) = 0.996165210164, with the enclosure collapsed at this precision (lo=hi at 12 decimals).
- f(−1)/f(1) = 0.00192107838382.

There is no small parameter in the centre sector at this coupling. Splitting off ℤ₂ vortices leaves an SO(3) theory at essentially the same coupling (already recorded in LITERATURE-COMPLETION). U(1)-TRUE as a number about the heat kernel; the physical interpretation as a vortex activity is a picture, not a theorem.

**Conclusion (NO).** Knot type of vortex loops/surfaces does not supply a small parameter for `hfine_Tmin_779_OPEN`. The only knot-theoretic invariant in the centre-vortex contribution to a fundamental Wilson loop is linking mod 2, which is abelian, and the project's own even/odd ratio is 0.99617.

---

## 2. Gluing formula (PROVED as Peter–Weyl algebra; U(1)-TRUE plumbing)

### 2.1 Haar-ON spin networks on a trivalent graph

Let G be a closed trivalent graph (every vertex has degree 3), for instance the 1-skeleton of the cube. A spin-network labelling assigns to each edge e a representation s_e ∈ ℕ (the project's integer, s=2j, dim d_s = s+1) and, at each vertex, the unique (up to phase) SU(2) intertwiner of the three incident representations, when the triad inequalities and the parity condition s₁+s₂+s₃ even hold. The Haar-ON state |s⟩ is the contraction of Peter–Weyl matrix elements √d_{s_e} D^{s_e}(U_e) with 3j-normalised intertwiners.

**Gram (PROVED, Peter–Weyl).** Distinct labellings are orthogonal, because ∫ D^{s *} D^{s'} = δ_{ss'} / d_s on each edge. After the √d normalisation, the four magnetic indices of each edge are contracted by δ's, and each vertex contributes a 3j orthogonality, with no leftover loops (the bra and ket are contracted edge by edge). Hence G_{s s'} = ⟨s|s'⟩ = δ_{s s'} in the ON basis. (In the *bare* 3j basis, without √d, one has G_{ss} = ∏_e 1/d_{s_e}.)

This was used as a convention, not only as a formal argument: the recoupling formula for a plaquette character in this basis was required to satisfy χ₀ = I (COMPUTED-NUM, max error 2·10⁻¹⁶ at S=1 and S=2), hermiticity, commutation of operators on opposite (edge-disjoint) faces of the cube (max commutator 0 at S=1,2), and the fusion ring χ_{1/2}² = χ₀ + χ₁ on the external-zero sector whenever the fusion outputs remain inside the spin cutoff (COMPUTED-NUM).

### 2.2 Gluing

Let B be a 4D lattice region, ∂B a closed 3-manifold skeleton (or a 2-sided 3-ball boundary), and H_{∂B} the Haar-ON spin-network space of the boundary graph. The lattice path integral of B, with the heat-kernel weight on every plaquette of B, defines a vector |Z_B⟩ ∈ H_{∂B} (or a covector, according to orientation), by leaving the boundary links unintegrated and expanding them in the spin-network basis.

If B = B₁ ∪_Σ B₂, with B₁ ∩ B₂ = Σ an interface and the rest of the boundaries disjoint, then, because the interior links of B₁ and B₂ are independent once the interface data on Σ is fixed, and because the Haar-ON basis of H_Σ is orthonormal,

Z(B₁ ∪ B₂) = ⟨Z_{B₁} | Z_{B₂}⟩_{H_Σ} = Σ_s  Z_{B₁}(s)^* Z_{B₂}(s).

If the boundary wavefunctions are instead written in a bare (non-ON) basis with Gram G, the same identity is

Z(B₁ ∪ B₂) = ⟨Z₁ | G⁻¹ | Z₂⟩.

This is the formula asked for. It is the Schur orthogonality of Peter–Weyl, plus Fubini for the Haar measure on interior links. U(1)-TRUE as plumbing: the same statement holds for U(1) charge networks, where the ON characters e^{inθ} already have G = I (no d_s factors).

A finite instance of the same inverse-Gram gluing for two fundamental strands already lives in the repo (`computations/four_strand_crossing_kernel.py`: the 2×2 diagram Gram of identity and swap, and its Weingarten inverse). That is a special case, not a new computation of this note.

### 2.3 Transfer operator

On a spatial slice Σ (the cube, for W=1 free bc; a cubic lattice of width W in general), the one-step transfer is the amplitude of a unit-time slab, viewed as an operator T: H_Σ → H_Σ. In the ON basis,

T_{s',s} = Z_{slab}(s at t, s' at t+1),

with the spatial magnetic weights attributed symmetrically (T_phys = M^{1/2} K M^{1/2}, K the kinetic convolution, M the multiplication by ∏_{spatial p} K_w(U_p)). This is similar to KM, and is self-adjoint and positive when M and K are. The physical eigenvalues are those of T_phys; λ₀ is the vacuum (normalised to 1 when the construction is exact), λ₁ is the top of the vacuum complement, and `hfine_Tmin` is λ₁(W)⁴ ≤ η, uniformly in W.

The kinetic term is diagonal in the spin-network basis: K|s⟩ = (∏_e w^{s_e(s_e+2)}) |s⟩. This is exact, not truncated, as soon as the Hilbert space is specified. The magnetic term is a product of Wilson-loop (character) operators on the spatial plaquettes, each expanded as Σ_r (r+1) w^{r(r+2)} χ_r(U_p), with χ_r computed by 6j recoupling at the four vertices of the face (formula in `transfer_cube.py`, tested as above).

DOB-COB weights enter the *influence* of this operator, not its definition: the cocycle W_{ij} = g_i h_j = R^{t_i − t_j} of `DobrushinCocycle.cocycleW` is the same one-sided time weight used in `FINITE-BOX-DS-MO` §2.

---

## 3. Y(L₀) in the spin-network basis, and the gap

**The finite-box memo's Theorem A is not repeated here** (it lives in `memo_wt` and was not touched). Its shape is: a Dobrushin–Shlosman / Martinelli–Olivieri condition DS-COB(V, R, α), with coboundary weights W_{xy} = R^{t_x−t_y}, implies the repo bridge `evenDecay_of_centredPowerDecayVC` and hence `hfine_Tmin` at η = R⁻⁴, for every W. For η=0.958 one needs only R=1.0108. The implication is U(1)-TRUE. The link-metric form of the condition is killed by a residual static-gauge soft mode (memo §§4–5,8). The recommended next step is a *gauge-quotient* metric (memo §9).

**Spin-network formulation (draft, OPEN as an implication; U(1)-TRUE as plumbing).** Let H_Σ be the Haar-ON spin-network space of a spatial slice, or of the boundary of a 4D block V of spatial size L₀ and time extent τ. For two boundary spin-network states ψ, ψ' that agree outside a face F ⊂ ∂V, let μ^ψ, μ^{ψ'} be the (normalised) states induced on a region A ⊂ V, or on the opposite face, by the box amplitude of §2.2. Set

K_V(F) := sup  d(μ^ψ, μ^{ψ'}) / ( w_F · d_Σ(ψ,ψ') ),

the sup running over admissible pairs that differ only on F, with d_Σ the Hilbert (or 1-Wasserstein of the ON coordinates) metric, and w_F = R^{t_F} the DOB-COB weight. Then

Y(L₀) := sup_{F ⊂ ∂V} Σ  K_V(F)    (or the DS sum over the finitely many truncated block shapes, as in the memo §2),

and the hoped-for condition is Y(L₀) ≤ α < 1 at some R ≥ 1.0108.

**What is proved and what is not.**

- The *form* of the implication "Y(L₀) < 1 at rate R ⇒ ∀W λ₁(W)⁴ ≤ R⁻⁴" is the same as Theorem A, once the metric is a length metric on gauge-invariant data with a single-site (or single-face) decomposition allowing path coupling. That identification, for the Gram metric, is OPEN (the memo's A1 step in the quotient). It is not claimed here. A Lean-ready statement would be a Prop `SpinNetworkDS_implies_hfine` with the same shape as the memo's draft `FiniteBoxInfluence_implies_hfine` / Theorem A, constructive, no `Classical.choice`, axioms in {propext, Quot.sound}. It should not be formalised until A1 is written.
- Because the basis already quotients by gauge, the static-gauge soft mode of the link-metric form does not act. That is the only sense in which this basis "helps Y(L₀)". It does not compute Y, and it does not prove the implication.
- **U(1) control (mandatory, U(1)-FALSE content of the check).** The same construction with U(1) charge networks (Kirchhoff 1-cycles, G=I, magnetic operators = Fourier shifts by face cycles, kinetic q^{n_e²} with q=w³) must have Y(L₀) fail at matched β_V=0.667 once L₀ is larger than the photon threshold of the target η. Otherwise Theorem A (or its quotient form) would give matched U(1) a uniform gap, which is false in the Coulomb phase (CONJECTURE-level as a theorem, numerically standard; rigorous at large β_V by Guth / Fröhlich–Spencer, as in DIRECT-779). Free-photon heuristic (COMPUTED-NUM, same formula as DIRECT-779, reproduced): λ₁⁴ crosses 1/5 at W=7 (0.212) and 0.958 at W=292–293. W=1, computed exactly below, is nowhere near that threshold.

---

## 4. Sign problem

SU(2) 6j symbols are signed. In the cube calculation, at S=SK=2, 27438 of the nonzero recoupling contributions were positive and 7392 were negative (COMPUTED-NUM). The heat-kernel coefficients (s+1)w^{s(s+2)} are positive, and the true path integral is positive, but individual spin-foam amplitudes are not. This does not block exact diagonalisation of a finite matrix. It does block a sign-free Monte Carlo over foams, and it forces truncation-error bounds that use absolute values (triangle inequality) to be pessimistic. I did not run any Monte Carlo of signed amplitudes.

U(1) charge-network amplitudes are unsigned (Fourier coefficients q^{n²} > 0, shifts have coefficient 1).

---

## 5. Computations (W=1 free-bc cube)

Geometry: spatial box [0,1]³, the project's free-bc width W=1. The transfer is one time step (a single 4-cube). Hilbert spaces:

| basis | cutoff | dimension |
|---|---|---|
| SU(2) spin networks, s_e ≤ S | 0,1,2,3,4 | 1, 32, 1013, 14879, 148678 |
| U(1) circulations, \|n_e\| ≤ N | 0,1,2,3,4 | 1, 69, 767, 3955, 13653 |

S=3 already makes a dense matrix 14879² × 8 bytes ≈ 1.8 GiB, over the box cap; S=3 was not run as a dense job. U(1) N=3 (dim 3955) was the heaviest dense job, peak RSS 788 MiB.

**Truncation of the heat kernel (COMPUTED-CERT tails; COMPUTED-NUM positivity).** Convolution 2-norm tail = u_{S+1} = w^{(S+1)(S+3)}. Multiplication L^∞ tail = tail_f(S) = Σ_{s>S} (s+1)² w^{s(s+2)}, with a geometric remainder. At w=779/1000: tail_f(S=2) ≤ 0.446, tail_f(S=3) ≤ 0.068, tail_f(S=4) ≤ 0.00607, tail_f(S=5) ≤ 3.14·10⁻⁴. The truncated class function K^{≤SK}(θ) = Σ_{s≤SK} (s+1) w^{s(s+2)} χ_s(θ) is positive for all θ at w=0.35 and w=1/2 already at SK=1. At w=0.779 it is *negative* at SK=1 (K(π)=−0.891) and SK=3 (K(π)=−0.048), and positive at SK=2 and at SK≥4, converging to K(π)/K(0) = f(−1)/f(1) = 0.00192. Odd truncations overshoot at the antipode because χ_s(π) = (−1)^s (s+1).

**A further, structural truncation error.** Even when K^{≤SK} is a positive function, the operator used here is the product of *compressed* face operators ∏_p (P_S K_p^{≤SK} P_S), not the Galerkin compression P_S (∏_p K_p) P_S of the true magnetic weight. The latter is PSD whenever the kernel is a positive function; the former need not be. This is why, at w=0.779, M failed to be PSD at every (S,SK) with S≤2, including SK=2 where the *function* is positive. The correct transfer matrix element is a 16-vertex 6j contraction of the 4-cube (the repo already has the closed-foam product formula in `computations/vertex_amplitude.py`) with two open spatial 3-faces. That contraction was not run in this pass.

### 5.1 Comfortable nomes, where M is PSD (COMPUTED-NUM, not a certificate of `hfine`)

Self-adjoint T = M^{1/2} K M^{1/2}. λ₀ should be 1; the gap proxy is λ₁/λ₀. Recoupling tests as in §2.1.

| group | w | cutoff | dim | λ₀ | λ₁/λ₀ | (λ₁/λ₀)⁴ | w¹² |
|---|---|---|---|---|---|---|---|
| SU(2) | 0.35 | S=SK=1 | 32 | 1.00000017 | 3.3730·10⁻⁶ | 1.29·10⁻²² | 3.379·10⁻⁶ |
| SU(2) | 0.35 | S=SK=2 | 1013 | 1.00000017 | 3.3568·10⁻⁶ | 1.27·10⁻²² | 3.379·10⁻⁶ |
| U(1) | 0.35³ | N=NK=2 | 767 | 1.00000009 | 3.3793·10⁻⁶ | 1.30·10⁻²² | 3.379·10⁻⁶ |
| SU(2) | 1/2 | S=SK=1 | 32 | 1.000107 | 2.4037·10⁻⁴ | 3.34·10⁻¹⁵ | 2.441·10⁻⁴ |
| SU(2) | 1/2 | S=SK=2 | 1013 | 1.000107 | 2.3249·10⁻⁴ | 2.92·10⁻¹⁵ | 2.441·10⁻⁴ |
| U(1) | (1/2)³ | N=NK=2 | 767 | 1.000053 | 2.4439·10⁻⁴ | 3.57·10⁻¹⁵ | 2.441·10⁻⁴ |
| U(1) | (1/2)³ | N=NK=3 | 3955 | 1.000053 | 2.4439·10⁻⁴ | 3.57·10⁻¹⁵ | 2.441·10⁻⁴ |

The U(1) N=2 and N=3 values at w=1/2 agree to all printed digits (truncation in N is converged). SU(2) S=1 and S=2 at w=0.35 agree at the 0.5% level; at w=1/2 the magnetic correction is a few percent (SU(2) slightly below the pure kinetic value w¹², U(1) slightly above). The first excitation is a 4-edge spatial plaquette of fundamental charge, with kinetic weight u₁⁴ = w¹². This is U(1)-TRUE at W=1: the two groups do not separate. The free-photon heuristic at W=1 (λ₁⁴ ≈ 0.0052, λ₁ ≈ 0.27) is a weak-coupling number and is *not* the W=1 gap; the cheaper excitation is the strong-coupling plaquette.

### 5.2 Physical nome w=779/1000 (COMPUTED-NUM, not certified)

SU(2), M not PSD at (S,SK)=(1,1), (1,2), (2,2), (2,3); min eigenvalues of M were −0.32, −0.18, −0.66, −0.73. T = M^{1/2} K M^{1/2} is not defined. The Hermitian proxy T' = K^{1/2} M K^{1/2} (similar to KM when defined) has a few negative eigenvalues and a largest pair (S=2, SK=2) λ₀≈1.426, λ₁/λ₀≈0.0396, (λ₁/λ₀)⁴≈2.47·10⁻⁶; SK=3 is almost the same (0.0398). These are **not** claimed as transfer eigenvalues of the true theory.

Matched U(1), q=w³=0.472729139, β_V=0.66735 (float): at N=1, M is not PSD (min eig −0.017). At N=2 and N=3, M is PSD and the spectrum has converged:

- N=2: λ₀=1.204003, λ₁/λ₀=0.062266, (λ₁/λ₀)⁴=1.5032·10⁻⁵, dim=767.
- N=3: λ₀=1.204006, λ₁/λ₀=0.062267, (λ₁/λ₀)⁴=1.5032·10⁻⁵, dim=3955.

λ₀≠1 is a truncation artefact of the magnetic product (missing high-charge modes). The ratio is stable and of the same order as w¹²=0.04994, with a ~25% magnetic correction. It is still a W=1 number, four orders of magnitude below the free-photon W=1 value and eight orders below η=0.958. **A W=1 computation cannot implement the U(1) control**, which is a long-distance photon.

### 5.3 Resources

All jobs: `prlimit --as=1073741824`, `OMP_NUM_THREADS=1`, `python3 -P`. Wall-clock: coefficients <1 s; Kauffman <1 s; transfer suite 105.6 s; positivity + T' proxy 26 s. Peak RSS 787.8 MiB, during the U(1) N=3 dense diagonalisation (dim 3955). SU(2) S=2 peaked at 79 MiB. No other heavy Python job was running during the transfer suite.

---

## 6. What this does and does not say about Y(L₀)

The spin-network basis makes the *operator* of a finite block explicit, and at W=1, w≤1/2, the spectrum is computable and agrees with a simple kinetic picture, equally for SU(2) and U(1). That is evidence that the basis is correctly normalised and that the gauge quotient is tractable on the smallest box. It is not a computation of Y(L₀), which is a *supremum over boundary data* of an influence, and it is not a width-uniform gap.

At w=0.779 the same construction, with a face-by-face compressed magnetic product, is not a positive transfer on any certifiable cutoff that fits in 1 GiB as a dense matrix. A matrix-free Galerkin (the 16-6j open 4-cube) could in principle be tried at S=3, still only W=1, still U(1)-TRUE at that volume. It would not close `hfine_Tmin`, and it is not recommended as the next use of box time.

---

## 7. Lean-ready statements (draft only; not formalised)

Intuitionistic, Mathlib-free, no `Classical.choice`. For later Mac work, if wanted:

1. The ON Gram of trivalent spin networks (finite graph, finite spin cutoff) as a rational identity of 3j / Peter–Weyl, axioms in {propext, Quot.sound}. U(1)-TRUE plumbing.
2. The coboundary weights already in `DobrushinCocycle.cocycleW`.
3. A named Prop `SpinNetworkDS_implies_hfine`, *not* to be formalised until the path-coupling step in the Gram metric is written on paper.

Nothing in this list is a chart change.

---

## 8. Recommendation

1. Drop knot polynomials, skein-module specialisations, and vortex knot type as sources of a small parameter. The argument in §1 is the reason, not a lack of effort.
2. Keep the finite-box / gauge-quotient route of `FINITE-BOX-DS-MO` §9, now with the spin-network (SU(2)) and charge-network (U(1)) Hilbert spaces as the explicit quotient. The next *math* is the A1 contraction in that metric, with the U(1) control stated as a failure of Y at large L₀, not as a W=1 computation.
3. Do not spend box time on W=1 certificates, Doeblin refinements, or Monte Carlo of signed foams. Those cannot reach a project-useful statement (already the conclusion of DIRECT-779 §6 and of the finite-box memo's kill criteria at small blocks).
4. No push until darthur says so.

---

## 9. Reading and computation log (what I actually opened)

**Read in full, statements and proofs as used above:** Bullock, q-alg/9604014 (abstract, §§1–2, Theorem 3, Theorem 10 and its proof sketch; not every Procesi/Razmyslov identity in §§3–4). The Kauffman and Jones specialisations, and the Mandelstam identity, were computed or proved in this note, not taken from a paper.

**Read for the statements used:** Przytycki–Sikora, q-alg/9705011 (introduction and the A=−1 / character-ring statements; not every later section). Greensite, hep-lat/0301023, on linking (pp. 14–16 and around eq. (43)), the area-law / piercing / extension argument (§6.4), and the concluding summary (p. 94). I did not re-read the Monte Carlo catalogues.

**Repo, not re-derived:** `DobrushinCocycle.lean` (cocycle / coboundary weights); `FINITE-BOX-DS-MO-2026-11-28.md` (Theorem A, kill of the link-metric form, gauge-quotient recommendation) — read, not modified; `LITERATURE-COMPLETION-2026-11-28.md` and `DIRECT-779-2026-11-28.md` (statement of `hfine_Tmin`, η table, U(1) matching, even/odd ratio); `computations/wigner_6j.py` (exact 6j); `computations/vertex_amplitude.py` and `four_strand_crossing_kernel.py` (existing 4-cube / Gram-inverse special cases).

I have not cited a result I did not read at the depth just stated, and I have not claimed a transfer-matrix gap at w=0.779.
