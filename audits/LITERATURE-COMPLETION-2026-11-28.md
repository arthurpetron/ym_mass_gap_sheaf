# LITERATURE-COMPLETION: Piazza–Shen, Li–Lu, Hayakawa et al. toward `hfine_Tmin_779_OPEN` (2026-11-28)

Requested by darthur (t358u, t359u): take the papers previously judged "not reaching 4D at this coupling" and push them to the form needed by **completing or adapting them**. Real math progress, not docs-only. This is box work: full proof-reads, quantitative comparison, attempted extra lemmas, and light recomputation. **No Lean, no push, no change to `docs/pdf_references`.**

**Base:** `origin/main` b4b819774e364e6395afae7b0cdf0ccb8c883021. Worktree `/workspace/lit_wt`, branch `literature-completion-2026-11-28`. Other worktrees were not touched. PDFs used for reading were copied or downloaded into `/workspace/lit/` (not into the repo). In this b4b81977 checkout, `docs/pdf_references/` is absent. A read-only check of other checkouts found the four target papers already stored under `ym_prover_wt/docs/pdf_references/functional_inequalities/` (2610.35286, 2610.35759) and `schur_shorted_operators/` (2609.39802, 2610.23695); those files were not modified. The snapshot `ym_step2cond/docs/pdf_references/` contains only four unrelated PDFs (Chevyrev–Garban Villain, two 2026 preprints, Drouffe–Zuber).

**Machine-checked:** nothing new. **Computed:** the convention-matching and curvature/Doeblin numbers in §0 and §8 (`computations/literature_completion_2026_11_28/`, stdlib only, `<1 s`, 1 GiB `prlimit`). They agree with `SCOPE-SLAB-CURVATURE-2026-11-27` and `DIRECT-779-2026-11-28` to the reported digits. **No theorem of this note is a Lean statement.** Anything proposed for later Lean is intuitionistic, Mathlib-free, and axiom-bounded, and is marked as a draft.

**Bottom line.** I read the four papers through their proofs (the previous pass had only statements, or statements plus a skim, for Hayakawa and for Li–Lu §§4–5). I also read the closest relatives listed in §7 at the depth recorded there. **None of them can be completed, by a lemma I could prove, to a width-uniform 4D SU(2) heat-kernel transfer gap at nome `w = 779/1000`.** The exact numerical gaps are:

- Shen–Zhu–Zhu Bakry–Émery / Wilson matching: our `β_W = 2.255…` is **27.06×** the SZZ threshold `β_W < 1/12`, and the SZZ curvature constant is `KS = −26.06` (needs `KS > 0`). Cao–Nissim–Sheffield's improved vertex-σ-model factor still leaves a **13.53×** deficit (`β_W < 1/6`).
- Heat-kernel configuration-uniform Bakry–Émery (the action actually used): at the centre configuration, `K = 2 + 16 φ''(π) = −159.79`, with `φ''(π) = −10.1119`. The method requires `|φ''(π)| < 1/8`; the curvature defect is **80.90×** too large. The nome threshold is `w* = 0.30434` (`u* = 0.02819`) versus `w = 0.779`. This is the same no-go as `SCOPE-SLAB-CURVATURE` (recomputed, not new).
- Piazza–Shen: the 2D convolution / block-independence mechanism does not have a 4D analogue that I can prove. The missing lemma is a Hessian bound on the *effective action of a 4D block interior*, which is a 3D Yang–Mills LSI at the same coupling — not easier than `hfine_Tmin`.
- Li–Lu: the criterion needs a Gaussian reference and `η = ‖b‖_{L^2(ds)} < 1` for the smoothed interaction Hessian. Compact SU(2) links have no such Gaussian. A Haar / heat-kernel replacement can be *stated* (Lemma L, OPEN); I cannot verify `η < 1` at this coupling, and a microscopic bound already gives `b(0) ≫ 1`.
- Hayakawa 2609.39802: finite-group, vertex-term quantum doubles, cubic graphs of girth ≥ 6, and `βJ < log(5/3) ≈ 0.5108` (or `log 3 ≈ 1.0986` for `S_3`). The 4D hypercubic lattice has girth 4; the interaction is a plaquette heat kernel on a compact group; the coupling is not high-temperature. The abstract assembly theorem is usable as a *shape* for a finite-box criterion, not as a proof of the inputs.
- Hayakawa 2610.23695 (ROL): the spectral-descent theorem is an abstract local-to-global machine. Its inputs (Gram / link-walk / terminal energy, or spectral independence `λ_max(Ψ) ≤ η_k`) at this coupling are the open problem. The implication "those inputs ⇒ a volume-uniform Glauber / heat-bath gap" is U(1)-TRUE in structure and therefore cannot, by itself, be evidence for the SU(2) gap (matched U(1) is on the Coulomb side of the Villain transition and breaks `η = 1/5` at `W = 7`).

`hfine_Tmin_779_OPEN` stays OPEN. The only precise new reduction this reading supplies is a named, literature-backed form of the finite-box implication already recommended in `DIRECT-779` §6 / route R1: the missing operator hypotheses are exactly Hayakawa's Theorem 1 (classical specialisation) or ROL Theorem 5.2 / Corollary 6.5, and a SZZ-type Poincaré-to-clustering step is then needed to reach the transfer operator. That implication is not proved here. It does not discharge the statement.

---

## 0. Target, dictionary, and numbers used below

The head input is `hfine_Tmin_779_OPEN`: for every spatial width `W`, `WilsonVacuumSqTwoStepFactor` at nome `779/1000` with factor `η`. The project value is `η = 1/5`; the weakest seed-monotone value is `η = 0.958`. Equivalently `λ_1(W)^4 ≤ η` for the OS transfer operator on the vacuum complement of the infinite-time heat-kernel slab, free spatial boundary on `[0,W]^3`. Required gaps:

| `η` | `λ_1` bound | required `m_W = −log λ_1` |
|---|---|---|
| `1/12` (old T4) | `0.53728` | `0.62123` |
| `1/5` (T_min) | `0.66874` | `0.40236` |
| `0.958` | `0.98933` | `0.010727` |

(Computed: `quant_constants.py`. Agrees with `DIRECT-779` §1.)

Dictionary, from the repo:

- `coeffW w s = (s+1) w^{s(s+2)}`, `u = w^3`. At `w = 779/1000`, `u = 472729139/10^9 = 0.472729139`.
- Heat time: `τ = −4 ln w` on radius-2 `S^3` (`K = 1/2`); unit-`S^3` time `t = −ln w` with `Ric = 2`. Bakry–Émery numbers below use the unit metric, as in Shen–Zhu–Zhu after rescaling (`SCOPE-SLAB-CURVATURE` §1).
- The carrier is the **heat-kernel** action, not Wilson. Wilson `β_W` is used only to match the fundamental character coefficient, `I_2(β_W)/I_1(β_W) = u`, giving `β_W = 2.255265…`.
- SZZ / Piazza–Shen measure: `dμ ∝ exp(N β Re Tr U_p) ∏ dHaar(U_e)`. For SU(2), `exp(2 β_SZZ Tr U_p)`. Standard Wilson SU(2) is `exp((β_W/2) Tr U_p)` (action `β_W ∑ (1 − ½ Tr U_p)`). Hence `β_SZZ = β_W/4`. This is the matching that converts SZZ's `|β| < 1/(16(d−1))` into `β_W < 1/12` for `d = 4`, as already recorded in `work_plan.md`.
- Matched U(1): `q = u`, Villain `β_V = −1/(2 log q) = 0.66735`. The 4D Villain transition is near `0.64`, so this point is on the Coulomb (gapless) side. Free-photon estimate: `λ_1(W)^4` crosses `1/5` at `W = 7` and `0.958` at `W ≈ 293` (`DIRECT-779` §3; not rerun).
- Inhabited Doeblin: `f(−1)/f(1) = 0.001921078…`; `f_odd(1)/f_even(1) = 0.99616521…`. The mix-rate is useless for any `η < 0.958` already at `W = 1`.

**U(1) rule, applied throughout.** A claim is U(1)-TRUE if its hypotheses and mechanism also hold for the matched U(1) theory. Such a claim cannot be evidence for `hfine_Tmin`. A claim is U(1)-FALSE if it uses non-abelian structure (positive Ricci, a centre, a faithful representation of the centre, non-abelian defect topology, etc.) in an essential way. U(1)-FALSE structure is necessary, not sufficient.

---

## 1. Piazza–Shen, arXiv:2610.35286 (13 pp.)

**Read:** the whole paper, including the LSI-tensorisation algebra in §§4–6 and the β-dependence discussion in §7. (The previous pass left §§4–6 partially unread.)

**Theorem 1.1 (their numbering).** For every integer `N ≥ 2` and every `β ∈ ℝ` there is `C_{N,β} > 0`, depending only on `N` and `β`, such that for every `L ≥ 1` and every smooth `F` on `SU(N)^{E_L}`,

`Ent_{μ_{L,N,β}}(F^2) ≤ 2 C_{N,β} ∑_e ∫ |∇_e F|^2 dμ`.

The constant is volume-uniform and *not* claimed uniform in `β`. Section 7 shows that, at least for `N` a multiple of 4, one has `C_{LS} ≳ β^{1/3}` along a sequence of non-minimizing critical points with vanishing Hessian (gauge-invariant cutoff functions are allowed, Remark 7.1).

**Hypotheses.** Two-dimensional torus `(ℤ/Lℤ)^2`; structure group `SU(N)`, `N ≥ 2` (Remark 1.2: the same argument works for `SO(N)`, `N ≥ 3`); Wilson measure (1.1), any `β`. The proof uses `Ric_G = (N/2) g` for the Hilbert–Schmidt metric, so it excludes `U(1)` and `SO(2)`.

**Mechanism, from the proofs.**

1. *Block disintegration (§3).* Partition the 2D lattice into `n × n` blocks. Integrate the interior edges. In 2D, an axial spanning tree reduces each block to a convolution of the single-plaquette density `w` on the block-boundary holonomy `W_{∂B}`: the interior partition function is exactly `w^{*n}(W_{∂B})`. Conditional on the skeleton (block-boundary links) `s`, the interiors of distinct blocks are independent, and the conditional law `ν_s` is a product over blocks.
2. *Convolution contracts the Hessian (§2).* Write `t = N^2 |β|` and `r = 1 − ½ e^{−2t}`. Then `e^{−2t} ≤ w ≤ e^{2t}`, and Lemma 2.1 gives `w^{*k} = 1 + r^{k−1}(w−1) ∗ v^{*(k−1)}`. Lemma 2.2: `max{ ‖w^{*k}−1‖_∞, ‖∇ w^{*k}‖_∞, ‖Hess w^{*k}‖_∞ } ≤ M r^{k−1}`, with `M` explicit in `N,|β|`.
3. *Marginal LSI by Bakry–Émery (§4).* The skeleton Hamiltonian is `H̄(s) = ∑_B log w^{*n}(W_{∂B})`. Lemma 4.1 bounds `‖Hess H̄_B‖_∞ ≤ 4√n (‖∇ψ‖_∞ + ‖Hess ψ‖_∞)` and `‖Hess H̄‖_∞ ≤ 8√n (⋯)`. For `n` large enough that this is `≤ 1/2`, one has `Ric_G − Hess H̄ ≥ (1/2) g`, hence `Ent_{μ̄}(f^2) ≤ 4 ∑_{e∈S} μ̄(|∇_e f|^2)` — a constant *independent of `β`*, once `n = n(N,β)` is chosen.
4. *Conditional LSI by Holley–Stroock (§5).* Haar product has LSI constant `2/N` by Bakry–Émery (`Ric = N/2`). Oscillation of a block Hamiltonian is `≤ 4 t n`, so `C_{LS}(ν_s) ≤ K := e^{4 t n}`, and the bound tensorises over blocks.
5. *Two-scale gluing (§6).* The chain rule `Ent_μ(F^2) = μ̄(Ent_{ν_s}(F^2)) + Ent_{μ̄}(ν_s(F^2))`, plus a gradient bound on `√(ν_s(F^2))` (Lemma 6.1 / (6.7)), closes Theorem 1.1. The volume-uniform constant is of the shape `O(K + K t^2 n)` with `K = e^{4 t n}`.

**Quantitative constants at our coupling, if one pretends the 2D theorem applies.** With the SZZ/PS convention, `t = N^2 |β_SZZ| = 4 · (β_W/4) = β_W = 2.255…`. Then `r = 1 − ½ e^{−2t} ≈ 0.9945`. Convolution still contracts, but slowly: `n` must be large (hundreds) to make `M r^{n−1}` small enough for Lemma 4.1. The Holley–Stroock factor is then `e^{4 t n}`, enormous but finite and volume-uniform. This is why 2D works at all `β`. It is not a 4D result.

**Where a 4D adaptation breaks.** The authors already flag the obstruction (p. 2): "In higher dimensions, conditional integrations would naturally produce nonlocal, larger Wilson loops, which would be much more difficult to analyze." More precisely, after reading the proofs:

- Conditional independence of *disjoint block interiors given their boundaries* is true in every dimension for a finite-range plaquette action (the Gibbs–Markov property). That is not the obstruction.
- The 2D miracle is that the *marginal* on the skeleton is a *local* function of a single block-boundary holonomy, obtained by convolution. In 4D, `log Z_int(boundary)` is the effective action of a 3D lattice gauge theory on the cubical 3-skeleton. It is a nonlocal functional of a 3D connection, not a convolution of plaquette weights. Bounding its Hessian uniformly by `Ric_G / 2` is a 3D Yang–Mills LSI at the same `β`.
- Taking the block side `n` large does not flatten this 3D effective action: even if individual large Wilson loops approach Haar (as they would under an area law), the *joint* law of the skeleton remains a 3D gauge theory. There is no 2D-style random-walk convolution in the extra dimensions.

**Extra lemma that would close the gap (not proved).**

> **Lemma P (4D block Hessian, OPEN).** There exist a block side `n` and a constant `C < Ric_{SU(2)}/2` such that, for every boundary configuration of an `n^4` block in 4D SU(2) heat-kernel (or Wilson) gauge theory at `w = 779/1000`, `‖Hess log Z_int‖_∞ ≤ C`.

If Lemma P and a Holley–Stroock / two-scale gluing of the same shape as §§5–6 were available, a volume-uniform LSI would follow, and a SZZ-type argument (§7.1) would give clustering. I cannot prove Lemma P: it is a 3D LSI at intermediate coupling, of the same difficulty as the head statement. Weaker versions I considered and rejected:

- *Haar / small-n Holley–Stroock only,* without flattening the skeleton: oscillation is `O(β · n^4)`, the constant is `e^{O(β n^4)}`, and the skeleton Hessian is `O(β n^3)` (3-volume), which is larger than Ricci for any `n ≥ 1` at `β_W ≈ 2.25`. This fails the Bakry–Émery step, and is the same no-go as uniform BE (`K = −159.79`).
- *Centre-vortex / SO(3)×Z₂ split.* SO(3) has positive Ricci, so the method is U(1)-FALSE in structure. The even/odd plaquette-weight ratio is `0.99616521` (COMPUTED), so the Z₂ sector has no small parameter. The SO(3) sector is still a 4D non-abelian gauge theory at essentially the same coupling. This does not discharge Lemma P.

**U(1).** The Ricci step is U(1)-FALSE (they say so, Remark 1.2). The 2D *mass gap* itself is U(1)-TRUE and essentially trivial (they say so, p. 2: decorrelated Wilson loops). So even the 2D theorem, useful as an LSI, is not evidence of a non-trivial 4D non-abelian gap. A 4D adaptation that used only convolution-style averaging, without Ricci or another non-abelian input, would be U(1)-TRUE and would be refuted by the photon at `W = 7`.

**Verdict.** DOES-NOT-APPLY in 4D. The only extra lemma is Lemma P, which is OPEN and not easier than `hfine_Tmin`. No part of the 2D proof becomes a Lean-ready discharge of a project node.

---

## 2. Li–Lu, arXiv:2610.35759 (33 pp.)

**Read:** the whole paper, including the proofs in §§4–5, the sine-Gordon verification in §6, and Appendices A–B (the previous pass skimmed §§4–5).

**Theorem 3.1 (entropy decay under a smoothed Hessian bound).** Let `U(q) = ½ ⟨q, A q⟩ + V_0(q)` with `A ⪰ Id` and `V_0 ∈ C^∞_b(ℝ^d)`. Let `b(s) = sup_q ‖ Q_s ∇² V_s(q) Q_s ‖_{op}` be the operator-norm bound on the interaction Hessian, smoothed along the Polchinski flow of Bauerschmidt–Bodineau, and `η = (∫_0^∞ b(s)^2 ds)^{1/2}`. If `η ≤ η* < 1`, the underdamped Langevin law satisfies

`Ent(ϱ_t | μ) ≤ C_{γ,η*} e^{−c_{γ,η*} t} Ent(ϱ_0 | μ)`,

with explicit constants depending only on the friction `γ` and on `η*` (their (3.3)–(3.4)): `c = (1−η*) θ / (1+θ)`, `C = (1+θ)/(1−θ)`, and `θ = min{ γ/(2K), γ(1−η*)/(2(γ+η*)^2) }`, `K = max{2,γ} + η*/√2`. In particular `1 < C < 3` and `c ↓ 0` as `η* ↑ 1`. The estimate is uniform in dimension and in `A`. Linearization gives `L^2` decay (Corollary 3.3).

**Theorem 3.5.** For massive 2D lattice sine-Gordon, `0 < β < 4π`, and sufficiently small dimensionless local coupling `z`, one has `η_{ε,L} ≤ 1/2` uniformly in the lattice spacing and the volume, by the charge-expansion bounds of Bauerschmidt–Bodineau. The resulting entropy decay is uniform in `ε, L`. The range `β < 4π` is exactly the square-integrability of `b(s) ∼ s^{−α/2}` at `s = 0`, with `α = β/(4π)` (their (3.9)).

**Hypotheses that matter for us.**

- A *Gaussian* reference measure, with a uniformly massive covariance `A ⪰ Id`.
- The interaction is a smooth *bounded* perturbation `V_0` of that Gaussian (all derivatives bounded).
- The scale-`L^2` smallness `η < 1` of the *smoothed* Hessian. A large microscopic Hessian is allowed if it is killed on a short range of small scales (they emphasise this after (1.2)).
- The dynamics are underdamped Langevin on `(q,p) ∈ ℝ^d × ℝ^d`, not a transfer operator on a compact group.

**Mechanism, from §§3.3–5.** A phase-space extension of the Polchinski flow is built so that Gaussian coarse-graining commutes with free kinetic evolution. Entropy is decomposed across scales as in Bauerschmidt–Bodineau. A hypocoercive corrector is assembled from position–momentum cross terms; a force defect tracks the change of the averaged interaction force away from equilibrium. The interaction enters the decay rate only through `η`. Appendix B identifies the construction with the BB21 / BBD24 variables.

**Where a 4D SU(2) adaptation breaks.**

1. *No Gaussian reference.* Lattice SU(2) links take values in a compact group. The product Haar (or a free heat kernel) is the natural reference, not `N(0, A^{−1})` on a linear space. The whole Polchinski semigroup, the covariance `C_s`, the operators `Q_s`, and the Gaussian integration-by-parts used in Lemmas 4.1–4.3 and A.2–A.4 are linear-space constructions. Cao–Chatterjee (2111.10652, 2111.12813; §7.5) use a 3D Gaussian free field as a *short-distance* model for continuum YM; that is the same Gaussian hypothesis, in a continuum 3D setting, and it does not produce a 4D lattice gap at `β_W ≈ 2.25`.
2. *The criterion `η < 1` is not verified, and is not small at this coupling.* Even after replacing the reference (Lemma L below), a configuration-uniform bound on the unsmoothed Hessian is the Bakry–Émery input already known to fail: `|φ''(π)| = 10.1119` and six plaquettes per link in `d = 4` give a microscopic `b(0)` of order tens, far above 1. Li–Lu would still be useful if smoothing drove `b(s)` down on a short scale interval, as for sine-Gordon below `4π`. In 4D SU(2) at the crossover there is no charge expansion or Brydges–Kennedy representation that I can cite, and no small running coupling at the lattice scale (that is what "crossover, `u = 0.473` above roughening `t_R ≈ 0.40`" means). I did not invent such an estimate.
3. *Even a verified Langevin entropy decay is not yet `λ_1(W)^4 ≤ η`.* One still needs a Poincaré / LSI-to-transfer step, uniform in the free-boundary width (see §6).

**Extra lemma (stated, not proved).**

> **Lemma L (Haar / heat-kernel Polchinski criterion, OPEN).** Let `μ` be the 4D SU(2) heat-kernel measure at `w = 779/1000`, viewed as a bounded perturbation of product Haar (or of a free heat kernel of the same nome). Let `b(s)` be the operator-norm bound on the interaction Hessian after heat-kernel (or representation-truncated) smoothing at scale `s`, and `η = (∫ b(s)^2 ds)^{1/2}`. If `η < 1`, then the Langevin dynamics of the links is exponentially ergodic in entropy, uniformly in the volume, with Li–Lu constants at that `η*`.

This is a *shape* I can write, not a theorem I proved: the phase-space corrector and the Gaussian IBPs have to be rewritten on `SU(2)^E`, and the resulting `η` has to be shown `< 1`. I do not have either. In 2D, Piazza–Shen is exactly the statement that group-valued smoothing (convolution) *does* drive the Hessian to zero at large scale, for any `β`; that is the compact-group success story, and it uses 2D exact solvability. I cannot run a 4D analogue.

**U(1).** A Gaussian (spin-wave / photon) reference is the right description of 4D U(1) on the Coulomb side of the transition. Any argument that treats 4D SU(2) at `w = 0.779` as a small perturbation of a massless or massive Gaussian is U(1)-TRUE in spirit and is false for the matched U(1) (no gap). Lemma L, if proved with `η < 1` by a calculation that also applies to U(1) at `β_V = 0.667`, would be self-refuting. To be evidence, the verification of `η < 1` must fail for that U(1) and succeed for SU(2) — i.e. it must use non-abelian content. I have no such verification.

**Verdict.** DOES-NOT-APPLY at this coupling, for this group. Theorem 3.1 is a genuine criterion, but its hypotheses are not met and I could not prove the compact-group replacement. No discharge of `hfine_Tmin`.

---

## 3. Hayakawa–Southwell–Leditto–Chen–Hsieh, arXiv:2609.39802 (76 pp.)

**Read:** the paper through the proofs of Theorem 1 (abstract assembly: Proposition 8, Lemma 9, and the shorting lemmas in §3) and Theorem 2 (finite-group Davies gaps: the verification plan in §2.2 and §§6, 8–9, including the `S_3` star certificate in §9 and Appendix). I did not transcribe the exact-arithmetic certificate of Appendix C line-by-line; I read the statement of Proposition 32, the interval `0 ≤ t ≤ 2`, and the way it is fed into Proposition 29 / Corollary 30 / Theorem 2(ii).

**Theorem 1 (abstract gap assembly under double localization).** On a finite-dimensional Hilbert space, write `K = ∑_{i∈I} K_i ⪰ 0`, and fix an interface projection `Π` and a family `P` of local update collections. Assume spectral conditions

- (i) `A := Π K Π ⪰ a Π`,
- (ii) `K_p ⪰ g_loc E_p^⊥` for each `p ∈ P`,
- (iii) the shorted operator `S_Π(K_p) ⪰ c_Sch C_p`,

and assembly conditions (G1) fixed-space cover with constant `κ_cov`, (G2) overlap `∑_p K_p ⪯ r_K K`, (G3) `∑_p C_p ⪰ r_A A`. Then

`T ⪰ τ Π^⊥`, `S_Π(K) ⪰ η A`,

with `τ = g_loc κ_cov / r_K` and `η = min{ c_Sch r_A / r_K, 1 }`, and

`K ⪰ (1 − √(1−η)) min{a, τ} I`.

The two-block step (Lemma 9) is a Schur-complement / shorted-operator estimate: `∥C∥ ≤ √(1−η)` for the off-diagonal block after normalisation, hence a gap `(1−∥C∥) min{a,τ}`.

**Theorem 2 (finite-group Davies gaps).** Let `Γ` be a nontrivial finite group, `J > 0`, and `G` a finite simple cubic graph of girth at least 6. The Hamiltonian is a sum of *vertex* terms `H = −J ∑_v A_v` (quantum-double / Kitaev-type, commuting projections), with a unit-rate complete-star Davies bath. Let `t = e^{βJ} − 1`.

- (i) For every `t* < 2/3`, i.e. `βJ < log(5/3) ≈ 0.51083`, there is `c_{Γ,t*} > 0` independent of `|V(G)|` such that the full GNS gap of `K_{G,β}` is at least `c_{Γ,t*}`.
- (ii) For `Γ = S_3`, the same holds on the whole interval `0 ≤ βJ ≤ log 3 ≈ 1.0986` (`t ≤ 2`), by an exact star certificate (Proposition 32) that goes beyond one-site Dobrushin (they say this explicitly, p. 4 and §1.2).

The temperature restriction in (i) comes *only* from the classical estimate for the irrep-label interface. Local quantum estimates are valid on any bounded interval of `β`, with constants depending on the endpoint; the geometric conditions (`κ_cov = 6`, `r_K = 12`, `r_A = 4`, from Lemmas 16 and 23) are temperature-independent. Improving the classical interface extends the range without changing the rest (their comment after Theorem 2). Girth ≥ 6 is used to prevent short-cycle identifications among centered three-edge paths and neighboring stars (Lemma 16).

**Where a 4D SU(2) adaptation breaks, with numbers.**

1. *Girth.* The 4D hypercubic lattice has girth 4 (plaquettes). Lemma 16 and the centered-path localisation as written do not apply. This is a geometric obstruction, not a constant that can be moved a little.
2. *Finite group versus compact Lie group.* The Hilbert space is `ℂ[Γ]` per edge, finite-dimensional. For SU(2) one would need a representation truncation of `L^2(SU(2))` and tail bounds; that can be stated, but it is new analysis, and it is not the main obstruction.
3. *Vertex terms versus plaquette heat-kernel / Wilson action.* The Hamiltonian is a sum of commuting vertex projectors, not a non-commuting plaquette interaction. The KMS/GNS comparison (Proposition 10) and the frustration-free local Davies operators (Lemma 11) use that structure. There is no identical Davies generator for 4D SU(2) Yang–Mills whose gap is the transfer-matrix gap.
4. *High temperature versus `β_W ≈ 2.25`.* The unconditional range is `βJ < 0.5108` (or `1.0986` for `S_3`). Even if one formally set `J = 1` and compared `β` to `β_W`, one would be a factor of about `2.25/0.51 ≈ 4.4` (or `2.0` versus `log 3`) on the wrong side, and the comparison is not meaningful: the models are different. The paper's own calibration against Bergamaschi's all-to-all high-T bound (Appendix) shows that their range is a high-temperature window, not a crossover window.
5. *A dynamical gap for a sampler is not `λ_1(W)`.* Even a uniform Davies / Glauber gap would still need the transfer-matrix step of §6.

**What can be adapted (the abstract theorem, not Theorem 2).** Theorem 1 does not mention groups, dimension, or temperature. In a *classical* specialisation (`Π = Id` on mean-zero functions, or the irrep-label / character interface only), it becomes: a lower bound on a global interface gap `a`, plus uniform local gaps and shorted-Schur bounds on `O(1)`-size regions, plus cover/overlap, imply a volume-uniform gap. That is a precise finite-box criterion in the Dobrushin–Shlosman / Martinelli–Olivieri direction, with explicit constants `(1−√(1−η)) min{a,τ}`. Combined with DOB-COB (already in Lean as `cpow_cocycle` / `cpow_cocycle_resolvent` / `cpow_gauge`) it is a reasonable *shape* for route R1. **The inputs at `w = 0.779` are not supplied.** I cannot prove a star certificate, or even a one-site Dobrushin bound, for 4D SU(2) heat-kernel links at this nome: the inhabited one-link weight ratio is `0.001921`, and the existing Dobrushin / TB-DOB / BE no-gos at this nome are recorded in `SCOPE-SLAB-CURVATURE`, `NEW-ROUTES`, and `DIRECT-779`. Local quantum (or local Langevin) estimates "on any bounded interval of `β`" do not help if the *classical interface* is the open problem — which is exactly their diagnosis of Theorem 2(i).

**U(1).** Theorem 1 is U(1)-TRUE as an implication (it is abstract linear algebra). Theorem 2 applied to `Γ = ℤ_n` is a high-T finite-group statement, also U(1)-TRUE in the abelian case, and at high T both U(1) and SU(2) have gaps. Neither is evidence at the crossover. Any use of Theorem 1 as evidence for `hfine_Tmin` must come with an input that the matched U(1) fails (the box check `Y(L)` must fail for `L ≳ 7`).

**Verdict.** Theorem 2 DOES-NOT-APPLY. Theorem 1 is a usable *implication schema* (see §6), not a proof of the SU(2) inputs. I did not complete Theorem 2 to compact 4D plaquette YM.

---

## 4. Hayakawa, arXiv:2610.23695 (ROL, 56 pp.)

**Read:** §1, the definitions and one-step / recursive localisation lemmas in §§2–3, Theorem 5.2 and its proof (including Proposition 5.3 and the energy transport in §5.5), Corollaries 5.6 and 5.8, the classical identifications in §6 (Proposition 6.1, Theorem 6.4, Corollary 6.5), and the one-step gluing-defect complementation in §7 (Proposition 7.1). Recursive use of the defect is explicitly left open by the author (§7).

**Theorem 5.2 (spectral descent along the hierarchy).** In a retained-localisation hierarchy, given (i) deepest Gram bounds `θ_{τ⋆}`, (ii) classical link-walk gap lower bounds `λ_τ > 0` at internal nodes, (iii) terminal energy lower bounds `δ_σ > 0` at stopping nodes, and assuming the retention condition and the energy-assembly inequality (81), one has `θ_τ < 1` at every internal node, and if `I_∅ ≠ 0` then

`gap(L_∅) ≥ δ_∅ = min_{paths} δ_{t(p)} ∏_k (1 − θ_{τ_k})`.

**Corollary 5.6 (complete uniform descent).** On the boolean lattice, if every stopping energy is `≥ δ` and the deepest Gram bounds satisfy `θ ≤ (1+ε)/2` with `0 ≤ ε < 1/(n−1)`, then `gap(L_∅) ≥ δ(1−(n−1)ε)/n`.

**Corollary 5.8.** The same descent with *given* levelwise Gram bounds, no link-walk hypothesis.

**Corollary 6.5 (recovery of the Anari–Liu–Oveis Gharan spectral-independence bound).** For a full-support law on `{0,1}^V`, if every conditional law at `|S| = k` has `λ_max(Ψ) ≤ η_k < n−k−1`, then the single-site heat-bath walk has

`gap(I − P_HB) ≥ (1/n) ∏_{k=0}^{n−2} (1 − η_k/(n−k−1))`.

This is identified with the descent via the increment-Gram / influence identity (Theorem 6.4). Independent spins give `η_k = 0` and gap `1/n`.

**Mechanism.** Variance (or a general effective energy) is decomposed along a subspace hierarchy; the gluing defect is nonnegative and, in the main theorem, discarded. Geometry (Gram overlap of removed subspaces, or link-walk gaps) controls the fraction of norm retained at each step; terminal energy supplies the scale. Spectral independence is one way to bound the Gram overlap for binary spins.

**Where a 4D SU(2) adaptation breaks.**

- The theorem is abstract and does not fail for dimensional or compactness reasons. What fails is the *inputs* at `w = 0.779` in 4D: a uniform bound `η_k < 1` (or a link-walk gap and a deepest Gram bound with retention `θ < 1`) for the Glauber / heat-bath / Langevin dynamics of SU(2) links, uniformly in the volume and in boundary conditions. Spectral independence is a high-temperature-type property (the author places it in that literature: Alev–Lau, Anari–Liu–Oveis Gharan). Known Langevin / LSI results for lattice YM (SZZ, §7.1) hold only at small `β`. The project's one-link and small-block Dobrushin / BE no-gos at this nome are the concrete obstruction.
- Corollary 6.5 is stated for *binary* spins. A compact-group or character-valued extension needs a replacement for the signed influence matrix (e.g. a Wasserstein or Hilbert–Schmidt influence on `SU(2)` or on truncated spin networks). That is a real but secondary gap; the primary gap is that any such influence is not `< 1` uniformly at this coupling.
- Section 7's defect complementation is a one-step estimate, not a recursive machine, and I did not invent the recursion.

**Relation to DOB-COB.** The Lean module `DobrushinCocycle.lean` already gives a Neumann / resolvent bound for *submultiplicative* (cocycle / coboundary) weights, including a gauge form `W_{ij} = g_i h_j`. That is a one-sided improvement on symmetric Dobrushin, and it is U(1)-TRUE bookkeeping. It does not produce the Gram / influence inputs of Theorem 5.2. It *can* be the assembly step that turns a one-step slice influence `κ*` into a two-step transfer bound (the TB-DOB budget already recorded). At `w = 0.779` even the collapsed ceiling is not met by existing heuristics (`NEW-ROUTES` §3: typical kinetic terms already near the ceiling; worst case unknown).

**U(1).** Theorem 5.2 and Corollary 6.5 are U(1)-TRUE implications. The matched U(1) does not have spectral independence at `β_V = 0.667` (Coulomb photon, long-range influence). Therefore: if one could *verify* the inputs for SU(2) by an argument that also applied to this U(1), the implication would "prove" a false statement. The inputs must be checked in a way that fails for U(1) and can succeed for SU(2). That is the same U(1) control as route R1 in `DIRECT-779`.

**Verdict.** The abstract descent is USEABLE AS AN IMPLICATION (OPEN inputs). It is not a proof at this coupling. It does not by itself move `hfine_Tmin`.

---

## 5. Closest relatives, read at the depth stated

### 5.1 Shen–Zhu–Zhu, arXiv:2204.12737 (already on disk as `hcross_lit/2204.12737.pdf`)

**Read:** the introduction and main statements (Assumption 1.1, Theorems 1.2 and 1.4, Corollaries 1.5–1.6), the Bakry–Émery verification (Ricci formula (4.8), Hessian Lemma 4.1, Theorem 4.2), and the mass-gap derivation from Poincaré in §4.3 / Corollary 1.6 (and enough of the covariance estimate to see the rate depends on `KS`). I did not re-check every line of the infinite-volume SDE construction in §3 and §5.

**Statement.** For `SU(N)`, if `|β| < 1/(16(d−1))`, the Langevin dynamics on the whole lattice have a unique invariant measure, volume-uniform LSI and Poincaré with explicit constant `KS = (N+2)/2 − 1 − 8N|β|(d−1)`, and exponential decay of covariances of cylinder functions (including Wilson loops), i.e. a mass gap. For `SU(2)` in `d = 4`, `|β_SZZ| < 1/48`. Under the matching of §0 this is `β_W < 1/12`.

**COMPUTED at our matching:** `β_SZZ = 0.56382`, `KS = 1 − 48 β_SZZ = −26.063`, ratio to threshold **27.06**. The Bakry–Émery step (4.7) is simply false: Ricci cannot dominate the Hessian.

**Mechanism.** Configuration-uniform Bakry–Émery on the product manifold `G^E`. This is the same method that `SCOPE-SLAB-CURVATURE` already rules out for the heat-kernel action at every strong-tier step from 1 on, and more severely at `w = 0.779` (`K = −159.79`, defect **80.90×**, `w* = 0.30434`). Heat-kernel is *worse* than Wilson near the antipode (deep concave maximum of `−log f_w`).

**U(1).** The Ricci lower bound is U(1)-FALSE (`Ric_{U(1)} = 0`). SZZ therefore does not apply to U(1) at any `β`. The *failure* of BE at our SU(2) coupling is a statement about a method, not non-abelian evidence for a gap. (SZZ's mass-gap implication from a *positive* `KS`, once one has it, is U(1)-TRUE as an implication and would be consistent if it applied.)

**Verdict.** DOES-NOT-APPLY at this coupling, by a factor 27 in Wilson matching and a factor 81 in heat-kernel curvature. The implication "volume-uniform Poincaré ⇒ clustering" is the useful piece, and is already in the literature; see §6.

### 5.2 Shen–Zhu–Zhu, arXiv:2401.13299 (YMH, 60 pp.)

**Read:** the abstract, introduction, and the regime statement: small `(β, κ)` for compact Higgs, or small `(β, κ/m)` for unbounded Higgs; LSI / Poincaré / mass gap by disintegration plus the pure-YM analysis of SZZ23. I did not read every unbounded-Higgs correlation estimate in full.

**Verdict.** DOES-NOT-APPLY. It extends SZZ to a Higgs field, still at strong coupling. Adding a Higgs does not relax the Yang–Mills inverse-coupling threshold to `β_W ≈ 2.25`.

### 5.3 Cao–Nissim–Sheffield, arXiv:2509.04688 (8 pp.)

**Read:** the whole note, including the invocation of [DF80, Theorems 1.2–1.3] (σ-model mass gap in height-1 slabs ⇒ area law, using a nontrivial centre) and the comparison with SZZ (their combinatorial factor is `4Nβ(d−1)` instead of `8Nβ(d−1)`, because they apply Bakry–Émery to the *vertex* σ-model of vertical edges after conditioning on a slab, rather than to the edge YM system).

**Theorem 1.6.** Area law in the 't Hooft regime `β < β_G^*`, for `G ∈ {U(N), SU(N), SO(2N)}` (nontrivial centre). For SU/SO this threshold is twice SZZ's (they say so). Under the matching of §0, that is `β_W < 1/6` in `d = 4`. **COMPUTED:** our `β_W` is still **13.53×** larger.

**U(1).** The DF80 step uses a nontrivial centre element `zI ∈ G` and is U(1)-TRUE for compact `U(1)` (the centre is the whole group). Area law is *false* for 4D U(1) at weak coupling (perimeter law). Their range is a strong-coupling 't Hooft window, where abelian and non-abelian theories both confine. It is not a result at our crossover, and it targets area law, not a transfer gap (though DF80's slab mixing is close in spirit to a transfer estimate).

**Verdict.** DOES-NOT-APPLY at this coupling (factor 13.5). Useful as a template: a *slab* mixing condition plus a centre argument gives area law. That is still an input we do not have at `w = 0.779`, and area law is not `λ_1(W)^4 ≤ η`.

### 5.4 Adhikari–Cao, arXiv:2202.10375 (35 pp.)

**Read:** the introduction, Theorem 1.1, and the strategy (defect expansion, non-abelian linking, reduction to a percolation / swapping estimate, §§1–3). I did not recertify every cluster estimate in the later sections.

**Theorem 1.1.** For a *finite* (possibly non-abelian) gauge group, at *weak* coupling `β ≥ (1/Δ_G)(114 + 4 log |G|)`, covariances of conjugacy-invariant functions of Wilson loops in two well-separated rectangles decay as `e^{−(β/2) Δ_G (L−1)}` times a volume factor. This is a mass gap at *large* `β` for finite groups.

**Verdict.** DOES-NOT-APPLY: finite group, opposite coupling regime (large `β`, defects rare). For SU(2) at `β_W ≈ 2.25` one is not in a rare-defect expansion. The non-abelian topology of linked defects (their §1.2) is U(1)-FALSE structure, but in a regime we are not in. **U(1) control:** the same large-`β` argument for a finite abelian group gives a gap in the confined phase of that discrete abelian theory, not a 4D compact U(1) Coulomb-phase counterexample; it still does not reach compact SU(2) at intermediate `β`.

### 5.5 Cao, arXiv:2001.05627 (72 pp.); Forsström–Lenells–Viklund, arXiv:2001.07453 (38 pp.); Chatterjee, arXiv:2006.16229 (35 pp.)

**Read:** main theorems and the regime/hypotheses (not every Stein / Poisson or cluster estimate).

- Cao: Wilson-loop expectations to first order at *weak* coupling for finite groups with a faithful unitary representation, `β ≥ (1/Δ_G)(1000 + 14 log |G|)` and `‖A_β‖_{op} < 1`.
- Forsström–Lenells–Viklund: the same type of leading-order Wilson-loop law for `G = ℤ_n` at large `β`, without duality or cluster expansion. This is abelian, U(1)-TRUE, and at weak coupling (perimeter-law type physics).
- Chatterjee "A probabilistic mechanism for quark confinement": *if* one has exponential decay of correlations under *arbitrary boundary conditions*, and a representation that sees the centre, then unbroken centre symmetry and Wilson area law. This is an implication in the DF80 / Tomboulis direction. The hypothesis is essentially a strong, boundary-uniform mass gap — the same kind of input `hfine_Tmin` is asking for, or stronger (arbitrary BC, not just free). It does not prove the input. **U(1):** the implication uses the centre and is U(1)-TRUE for U(1) itself; the hypothesis is false for 4D U(1) in the Coulomb phase, which is consistent.

**Verdict.** DOES-NOT-APPLY as proofs of `hfine_Tmin`. Chatterjee 2006.16229 is a useful *implication* (clustering + centre ⇒ area law), not a gap proof.

### 5.6 Cao–Chatterjee, arXiv:2111.10652 and 2111.12813

**Read:** abstracts, introductions, and the main existence / state-space statements. I did not read every PDE estimate in these 79+73 page papers, and I do not cite any lemma I did not read.

These construct a local Yang–Mills heat flow in DeTurck gauge for GFF-like distributional initial data on the 3D torus, and a state space of "random distributional gauge orbits" *assuming* 3D YM behaves like a GFF at short distances, with regularized Wilson loops as a consequence. They are continuum 3D constructions with a **Gaussian reference**. They are the conceptual neighbour of Li–Lu's Gaussian hypothesis, and of the continuum 2D/3D stochastic-quantization line (Chandra–Chevyrev–Hairer–Shen), not a 4D lattice mass gap at `β_W ≈ 2.25`.

**Verdict.** DOES-NOT-APPLY.

### 5.7 Balaban (comparison only, as instructed)

Balaban's work is a weak-coupling (small `g`, UV, small-field) renormalisation-group tightness / construction programme in 3D and 4D. It is not an IR mass-gap proof, and it does not apply at `β_W ≈ 2.25` (`g^2 ≈ 1.8`), nor at the project's already-strong step 2 (`β_W ≈ 0.5`). This agrees with `MULTISCALE-RG-SCOPE-2026-11-28`. No new attempt to "complete Balaban to the crossover" was made; the instruction was to use it as comparison only.

### 5.8 Chatterjee, arXiv:1803.01950

**Read:** this short survey, as background. It poses the mass-gap and continuum-limit problems and reviews the literature; it does not prove a 4D non-abelian gap at intermediate coupling.

---

## 6. What can be completed: a named implication, not the inputs

The only piece of this literature that I can adapt into a precise, Lean-ready *shape* (still OPEN, still not a proof) is the local-to-global machine, specialised to the project's transfer operator and to the existing DOB-COB weights.

**Draft (docs only; not Lean; intuitionistic).**

> **Prop `FiniteBoxInfluence_implies_hfine` (OPEN, research).** There exists a finite `L_0` and a numerical condition `Y(L_0)` on (gauge-invariant, or gauge-fixed with a controlled remainder) influence / Gram / shorted-Schur constants of the 4D SU(2) heat-kernel specification at nome `779/1000`, in all spatial `L_0`-blocks and for all admissible boundary holonomies, such that:
>
> 1. `Y(L_0)` implies the hypotheses of Hayakawa 2609.39802, Theorem 1, in a classical specialisation (or of Hayakawa 2610.23695, Theorem 5.2 / Corollary 5.8), uniformly in the volume;
> 2. the resulting volume-uniform Poincaré (or heat-bath / Langevin) gap, together with a SZZ-type covariance estimate (SZZ Corollary 1.6 / §4.3) and OS reflection positivity already in the carrier, implies `∀ W, λ_1(W)^4 ≤ 0.958` (and, with a larger `L_0` or a stronger `Y`, `≤ 1/5`);
> 3. **U(1) control (mandatory):** `Y(L_0)` is false for the matched Villain U(1) theory at `q = u` once `L_0` is larger than the photon threshold relevant to the target `η` (`L_0 ≳ 7` for `η = 1/5`; much larger for `η = 0.958`).

Steps (1)–(2) are U(1)-TRUE as implications. Step (3) is the non-abelian content. I did **not** prove this proposition: item (1) needs a gauge-invariant formulation of the interface (gauge orbits spoil a naive sup over boundary conditions; gauge fixing makes the interaction long range — the same defects already recorded in `DIRECT-779` R1); item (2) needs a written, constructive, width-uniform transfer of a dynamical gap to `WilsonVacuumSqTwoStepFactor` on the free-boundary vacuum complement (SZZ works with periodic infinite-volume cylinder functions and a Wasserstein / LSI gap; the project's carrier is OS / free-boundary / time-shift). Item (3) is a test, not a proof.

This is a sharpening of the finite-box memo already recommended, with the operator hypotheses filled in from the papers. It does not move the chart.

I did not attempt a box computation of `Y`: another track is the finite-box memo; a heuristic MC of a sup over boundary holonomies is not a certificate (`DIRECT-779` §6); and no heavy job was running, but the computation would not have discharged anything.

---

## 7. Attempts that failed, in short

| Attempt | Tag | Why it stops |
|---|---|---|
| Push Piazza–Shen block convolution to 4D | OPEN extra Lemma P; practically DOES-NOT-APPLY | Effective action is 3D YM; no convolution formula; Hessian bound is a 3D LSI at the same `β` |
| Flatten 4D blocks by large `n` only | DOES-NOT-APPLY | Skeleton Hessian does not go to 0; Holley–Stroock `e^{O(β n^4)}` does not produce BE on the skeleton |
| Centre-vortex split to help Lemma P or BE | OPEN, no small parameter | `f_odd(1)/f_even(1) = 0.99616521` (COMPUTED); SO(3) sector still at the crossover |
| Replace Li–Lu's Gaussian by Haar / heat kernel and verify `η < 1` | Lemma L OPEN; `η < 1` not obtained | No Polchinski theory on `SU(2)^E` written; `b(0)` already `≫ 1`; no scale-decay estimate at the crossover |
| Push SZZ BE through the matching | COMPUTED no-go | `KS = −26.06`, `β_W / (1/12) = 27.06`; heat-kernel `K = −159.79`, defect `80.90×`, `w* = 0.30434` |
| Push CNS vertex-σ-model factor | COMPUTED no-go | Still `β_W / (1/6) = 13.53`; targets area law in the 't Hooft window |
| Extend Hayakawa Thm 2 to SU(2) plaquettes on `ℤ^4` | DOES-NOT-APPLY | Girth 4; compact group; plaquette vs vertex; high-T vs crossover |
| Supply ROL / SI inputs at `w = 0.779` | OPEN, not obtained | Inputs are the open problem; existing Dobrushin / BE no-gos; U(1)-TRUE implication |
| Weak-coupling finite-group expansions (Adhikari–Cao, Cao, FLV) | DOES-NOT-APPLY | Opposite regime; finite groups |
| Cao–Chatterjee GFF heat flow | DOES-NOT-APPLY | Continuum 3D, Gaussian reference |

Nothing in this list is a discharge of `hfine_Tmin_779_OPEN`.

---

## 8. Compute

One light job, after checking that no other heavy Python/Lean job was running (`ps`). Limits: `prlimit --as=1GiB`, `OMP_NUM_THREADS=1`, `python3 -P`, well under 2 CPU-h.

| Job | CPU | Peak RSS (order) | Result |
|---|---|---|---|
| `quant_constants.py` | `< 1 s` | small (stdlib, Decimal) | numbers in §0 and in the SZZ / BE / Hayakawa / U(1) lines above; output `computations/literature_completion_2026_11_28/quant_constants_output.txt` |

Independent recomputation, not a new physical claim. Agrees with `SCOPE-SLAB-CURVATURE` (`β_W ≈ 2.255`, `K ≈ −159.8`, `w* ≈ 0.304`, `φ''(π) ≈ −10.11`) and `DIRECT-779` (`f(−1)/f(1) = 1.921e-3`, `f_odd/f_even = 0.99616521`, `β_V = 0.66735`, slack table).

---

## 9. Recommendation

1. **Do not treat any of these papers as a route that can be "finished" to `hfine_Tmin` by a short extra lemma.** The missing lemmas (P, L, and the ROL/Hayakawa inputs) are themselves quantitative 4D non-abelian problems at this coupling, or are worse (a 3D LSI at the same `β`).
2. **Keep `hfine_Tmin_779_OPEN` OPEN.** Record, if and when status docs are updated with darthur's approval, the quantitative factors: SZZ Wilson-matching deficit **27.06×**, CNS **13.53×**, heat-kernel BE defect **80.90×**, Hayakawa high-T window `βJ < 0.5108` (or `1.0986` for `S_3`) in a different model with girth ≥ 6.
3. **The only literature-backed next math step is still the finite-box criterion (R1),** now with a precise operator form (§6) taken from Hayakawa Theorem 1 and ROL Theorem 5.2, plus a still-unwritten OS / SZZ transfer step, plus mandatory U(1) control. That is a research proposition, not a computation, and not a chart change. I would not run box Monte Carlo of `Y` until the implication exists on paper.
4. **Do not spend box time** on completing SZZ/BE, on Doeblin refinements, on finite-group weak-coupling expansions, or on W=1 certificates. Those were already no-gos and this reading confirms them with factors.
5. **No push** of this worktree until darthur says so. The Prover is not being asked to formalise §6.

---

## 10. Reading log (what I actually opened)

**In full, statements and proofs:** Piazza–Shen 2610.35286; Li–Lu 2610.35759 (including §§4–5 and appendices); Hayakawa et al. 2609.39802 (Theorems 1–2 and the assembly / finite-group verification, not every line of the exact-arithmetic appendix listing); Hayakawa 2610.23695 (through Theorem 5.2, Corollaries 5.6–5.8 and 6.5, and §7 as a one-step estimate); Cao–Nissim–Sheffield 2509.04688 (the whole 8-page note).

**Main theorems, hypotheses, and the estimates needed for the constants / mechanisms above:** Shen–Zhu–Zhu 2204.12737 (Assumption 1.1, Ricci/Hessian/BE, mass-gap corollary); Shen–Zhu–Zhu 2401.13299 (regime only, in depth as stated in §5.2); Adhikari–Cao 2202.10375 (Thm 1.1 and the strategy of §§1–3); Cao 2001.05627, Forsström–Lenells–Viklund 2001.07453, Chatterjee 2006.16229, Chatterjee 1803.01950 (main theorems / survey).

**Statements, assumptions, and strategy only (not every PDE estimate):** Cao–Chatterjee 2111.10652 and 2111.12813.

I have not cited a result I did not read at least at the depth just stated, and I have not completed a proof that I could not actually complete.
