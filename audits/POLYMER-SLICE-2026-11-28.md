# Polymer / cluster / path-sum slice bounds for SLICE-AMP at u = 1/8 (2026-11-28)

**Scripts:** box-only, `/workspace/novel_paths/yb15/` (`polymer_slice.py`, `saw_animals.py`); not committed (docs-only).

**Label: paper design + box numerics. No Lean in this commit. NOT gap evidence.**
Base: origin/main **cf435adc**. Continues `audits/SMALL-BLOCK-W1-2026-11-27.md` and
`audits/SLICE-AMP-DESIGN-2026-11-27.md`. Target: SLICE-AMP(1/2), a uniform product-geodesic
W₁ Lipschitz constant κ_* ≤ **216/793** ≈ 0.272383 at w = 1/2, u = w³ = 1/8, in a form that
can survive 12κ > 1.

Nothing here discharges `hfine_T2_half_OPEN` or `hfine_T3_6068_OPEN`. SLICE-AMP as a
*statement* is not refuted (typical-case slice MC, max tot2s = 0.148, still sits under the
budget). Every certificate that was a candidate to *prove* it at u = 1/8 fails, with a
quantified margin.

A framing of the strong tier as steps 0–3 plus an open step-4 crossover is in §0 and in
`work_plan.md` (YB-15). Machine-checked facts are separated from assumptions throughout.

## 0. Strong-tier framing (steps 0–3 + open step-4 crossover)

Schedule T head nomes: `1/64, 1/8, 7/20, 1/2, 606841/10⁶, 779/1000`. The two-step factor at
step n is a bound at the *fine* nome w_{n+1}. The honest status is:

| step | fine nome | Lean name | Machine-checked in the repo | Assumed / OPEN | Method |
|---|---|---|---|---|---|
| seed | 1/64 | `r3_seedT`, schedule T | `NomeSchedule`, seed arithmetic (decide) | — | existing seed |
| 0 | 1/8 | `hDob` input of `hcross_unifT` | reductions only | `hDob_OPEN` (PROVED-AUD *on paper*, q₀ = 1/1024) | TV-Dobrushin |
| 1 | 7/20 | idem, W₁ | reductions only; `DobrushinNeumann` algebra (`cpow`, `cpow_resolvent`) | `hDobW1_OPEN` (PROVED-AUD *on paper*, q₁ = 1/10, H⁻¹ certificate) | W₁-Dobrushin |
| 2 | 1/2 | `hfine_T2_half_OPEN` | budget arithmetic (`certT2_*`, η = 1/128, ceiling 216/793) | the fine bound itself | **hinges on SLICE-AMP(1/2)** |
| 3 | 0.606841 | `hfine_T3_6068_OPEN` | η = 1/12 arithmetic; SC half of `DyadicRGStep`; full `DyadicRGStep` *passes* here | the fine bound itself | **same shape as SLICE-AMP, harder u ≈ 0.223** |
| 4 | 0.779 | `hfine_T4_779_OPEN` | SC half of `DyadicRGStep` (tight: (779/1000)² = 606841/10⁶); AF half **fails** (`strongT_not_dyadic`); floor/budget arithmetic | the fine bound itself | **OPEN crossover: needs a multiscale small/large-field argument, or a large-box DS certificate.** No method in the repo. |

**What is machine-checked** in `Robust3CrossStrongTier.lean` (and `DobrushinNeumann.lean`):
the schedule, the SC/AF halves of the unconsumed `DyadicRGStep` convention, the exact-rational
budget and floor, and the *reductions* (`scaleChain_of_twoStepFactor`, width-uniform floor
from named OPEN inputs). Those reductions are not gap evidence: `htwo_OPEN` is itself a direct
two-step gap bound at the fine nome.

**What is not:** every analytic input from step 0 on (`hDob_OPEN`, `hDobW1_OPEN`, the three
`hfine_T*` props, Föllmer, the geodesic W₁ comparison, spacing `hwin_MC` / `hoff_OPEN`,
`hafδ`, `hupper`, `hschur`). Steps 2–3 are not “the same as steps 0–1 with a larger nome”.
They hinge on SLICE-AMP, which does not follow from small-block Dobrushin (already a no-go)
nor from the expansions in this note. Step 4 is not “one more strong-coupling step”: uniform
curvature and Dobrushin are out by about two orders of magnitude (K ≈ −160, vortex activity
≈ 0.996; `audits/SCOPE-SLAB-CURVATURE-2026-11-27.md`), and the AF half of `DyadicRGStep`
fails only here (D-jump 1.981 > 750/971; step 3’s jump 0.5435 passes). Step 4 is past the
matched-U(1) transition, so a proof of it would be non-abelian content.

The strong tier should be read as: **close steps 0–3** (0–1 on paper, 2–3 via SLICE-AMP), and
treat **step 4 as an open crossover** that needs a different, multiscale argument.

## 1. Verdicts at a glance (u = 1/8)

| Method | Criterion | Numbers at u = 1/8 | Verdict | U(1) | Lean cost |
|---|---|---|---|---|---|
| 3D cluster / polymer around the kinetic product, Kotecký–Preiss with a(γ)=ξ\|γ\| | ∃ ξ>0: Σ_{γ'≁γ} \|z(γ')\| e^{ξ\|γ'\|} ≤ ξ\|γ\|. With tree entropy, need (eΔ)z < 1 and a finite ξ | Δ = 12, eΔ ≈ 32.619, z_1 = 2u = 1/4, **(eΔ)z = 8.155**. Need z < 1/(eΔ) ≈ 0.03066. Kinetic-product Mayer factor ‖k‖_∞ ≈ 0.533, (eΔ)z ≈ 17.38 | **Fails, on paper**, by **8.2×** (character z) to **17×** (Mayer L^∞). Tighter tree e(Δ−1) still 7.48×. The 3D-polymer prediction in the design note (heuristic κz ≳ 2.5) was *optimistic*; the explicit KP constant is worse | **U(1)-true** (at w=1/2, z_{U(1)} = 2w = 1 is even larger) | Arithmetic only, not worth a Prover push as a closer |
| Self-avoiding / path-sum influence | Total ≤ κ Σ_n c_n κ^n, with c_n the SAW count on the degree-12 link graph; need μκ < 1 and κG(κ) ≤ 216/793 | c_n for n≤7 exact (c_7 = 16 812 444); ratios fall 12 → 10.365; μ ∈ [10.2, 11]. **n≤3 already: κG ≥ 0.376 > 216/793 at the aligned lower bound κ ≥ 0.090.** To meet the budget need κ ≤ 0.0679 (μ=11 tail). Uniform κ ≈ 0.16: series diverges | **Fails** the budget at u = 1/8: **on paper** from κ ≥ 0.090 and c_n (n≤3), by 0.376/0.272 ≈ **1.38×** on the partial sum (and more with the tail). The *method* does survive 12κ > 1, and would have closed if κ were ≤ 0.068 | **U(1)-true** | Cheap, and should be combined with the approved small-block no-go: aligned 1-link lower bound + c_0…c_3 (or 12·11^{n−1} only as an *upper* bound, which does not give a no-go; the exact n≤3 counts do) |
| `DobrushinNeumann` ρ^{d} weighting | Σ_j C_{ij} ρ^{d_{ij}} ≤ α < 1 with ρ ≥ 1, then (cpow k)_{ij} ≤ α^k / ρ^{d_{ij}} | For nearest-neighbour C, the sum is 12κρ ≥ 12κ ≥ 1.080 | **Cannot fire.** The Lean weighting (ρ ≥ 1) is *stricter* than the unweighted row sum, so it cannot bypass 12κ > 1. The opposite convention r < 1 makes (C^k)_{ij} *grow* with distance and does not control ℓ¹ | **U(1)-true** | Already in Lean; no change needed |
| Structured staple-response / directional cancellation | A first-neighbour Lip r ≪ κ, or an effective degree d_eff with d_eff r < 1 and κ/(1−α) ≤ 216/793 | 2-link quadrature: a neighbour of the source moves at \|dEV\|/\|dEU\| ≈ 0.10, which is **exactly the κ² order** (0.09² = 0.008, measured 0.009–0.016). All 12 neighbours are the same type (one shared plaquette; parallel-opposite is gauge-equivalent to a corner). First generation already κ+12κ² = 0.187 (aligned) to 0.47 (uniform). Typical MC (tot2s ≈ direct) is not a uniform bound | **Fails as a uniform certificate.** There is a typical-case “almost no spread”, but the worst-case neighbour Lip is ordinary second-order Dobrushin, already counted in the SAW sum | **U(1)-true** | None, unless a new identity for cancellations is found (none was) |
| Block-spin / decimation, then Dobrushin or KP | After one 2×2×2 (or 2×2-loop) blocking, the coarse z' should satisfy (eΔ)z' < 1, or a coarse row sum < 1. Coarse plaquette graph still has Δ = 12 | A spatial plaquette under the kinetic product is already nearly Haar (E_0[f(U_p)] ≈ 1.002, E_0[χ_1] ≈ 0.007). A 2×2 loop is even closer to Haar; ‖k‖_∞ stays O(1), not below 0.0307 | **Fails** as a one-step closer. Many-step / Balaban-type RG is exactly the missing *step-4* method, and is circular as a step-2 certificate | **U(1)-true** as a one-step test. A genuine small/large-field argument at w = 0.779 would be the non-abelian content of step 4 | Do not start |

## 2. Cluster expansion around the kinetic product

### 2.1 The expansion

The slice measure is μ ∝ (Π_{spatial p} f_w(U_p)) μ_0, where μ_0 is the product of single-link
kinetic laws (two heat kernels to the frozen neighbouring slices). Write
f_w = Σ_{s≥0} (s+1) w^{s(s+2)} χ_s, so the s = 0 term is 1 and the leading character activity
is z_1 = 2w³ = 2u = 1/4. Alternatively, centre at the μ_0 mean m = E_0[f_w(U_p)] and write
f = m(1+k) with E_0[k] = 0, and expand Π_p (1+k_p).

Incompatibility for Kotecký–Preiss: two polymers that share a link, or that are edge-adjacent
as plaquette animals. The 3D plaquette graph has degree **Δ = 12** (4 edges × 3 other faces).

### 2.2 Kotecký–Preiss, explicit entropy

The size-weighted criterion (Ueltschi’s form of KP, as already quoted in
`SCOPE-SU2-ORTHOGONALITY-EXPANSION-2026-11-16.md`, from arXiv:math-ph/0304003 Theorem 1;
the original Kotecký–Preiss CMP 103 (1986) was not re-fetched) is: there exists a ≥ 0 with

> Σ_{γ' ≁ γ} |z(γ')| e^{a(γ')} ≤ a(γ)    for every γ.

Take a(γ) = ξ|γ|. A standard tree-embedding bound says that the number of connected n-sets
containing a fixed face is at most (eΔ)^{n−1}. A polymer of size m is incompatible with at
most m(1+Δ) such n-sets (overlap or edge-adjacency). The geometric series converges only if
q = eΔ z e^ξ < 1, and then one needs (1+Δ) z e^ξ / (1−q) ≤ ξ.

**A necessary condition, independent of ξ:** eΔ z < 1, i.e. z < 1/(eΔ) ≈ 0.03066
(or z < 1/(e(Δ−1)) ≈ 0.03344 with the slightly tighter tree bound). If this fails, the
series already diverges at ξ → 0^+, and no ξ works.

The repo’s coarser animal count `animalCount n ≤ ((D+1)²)^n` (used on a 1-D chain in
`SCOPE-POLYMER-KP-STRONG-COUPLING-2026-10-07.md`) would be 169^n at D = 12 and is even
less forgiving. The signed finite-degree lemma in that note (D = 24, M = 2 ⇒ ε ≤ 2^{-25})
does not apply to unbounded animals.

### 2.3 Numbers at u = 1/8

- Character activities: z_1 = 1/4, z_2 = 3/256 ≈ 0.01172, Σ_{s≥1} z_s ≈ 0.2618.
  L^∞ decorations (s+1)² w^{s(s+2)} sum to ≈ 0.5356.
- **(eΔ) z_1 = 8.155.** Fails by **8.16×**. Need z ≤ 0.03066, we have 0.25.
- Tighter tree: e(Δ−1) z_1 = 7.475, fails by **7.48×**, need z ≤ 0.03344.
- This is the quantification promised in the design note, which had a *heuristic* 3D
  plaquette-animal growth κ ≳ 10 and κz ≳ 2.5. That heuristic was too kind: the explicit
  KP entropy eΔ ≈ 32.6 is what a paper certificate would have to use, unless a much sharper
  closed-polymer count is proved (the 4D work aimed at κ = 96 or 64; even a miracle κ = 10
  still gives κz = 2.5 > 1 at z = 1/4).
- Planar reinforcement (literature, not re-proved here): square polyominoes in one plane
  have growth at least 4 (Klarner constant; published lower bounds lie above 4). Already
  K z_1 ≥ 1, and for any ξ > 0 one has K z e^ξ ≥ e^ξ > 1, so the planar sub-series diverges
  under a product bound |z(γ)| ≤ (1/4)^{|γ|}. 3D animals only add entropy.

### 2.4 The kinetic-product Mayer factor is not small

A 400 000-sample Monte Carlo of μ_0 (each of the four plaquette links drawn from the
2-staple class-function law at w = 1/2) gives:

- E_0[c] per link ≈ 0.238, but E_0[f(U_p)] ≈ **1.0018** and E_0[χ_1(U_p)] ≈ **0.007**.
  The spatial plaquette is nearly Haar: four moderately concentrated links still multiply
  to an almost uniform holonomy.
- Hence k = f/m − 1 has ‖k‖_2 ≈ 0.250 and ‖k‖_∞ ≤ 0.533 (the full oscillation of f,
  since f(1) ≈ 1.536 and f(−1) ≈ 0.535). Adjacent plaquettes are almost independent
  (E[k_1 k_2] ≈ 0).
- KP with the safe z = ‖k‖_∞ gives (eΔ)z ≈ **17.38**, failure by **17×**.
- This is *uniformly* the right order: SLICE-AMP must cover all kinetic boundaries, including
  those that make the four links less concentrated, where U_p is even closer to Haar.

So one cannot retreat from z = 1/4 to a “small fluctuation around the kinetic product”.
The fluctuation is O(1).

### 2.5 U(1) and Lean

The same KP obstruction is visible for compact U(1) at the matched heat kernel, and is
worse (z = 2w = 1 at w = 1/2). Not non-abelian evidence. Lean cost is a few dozen lines of
rational arithmetic on (eΔ)z if anyone wants the no-go machine-checked; it does not move
`hfine_T2_half_OPEN`.

## 3. Self-avoiding / path-sum influence, and `DobrushinNeumann`

### 3.1 The criterion (this one *does* survive 12κ > 1)

Write the influence of a kinetic source at a link ℓ_0 as a sum over paths on the degree-12
spatial link graph (two links adjacent when they share a plaquette). If each step costs at
most κ, then

> W₁(slice) ≤ κ Σ_{n≥0} c_n κ^n =: κ G(κ),

where c_n is the number of n-step self-avoiding walks from a fixed link (c_0 = 1, c_1 = 12).
A cruder walk count c_n ≤ 12·11^{n−1} (no immediate reversal) gives the same shape with
μ ≤ 11. The series converges if μκ < 1, i.e. κ < 1/μ, *even when* 12κ > 1. That is the
whole point of replacing a row sum by a path sum. One then still needs κ G(κ) ≤ 216/793.

`DobrushinNeumann` does **not** supply this. Its hypothesis is Σ_j C_{ij} ρ^{d_{ij}} ≤ α
with **ρ ≥ 1**. On a nearest-neighbour matrix that sum is 12κρ ≥ 12κ ≥ 1.080, so the
criterion cannot fire. The weighting is for spatial decay *inside* the contracting regime;
it cannot create a contraction. (The opposite convention r < 1 would make (C^k)_{ij} grow
with distance and would not control the unweighted ℓ¹ sum that SLICE-AMP asks for.)

### 3.2 SAW counts and numbers

Exact counts on the 3D link graph, one job, n ≤ 7 (3.2 s):

> c = (1, 12, 132, 1412, 14900, 155892, 1622036, 16812444).

Ratios c_n/c_{n−1} fall 12, 11, 10.697, 10.552, 10.463, 10.405, 10.365. The connective
constant therefore lies in about [10.2, 11], and 1/μ ∈ [0.0909, 0.098].

At the aligned 1-link lower bound κ ≥ 0.0900 (on paper, 1D class function;
`audits/SMALL-BLOCK-W1-2026-11-27.md`):

- Already the n ≤ 3 partial sum is G ≥ 1 + 12κ + 132κ² + 1412κ³ = 4.17855, hence
  **κG ≥ 0.37607 > 216/793 ≈ 0.27238** (overshoot 1.38×). The n ≤ 7 partial sum is
  0.697, and the last term is still 0.80 and only slowly decreasing.
- A rigorous 11-tail (c_{7+k} ≤ c_7 11^k) has μκ = 0.990 and inflates κG to about 7.86
  (29× the budget). An empirical-μ tail still gives κG ≈ 1.5–1.7.
- To meet the budget with this bound one would need **κ ≤ 0.0679** (μ = 11) or ≈ 0.0683
  (μ ≈ 10.2). That is almost the same threshold as 1-site Dobrushin-plus-resolvent
  (κ ≤ 0.06381). The actual κ is at least 0.090, about **1.32×** too large, and the
  numerical uniform envelope ≈ 0.17 is past the radius (μκ > 1): the series diverges.

So SAW is a genuine improvement in *shape* (it can converge when 12κ > 1, and at a
hypothetical κ = 0.06381 one would have κG ≈ 0.219 < 0.272). It is not an improvement
in *reach* at u = 1/8.

### 3.3 Lean

A Lean no-go can reuse the aligned 1-link lower bound (the small-block no-go already
approved for the Prover) plus the exact c_0…c_3 and the inequality 0.09 · G_3 > 216/793.
c_3 = 1412 is a finite enumeration on a degree-12 graph (or a short geometric case
analysis). That is the useful formalisation; it is still only a negative result.

## 4. Structured staple response

The hope was that the response of the slice to a kinetic insertion is concentrated on the
source link and one direction, so that an effective degree times a small r contracts.

A 2-link quadrature at w = 1/2 (already in the small-block note: nested Haar 12×8×16)
gives, for an external staple of U, a neighbour V with |dEV|/|dEU| ≈ 0.10 (aligned 0.099,
random max 0.119). All twelve neighbours of a link are of the same type: each is a third
edge of one of the four incident plaquettes, and a parallel-opposite edge is
gauge-equivalent to a corner pair (both are f(Re(U W V^{−1}))). There is no 4-large +
8-small split.

The ratio 0.10 is not a new small constant. It is the ordinary second-order size
κ² / κ: 0.09² = 0.0081, and the measured |dEV| is 0.009–0.016. Putting this back into a
generation expansion reproduces the SAW path sum of §3, which already overshoots.
First generation alone is κ + 12κ² = 0.187 (aligned) to ≈ 0.47 (uniform envelope).

The typical-case slice MC (tot2s ≈ the direct term, no in-slice amplification above
noise) remains consistent with a *typical* cancellation or mixing, and still sits under
the budget. That is not a uniform Lip bound. No identity that would turn the typical
cancellation into a worst-case contraction was found.

U(1)-true. Lean: nothing to formalise.

## 5. Block-spin / decimation then Dobrushin

One 2×2×2 (or 2-plaquette) blocking leaves a coarse cubic link lattice whose plaquette
graph still has degree 12. The only way this helps is if the coarse Mayer activity z'
drops below 1/(eΔ) ≈ 0.0307, or if a coarse Dobrushin row sum falls below 1.

Because a *unit* spatial plaquette is already nearly Haar under μ_0 (§2.4), a length-2
Wilson loop is not more concentrated: ‖k‖_∞ stays O(1). A single decimation step does
not enter the KP or Dobrushin window.

A many-step / small-field–large-field (Balaban-type) argument is precisely what step 4
needs, and would be the first non-abelian method on the schedule if it closed at
w = 0.779. It is not a step-2 certificate: using a multiscale gap to prove the first
interacting slice bound is circular. Not started, and not recommended as a SLICE-AMP
closer.

## 6. What remains of SLICE-AMP

- The *statement* is still plausible typically (design-note MC, tot2s ≈ 0.148 < 216/793)
  and still the only reduction that would give `hfine_T2_half_OPEN` (and, with more
  pain, a model for `hfine_T3_6068_OPEN`).
- Every uniform method tried at u = 1/8 has now failed:
  - 1-site and T1 2-link Dobrushin row sums (12κ ≥ 1.080, 16κ ≥ 1.440);
  - 3D KP / polymer, by 8–17× on the activity;
  - SAW / path-sum, by 1.38× already at the n≤3 partial sum, and diverging at the
    uniform κ;
  - structured cancellations and one-step decimation, which reduce to the above.
- A proof of SLICE-AMP would need a genuinely new input: a typical-to-worst-case
  upgrade that is not a uniform Lip constant of Dobrushin type, or a correlation
  inequality that beats the SAW generating function, or a computer-assisted finite-box
  bound with an explicit modulus (GRID-SUP on a raw 3D box remains a computational
  no-go, as in the design note). None of those is designed here.
- Step 3 is strictly harder (u ≈ 0.223). Step 4 is a different problem (multiscale
  crossover), not a larger-u version of SLICE-AMP.

## 7. Resources (this round)

- Box limits honoured: `prlimit --as=1073741824`, `OMP_NUM_THREADS=1`, `python3 -P`,
  one heavy job at a time, no Lean against the full repo closure, no push, no Mac.
- `polymer_slice.py`: character / KP arithmetic, 400 000-sample μ_0 Monte Carlo
  (RSS modest, < 1 s of sampling). A 3D animal-growth enumeration was started and
  aborted after a geometry bug in a neighbour list; it is not used (Δ = 12 is
  elementary and sufficient).
- `saw_animals.py`: exact SAW counts n ≤ 7 in 3.2 s; n ≤ 5 in 0.03 s; n ≤ 6 in 0.29 s.
- All jobs well under 2 CPU-h and 1 GiB. No stray heavy processes were left running.
