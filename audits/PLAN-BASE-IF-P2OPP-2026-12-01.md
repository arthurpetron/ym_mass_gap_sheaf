# PLAN (2026-12-01): BASE, IF and P2opp — methods, first attacks, odds, kill criteria

Branch `backchain-2026-12-01` (local, not pushed). Inputs read in full: `audits/BACKCHAIN-CLAY-2026-12-01.md`,
`computations/backchain_2026_12_01/*`, `audits/VET-2611.39042-shen.md`, ladder_wt `audits/PINNED-HALF-2026-11-30.md`
§0–§17 (branch `pinned-half-2026-11-30`, 3a2b7743). `lean/SORRY_LEDGER.md` (origin/main f574ae69) read for the OPEN entries
of R1 / width ladder (it is 68k lines; only those entries). `work_plan.md` is 94k lines; only the header/goal section was
read. `docs/pdf_references` untouched. New computations: `computations/plan_2026_12_01/` (all NUMERIC, box limits kept:
1 GiB cap, 1 thread, `python -P`, every run < 7 CPU-min).

Tags as in the backchain note: PROVED-LEAN, PROVED-PAPER, CERTIFIED-NUMERIC, NUMERIC, OPEN, FALSIFIED. Every method and
claim carries **U(1)-true** (also holds for the matched U(1), so it cannot carry non-abelian physics) or **U(1)-false**.

---------------------------------------------------------------------------------------------------------------------
## 0. Summary

| item | exact need | top method | first step | odds (my estimate) | U(1) |
|---|---|---|---|---|---|
| P2opp | BASE slot for the 4-link ring, rate ≥ 0.01073/step | **R1-w + L² cones**: certify static/slow segments with an L² cone around the twist-dependent ground state; pay a bounded penalty per large twist switch; average the switches with a Peierls bound (needs R1 restated) | numeric: switch penalty K(φ) vs switch probability ε(φ) (§3.3 N-P1) | 0.35 within ~6 weeks for a NUMERIC go/no-go; 0.25 for a full certificate in 3 months | true |
| BASE (all 5 open patterns) | g((1,1,1);P) ≥ m0 = 0.01073 trajectory-uniformly (or in the R1-w sense) | same machinery per pattern (L² eigen-data on a twist grid + switch penalties); k-step Birkhoff as fallback for 1–2-link patterns | static full-space gaps of P3U, P3corner, P2adj on twist grids (only P1, P2opp known) | 0.3 in 3 months (interior-vertex patterns are the cost) | true |
| IF | interface covariance decay, uniform over the gluing tree, rate m0 | **IF-RG**: a rigorous, finitely-many-step blocking sandwich (Ito/Tomboulis Migdal–Kadanoff type) from w = 0.779 into a proven strong-coupling regime, plus a "blocked-gap ⇒ interface decay" transfer lemma | numeric: MK flow shows SU(2) reaches strong coupling in 5–6 steps while matched U(1) is marginal (done, §4.4); next: test whether rigorous upper/lower MK bounds bracket the first 2 steps within the 10% drift | ≤ 0.03 in months; the first two steps are cheap and decide whether to continue | false (the separation lives in the curvature of S³) |

Quick numeric results today (all NUMERIC, PW s ≤ 2 for P2opp):
1. **Single-step certificates for P2opp are falsified in three forms** (pointwise sub-eigenfunction, round L² cone, sector-adapted L² cone): best rates −5.1, −1.8, −1.8 per step vs +0.0107 needed. Cause, measured: the twist moves the ground state by ~53° in one step (overlap ⟨Perron(0,0), Perron(0,π)⟩ = 0.601) while one step only contracts by λ1/λ0 = 0.63–0.85. Any per-block cone method needs blocks of ≳ 8–14 steps, which matches the Birkhoff finding (k = 4 marginal, k = 8 works).
2. **Twist switching does not hurt the true L² rate**: alternating (0,0)/(0,π) gives σ2/σ1 rates 0.34/step at k = 2, 4, 8; (0,π)/(π/2,π/2) with Rx/Lx steering 0.27/step. The round-4 worst case 0.136/step stands (the round-4 greedy alphabet lacked (0,π); now checked).
3. **Arithmetic correction to ladder note §17.2**: the 8-step Birkhoff target is Δ ≤ 4·artanh(e^{−8·0.010727}) = **6.30** (ρ_min ≥ 0.0429), not 7.3 (7.3 corresponds to 0.0065/step). The sampled 8-step Δ ≈ 2.84 still passes; the margin is 2.2× in Δ, not 2.6×.
4. **MK flow (heuristic)**: from the heat-kernel point, SU(2) a_1 = 0.473 → 0.422 → 0.362 → 0.290 → 0.203 → 0.102 → 0.017 in 6 steps; matched U(1) 0.4727 → 0.4679 in 8 steps. The SU(2)/U(1) separation is ~10% after one blocking step.

---------------------------------------------------------------------------------------------------------------------
## 1. Exact statements needed

Notation as in PINNED-HALF §1/§4: unit cube with pinned face set P, temporal gauge, per-step operator
T(ζ_u) = M(ζ_{u+1})^{1/2} K M(ζ_u)^{1/2}; trajectory ζ = (ζ_u); m0 := −¼ log 0.958 = 0.010727.

**BASE(m0)** (U(1)-true; OPEN for P2opp, P3U, P3corner, P2adj, P1). For every nonempty P and all gauge-invariant local F, G
there is C_{F,G,P} independent of t and of the P-trajectory with |Cov(F_0, G_t | ζ)| ≤ C e^{−m0 t}.
Certified so far: P∅ (m ≥ 1.42), P4adj (m ≥ 0.01561), P7 (2+1D).

**P2opp(m0)** = the BASE slot for P = {x = 0, x = 1}: 4 dynamic links z_1..z_4 on the (y,z) ring, adversary per step
= the two face-holonomy classes (θ0_u, θ1_u) ∈ [0,π]² plus Σ-vertex (collective) rotations (steering). Unavoidable in
every binary gluing tree (PROVED, §16.4). Equivalent quantitative form used below: the family
𝒮 = {U_g S_θ U_g^{-1} : θ ∈ [0,π]², g ∈ Stab-rotations}, S_θ = K^{1/2} M_θ K^{1/2}, must be *dominated of index 1*
with exponent ≥ m0: σ2/σ1(A_t ⋯ A_1) ≤ C e^{−m0 t} for all A_u ∈ 𝒮 (sufficient for the covariance bound up to a
one-time constant, because the covariance numerator is a 2×2 minor ⟨u1∧u2, (P∧P)(v1∧v2)⟩ and the boundary vectors are
one-step smoothed). Bochi–Gourmelon (arXiv:0808.3811, abstract, intro and definitions read): for a compact set of matrices,
this uniform singular-value gap is *equivalent* to a strictly invariant multicone. So a single-step multicone certificate
exists in principle; §3 shows it cannot be a round or sector-round L² cone.

**IF(m0)** (U(1)-false, but only for W ≳ 293). For every box B = B1 ⊔_Σ B2 of the gluing tree of (W,W,W) and every outer P:
|Cov_ν(E[F | ζ_Σ], E[G_t | ζ_Σ])| ≤ C e^{−m0 t}, uniformly over P-trajectories.

**JOIN constraint** (applies to all three): each certificate should be stated on a box N of character coefficients around
the heat-kernel point. L²/eigenvalue certificates (§3) are continuous in the coefficients and fit J1 directly; pointwise
cross-ratio certificates also do but at larger cost.

### 1.1 Proposed restatement R1-w (OPEN; needs a paper proof, then a Lean change to `PinnedHalfR1.lean`)
In the R1 covariance split, the first term is E_ν[Cov(F,G | ζ_Σ, ζ_P)]. Only the outer data ζ_P needs a sup. The newest
interface ζ_Σ is **averaged** under ν. Proposal:
- g_w(B; P) := sup{m : |Cov(F_0, G_t | ζ_P)| ≤ C exp(−m t + A·V_t(ζ_P)) for all ζ_P}, where V_t counts "large switches"
  of the pinned face classes and of steering in [0, t] (weighted by a penalty function A(φ) of the jump size).
- Step: g_w(B;P) ≥ min(g_w(B1; P1∪Σ), g_w(B2; P2∪Σ), m^Σ) **provided** sup_{ζ_P} E_ν[exp(A·V_t(ζ_Σ))] ≤ C' e^{δ t}, and the
  min is reduced by δ.
- What it buys: static segments of P2opp-type patterns become single-step certifiable (cone around their own ground
  state, rate = static full-space gap ≥ 0.165), and switches cost a bounded factor.
- Risk: the exponential-moment bound on ν must be uniform in the outer data. My expectation is that it is a local,
  Peierls-type bound: a large class jump of a Σ face between consecutive slices forces flux through the 4 temporal
  plaquettes around it. That is U(1)-true, so it does not smuggle in IF. NOT checked.
- Kill: if the switch suppression ε(φ) is not small enough that the annealed loss log(1 + Σ K(φ)ε(φ)) < gap − m0
  (≈ 0.15 for P2opp), or if the moment bound needs interface mixing (that would be circular with IF).

---------------------------------------------------------------------------------------------------------------------
## 2. Literature opened this pass (and what was not)

| ref | read | used for | U(1) |
|---|---|---|---|
| Shen–Zhu–Zhu, arXiv:2204.12737 (CMP 400 (2023) 805) | abstract, main assumption (NSF PAR copy) | Bakry–Émery via Ricci of SU(N): K_S = (N+2)/2 − 1 − 8N|β|(d−1) > 0 for SU(N), i.e. |β| < 1/(16(d−1)) (= 1/48 for d = 4); LSI, Poincaré, mass gap | method U(1)-false (needs Ric > 0); conclusion U(1)-true (strong coupling) |
| Shen, arXiv:2611.39042 | full (VET note) | anisotropic semi-strong; constants ~1e-9 | true |
| Nissim, arXiv:2510.22788 | abstract | BE fails for U(N) (Ric not uniformly positive); fixed by U(1) random environment + cluster expansion | — confirms the curvature dichotomy |
| Cao–Nissim–Sheffield, arXiv:2509.04688 | abstract | SZZ dynamics ⇒ Durhuus–Fröhlich mass-gap condition ⇒ area law (needs nontrivial centre) | gap ⇒ confinement direction only |
| Cao–Nissim–Sheffield, arXiv:2505.16585 | abstract + intro | area law β < c_d; survey: Fröhlich–Spencer U(1) deconfinement, Göpfert–Mack 3D U(1) | — |
| Chatterjee, arXiv:2006.16229 | abstract | nontrivial centre + exponential decay under all b.c. ⇒ unbroken centre ⇒ confinement | gap ⇒ confinement only |
| Adhikari–Cao, arXiv:2202.10375 | abstract + §1 | exponential decay for finite (incl. non-abelian) gauge groups at weak coupling | U(1)-false (discreteness), but SU(2) is not discrete; usable only for an effective Z2 sector |
| Bochi–Gourmelon, arXiv:0808.3811 | abstract, intro, definitions | domination ⇔ uniform σ_{i+1}/σ_i gap ⇔ invariant multicone | true (structural) |
| Caputo–Menz–Tetali, arXiv:1405.0608; Anari–Liu–Oveis Gharan, arXiv:2001.00303; Chen–Eldan, arXiv:2203.04163; Chen–Liu–Vigoda-style fact via arXiv:2105.01201 §3.1 | abstracts (+ §3.1 of 2105.01201: AT(C) ⇔ Glauber gap ≥ 1/(C|V|)) | approximate tensorisation (AT) route for O-1/L4 (§3.5) | true |
| Ollivier, arXiv:math/0701886 | abstract | coarse Ricci / Lipschitz contraction | true |
| Bauerschmidt–Bodineau–Dagallier, arXiv:2307.07619 | abstract | multiscale (Polchinski) Bakry–Émery | method could be false if run on S³ |
| Ito–Seiler, arXiv:0901.4246 | abstract (round 2 read 0711.4930 in full; 0803.3019 abstract via search) | Tomboulis gaps: common interpolation parameter t*, uniformity, r < 1 | — |
| Dimock, arXiv:1108.1335 | abstract | Bałaban RG exposition (scalar φ⁴, small fields) | — |

**Not opened (paywalled, offline, or out of time); cited only as background and not relied on for any number:**
Witsenhausen 1975 (maximal-correlation tensorisation); Diaconis–Saloff-Coste 1993 (comparison); Birkhoff 1957 and Bushell
1973 (Hilbert-metric contraction for general cones: τ = tanh(Δ/4), used in §3, standard); Liverani 1995 (Lipschitz cones);
Davies–Simon 1984 (intrinsic ultracontractivity); Mack–Petkova 1979/80 (Z2 vs SU(2) vortex comparison); Tomboulis–Yaffe 1985;
Fröhlich–Spencer 1982 and Guth 1980 (4D U(1) Coulomb phase); Singer 1981 (positive curvature of the non-abelian orbit
space); Durhuus–Fröhlich 1980; K. R. Ito's rigorous MK papers (1985).
Search also surfaced two unrefereed Zenodo records (SU(2) "area law up to β ≈ 0.813", SU(2) strong coupling "to β_W = 0.5325").
They are unvetted and not used.

---------------------------------------------------------------------------------------------------------------------
## 3. P2opp (and the BASE machinery)

### 3.1 What today's numerics decide (`computations/plan_2026_12_01/`)
| test | script / output | result | verdict |
|---|---|---|---|
| T-P2a: common pointwise sub-eigenfunction h (S_θ h ≥ μ_θ h) + exterior-power bound ‖Λ²P‖ ≤ ∏λ0λ1 | `lyap_ext2.py` | λ0/μ up to 14–25 off the matched θ; inf rate −5.1 (h = Perron(0,0)), −6.2, −5.1 | **FALSIFIED** as a single-step certificate (pointwise = L∞, extensive) |
| T-P2b: round L² (Lorentz) cone around a fixed singlet e; Birkhoff for general cones gives τ = κ'/κ, κ' = (b + rκ)/(c0 − bκ) | `lorentz_cone.py` | feasible only at the θ that e was built from; best rate −1.81 / −2.14 / −1.12 | **FALSIFIED** |
| T-P2d: sector-adapted cone (singlet sector vs rest, separate apertures) | `sector_cone.py` | N_nn/c0 up to 1.46 and N_ss/c0 up to 1.53 (the true ground state at θ ≠ 0 lies outside e's span); best −1.81 | **FALSIFIED** |
| T-P2c: L² proxy σ2/σ1 under twist switching not tested in round 4 | `alt_traj.py` | 0.354/0.346/0.342 per step (k = 2/4/8) for (0,0)/(0,π); 0.27 for (0,π)/(π/2,π/2) + Rx/Lx | switching is **not** an L² obstruction; worst-known stays 0.136 |
| arithmetic | — | 8-step target Δ ≤ 6.30 (not 7.3) | correction to §17.2 |

Mechanism (NUMERIC, U(1)-true structure): ground-state overlap between θ = (0,0) and (0,π) is 0.601 (angle ≈ 53°).
For a cone around Perron(θ) mapped by S_θ' with Perron angle φ, κ' = q(sin φ + κ)/(cos φ − κ sin φ), q = λ1/λ0(θ').
With φ = 53°, the best achievable κ(cos φ − κ sin φ)/(sin φ + κ) is about 0.10. So the contraction must satisfy q^k ≲ 0.1, i.e.
k ≳ 8 at q = e^{−0.289} and k ≳ 14 at q = e^{−0.165}. **Every block-cone certificate for P2opp needs blocks of ≳ 8 steps.**
This is consistent with the Birkhoff k = 4 / k = 8 data and explains it without the (falsified) slow-mode story.

### 3.2 Methods (ranked)
1. **R1-w + L² cones (top).**
   - Within a segment where the twist class stays near θ, the round cone C(θ, κ) around Perron(θ) is S_θ-invariant with
     contraction q(θ) = λ1/λ0. That rate is ≥ 0.165 numerically (full space, includes steering frames, since U_g C(θ) = C(gθ)).
   - A large switch costs a re-entry factor K(φ). Re-entering from an arbitrary positive vector takes ~log(tan_max/κ)/gap
     steps, with tan_max ~ 20 from one-step smoothing (estimate), i.e. K ≲ e^{3.3}.
   - Everything is L²/eigenvalue data on a 2-parameter θ family plus pairwise (θ, θ′) angles. Lean certificates in the
     style of the kernel-checked W1 PSD block are possible.
   - Why it could fail: R1-w may not close, or switch suppression may be too weak at w = 0.779 (§1.1 kill). U(1)-true.
2. **k-step Birkhoff, k = 8 (fallback, sharp).**
   - By the cap theorem, sup over endpoint reweights of the block maximal correlation equals the block Birkhoff τ.
     So this is the exact object for trajectory-uniform BASE at block length k.
   - Sampled Δ ≈ 2.84 vs the target 6.30.
   - Certification: the half-block cosine bound Δ(B) ≤ −2 log min ρ(x,y), with ρ = ⟨k^L_x, k^R_y⟩/(‖k^L_x‖‖k^R_y‖) and
     B = L·R split at the middle (PROVED-PAPER here, same Cauchy–Schwarz argument as §13; not exact for non-palindromic
     blocks). This cuts the cross-ratio domain from 48 to 24 dims, but a sup over 14 twist parameters remains. Too large
     for Lipschitz grids on the box; needs branch-and-bound with a monotonicity reduction (e.g. a proof that bang-bang
     twists are worst). U(1)-true.
3. **Exterior-power + multicone (Bochi–Gourmelon).** Existence is guaranteed if domination holds, but the cones must be
   non-round and adapted to 8+-step histories. No construction known. U(1)-true.
4. **AT / site-to-block factorisation (§3.5).** Reformulates the per-step maximal correlation but needs weak dependence,
   which fails at plaquette ratio 520. Kept as an explanation of the 1/n law, not as a certificate.

### 3.3 First concrete attack (P2opp)
- **N-P1 (numerics bot, ≤ 20 CPU-min/run, PW s ≤ 2 then s = 3 spot checks):**
  (a) static full-space gap(θ) on a 17×17 θ-grid, extending the 25-point grid used here;
  (b) Perron-angle map φ(θ, θ′) and the re-entry factor K(φ) from the aperture recursion;
  (c) the switch probability: under the pinned cube law with the 4 temporal plaquettes around a face, a crude
      conditional upper bound ε(φ) on a class jump ≥ φ between consecutive slices.
  **Success:** sup_θ log(1 + Σ_φ K(φ) ε(φ)) ≤ min_θ gap(θ) − 0.0107 with margin ≥ 2×.
  **Kill:** the inequality fails by more than 2× at s ≤ 2.
- **Paper lemma L-P1 (me):** state and prove R1-w (§1.1), including the exponential-moment step. Kill if the moment bound
  needs interface mixing.
- **Lean (plumber), now:**
  (i) `lorentz_step`: rational lemma. From c0 > bκ and (b + rκ) ≤ τκ(c0 − bκ), conclude that the image aperture is ≤ τκ
      (pure ordered-field arithmetic, decide-free).
  (ii) An abstract weighted min-induction generalising `tree_pinned` in `PinnedHalfR1.lean` with additive penalties
      (order/arith only), to be wired once L-P1 is fixed.
- **Estimate:** N-P1 1–2 weeks of box time; R1-w paper 2–4 weeks; certificate (PSD bounds on a θ-grid + Lipschitz in θ)
  4–8 weeks. **Overall 0.25 for a certificate in 3 months.**

### 3.4 BASE beyond P2opp
| pattern | gauge-fixed | known | first step |
|---|---|---|---|
| P3U (2 links, no interior vertex) | SU(2)² | 2-step Birkhoff 0.0076 (fails), static gap unknown | static gap over (A,B) classes; 4-step Birkhoff (2-link cubature is cheap); then R1-w cones |
| P3corner (3 links, 1 interior vertex) | SU(2)² | nothing | build the PW model with Gauss projection (rotor.py/network.py) and get static gaps |
| P2adj (5 links, 2 interior vertices) | SU(2)³ | nothing | same |
| P1 half-cube (8 links, 4 interior vertices) | SU(2)⁴ | static gap ≥ 1.69 (S = 2, 3 checked) | Perron-angle map over θ ∈ [0,π] (1 parameter); R1-w cones should have a huge margin (gap 1.69 vs 0.0107) |

- Difficulty: P1 and P2opp are the heavy ones (38k–810k states).
- **Odds for all of BASE in 3 months: ~0.3.**
- Kill: if R1-w dies, fall back to k-step Birkhoff per pattern. That is feasible for P3U only; for P1/P2adj, BASE stalls.

### 3.5 Structural lemma (PROVED-PAPER here, U(1)-true): the 1/n law is a site-to-block factorisation loss
- For the one-step pair law π on (X, Y) ∈ SU(2)^{n} × SU(2)^{n}, let C_AT be its approximate-tensorisation constant over the
  2n link sites: Var f ≤ C_AT Σ_v E Var_v f. Then **1 − ρ(X,Y) ≥ 1/(n·C_AT)**.
- Proof:
  - E[Var(f | all but v)] ≤ E[Var(f | Y)] for every v in the X-block, since σ(Y) ⊂ σ(all but v); likewise for Y.
  - Summing gives Var f ≤ n·C_AT·(E Var_X f + E Var_Y f).
  - The two-block constant equals 1/(1 − ρ): the random-scan two-block sampler has eigenvalues (1 ± ρ)/2.
- So the forced 1/n of route M is the product-function loss of site-to-block factorisation (f = ∏ mean-zero factors saturates
  it).
- LCMC (c ≥ 0.128 at n_P ≤ 12) ⇔ a C_AT ≤ 7.8 bound for Lipschitz-reweighted pair laws.
- Known AT theorems (Caputo–Menz–Tetali; Marton; spectral independence / localisation schemes) need Dobrushin-type weak
  dependence. Plaquette ratios of 520 at w = 0.779 violate that, so this explains O-1 but does not certify it.
- **Recommendation: demote O-1/L4 from "certificate route" to "heuristic".** The certificate routes are §3.2 (1)–(2).

---------------------------------------------------------------------------------------------------------------------
## 4. IF

### 4.1 What any proof must use
IF fails for matched U(1) (Coulomb photon, pinned boxes rate ~ c/size), so the proof needs non-abelian input. Candidates:
- **(a) Curvature of S³ = SU(2).**
  - Enters via Ricci > 0 (Bakry–Émery, SZZ).
  - Also via the non-Gaussian van Vleck factor ψ/sin ψ of the heat kernel, which drives the MK flow (§4.4).
  - Also via the positive orbit-space curvature (Singer 1981, not opened; on the lattice, O'Neill's formula makes the
    quotient curvature ≥ the product curvature).
  - U(1)-false.
- **(b) Centre Z2 / vortices** (KT, Tomboulis–Yaffe, Mack–Petkova, Tomboulis 0707.2179). U(1)-false (KT case (b) for U(1)).
  The implication VF ⇒ gap is unknown (B2).
- **(c) Asymptotic freedom = IR growth of the coupling.** U(1)-false (U(1) is IR free). It is the same physics as (a) at
  the level of the RG.

### 4.2 Methods (ranked)
1. **IF-RG (top): a finite-step rigorous blocking sandwich from w = 0.779 into a proven strong-coupling regime, plus a
   transfer lemma.**
   - Why it could work:
     - We only need finitely many steps from ONE starting coupling, not uniformity over all β. The Ito–Seiler objections
       (common t*, uniformity, r < 1) are about the all-β claim and might be checkable numerically at 5–6 explicit steps.
     - MK separates SU(2) from U(1) by ~10% at step 1 (§4.4), so a sandwich with < 10% slack per step is U(1)-false at
       finite size. This is the escape from "conservation of difficulty" (finite *correlation* certificates cannot separate
       below W ≈ 293, but *flows of effective actions* can).
   - Why it could fail:
     - (i) MK sandwiches bound partition functions / free energies, not correlations. The transfer lemma "strong-coupling
       gap of the sandwich-bracketing actions ⇒ IF for the original" is OPEN (the same gap as B2).
     - (ii) Bond-moving inequalities have their own slack; at step 1 the slack must be < 10%.
     - (iii) The landing regime must be one where a gap is *proved*: SZZ needs β_W ≲ 1/12 (SU(2), d = 4); OS-type
       cluster expansion; Shen's anisotropic regime needs weak directions ~1e-9.
   - U(1)-false.
2. **O-2 multiscale bootstrap with vortex free energy (M1–M4).** Hardest step M3 = VF ⇒ interface decay. Open since
   Tomboulis; Ito–Seiler 2008–09 found unproved steps and no accepted follow-up exists (search). U(1)-false.
3. **Gauge-invariant Dobrushin–Shlosman finite-size criterion (B3).** Needs a new theorem (DS for gauge-invariant observables
   only) plus a finite-size check at L0 large enough to be U(1)-false. U(1)-false. Odds ~0.02.
4. **Multiscale Bakry–Émery on SU(2)^E/gauge (Polchinski flow, arXiv:2307.07619, run on S³).** Single-scale BE fails
   at w = 0.779 by a large factor (rough estimate: heat-kernel action at t = −ln w = 0.25 has Hess(−log f) ≈ 1/(2t) = 2 at
   the identity, i.e. β_W ~ 2, versus the SZZ threshold β_W ≲ 1/12). Multiscale BE on a compact curved target is not in the
   literature (opened: abstract only). U(1)-false method. Odds ~0.01.

### 4.3 First concrete attack (IF)
- **N-IF1 (numerics bot):** implement the Tomboulis/Ito rigorous MK-type *upper and lower* bounds (bond moving with
  Hölder/Jensen; decimation exact for heat kernels) for SU(2) and matched U(1) from w = 0.779, steps 1–3.
  **Success:** the SU(2) lower bound on the step-1 drift exceeds the U(1) upper bound (i.e. a provable separation ≥ a few %).
  **Kill:** if the sandwich slack at step 1 exceeds the 10% drift, IF-RG is dead as a finite-size route.
- **Paper L-IF1 (me):** formulate the transfer lemma precisely. This is the real open core.
  - If the original measure's pinned-box twist/interface functionals are sandwiched between those of two actions
    A_±, both in a proven gap regime after k exact blocking steps, then IF(m) holds with m = m(A_±, k).
  - Decide quickly whether it is false in general by finding a counterexample in a Z2 or Ising toy. Kill if a toy
    counterexample appears.
- **N-IF2 (numerics bot, optional):** MC twist-influence decay (SU(2) vs U(1)) at transverse L = 4–8, periodic. This is
  only diagnostic, since it cannot separate the groups below the photon scale.
- **Lean:** nothing yet. The MK recursion on character coefficients is finite arithmetic once truncated, so it is
  Lean-ready later for interval checks.
- **Estimate:** N-IF1 2–3 weeks. The transfer lemma is research-level, open-ended, probably the whole problem.
  **Odds ≤ 0.03 in months.** Use the first two steps to decide whether to keep going.

### 4.4 MK flow numerics (`mk_flow.py`, NUMERIC heuristic, U(1)-false separation)
| step | SU(2) a_1 (spin ½) | U(1) a_1 |
|---|---|---|
| 0 | 0.47273 | 0.47273 |
| 1 | 0.42224 | 0.47191 |
| 2 | 0.36215 | 0.47135 |
| 3 | 0.28971 | 0.47080 |
| 4 | 0.20253 | 0.47024 |
| 5 | 0.10224 | 0.46967 |
| 6 | 0.01678 | 0.46910 |
| 7 | 0.00002 | 0.46851 |
(d = 4, b = 2: bond moving f ← f⁴, decimation a_s ← a_s⁴.) MK is an uncontrolled approximation; this only shows where
the U(1)-false content enters and how much precision a rigorous recursion needs.

---------------------------------------------------------------------------------------------------------------------
## 5. Order of attack and hand-offs
1. **Me (paper), weeks 0–3:** R1-w (§1.1) proof or kill; in parallel the IF-RG transfer-lemma toy test (L-IF1).
2. **Numerics bot, weeks 0–2:**
   - N-P1 (P2opp angle map, gaps, switch costs);
   - static gaps for P3U, P3corner, P2adj (new PW models with Gauss projections);
   - N-IF1 steps 1–3.
   Box limits as usual; one heavy job at a time.
3. **Lean plumber, now (independent of the math):**
   - (a) `lorentz_step` rational lemma (§3.3).
   - (b) weighted `tree_pinned` (penalised min-induction), abstract.
   - (c) the half-block cosine bound for non-symmetric blocks as an inequality on positive reals (analogue of §13 step 2).
   - (d) the P4adj τ input `P4adjTauBound_TRUSTED` → exact-rational `decide` (already scoped).
   - None of these needs `AXIOM_AUDIT --update`.
4. **Weeks 3–8:** if N-P1 passes and R1-w closes, certify P2opp and P1 with PSD/eigenvalue certificates on θ-grids,
   reusing the W1 matrix pipeline. If R1-w dies, run 4-step Birkhoff for P3U only and report BASE as stalled for
   P2opp/P1/P2adj.
5. **IF:** continue only if N-IF1 shows a provable step-1 separation AND L-IF1 survives the toy test. Otherwise park IF
   and work the JOIN item J1 (restating certificates on coefficient boxes), which is cheap and needed anyway.

---------------------------------------------------------------------------------------------------------------------
## 6. Resources (today)
| run | CPU | peak RSS | notes |
|---|---|---|---|
| lyap_ext2.py | 150 s | 245 MiB | 1500 sample points, 15 θ |
| lorentz_cone.py | 206 s | 85 MiB | 25 θ |
| alt_traj.py | 334 s | 81 MiB | 18 trajectories |
| sector_cone.py | 390 s | 83 MiB | 9 θ |
| mk_flow.py | < 1 s | — | |
All runs: `prlimit --as=1 GiB`, OMP/OpenBLAS threads = 1, `python -P` (venv `/workspace/ym_tmgap_2026-11-15/venv2`, which has
scipy), MemAvailable ≥ 9.7 GiB, load1 ≤ 2.2. Nothing pushed, nothing sent, no Lean, no Mac.
