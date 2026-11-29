# NEW-ROUTES (2026-11-28): reorganising and filtering the routes for steps 2–4

**Approved by darthur (t354u: "work through finding more paths forward").** Paper plus box computations. No Lean theorems, no chart change, and no Lean run on the box. **Machine-checked: nothing new.** Every Lean statement below is an UNCHECKED draft.

**Base:** origin/main b4b81977 (M1 pushed).

**Scripts and outputs** (`computations/new_routes_2026_11_28/`):
- `t1_budget_seed.py` and `t1_budget_seed_output.txt`: exact rationals.
- `g57_g4bb.py`: an unchanged copy of `math_frontier_1119/steps25/g57_g4bb.py`.
- `steps25/rss_guard.py`: copy. (`g4b_pot_F.pkl`, a 410-byte pickled table of [(z, F(d,k))] used as input argv[4] of `g57_g4bb.py`, is deliberately not tracked; it comes from `g4_pot.py`.)
- `t2_g4bb_x1421_N14_{e9,1e-10,1e-11}_output.txt`.
- `runlog.py`, `memlog.sh`, `memlog.txt`.

## 0. Headline: what changes the decision

1. **Schedule collapse (§1.1).** Under the zero-RG-map convention of `Robust3CrossStrongTier` (c = 0 on every crossover step), the head steps 0–3 carry no load. Four facts from the code:
   - `NomeSchedule` only requires 0 < w < 1, monotonicity and w → 1.
   - `DyadicRGStep` has no consumer (the module says so).
   - The spacing table `rhoHead` is a free parameter with ρ ≥ 1, and `aHK` is a free positive function. Skipping nomes only makes 2·a(w_{j+1}) ≤ ρ_j a(w_j) easier.
   - The AF offset `s` is independent of `k`, so the AF tail term B is unchanged.

   **Consequence:** the schedule T_min = (1/64, 779/1000, then the instance-B tail) with k = 1 and AF offset 5 needs **one** crossover input: a width-uniform gap at w = 0.779.
   - With the proved seed 1/4: λ₁⁴ ≤ η for any η < 1/4 − B ≈ 0.208. For example η = 1/5, floor 0.00607.
   - With item 2 below: any η < 1 − B ≈ 0.958.
   - **hfine_T2_half_OPEN, hfine_T3_6068_OPEN, SLICE-AMP, hDob_OPEN, hDobW1_OPEN and AlignedW1LowerOPEN all leave the main chain.**
   - Conversely, under the current wiring no amount of progress on steps 2–3 moves the chart while step 4 is open.
   - Steps 2–3 would matter only if real crossover RG maps (c > 0, `hupper` non-trivial) are built. That is the multiscale problem MULTISCALE-RG-SCOPE found no realistic scheme for.
2. **Seed monotonicity (§1.2).**
   - `scaleChain_crossover_floor_off` accepts any seed s ∈ [0, 1) with `hseed` at s.
   - `WilsonVacuumSqContraction` is monotone in r ≥ 0, so `r3_seedT` (s = 1/4) gives every s ∈ [1/4, 1).
   - The budget becomes E + B < s < 1, and the floor (1 − s)(s − D) stays positive.
   - Even keeping the five-step schedule, η₂, η₃, η₄ can each be 1/4: seed 9/10, floor 0.0098. The TB-DOB ceilings rise from 216/793 = 0.272 (step 2) and 120/289 = 0.415 (steps 3–4) to **204/433 = 0.4711**. The limit as η → 1 is 1/2.
3. **The step-2 sphere-gas route (CERT-REL) revives if step 2 is kept (§2.1, test T2).**
   - With η₂ = 1/4 the decay boost drops from 1.385 to 1.091, so the attached activity at w = 1/2 falls from 0.1873 to **0.1475** (−21.5%).
   - The decisive tail test that stopped the old frontier (§57, failing by 1.4× on R2 and ≥ 6× on R1 at t ≈ 0.188) now gives **T(x′ = 0.1421) ≤ 2.142·10⁻⁵** (CERT-NUM, float B&B, ε = 10⁻¹¹, 84 s).
   - That meets R1 (≲ 5.7·10⁻⁵) by 2.7× and R2 (≤ 3.69·10⁻⁴) by 17×.
   - **Caveat:** x′ was scaled linearly in t, which is a conservative proxy, not a re-derivation (§2.1).

**Bottom line:** the real open content of the strong tier is one statement, a width-uniform lattice gap at w = 0.779 (β_W ≈ 2.25). It is past the matched-U(1) transition, so it is U(1)-false, and no method is known for it (§3). Everything else is either removable bookkeeping or U(1)-true certification.

## 1. Bookkeeping routes (category (e)): verdict WORKS, pending a Prover Lean check

### 1.1 E1, schedule collapse

**Statement (draft).**

```lean
/-- Head (1/64, 779/1000), then instance B: nome j = r3NomeB (j+5) for j ≥ 1 (779/1000 = r3NomeB 6). -/
def r3NomeTmin (j : Nat) : Q' := if j = 0 then Q'.mkPos 1 64 (by decide) else r3NomeB (j + 5)
def robust3ScheduleTmin : NomeSchedule := ...            -- pos/lt_one/mono/limit from instance B
def etaTmin : Nat → Q' := fun j => if j = 0 then Q'.mkPos 1 5 (by decide) else 0
theorem budget_Tmin_ok : etaTmin 0 + Q'.mkPos 1 10 (by decide) * (afA*afA) * inv (5+1+2) < timeRate := by decide
/-- The ONLY crossover input (OPEN, U(1)-false). Implied by `hfine_T4_779_OPEN` (1/12 ≤ 1/5, `twoStepFactor_mono`). -/
def hfine_Tmin_779_OPEN : Prop := ∀ W, fineAtTmin W 0 (Q'.mkPos 1 5 (by decide))
theorem robust3Tmin_floor_width_uniform ... -- as robust3T_floor_width_uniform, k = 1, AF offset 5,
                                             -- inputs: hupper (AF steps only), hfine_Tmin_779_OPEN, hafδ, spacing
```

**Exact arithmetic (T1b):**

| seed | η(0.779) | D = η + B | floor (1 − s)(s − D) | λ₁ bound η^{1/4} |
|---|---|---|---|---|
| 1/4 | 1/5 | 0.241904 | 6.07·10⁻³ | 0.669 |
| 9/10 | 3/4 | 0.791904 | 1.08·10⁻² | 0.931 |
| 99/100 | 9/10 | 0.941904 | 4.8·10⁻⁴ | 0.974 |

B = 942841/22500000 for k = 1 with AF offset 5 (afGap(6) at the first AF step, as now).

**What it moves:**
- Removes five OPEN head inputs from the chain.
- Weakens step 4 from 1/12 to 1/5, or to any η < 0.958 with E2.
- **U(1) mark:** the bookkeeping is U(1)-true. The surviving input is U(1)-false.

**Cost:** one additive Lean module (Prover, on the Mac); zero box.

**Risks to check in Lean:**
- `hwin_MC` / `hoff_OPEN` index ranges (lo, hi) for the new head.
- `omegaTOf` length.
- Whether any downstream consumer pins schedule T specifically. None was found by grep in this note.

### 1.2 E2, seed monotonicity

**Statement.** `wilsonVacuumSqContraction_mono : 0 ≤ r → r ≤ r' → WilsonVacuumSqContraction r → WilsonVacuumSqContraction r'`. This is PROVABLE in one line from `completedInner_nonnegative` and `RCscale_mono_scalar`, like `twoStepFactor_mono`.

Then use `scaleChain_crossover_floor_off` with seed s ∈ [1/4, 1).

**Exact budgets on T (T1):**

| package | E + B | floor | step-2 κ* | step-3/4 κ* | CERT-REL t at w = 1/2 |
|---|---|---|---|---|---|
| current (s = 1/4) | 0.226384 | 0.0177 | 216/793 = 0.2724 | 120/289 = 0.4152 | 0.18730 |
| s = 1/4, η₂ = 1/32 | 0.249822 | 1.34·10⁻⁴ | 5950/16661 = 0.3571 | 0.4152 | 0.16799 |
| **s = 9/10, η₂,₃,₄ = 1/4** | 0.801905 | 0.0098 | **204/433 = 0.4711** | 0.4711 | **0.14754** |
| s = 99/100, η = 3/10 | 0.951905 | 3.8·10⁻⁴ | 21125/44186 = 0.4781 | 0.4781 | (kap 1.079) |

U(1)-true. Cost: trivial Lean.

### 1.3 E3/E4, finer or more steps
- **No-go under zero maps.** Each extra step adds an η and an OPEN input, while B falls only as 1/(s+k+2).
- Finer schedules help only with real RG maps (c > 0), and those are the open multiscale problem.

## 2. Certification routes for step 2 (relevant only if step 2 is kept)

### 2.1 B1, 4D sphere-gas cluster expansion (CERT-REL; math_frontier Chain I + §§26–59), *revived*

- The existing programme, in `math_frontier_1119/conditional_chain_hyps.md` and `steps25_frontier.md`, ran at w = 279/500 with t ≤ 0.188. It stalled on:
  - the "special multi-component Γ_tot" piece (§57: R1 short ≥ 6×, R2 short 1.4×);
  - the CONJ items: spin ≥ 1 sector II.6, off-plane active G4, A1/H-up, the special piece;
  - the bridge `KPToFineAt_BRIDGE_decay_OPEN` and small widths W ≤ 7.
- At w = 1/2 the repo fitted the boosted activity to that row exactly (`certT2_act`: 0.187302 ≤ 0.187969), so there was no gain. With E2 (η₂ = 1/4) the boost is 1.091 and **t = 0.14754**, so every t-monotone certified piece holds with room.
- **Test T2 (run).** §57's decisive inactive-G4 tail T(x) = 4 Σ_{v₀ deg 4, |E| ≥ 14} x^{|E|} ∏m, same script and tables, at x′ = 0.1809662 × (0.14754/0.188) → 0.1421 (rounded up):

| ε | exact part | bounded part | T(0.1421) ≤ | CPU |
|---|---|---|---|---|
| 10⁻⁹ | 2.88·10⁻⁸ | 9.09·10⁻⁵ | 9.093·10⁻⁵ | 3 s |
| 10⁻¹⁰ | 1.29·10⁻⁷ | 4.62·10⁻⁵ | 4.630·10⁻⁵ | 16 s |
| 10⁻¹¹ | 1.70·10⁻⁷ | 2.13·10⁻⁵ | **2.142·10⁻⁵** | 84 s |

  The old run at x = 0.181 was ≥ 9.85·10⁻⁴ at ε = 10⁻¹⁰. Requirements: R2 is T ≤ 3.69·10⁻⁴ (old room, which only grows at lower t) and R1 is ½·14·T/4 ≲ 10⁻⁴, i.e. T ≲ 5.7·10⁻⁵. **Both pass**, by 17× and 2.7×.
- **What is NOT done:**
  - x′ ∝ t is a proxy. x = x_f e^{β_n}, with x_f ∝ TAUF = t·e^{9τ_s W₀⁺}. β_n and W₀⁺ also fall at lower t, so the proxy is conservative but not derived.
  - Still to redo at the new t: the Z₂ comparison table, the two-sheet KP, the active-sector tilted tail, off-plane active G4 (no bound yet), spin ≥ 1 (CONJ), H-up, the bridge, and W ≤ 7.
- **Verdict:** needs X (a full Chain-I rerun at t = 0.1475, roughly 2–4 box CPU-h in pieces, plus paper work for spin ≥ 1 and the bridge). U(1)-true. It moves `hfine_T2_half_OPEN`, which is **moot under E1**.
- **Step 3 is out of range for this route:** unboosted t ≈ 0.242 exceeds the potential radius ≈ 0.240. No-go.

### 2.2 TB-DOB reorganisations (category (a))

| # | Idea | Verdict | Reason | U(1) |
|---|---|---|---|---|
| A1 | Time-thick slabs (2-tick sites) | no-go | Ceiling becomes 1/(R² + R⁻²) = 0.087 at R = 27/8, while κ₂ ≥ the near-slice term ≈ 0.11–0.15. One-sided κ(R + 1/R) is already exact for a nearest-neighbour chain. | true |
| A2 | Link-level Dobrushin with one-sided time weights, DOB-COB / Collatz–Wielandt / optimal cocycle weights | **no-go, certified on paper** | The in-slice influence matrix is translation-invariant, with entries ≥ the aligned value 0.090 (entries are sups over environments). For a translation-invariant nonnegative stencil the Perron root equals the row sum, so for any positive weight h, max_i (Ch)_i/h_i ≥ 12·0.090 = 1.08 > 1. Time weights cannot help an in-slice row. | true |
| A3 | Non-geodesic metrics (chordal, concave φ, learned) | needs X, low prior | The bound needs c_s ≤ 1/12 per neighbour, and ≤ 0.055 for the old budget or ≤ 0.064 at κ* = 0.471. The geodesic aligned value is 0.090. At the infinitesimal level a metric change rescales by φ′ ratios on the support; a > 30% gain is implausible. A cheap 1D test is possible but was not run. | true |
| A4 | Dobrushin–Shlosman / Martinelli–Olivieri finite box with Collatz–Wielandt h | no-go on the box | The sup over S³-valued boundary data in boxes ≥ 2³ is the GRID-SUP (SLICE-AMP §2: N^M ~ 10²⁵³). | true |
| A5 | Gauge-quotient Wasserstein | no-go | A single kinetic link perturbation is not pure gauge. The response is local (direct term dominates in MC), so the quotient metric gains O(1) at best. | true |
| A6 | SAW path-sum at the new ceiling | **still no-go** | T1: the largest uniform single-link κ with κG(κ) ≤ 204/433 is **0.0764** (it was 0.0679 at 216/793), still below the aligned lower bound 0.090. | true |

### 2.3 Exact / inequality routes (category (b))

| # | Idea | Verdict | Reason | U(1) |
|---|---|---|---|---|
| B2 | Transfer matrix T = K^{1/2} V K^{1/2} with the kinetic gap: K ≤ u⁴ = 2.4·10⁻⁴ on gauge-invariant non-constants (minimal loop of 4 links, β_s ≤ u) | no-go as stated | λ₁ ≤ ‖V‖_∞ u⁴, but ‖V‖_∞ = f_max^{#plaquettes} is volume-exponential. Localising it is the cluster expansion, which is B1. The proved fact (K gap ≤ u⁴) is a cheap finite lemma worth recording. | true |
| B3 | Thin-slab exact spin-foam transfer | no-go stand-alone | A finite slab gives no width-uniformity without a separate decay argument (which is B1 again). | true |
| B4 | RP / chessboard / Fröhlich–Simon–Spencer infrared bounds / Osterwalder–Seiler | no new content | Infrared bounds give *lower* bounds on correlations (the wrong direction for a gap). The chessboard large-field / Peierls bound is U(1)-true and void at step 4 (vortex activity t = 0.996). Osterwalder–Seiler is small-β cluster expansion (= KP/B1). | true |
| B5 | GKS / Ginibre for SU(2) characters; Holley / FKG; monotone coupling from positive coeffW | no-go | Ginibre's proof uses abelian characters (U(1), Z_N); no SU(2) analogue is known. The spin-foam weights are not positive (6j signs), and SU(2) has no lattice order for FKG. Any such inequality would also hold for U(1), so it carries no non-abelian content. Positivity of coeffW gives only 1-site comparisons (used in M1). | true |
| B6 | Griffiths-type monotonicity of the gap in the nome | not available, and moot under E1 | | — |

## 3. Step 4 (category (c)): must stay a named OPEN hypothesis

- **After E1 it is the only head input:** λ₁(T_{0.779})⁴ ≤ η width-uniformly, for some η < 0.958. This is a lattice mass gap at β_W ≈ 2.25, past the matched-U(1) transition (U(1) is an MK fixed line at q = 0.473; MULTISCALE-RG-SCOPE §6). Any proof is non-abelian content, U(1)-false.
- **TB-DOB at 0.779, even at the collapsed ceiling 0.4987.**
  - Existing MC (`/workspace/novel_paths/yb14/slice_resp_0.779_L3_*.out`, not rerun) gives a direct kinetic term of 0.229 (aligned boundary) and 0.384 (Haar boundary) per kinetic link. The off-diagonal sums (0.79 and 1.19) are dominated by noise (median noise × 80 links ≈ 0.6–1.2).
  - So the *typical* case is already within 1.3× of the ceiling, and the worst case is unknown. A certificate would be a 3D GRID-SUP at the crossover. **No-go.**
- **Non-abelian handles that could give a certifiable statement:**
  - **Centre vortices (Tomboulis–Yaffe).** The vortex free-energy criterion bounds Wilson loops (area law), not the transfer-matrix gap. Certifying the free-energy decay at 0.779 needs infinite-volume control. No finite certificate is known.
  - **SO(3) × Z₂ split (SO3-BE line).** The Z₂ sector carries no suppression (t = 0.996). The SO(3) sector would need its own gap, at the same crossover.
  - **Centre symmetry of T.** It splits the vacuum complement into centre-even and centre-odd parts. That is an exact finite lemma, but it does not bound either sector.
  - **Finite-W gaps.** `wilsonVacuumSqContraction_mixRate` exists but degenerates as W → ∞.
- **Verdict:** keep `hfine_T4_779_OPEN` (or `hfine_Tmin_779_OPEN`) as a named OPEN hypothesis. No route with a feasible first milestone exists.

## 4. Sheaf / categorical (category (d))

- The only finite lemmas found that do work are already in: DOB-COB (compiled at 1370690a) and the Z₂ H²-exactness parity fact.
- E1 is itself the structural observation. With zero crossover maps, the composite of the head steps is the zero morphism. The head then factors as a *product* of independent single-nome statements, so only its hardest factor (w = 0.779) matters.
- No new sheaf construction moves a box.

## 5. Literature (category (f))

- **Read this session:** `math_frontier_1119/conditional_chain_hyps.md` in full; `steps25_frontier.md` §§57 and 59 (the B1 frontier).
- **Listed by title only, not read in full** (`ym_prover_wt/docs/pdf_references`, untouched):
  - Li–Lu, Polchinski-flow multiscale decay criterion (2610.35759);
  - Piazza–Shen, LSI for 2D SU(N) at all couplings (2610.35286; uses 2D exact structure);
  - Hayakawa et al., local-to-global gap descent / double localisation for Gibbs samplers (2609.39802, 2610.23695).
- **Possible new (a)-type route, "local-to-global spectral independence":** it controls Glauber gaps, not the transfer-matrix gap, and needs influence spectral radius < 1, which A2 already refutes at the link level. Low prior; read before investing.

## 6. Ranked routes

| Rank | Route | Verdict | Moves | Cost | U(1) |
|---|---|---|---|---|---|
| 1 | **E1 schedule collapse** | works (Lean check pending) | removes steps 0–3 inputs; step 4 target from 1/12 to 1/5 | 1 additive module (Mac) | bookkeeping true; leaves the U(1)-false core |
| 2 | **E2 seed monotonicity** | works | κ* ceilings to 0.471; step-4 η up to 0.958 under E1 | one-line lemma + decide | true |
| 3 | B1 sphere gas at w = 1/2, t = 0.1475 | needs X (full rerun); decisive tail passes | `hfine_T2_half_OPEN` (moot under E1) | 2–4 box CPU-h + paper | true |
| 4 | E3 reallocation at s = 1/4 (η₂ = 1/32) | works but dominated by E2 | κ*₂ to 0.357 | decide | true |
| — | A1–A6, B2–B6 | no-go (reasons above) | — | — | true |
| — | Step 4 by any listed method | no-go; named OPEN | — | — | false |

**Single best next step.** Have the Prover add the T_min instance and `wilsonVacuumSqContraction_mono` as an additive module, checked on the Mac. Then darthur decides whether steps 2–3 stay in the chart at all. If T_min checks, all step-2/3 work (SLICE-AMP, TB-DOB, CERT-REL) is off the critical path. The project's remaining head content is then exactly `hfine_Tmin_779_OPEN` (U(1)-false), plus the AF-tail inputs.

## 7. Compute

| Job | CPU | Peak RSS |
|---|---|---|
| T1 / T1b | < 0.1 s | — |
| T2 (3 runs) | 3.2 + 15.8 + 84.4 s | 11–12 MB |
| Title scan | < 1 s | — |

Total ≈ 0.03 CPU-h. Minimum available RAM was 11.6 GB (`memlog.txt`). One job at a time, `prlimit --as=1GiB`, `OMP_NUM_THREADS=1`, `python3 -P`.
