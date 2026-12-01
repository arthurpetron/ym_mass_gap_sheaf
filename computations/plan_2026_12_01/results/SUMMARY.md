# Plan 2026-12-01 numerics: P2opp switches (N-P1), BASE steady-twist gaps, IF MK diagnostic

Branch backchain-2026-12-01 (local only). Box limits: each run `prlimit --as=1 GiB --cpu=1200 s`, nice 19,
OMP/OpenBLAS/MKL/NumExpr threads = 1, `python3 -P` (venv2). The wrapper is `../run_capped.sh`. It records nproc (8), free and
load before each run, samples MemAvailable, load and RSS every 30 s to `logs/<run>.res`, and SIGSTOPs the run while
MemAvailable < 25 % or a lake/lean process runs. The Prover/Plumber Lean build (`ym_plumb/baseif_olean`, 7 GB RSS) ran
10:31–10:47 PT and paused my jobs. Box-wide MemAvailable then fell to 15.7 %, with my jobs stopped. While my jobs were
running, MemAvailable was ≥ 25 %. Nothing pushed; no Lean; no Mac; prod7 untouched;
`computations/r1w_iftoy_2026_12_01/` is not mine and was not touched.

## Job 1: P2opp (N-P1). NUMERIC, U(1)-true. Verdict: the switch test FAILS by ~9×, so R1-w stays parked

Model: ladder_wt `p2opp_net` (PW s ≤ 2 per link, 38416 states, S_θ = K^½ M_θ K^½, w = 0.779).

**(a) Static full-space gap on the 17×17 grid** (`../p2opp_grid.py`, `p2opp_grid/S2_row*.npz` holds λ0..2 and Perron vectors).
- min gap = **0.16491 at (π/2, π/2)** exactly; max 0.45815 at (0, π)/(π, 0); 0.28920 at (0,0) and (π,π).
- The symmetries gap(t0,t1) = gap(t1,t0) = gap(π−t0, π−t1) hold to 1e−14.
- It reproduces the known values 0.2892 / 0.4582 / 0.1649 (P2opp ≥ 0.165 ✓).
- Budget g − m0 = 0.16491 − 0.0107 = **0.1542**; with a 2× margin it is 0.0771.
- Caveats: s ≤ 2 truncation (the plan's s = 3 spot checks were not repeated); 17×17 grid spacing π/16.

**(b) Perron-angle map and sensitivity** (`p2opp_switch.json`, `p2opp_sens.json`, `../p2opp_sens.py`). Finite differences
with h = 0.02–0.2 rad agree to 3 digits, so the response is linear, not quadratic.

| base twist | s along t0 / t1 | s diag / antidiag | steering s (L or R, per rad of axis tilt) |
|---|---|---|---|
| **(π/2, π/2)** | **0.477** / 0.477 | 0.380 / 0.558 | **0.560** (0.505 at χ = π/2) |
| (0, 0) | 0.424 | 0.424 / 0.424 | 0 (singlet ground state) |
| (π/4, π/4) | 0.475 | 0.459 / 0.491 | 0.350 |
| (0, π) | 0.876 | 0.876 / 0.876 | 0 |
| (π/2, 0) | 0.429 / 0.633 | 0.542 / 0.429 | 0.512 (L), 0 (R) |

- Units: rad of Perron angle per rad of class change (= deg/deg).
- So **s ≈ 0.48 at (π/2,π/2) ≫ 0.1**. The CONJECTURE (R1W §3.2) that s is quadratic near the central classes is
  **falsified**: s = 0.42 at (0,0).
- Grid Perron angles: max 61.3° over all pairs; (0,0)–(0,π) 53.0°; (0,0)–(π/2,π/2) 36.1°; nearest grid neighbours ≤ 9.6°.
- Steering-only angle at (π/2,π/2): 12.5°, 24.6°, 45.5° and 64.4° for χ = π/8, π/4, π/2 and π.

**(c) Jump law and the §3.1/§3.4 test** (`../face_jump_crate` (Rust, `face_jump`), `face_jump/L{4,6}.txt`, `../p2opp_switch.py`).
- MC setup: SU(2) heat kernel w = 0.779, periodic L = 4 (60 cfgs) and L = 6 (30 cfgs), Metropolis + 2 OR, ⟨plaq⟩ = 0.564 / 0.560.
- Each sample is a pair of opposite faces F0 (x) and F1 (x + a) at slices t and t + 1, with the next slice parallel-transported by
  the temporal link at the base vertex: classes (θ0, θ1) → (θ0', θ1') plus the axis tilts χ0 and χ1.
- Consecutive face classes are essentially independent: corr(θ, θ') = 0.027; mean |Δθ| = 0.43 rad; P(|Δθ| > 0.5) = 0.36.
  The axis tilt χ has mean 86° (random-axis-like).
- Loss Λ = min_a log E[tan(a + φ_P)/tan a] uses φ_P from bilinear-interpolated grid Perron vectors, both faces, and
  collective steering by the measured χ.

| law | mean / p90 φ_P | ε(φ_P ≥ 10°) | Λ (bootstrap sd) | best a | vs budget 0.1542 |
|---|---|---|---|---|---|
| L6, both faces + steering (**§3.4 test**) | 36.5° / 44.7° | 1.000 | **1.448 (0.006)** | 24° (κ = 0.45) | **FAIL, 9.4× budget** |
| L4, same | 36.6° / 44.6° | 1.000 | 1.446 (0.007) | 24° | FAIL 9.4× |
| L6, no steering | 17.7° / 29.7° | 0.785 | 0.704 (0.008) | 31° | FAIL 4.6× |
| L4, no steering | 17.4° / 28.7° | 0.791 | 0.696 (0.010) | 31° | FAIL 4.5× |

- The plan's literal indicator form log(1 + Σ_{φ ≥ φmin} K ε) gives 1.65–1.66 (φmin = 5°–20°, with steering): also FAIL.
- **Adversarial (specification-sup) law.** Not sampled separately. By the tower property, the ν-law is a mixture of
  specification laws, so for every a, E_ν[ψ_a] ≤ sup_bc E_spec[ψ_a]. Hence **adversarial Λ ≥ 1.45**, which is already 9.4× the budget.
  - The R1W §3.2 kinetic-bridge numbers (P(≥45°) from 0.48 up to 0.96) only push it higher.
  - So the adversarial ε is not small: ε(φ_P ≥ 10°) ≈ 1 even for the typical law.
- **R1-w re-open test (scope update): s ≲ 0.1 AND loss ≤ 0.154. Result: s = 0.477, loss ≥ 1.45. Both fail, so R1-w STAYS PARKED.**
- Caveats:
  - MC is a periodic L ≤ 6 lattice, not the pinned gluing-tree measure. That is enough for the lower bound above, but the
    finite-volume difference between L = 4 and L = 6 is < 0.2 %.
  - Only collective steering is modelled (the non-collective per-vertex part is omitted, which can only make things worse).
  - The cone loss uses the steady-state aperture recursion at a = κ.

**(d) 8-step Birkhoff Δ vs the corrected target 6.30** (`../birkhoff8_mc.py`, `birkhoff8_mc.json`, `logs/birkhoff8_mc.out`).
These are sampled LOWER estimates of Δ(B8) (60×60 configuration samples, PW s ≤ 2). NUMERIC, U(1)-true.

| trajectory (7 potentials, k = 8) | Δ8 ≥ |
|---|---|
| static (π/2,π/2) | 2.669 (ladder reference with its own sample set: 2.813) |
| steering Rx/Lx at (π/2,π/2) (ladder reference) | 2.843 |
| alternating (0,0)/(0,π) | 1.200 |
| alternating (0,π)/(π,0) | 0.573 |
| 4 MC-typical trajectories (iid MC classes plus measured steering) | 1.390, 1.597, 1.737, 1.707 |

- The worst value found is 2.84, against the target 6.30: a 2.2× margin. The near-static trajectories are the worst,
  and typical or spiky switching *lowers* Δ.
- This is consistent with R1W §3.4 (R-a). It is not a certificate: the sup over 14 twist parameters and over all
  configuration points is open (branch-and-bound needed).

## Job 2: steady-twist (static) pinned gaps. NUMERIC, U(1)-true
Code: `../base_models.py` (models plus conventions in the docstring), `../base_gaps.py`, `../test_base_models.py` (Hermiticity
1e−15; A ↔ A⁻¹ symmetry; azimuth invariance), `../p3u_refine.py`. Outputs: `base_P3corner.json`, `base_P3U.json`,
`p3u_refine.json`, `base_P2adj.json`.

| pattern | reduced model | twist parameters | min static gap (where) | max | truncation check |
|---|---|---|---|---|---|
| **P3U** | 2 links, no interior vertex, M = f(z1) f(z2) f(B z1 A z2⁻¹) | (A,B) mod conjugation: 3 params, 333-point grid + 5 Nelder–Mead starts | **0.5285** (flat valley where the loop holonomy class is π, e.g. A = −1, B = 1) | 1.0653 (A = B = 1) | S = 4 → 6: 0.528527 → 0.528519 |
| **P3corner** | gauge u_x = 1: 2 links + vertex Casimir | one class θ ∈ [0,π] | **1.0282** (θ = π), monotone in θ | 1.8396 (θ = 0) | S = 4/6/8 agree to 1e−5 |
| **P2adj** | 4 links (a, b, c' = mc, e' = me) + vertex Casimir (c',e') + Gauss law at v0 (Casimir penalty, labels = 0 checked) | one class θ ∈ [0,π] (only the 4-cycle holonomy enters) | **1.1745** (θ = π), monotone | 1.6603 (θ = 0) | S = 2 only. **S = 3 check at θ = π did NOT finish**: I killed it at 19.7 CPU-min, before the 20-min cap, with peak RSS 485 MiB and no eigenvalue returned. The S = 2 value is unverified at the truncation level; for comparison, P1 and P2opp moved ≤ 0.1 % from S = 2 to 3. |
| P1 (sanity) | ladder half_cube N4 | θ = π | **1.69139 reproduced** (S = 2) | — | — |
| P2opp (sanity) | — | — | 0.16491 reproduced | — | — |

- All the new patterns have static gaps ≫ m0 = 0.0107 and ≫ P2opp's 0.165, so P2opp remains the BASE bottleneck.
- The worst static twist is the centre-like holonomy −1 in every case, matching N4 / C2.
- U(1)-true: these are finite pinned-cube spectral statements; the analogous U(1) gaps also exist.
- Caveats:
  - Static only; trajectory-uniform rates (switching/steering) are not covered. P3U's 2-step Birkhoff was 0.0076 (fails).
  - The twist reduction is static: per-link translations absorb the pinned links. For trajectories those translations
    become steering operators.

## Job 3: IF MK sandwich (N-IF1), DEPRIORITISED by the 10:41 scope update; kept as a separation DIAGNOSTIC only

Per R1W-IFTOY (0cec74ae): a partition-function sandwich cannot imply IF unless its slack decays, so these are **not certificates** of anything about IF. The arb enclosures are rigorous *as numbers*. Step 1 is the diagnostic. Steps 2–3 cost < 1 s and were already run before the update, so they are shown for completeness.

Script `../mk_bounds.py`, output `mk_bounds.json`, log `logs/mk_bounds.{out,res}`.
Conventions: d = 4, b = 2, starting at w = 0.779. SU(2) uses f = Σ (s+1) a_s χ_s with a_s = w^{s(s+2)}. Matched U(1)
uses a_n = q^{n²}, q = w³ (so a_1 is equal at step 0).
- **Upper flow** (Tomboulis 0707.2179, Prop. III.1: ζ = b^{d−2} = 4, r = 1): bond moving f ← f⁴, renormalise, then
  exact decimation a ← a⁴. Z_Λ ≤ Z_Λ'(a^U).
- **Lower flow** (Tomboulis eq. (3.10), the stronger of his lower bounds: ζ = 1, r = 1): drop the moved plaquettes, then
  exact decimation a ← a⁴. Z_Λ ≥ Z_Λ'(a^L).

Rigour: arb balls at 200 bits; f⁴ is computed exactly in the character ring for s ≤ 48 (products up to s = 192). The
omitted tail is bounded in sup norm and enters every coefficient as ±4(M+ε)³ε. Tails are ≤ 1e−118 at every step.

| step | SU(2) a_1^U | U(1) a_1^U | a_1^L (both groups) | slack (U−L)/U SU(2) / U(1) |
|---|---|---|---|---|
| 0 | 0.472729139 | 0.472729139 | 0.472729139 | 0 |
| 1 | 0.4222379398296(9) | 0.4719123044214 | 0.04994010970 | 0.8817 / 0.8942 |
| 2 | 0.3621522520158 | 0.4713506337373 | 6.2201e−6 | 0.99998 / 0.99999 |
| 3 | 0.2897109425719 | 0.4707994282633 | 1.4969e−21 | ≈1 / ≈1 |
(Ball radii ≤ 1e−54. The upper flows reproduce `mk_flow.py` to all printed digits.)

**Verdict: KILLED (by the plan's §4.3 criterion).**
- The step-1 sandwich slack is 88 % (SU(2)) and 89 % (U(1)). The SU(2)/U(1) drift it would have to resolve is
  (0.47191 − 0.42224)/0.4727 = 10.5 %, so the slack is about 8.4× the drift.
- The lower flow depends only on a_1 (a ← a⁴), so it is **identical for SU(2) and U(1)**.
- Hence no provable separation: the SU(2) lower bound (0.0499) is below the U(1) upper bound (0.4719).
- The separation lives entirely in the upper (bond-moving) flow: U(1)-false, but only as a heuristic.
- Tags: the enclosures are CERTIFIED. The sandwich *statement* is U(1)-true, since the lower bound is group-blind and the
  sandwich contains both flows. The upper-flow separation is U(1)-false but not a bound on anything physical.
- Caveat: MK bounds act on partition functions. The a_j are coefficients of bounding actions, not effective couplings
  of the true measure (Ito–Seiler: the interpolation parameter is not common to twisted and untwisted Z).
- A sharper lower bound would need new mathematics. Gibbs–Bogoliubov only shifts the free energy and gives no
  coupling. This was not attempted.
- CPU < 1 s, peak RSS 23 MiB.

## Resources (CPU from process_time; peak RSS from the getrusage ru_maxrss of each run)
| run | CPU | peak RSS |
|---|---|---|
| p2opp_grid a/b/c (17×17) | 6.6 + 7.5 + 5.3 min | 86 MiB |
| p2opp_sens | 6.6 min | 80 MiB |
| p2opp_switch | 0.3 min | 314 MiB |
| face_jump L4 + L6 (Rust MC) | < 1 min | 3 MiB |
| birkhoff8_mc | 12.2 min | 181 MiB |
| base P3corner / P3U / p3u_refine | 2.0 / 3.2 / 3.0 min | 124 / 69 / 94 MiB |
| base P2adj S = 2 | 14.7 min | 79 MiB |
| base P2adj S = 3 (killed) | 19.7 min | 485 MiB |
| p1_sanity | < 0.1 min | 69 MiB |
| mk_bounds | < 0.1 min | 23 MiB |
- Total ≈ 81 CPU-min; every run is ≤ 20 CPU-min and ≤ 1 GiB.
- Min box MemAvailable: 15.7 % (10:30–10:47 PT and briefly at 12:13 PT, caused by other agents' Lean/RAM use). My jobs were
  SIGSTOPped during those periods; with my jobs running, MemAvailable stayed ≥ 25 % apart from ≤ 30 s sampling latency.
- Not stored in git (regenerable, about 95 MB): `results/p2opp_grid/*.npz` (`p2opp_grid.py`) and
  `results/face_jump/*.txt` (`face_jump --seed 11/12`).
- Optional SU(2) frustrated 2×2×2 block conditional gap (§4.6(ii)): NOT run. It needs a new 6-link model with a 6-fold
  vertex Casimir, which does not fit the existing two-slot pair_vertex code within the limits.
