# P2opp: slice conjecture away from the slice, and the truncation tail (2026-12-02)

Follows `P2OPP-BIRKHOFF-SHARP-2026-12-01.md` (§7, §8.5, §9). Code and results: `computations/p2opp_slice_tail_2026_12_02/`.
Model as before: static twist, P2opp ring, PW s≤2, w = 0.779, B = K(MK)^7, h = Σ_{k≥1}|s_k/s0||u_k|²/|u0|² (+ dropped-mode tail).
**U(1) tags:** every statement below is U(1)-true (charge sectors, positivity, moment/SOS arguments contain nothing non-abelian),
except where the SU(2) moment basis (Y_{t,a,b}, t ≤ 4) is used: the *method* is generic, the *numbers* are SU(2)-specific.

## SUMMARY (final for 2 Dec 19:30 PT; k=3 result appended 23:55 PT; YB-32 continuation 3 Dec, see §8 — interim)
**5 Dec status (12:01 PT) — what is CERTIFIED (rigorous*, s≤2 float model, centre twist unless stated; method U(1)-true, numbers SU(2)):**
- h ≤ 0.9178 for every configuration with AT LEAST ONE link on the slice: S0=0,1,2,3 certified, g_lower = 0.00448 / 0.00125 / 0.00139 / 0.00553.
- Link 0 on the slice: h ≤ 0.80 (g_lower 0.00480), h ≤ 0.70 (0.00468), **h ≤ 0.68 (0.00485)**. The slice max is 0.6767, so the k=3 relaxation is essentially exact.
  **At c=0.68 all four slice-link choices are certified as well: g_lower = 0.00485 / 0.00154 / 0.00158 / 0.00438 (S0=0..3). So h ≤ 0.68 for every
  configuration with at least one link on the slice.** The slice max is 0.6767; the gap is 0.0033.
- Link 0 on the slice at the neighbouring twist (π/2+0.02, π/2): h ≤ 0.80, g_lower 0.00538.
**Off the slice (§8.4a–b), updated 3 Dec 15:55 PT:** h ≤ 0.68 whenever some link is within geodesic distance 0.0365 of the slice (ψ-transport of the slice duals).
Fixed-ψ full-space dual at ψ=0.06 (link 0) certified, g_lower 0.00459, and its ψ-cover gives **[0.0365, 0.0946]**. So for link 0 the reduction parameter
ψ ∈ [0, 0.0946] is certified at c = 0.68. **ψ-march (20:54 PT): link-0 ψ ∈ [0, 0.1915] certified** (steps ψ=0.0906 g_lower 0.00432, ψ=0.112 g_lower 0.00427, ψ=0.1331 g_lower 0.00175, ψ=0.1617 g_lower 0.00399),
which is 12.2% of [0, π/2]. **21:15 PT: retry with best-dual tracking at ψ=0.2075 certified (g_lower 0.00520), cover [0.1915, 0.2381] joins ⇒ link-0 ψ ∈ [0, 0.2381] certified. v2 march step ψ=0.2541 (g_lower 0.00390, best it 4) covers [0.2381, 0.2817]; step ψ=0.2977 (g_lower 0.00391, best it 12) covers [0.2817, 0.3273]; step ψ=0.3433 (g_lower 0.00353, best it 4) covers [0.3273, 0.3572]; step ψ=0.3732 (g_lower 0.00327, best it 12) covers [0.3572, 0.4092]; step ψ=0.4252 (g_lower 0.00482, best it 4) covers [0.4092, 0.4615]; step ψ=0.4775 (g_lower 0.00438, best it 8) covers [0.4615, 0.5106]; step ψ=0.5266 (g_lower 0.00509, best it 4) covers [0.5106, 0.5567]; step ψ=0.5727 (g_lower 0.00542, best it 4) covers [0.5567, 0.6046]; step ψ=0.6206 (g_lower 0.00530, best it 4) covers [0.6046, 0.6604]; step ψ=0.6764 (g_lower 0.00448, best it 8) covers [0.6604, 0.7029]; step ψ=0.7189 (g_lower 0.00361, best it 8) covers [0.7029, 0.7584]; step ψ=0.7744 (g_lower 0.00256, best it 12) covers [0.7584, 0.8196]; step ψ=0.8356 (g_lower 0.00287, best it 4) covers [0.8196, 0.8998]; step ψ=0.9158 (g_lower 0.00250, best it 8) covers [0.8998, 0.9592]; step ψ=0.9752 (g_lower 0.00238, best it 8) covers [0.9592, 1.0214]; step ψ=1.0374 (g_lower 0.00239, best it 4) covers [1.0214, 1.0982]; step ψ=1.1142 (g_lower 0.00241, best it 4) covers [1.0982, 1.1670]; step ψ=1.183 (g_lower 0.00240, best it 8) covers [1.1670, 1.2204]; step ψ=1.2364 (g_lower 0.00193, best it 4) covers [1.2204, 1.2936]; step ψ=1.3096 (g_lower 0.00206, best it 8) covers [1.2936, 1.3478]; step ψ=1.3638 (g_lower 0.00140, best it 8) covers [1.3478, 1.4072]; step ψ=1.4232 (g_lower 0.000967, best it 4) covers [1.4072, 1.4810]; step ψ=1.497 (g_lower 0.00144, best it 8) covers [1.4810, 1.5347]; step ψ=1.5507 (g_lower 0.00108, best it 4) covers [1.5347, 1.5709] ⇒ **link-0 ψ ∈ [0, π/2] certified (100%).** By the reduction lemma, link 0 alone suffices: no other link and no permutation needs covering.
**ψ-march DONE (12:01 PT):** the logged covers join end to end from the already-certified [0, 0.0946] (slice-dual transport + ψ=0.06 cover) through to hi=1.57092 > π/2; every certified step has g_lower>0 (the 0.1875 ADMM fail was bypassed by the 0.2075 retry, which joins [0.1915, 0.2381] with no gap). So **h ≤ 0.68 on all of SU(2)^4 at the centre twist**, hence Δ ≤ 4 artanh 0.68 = 3.317 (rigorous*, s≤2 float model, centre twist only, no arb). The tail is still not controlled at S ≤ 4, so this still does not feed a rigorous L2/Δ for the untruncated kernel. `psi_march2.sh` finished; see results/k3/c68/psi_march.log (local, gitignored).
Proved, U(1)-true: the reduction to a 1-parameter family ψ (§8.2) and the interpolation lemma (its rigorous grid needs about 10^2–10^3 ψ points).
Numeric: link permutations are not symmetries (§8.1). S(ψ) decreases from 0.6767 to 0.600. θ-transport with S fixed holds at sampled offsets ≤ 0.04 (§8.3).

**Proved (elementary lemmas):** A1 moment/SOS certificate ⇒ h ≤ c on a whole family of configurations (one SDP, no grid); gauge lemma
(one slice link can be fixed at φ = 0). B1 perturbation lemma for L1; B2 end-absorption bound for the exact positive-kernel model.
**Rigorous numbers (arb), `results/tail_nogo.json`:** ‖m‖_∞ = f(e)^4 = 431.46, ‖m‖_∞/λ0 = 164.5 (λ0 numeric). Norm-based
pointwise kernel error from the end K's: relative ≈ 95 (S=3), 7.3 (S=4), 0.33 (S=5), 0.0089 (S=6); internal-K error over 6 K's:
2.46 (S=3), 0.158 (S=4), 6.1e-3 (S=5), 1.4e-4 (S=6) [relative bounds use numeric λ0, min|u0|², min B̃]. **So a norm-based
rigorous tail closes only at S ≥ 6 (S = 5 marginal for static centres, tolerance 0.62); S ≤ 4 cannot be certified this way.**
Bottleneck: multiplication by m amplifies by up to 431 while the comparison scale is s0·min|u0|² ≈ 0.011 s0.
**Numeric (not rigorous):** single-link and two-link moment relaxations are exact at all tested points (gaps ≤ 1e-8);
sup h with any one or any two links free (others on the slice at the argmax) = slice max 0.676653 (all 4 / all 6 choices);
sup over the whole family {links 2,3 on slice, any phases; links 0,1 free} = 0.67646 (SCS 1e-5), i.e. the slice max.
min|u0|² over two-free-link families = 0.01126 = the slice minimum (so the small-u0 region sits at the slice too).
**Rigorous* (s≤2 float model), new:** family certificates at the centre twist, c = 0.80: h ≤ 0.80 for all x with the slice pair
ANY two links on the slice (all 6 pairs certified) (any phases) and the other two links arbitrary; also c = 0.9178 for {2,3}. **Failed / not achieved:** global SC (no link on the slice) — the full SOS needs a 38 416-dim Gram matrix (U(1)² blocks up to 7620,
Σn_b² = 2.1e8), and even "one link on slice, three free" (blocks ≤ 630, 2.4M svec, 7.7M nnz) exceeded 1 GiB during assembly.
No analytic cover of the small-u0 region found. No rigorous tail at S ≤ 4.

## 0. Summary
| item | status |
|---|---|
| A1 Gram/moment reformulation of "h ≤ c on a set" (lemma) | proved (elementary) |
| A2 single-link moment relaxation is exact (9 test points, gap ≤ 8e-10) | numeric |
| A3 two-link moment relaxation is exact (3 test points, gap ≤ 1e-8) | numeric |
| A4 sup h over "two links on the slice, two links free" = slice max (all 6 pairs; families with one fixed + one circle link) | numeric (SCS) |
| A5 family certificates (one SDP each, no grid): h ≤ 0.80 whenever any 2 links are on the slice, centre twist (all 6 pairs); h ≤ 0.9178 for {2,3} | rigorous* (s≤2 float model) |
| A6 global SC (no link on slice) | NOT achieved; reduced to a concrete 13 720-dim (or 1-param 2744-dim) SDP, beyond box limits |
| A7 analytic cover of the small-u0 region | NOT achieved; numerically min|u0|² is itself attained on the slice (§2.3) |
| B1 perturbation lemma for L1 + end-absorption form | proved |
| B2 norm-based rigorous tail | rigorous constants computed (arb); **closes only at S ≥ 6 (S = 5 marginal)**; S ≤ 4 impossible with norm bounds |

## 1. Lemmas (proved)
**A1 (moment/SOS certificate).** Let F ⊆ links be "free", the others fixed or restricted to the slice circle, and let Φ_F(x) be the
feature vector (φ(q_a) ∈ C^14 for free links, ψ(φ_a) = (e^{ijφ_a})_{|j|≤2} ∈ C^5 for circle links, with φ(q(φ)) = Aψ(φ)), so that
cD(x) − N(x) = Φ_F* G_c Φ_F, G_c = c·c0c0* − Σ σ_k c_k c_k* − tail·I/n, |Φ_F|² ≡ n.
If L is Hermitian with ⟨L, X⟩ = 0 for every X in the moment span V_F = span{Φ_F Φ_F*} and G_c + L ≽ μ I, then
cD − N ≥ nμ on the whole family, so h ≤ c there (when μ ≥ 0).  Proof: Φ*LΦ = ⟨L, ΦΦ*⟩ = 0.
V_F is the tensor product of per-link spans: free link → complex span of the compressions Y_{t,a,b} (t ≤ 4, 55-dim; verified
residual 1.4e-14 against φφ*), circle link → Toeplitz 5×5 (9-dim).  If ≥ 1 link lies on the slice, the diagonal U(1)
z ↦ e^{iασ3} z e^{iασ3} fixes it, so G_c commutes with Q = Σ_free(q_L+q_R) and Z, L may be taken block diagonal (blocks ≤ 560 real).
Rigorous use: take L from the SCS dual, project it onto V_F^⊥ in float, bound the projection residual ‖P_V L‖_F, and bound
λ_min(G_c+L) blockwise with a Weyl allowance 10·n_b·ε·‖C‖.  Status of the resulting statements: same "rigorous*" as the
2026-12-01 slice certificates (exact given the float spectral data of the s≤2 operator).
**Gauge.** U(1)_L×U(1)_R shifts every slice phase by the same amount, so fixing one slice link at φ = 0 loses nothing:
one SDP covers all x with links s1, s2 on the slice (any phases) and the other two links anywhere in SU(2).

**B1 (perturbation of L1).** If (ũ0, s0, Q) satisfies L1 for B and ±(B′−B) ≼ E (E ≽ 0), then (ũ0, s0, Q+E) satisfies L1 for B′, so
Δ(B′) ≤ 4 artanh sup_x (h(x) + Φ_x*EΦ_x/(s0|ũ0(x)|²)).  Kernel form: if |B′/B − 1| ≤ ε_T pointwise then Δ(B′) ≤ Δ(B) + 2 log((1+ε_T)/(1−ε_T)).
**B2 (end absorption, exact positive model).** With Y = m(Km)^6 ≽ 0 and ‖m^{1/2}Km^{1/2}‖ = λ0:
|B(x,y) − B^P(x,y)| ≤ (‖m‖_∞ λ0^6 τ_S)^{1/2}(B(x,x)^{1/2}+B(y,y)^{1/2}), τ_S = ‖P_S^⊥K_x‖² (independent of x), where B^P truncates only the two end K's;
each internal K contributes relative operator error ≤ ‖m‖_∞ w^{c(S+1)}/λ0.

## 2. Goal A results
### 2.1 Exactness of the moment relaxation (NUMERIC)
- Single link free, others fixed (xhat + 8 random configurations), c = 0.9178: relaxation min = true min (multistart BFGS) to ≤ 8e-10
  (`elim1_pilot.py`, `results/elim1_pilot_c0.9178.json`).
- Two links free (196-dim, unreduced SCS): xhat, rand0, rand1: gaps 2.8e-9, 8e-9, 1e-8 (`elim2_pilot.py`, `results/elim2_pilot_c0.9178.out`;
  run was cut by the 20-min cap after 3 points, 190–350 s each without symmetry reduction).
### 2.2 Strong-form SC on sub-families (NUMERIC, `step12.py`, `results/logs/step12.out`)
With the remaining links at the centre-twist slice argmax x̂: sup h over one free link = 0.6766526 for each of the 4 links;
over two free links = 0.6766526 for all 6 pairs (one pair hit max_iters at 0.676646). Equal to the slice max 0.676651 (+ tail term).
Whole family {links 2,3 on slice, any phases; links 0,1 free}: SCS sup = 0.67646 at eps 1e-5 (`fam_speed.py`).
### 2.3 Small-u0 region (NUMERIC)
min|u0|²/s0 over the two-free-link families = 0.02876–0.02880 (adjacent pairs) and 0.011264 (pairs {0,2},{1,3}), the latter equal to
the slice minimum 0.01126. So the region where u0 is small is the slice itself, which is already certified (slice + tube r ≥ 0.0265).
No analytic bound "h small where u0 small" was found; the data say the opposite region (slice) carries both the max of h and the min of u0.
### 2.4 Family certificates (RIGOROUS*, s≤2 float model; `fam_cert.py`, `reverify.py`, `results/famcert_*.json`)
Statement: for the centre twist (π/2, π/2), **h(x) ≤ c for every x ∈ SU(2)^4 with links s1, s2 on the off-diagonal slice (arbitrary phases)
and the other two links arbitrary.** One SDP per (pair, c): features 14·14·5 = 980, blocks [5,30,105,210,280,...] (real ≤ 560), 4653 moment columns.
Verification: L = SCS dual projected onto V_F^⊥ (projection residual ‖P_V L‖_F ≤ 8e-18), λ_min(G_c+L) per block with Weyl allowance;
g_lower = n(λ_min − err − resid) > 0.

| twist | slice pair | free | c | SDP min g | λ_min(G_c+L) | eig err | g_lower | certified |
|---|---|---|---|---|---|---|---|---|
| centre | {2,3} | {0,1} | 0.80 | 0.013367 | 4.74e-6 | 5e-14 | 0.00465 | yes |
| centre | {2,3} | {0,1} | 0.9178 | 0.014259 | 8.28e-6 | 1e-13 | 0.00811 | yes |
| centre | {0,1} | {2,3} | 0.80 | 0.013295 | 4.79e-6 | ~5e-14 | 0.00469 | yes |
| centre | {0,3} | {1,2} | 0.80 | 0.012715 | 3.88e-6 | ~5e-14 | 0.00380 | yes |
| centre | {1,3} | {0,2} | 0.80 | 0.012748 | 4.74e-6 | 6e-14 | 0.00465 | yes |
| centre | {1,2} | {0,3} | 0.80 | 0.011505 | 8.06e-6 | 5e-14 | 0.00790 | yes (warm-started 3rd run; 2 cold runs had failed verification) |
| centre | {0,2} | {1,3} | 0.80 | 0.011460 | 7.49e-6 | 6e-14 | 0.00734 | yes (warm-started 2nd run) |

### 2.5 What blocks the global SC, quantified
- All four links free: Gram matrix 38 416, U(1)² blocks up to 7620, Σn_b² = 2.07e8 — far beyond 1 GiB.
- One link on the slice, three free (gauge fixes the slice link, so ONE SDP would cover all x with that link on the slice): 13 blocks
  [1,9,45,144,327,531,630,…], 2.44M svec rows, 22 851 invariant moment columns, ≈ 7.7M nnz. Assembly exceeded the 1 GiB cap
  (`step3_try.py`). Estimated SCS cost ≈ 2 s/iteration (cones dominate), 1–3k iterations → 1–2 CPU-h, i.e. 4–6 chained 20-min runs
  with streamed assembly (int32, no stored columns) and Kern in a separate process. Feasible next step, not run.
- General position (no link on the slice): gauge sets link 4 = real rotation R(r), r ∈ [0, π/2], no residual U(1): either a
  1-parameter family of 2744-dim unreduced SDPs (needs grid bridging; the Lipschitz bridge in §2.4-style is ~10⁴–10⁵ cells, infeasible),
  or a joint SDP with link 4 on the r-circle (13 720 features, no blocks) — workstation scale (tens of GB), not box scale.
- Lipschitz bridging over a slice phase was estimated infeasible (r ≈ 2e-5 at c = 0.69, ~1e5 cells); the circle-moment trick
  (Fejér–Riesz/Toeplitz) removes the grid entirely and is what made §2.4 possible.

## 3. Goal B results
- B1, B2 proved (§1).
- `tail_nogo.py` (arb, `results/tail_nogo.json`): f(e) = 4.5576, ‖m‖_∞ = 431.46; τ_S = ‖P_S^⊥K_x‖²:
  3.2e-1 (S=2), 5.5e-3 (S=3), 3.3e-5 (S=4), 6.7e-8 (S=5), 4.9e-11 (S=6).
  Relative kernel error bounds (end K's; using numeric λ0 = 2.6236, min|u0|²/s0 = 0.01126, min B̃ ≈ 0.25, H = 0.74):
  95 (S=3), 7.3 (S=4), 0.33 (S=5), 0.0089 (S=6). Internal K's (6 of them): 2.46, 0.158, 6.1e-3, 1.4e-4.
- Conclusion: with norm/positivity bounds the tail is **rigorously controllable only at S ≥ 6** (S=5 marginal: 0.33+ < 0.62 at static
  centres, not with cells). S=5 is 68.6M states, S=6 3.8e8 — not computable here. The amplification ‖m‖_∞/λ0 = 164 is the bottleneck;
  beating it needs pointwise (local) control of m near the configurations where u0 is small, i.e. again a global polynomial inequality —
  the same moment-SDP machinery as Goal A, applied to the "end-tail ratio". Not attempted.
- Memory-efficient s≤3/s≤4 enclosures were not run: they would not change the conclusion, since no rigorous S ≤ 4 → ∞ bridge exists.
- Also not done: rigorous upper bound on the exact λ0 (needs Collatz–Wielandt, a global sup).

## 4. Best rigorous Δ bound on the box
Unchanged from 2026-12-01: no unconditional bound. Conditional on SC + the s≤2 model: Δ ≤ 6.166 on [π/2 ± 0.255]².
New: SC is now certified (rigorous*, s≤2) on the 5-dim families "two given links on the slice" at the centre (§2.4), which does not by itself
change the box bound.

## 5. Lean candidates
1. Lemma A1 (moment/SOS certificate ⇒ pointwise bound) and the gauge lemma — abstract, Mathlib-free.
2. Lemma B1 and B2 (positive-operator/CS inequalities).
3. Verification of a family certificate given the float matrices: blockwise LDLᵀ of G_c + L (≤ 280×280 complex) plus the linear
   relation checks ⟨L, X_M⟩ = 0 — finite rational arithmetic, but large (4653 relations); a smaller candidate is the single-link case.
4. `tail_nogo` constants (f(e), τ_S) — finite sums with geometric tails.

## 6. Resources
All jobs on the box: ≤ 1 GiB AS, 1 thread, nice 19, `python3 -P`, ≤ 20 CPU-min each (prlimit). Peak RSS 645 MiB. Each family certificate
uses ≈ 14–16 CPU-min (SCS indirect, 780 s wall limit, then verification). MemAvailable ranged from 69% down to 19% (the low point was during
other agents' Lean builds); no job was paused (pause threshold 15%). Up to 3 concurrent jobs; the last runs were one at a time.
About 3.5 CPU-h in total. Box solvers: SCS 3.3.2 and Clarabel 0.11.1 installed via uv into /workspace/p2opp_pylib (outside the repo, not in the venv).

## 7. k=3 family certificate (one link on the slice, three free) — in progress
Statement sought (U(1)-true method, SU(2)-specific numbers): h(x) ≤ c for all x with link 0 on the off-diagonal slice circle
(any phase; gauge lemma fixes φ=0) and links 1,2,3 arbitrary in SU(2); centre twist; s≤2 float model; c = 0.9178.
- Size: 3 free links → 14^3 = 2744 features; diagonal-U(1) charge blocks [1,9,45,144,327,531,630,531,327,144,45,9,1];
  22851 Hermitian moment columns (k3.py build, 15 s, 432 MiB).
- SCS (CPU_INDIRECT, any lookback, normalize on/off, int32/int64) cannot allocate its work within 1 GiB AS: a probe with a trivial A
  shows SCS's m-dependent overhead alone is ~730 MiB at m = 2.44e6 real-embedded PSD rows. Recorded as a resource failure.
- Replacement: k3admm.py, ADMM on the moment problem in complex block form (Σ nb² = 1.22e6 entries). Key fact found: the moment
  columns are mutually orthogonal (Gram diagonal up to 2.5e-12 relative), so P_V is a diagonal rescaling. S = -ρU is PSD by
  construction; certificate L = P_⊥(S - G_c). Rigorous* verify: λ_min(G_c+L) - eig_err - ||P_V L||_F, with
  ||P_V L|| ≤ ||V*L|| / sqrt(λ_min(Gram)) (Gershgorin). RSS ≈ 440-470 MiB, ≈0.6 CPU-s/iteration, over-relaxation α=1.6,
  relative residual balancing for ρ.
- Progress log: results/k3/c9178/admm_log.jsonl; checkpoint admm_ckpt.npz (Y, U, ρ, it); chain via k3_chain.sh.
- RAM note: at ~22:58 PT the box MemAvailable fell to 8.8% (an outside host process, ~3.4 GB RSS, not ours); run_capped.sh SIGSTOPped
  the job and resumed it automatically when RAM recovered (~23:01 PT, 65%).

### 7.1 Outcome (23:51 PT, ADMM it 4650, checkpoint results/k3/c9178/admm_ckpt.npz — not committed, 39 MB)
**Certified (rigorous*, s≤2 float model; method U(1)-true, numbers SU(2)-specific):** h(x) ≤ 0.9178 for every x with link 0 on the
off-diagonal slice circle (any phase, gauge lemma) and links 1,2,3 arbitrary in SU(2), at the centre twist θ = (π/2, π/2), tail included
(3.14e-5). verify_admm.json: λ_min(G_c+L) = 1.6335e-6 (worst block is Q=0, size 630; other blocks 3.5e-6 to 6.2e-6), eig_err = 1.8e-14,
λ_min(Gram) ≥ 0.046656 (Gershgorin), ||P_V L||_F ≤ 1.0e-15, **g_lower = n(λ_min − eig_err − resid) = 0.00448 > 0**.
For comparison, the 2-links-on-slice certificate at the same c had g_lower = 0.00811. With one slice link fixed, this certificate covers
the 2-slice families with link 0 on the slice ({0,1},{0,2},{0,3}) as special cases. Whether other choices of slice link follow
by a ring symmetry at this twist is NOT checked here; otherwise they need their own S0 run.
- Float λ_min estimate trajectory: -1.6e-5 (it 350), -2.8e-6 (1100), -6.5e-7 (1950), +2.7e-7 (2600), +1.63e-6 (4650). ρ stayed
  fixed at 4.0e-4 (balanced). The primal moment value (an upper bound for the optimum, not exactly feasible) was 5.39e-6, so the
  relaxation optimum lies in [1.63e-6, about 5.4e-6]; more ADMM iterations would raise the margin.
- "rigorous*" caveat, as for §2.4: G_c is computed in floating point from the s≤2 kernel (Kern, cut 1e-7) and λ_min comes from LAPACK
  with a 10·n·eps·|ev|max allowance. Interval/arb re-evaluation of G_c and of the eigenvalue bound (e.g. via an LDLᵀ of G_c+L−μI
  in exact/ball arithmetic) has not been done.
- Resources: ADMM runs 245 + ≈1100×3 CPU-s (each ≤ 1100 CPU-s, under the 20-min cap); RSS 430–470 MiB; verify took 2 CPU-s at 328 MiB.
  Box MemAvailable dipped to 8.8% at ~22:58 PT and to below 15% again before 23:49 PT (outside host process); run_capped paused and
  resumed the job each time.

### 7.2 What it would take to extend (not started)
- **Other twists:** one k=3 run per twist centre and per slice-link choice S0 ∈ {0,1,2,3}, unless a ring symmetry identifies them (unchecked). Per centre: G (needs Kern,
  ~the earlier cost), build or vbuild (~10 s), ADMM ~4–5k iterations ≈ 45–50 CPU-min (3 chained capped runs; warm start from a
  neighbouring centre should cut that), verify 2 s. For the 153 centres that is ~120 CPU-h cold, which is feasible but long on this box. Covering
  the box between centres also needs a Lipschitz/perturbation margin in θ (Lemma B1-type bound against g_lower ≈ 0.0045).
- **No link on the slice:** the 4-free-link SOS (38416 features, Σn_b² ≈ 2.07e8) is out of reach at 1 GiB. Alternatives: (i) a joint
  SDP with one link on a 1-parameter family of circles (13,720 features) or (ii) a family of unreduced 2744-dimensional k=3 SDPs over
  a 1-parameter cover of the fourth link's conjugacy class with a perturbation margin. Either is workstation-scale. ADMM memory scales
  with Σn_b², so (i) needs ~8× the current RSS.

## 8. YB-32 continuation (3 Dec 2026)
### 8.1 Symmetry check: are the four slice-link choices equivalent? (`sym_check.py`, `sym_check2.py`; NUMERIC)
Tested on 30–40 random configurations at the centre twist: every permutation of the 4 links, combined with (a) per-link inversion masks,
(b) all 8 sign patterns on (q1,q2,q3), (c) collective q -> u q v with u, v in {1, i, j, k, (1+i)/√2, (1+j)/√2, (1+k)/√2}.
**Result: no non-identity permutation is a symmetry** (all found symmetries, 104 of them, have the identity permutation; tolerance 1e-8,
non-symmetries fail at O(1) relative error). Found collective symmetries: q -> u q v with u, v in the U(1) generated by i (the collective
U(1)², U(1)-true), the elements (u,v) ∈ {j,k}², global inversion, and the sign pattern τ: (q0,q1,q2,q3) -> (q0,-q1,q2,-q3) (complex
conjugation of the SU(2) matrix), plus products. Explanation: M = (Tw B2 B1 B0 + B0 B1 B2 Tw)/2 is an ordered product around the ring with
the twist on the (0,3) edge, so link relabelling is not an invariance (the L3 swap (θ0,θ1) -> (θ1,θ0) needs inversion + conjugation and
moves the twist; at the centre θ0 = θ1 it maps the problem to itself but fixes the link labels).
**Consequence (U(1)-true as a method statement):** the k=3 certificate with S0=0 covers "link 0 on the slice" only. The choices S0=1,2,3
need their own runs. These are queued (`k3_queue_S0.sh`, warm-started from the S0=0 checkpoint; shared Vm/Gm/lin since the moment
structure does not depend on S0).
**Results so far (rigorous*, s≤2 float model, c = 0.9178, centre twist):** S0=0: g_lower = 0.00448 (it 4650). **S0=1: CERTIFIED, g_lower =
0.00125** (λ_min = 4.55e-7, eig_err 1.7e-14, resid 1.2e-15; it 6190, i.e. 1540 warm-started iterations ≈ 1 chained run). **S0=2: CERTIFIED, g_lower = 0.00139** (λ_min 5.07e-7, it 6290). **S0=3: CERTIFIED, g_lower = 0.00553** (λ_min 2.01e-06, it 6220).
**=> All four slice-link choices certified: h ≤ 0.9178 for every configuration with AT LEAST ONE link on the slice, centre twist
(rigorous*, s≤2 float model; min g_lower = 0.00125).**

### 8.2 No-link-on-slice: reduction and quantified picture
**Reduction lemma (proved; U(1)-true).** Write q = z1 + z2 j (z1 = q0 + i q1, z2 = q2 + i q3). The collective symmetry q -> e^{iα} q e^{iβ}
(on every link, verified numerically above and part of the gauge lemma) maps (z1, z2) -> (e^{i(α+β)} z1, e^{i(α−β)} z2). Choosing α, β kills both
phases of link 0, so every configuration is equivalent to one with **link 0 = q(ψ) = (sin ψ, 0, cos ψ, 0)**, ψ = arcsin|z1| ∈ [0, π/2]
(geodesic distance of link 0 to the slice). Hence
  sup_{SU(2)^4} h = sup_{ψ ∈ [0,π/2]} S(ψ),   S(ψ) := sup over links 1,2,3 in SU(2) of h(q(ψ), ·),
and ψ = 0 is exactly the k=3 slice family (certified, §7). No choice of "which link is closest" is needed: link 0 alone suffices.
The stabiliser of q(ψ) in the collective group contains conjugation by j and τ (both fix (sin ψ, 0, cos ψ, 0)), a Z2 × Z2. This gives a real
(τ) Z2-graded (conj by j acts on PW features as a signed permutation) block structure for the fixed-ψ SDP, with blocks of about 1372. There is no
U(1) charge splitting for ψ > 0.

**Numerics (local multistart optimisation; lower bounds on the sups; NUMERIC):**
| ψ-proxy r = sin ψ | 0 | 0.1 | 0.2 | 0.35 | 0.5 | 0.7 | 0.9 | 1.0 |
|---|---|---|---|---|---|---|---|---|
| S | 0.6767 | 0.6764 | 0.6757 | 0.6737 | 0.6703 | 0.6622 | 0.6433 | 0.5995 |
(`opt_r.py S`, `results/opt_S_*.json`). At every argmax, link 2 sits on the slice (r_2 ≤ 1e-4).
T(δ) := sup h with ALL links at r_i ≥ δ: 0.6759 (δ=0.1), 0.6705 (0.3), 0.6569 (0.5), 0.6229 (0.7). The maximisers sit on the constraint
boundary r_i = δ, which is consistent with SC (`opt_r.py T`).
Lipschitz in link 0 (`lip_h.py`, `lip_g.py`): Λ_h := sup|∇_{link0} h| ≈ 0.471 (attained near the minimal-D region, h ≈ 0.23,
D = |u0|² ≈ 0.022); sup|∂h/∂ψ| ≈ 0.431. D ranges over [0.022, 13.5] in samples; |∇_{link0} g_c| ≤ ≈ 3.7 (where D ≈ 13.5).

**Interpolation lemma (proved; elementary; U(1)-true).** Let x' differ from x in ONE link by geodesic distance ε (S³ metric). In the
s≤2 model, u_k(x) = ⟨K^{1/2}Φ(x), V_k⟩ with orthonormal V_k, and K^{1/2}Φ factorises over links. So
‖K^{1/2}(Φ(x')−Φ(x))‖ ≤ δ := ε · L_φ · ‖k^{1/2}φ‖³, with L_φ = sup‖k^{1/2}∂_vφ‖ = 2.2684 (per link, constant by equivariance, `lphi.py`) and
‖k^{1/2}φ‖² = 4.1114 per link, so δ = 18.91 ε. Hence √D(x') ≥ √D(x) − δ, and √N(x') ≤ √N(x) + √σ1 δ (√N is a weighted seminorm of K^{1/2}Φ with
weights ≤ σ1 = (λ1/λ0)^7 = 0.3153; the constant tail term only helps). So if a certificate gives c_k D(x) − N(x) ≥ β at x, then N(x') ≤ c_t D(x')
whenever F(D) = √c_t(√D − δ) − √(c_k D − β) − √σ1 δ ≥ 0 for all D ≥ β/c_k. (N ≥ 0 forces D ≥ β/c_k, so no separate D_min is needed.)
**Quantified obstruction (`interp_lemma.py`, `results/interp_lemma.json`).** With c_t = 0.9178:
| c_k (fixed-ψ certificate) | β | δ_max | ε_max | ψ-grid points on [0, π/2] |
|---|---|---|---|---|
| 0.9178 | 0.0045 | 8.9e-5 | 4.7e-6 | 166,438 |
| 0.85 | 0.0045 | 0.0125 | 6.6e-4 | 1,193 |
| 0.80 | 0.0045 | 0.0169 | 9.0e-4 | 878 |
| 0.75 | 0.0045 | 0.0209 | 1.1e-3 | 713 |
| 0.70 | 0.01 | 0.0367 | 1.9e-3 | 406 |
Even with a certified D ≥ 1 at the grid points this only falls to 183–343 points. The worst case is always the small-D end (D ≈ β/c_k),
where a relative change δ/√D is large.
Cost per fixed-ψ SDP (ψ > 0): one 2744-dim problem with no U(1) splitting. With the Z2×Z2 stabiliser it becomes two real blocks of ≈1372;
eigh timing on this box is 0.43 s per real 1372 block, against 2.8 s for real 2744 and 2.2 s for complex 1372. So ≈1.4 s per ADMM
iteration including the moment projection. The projection is P1⊗P1⊗P1, a kron of the per-link 55-dim projector, so the moment span
never needs to be stored. That gives ≈2 CPU-h per ψ cold (≈5000 iterations), and less warm-started. **So the rigorous ψ-grid route costs about
10³ CPU-h: out of reach on this box, but not in principle.**
The numerical Lipschitz constant Λ_h ≈ 0.47 would allow spacing 2(0.9178 − c_k)/Λ_h ≈ 0.50 (for c_k = 0.80), i.e. **5 ψ-points**. The
factor ~150 between the rigorous δ/ε = 18.9 (Cauchy–Schwarz against the full ‖K^{1/2}ΔΦ‖) and the true sensitivity is the real obstruction.
What would close it: a **certified Lipschitz/derivative bound in ψ**, e.g. per grid point an SOS certificate of |∂_ψ(c_k D − N)| ≤ Λ_g D + γ,
which is the same 2744-dim size since ∂_ψφ(q(ψ)) is again a fixed vector. Add a second-order remainder from the degree-4 trig-polynomial
structure of g in ψ (Bernstein), plus a certified D lower bound near small-D points. Status: not done.
Status summary for the no-link-on-slice case: **not certified**. The reduction to a 1-parameter family is proved, the per-point
certificates are feasible at 1 GiB, and the obstruction is the rigorous interpolation constant, quantified above.

### 8.3 θ-perturbation: what one centre certificate buys (math; U(1)-true lemmas, SU(2)-specific numbers)
**Δ-level transport (L2, κ-lemma, L ≤ 3.3028; exact untruncated model).** A static centre with sup_{SU(2)^4} h ≤ c has Δ ≤ 4 artanh(c), and L2 adds
4κ = 4·7·L·|Δθ|_1. So the L1-radius is ρ(c) = (6.30 − 4 artanh c)/(28 L). A square grid of spacing ρ covers [π/2 ± 0.255]² with ⌈0.51/ρ⌉² centres
(about half of that with the swap symmetry L3):
| c at centre | 4 artanh c | ρ (L1) | centres (full) | with swap |
|---|---|---|---|---|
| 0.9178 | 6.30 | 0 | ∞ | ∞ |
| 0.85 | 5.025 | 0.0138 | 1369 | ≈703 |
| 0.80 | 4.394 | 0.0206 | 625 | ≈325 |
| 0.75 | 3.892 | 0.0260 | 400 | ≈210 |
| 0.70 | 3.469 | 0.0306 | 289 | ≈153 |
**Caveat (decisive):** L2 transports Δ, so it needs sup h over ALL of SU(2)^4 at the centre. The k=3 family certificate bounds h only on the
"one link on the slice" family. So until the no-link-on-slice case (§8.2) is closed, the family certificate does not feed L2. At c = 0.9178 it
gives zero budget anyway, so the useful question is the smallest c at which the k=3 family closes.
**c = 0.80, S0 = 0, centre: CERTIFIED (rigorous*), g_lower = 0.00480** (λ_min 1.75e-6, eig_err 1.6e-14, resid 6.4e-16; it 6330, ≈1 warm run from
c9178). **Neighbouring twist θ = (π/2+0.02, π/2), S0=0, c=0.80: CERTIFIED, g_lower = 0.00538** (λ_min 1.96e-6, it 7940). Warm-started from the centre c=0.80
dual: the centre dual was ALREADY a float-positive certificate at the neighbour from the first check (λ_min estimate 1.76e-6 at +20 iterations).
So empirically the h-level transport is far better than the crude bound above (5e-5). Run cost ≈ 1 capped run (≈18 CPU-min, mostly not needed).
**c = 0.70, S0=0, centre: CERTIFIED, g_lower = 0.00468** (λ_min 1.70e-6, it 7960). Since sup h on the slice is 0.6767,
the k=3 relaxation is nearly tight here. **c = 0.68, S0=0, centre: CERTIFIED, g_lower = 0.00485** (λ_min 1.77e-6, it 9660). Since sup_slice h = 0.6767,
this is within 0.0033 of the true family sup: the k=3 relaxation is essentially exact. S0 = 1,2,3 at c = 0.68 running; then S0 = 1,2,3 at the smallest closing c would be needed for 'any link'.
**h-level transport (direct perturbation of the family certificate in θ) is hopeless at this margin.** Positivity of kernels gives
‖T_θ' − T_θ‖ ≤ (e^{L|Δθ|_1} − 1)λ0. The Perron vector then moves by ‖ΔV0‖ ≲ ‖ΔT‖/(λ0 − λ1) ≈ L|Δθ|_1/0.152 ≈ 21.7|Δθ|_1. Through the
interpolation inequality of §8.2 (δ_eff = ‖K^{1/2}Φ‖·‖ΔV0‖ = 16.9‖ΔV0‖ ≤ δ_max ≈ 0.017 for c_k = 0.80), that gives |Δθ|_1 ≲ 5e-5, i.e. ~10^8 centres.
**So one centre certifies a θ-ball only through L2, i.e. only once a full-SU(2)^4 bound exists there.**

### 8.4 First certified piece OFF the slice: ψ-transport of the slice duals (`psi_transport.py`, `psi_lip.py`, `psi_cover.py`)
**Lemma (S-fixed transport; elementary; U(1)-true).** Fix link S0 at q(ψ) and let the other three links be free. For ANY L ⊥ V_full := span_C{Y_a⊗Y_b⊗Y_c}
(this contains every Φ_FΦ_F^*), g_c = Φ_F^*(G_c(ψ) + L)Φ_F. Take S, the PSD dual of the ψ=0 (slice) family SDP, and L(ψ) := P_⊥(S − G_c(ψ)). Then
G_c(ψ) + L(ψ) = S + P_V(G_c(ψ) − S) =: F(ψ). The ψ=0 L is block-diagonal in the U(1) charge, so it is orthogonal to the charged moments, and V_full is the
right span. P_V = Π1⊗Π1⊗Π1 is applied to dense 2744² matrices (≈8 s per ψ, RSS ≈ 615 MiB).
**ψ-Lipschitz (rigorous*).** G_c(ψ) is a matrix trig polynomial of degree ≤ 4 in ψ (checked: the Fourier coefficients for |m| = 5..8 are ≤ 2e-16).
So ‖F(ψ) − F(ψ')‖ ≤ |ψ − ψ'|·Λ_F with Λ_F = 2Σ_{m=1..4} m‖P_V G_m‖_op = 4.16e-4 (all four S0, c = 0.68). Each sample ψ_k therefore certifies
|ψ − ψ_k| ≤ (λ_min(F(ψ_k)) − eig_err − resid)/Λ_F.
**Pointwise values (c = 0.68):** with the ψ=0 dual, λ_min(F(ψ)) stays ≈ unchanged up to ψ = 0.03–0.04 for every S0. For S0=0: 1.766e-6 (ψ=0, which reproduces
the SDP verify exactly), 1.762e-6 (0.024), 1.08e-6 (0.04), −9.3e-8 (0.05), −6.8e-6 (0.1). For S0=1,2 it is ≈5.5e-7 out to 0.04. The adaptive rigorous covers are in §8.4a.

### 8.4a Adaptive rigorous* ψ-covers (c = 0.68, centre twist; `psi_cover.py`, results/k3/*c68/psi_cover.json)
| slice link S0 | certified ψ-interval (link S0 at geodesic distance ψ from the slice) | samples | min sampled λ_min |
|---|---|---|---|
| 0 | [0, 0.0365] | 6 | ≈1.08e-6 near the end |
| 1 | [0, 0.0471] | 20 | ≈5.5e-7 |
| 2 | [0, 0.0484] | 20 | ≈5.7e-7 |
| 3 | [0, 0.0401] | 7 | ≈1.5e-6 |
**Certified (rigorous*, s≤2 float model; method U(1)-true):** h ≤ 0.68 for every configuration in which SOME link lies within geodesic distance 0.0365
of the off-diagonal slice (per link: 0.0365 / 0.0471 / 0.0484 / 0.0401). This is a full-dimensional tube in SU(2)^4: the first certified region off the
slice. Each cover stops where the transported ψ=0 dual degrades, not where h approaches c (S(ψ) ≈ 0.676 there, and the margin c − S is unchanged).

### 8.4b Fixed-ψ full-space duals and the ψ-march (link 0, c = 0.68; `psi_admm.py`, `psi_cover2.py`, `psi_march.sh`)
By the reduction lemma (§8.2, U(1)-true), sup_{SU(2)^4} h = sup_{ψ∈[0,π/2]} S(ψ) with link 0 at q(ψ). So covering link-0 ψ ∈ [0, π/2] gives the full bound.
`psi_admm.py` runs a 2744-dim complex64 ADMM for the fixed-ψ family SDP, warm-started from the previous dual: about 29 CPU-s per iteration, RSS ≈ 570–700 MiB, with C built
in a subprocess and scipy eigh evr. The float64 check afterwards computes λ_min(S + P_V(G(ψ) − S)) with the same Weyl/residual allowance as §8.4.
- ψ = 0.06: **certified**, λ_min 1.674e-6, resid 1e-10, g_lower 0.00459 (35 iterations, 1020 CPU-s). Already-good warm duals barely move under ADMM (rp ≈ 0.03–0.06 throughout).
- `psi_cover2.py` does a bidirectional transport cover from a full-space dual. Since the full dual is not U(1)-block-diagonal, it uses the same F(ψ) and Λ_F = 4.16e-4.
  From ψ=0.06 it covers **[0.0365, 0.0946]** (10 samples, 106 CPU-s, RSS 703 MiB). That joins the slice cover, so link 0 is certified on [0, 0.0946].
- `psi_march.sh` steps ψ_k = hi − 0.004 → psi_admm (450 CPU-s budget, warm) → psi_cover2 down to hi and then up, and stops on any failure.
  At ≈0.035–0.05 gained per step and ≈10 CPU-min per step, [0.0946, π/2] needs about 30–45 steps, ≈ 5–8 CPU-h. Disk: one 120 MB dual npz per step is kept.
  Caveat: S(ψ) drops to 0.600 at ψ = π/2, so the margin grows; but the transport radius depends on the dual's λ_min, not on c − S. Rigorous* = float64 eigensolver
  plus a Weyl bound, s≤2 truncated model (not the exact kernel), not arb.
- March log (c = 0.68). Early steps took ≈11.4 min wall / ≈9.5 CPU-min and gained ≈0.021, with g_lower ≈0.0043 and λ_min ≈1.56e-6:
  ψ=0.0906 → cover [0.0946, 0.1160] (12 it); ψ=0.112 → cover [0.1160, 0.1371] (12 it).
  ψ=0.1331 → cover [0.1371, 0.1657] (11 it, ≈15.4 min wall / 514 CPU-s ADMM+check), gain 0.0286, but g_lower dropped to 0.00175 and λ_min to 6.39e-7.
  ψ=0.1617 → cover [0.1657, 0.1915] (15 it, 471 CPU-s ADMM+check + 78 CPU-s cover; wall stretched by a 16:38–17:55 PT MemAvailable pause), gain 0.0258, g_lower recovered to 0.00399 and λ_min to 1.45e-6.
  Remaining 1.379 to π/2. Step ψ=0.1875 from hi=0.1915 (warm ψ=0.1617 npz, 16 it, 480 CPU-s) FAILED at 20:54 PT: λ_min −3.02e-7, g_lower −0.00083, not certified. The march stopped; coverage stays [0, 0.1915]. The miss is tiny (successful steps had λ_min 6.4e-7 to 1.7e-6). No automatic rerun.
  A ≈2× speed-up is available but NOT applied: place ψ_k ≈ hi + 0.016 so the bidirectional cover reaches back down to hi (the down-reach was 0.0235 at ψ=0.06).

### 8.4c Diagnosis of the ψ=0.1875 failure and the v2 march (3 Dec 21:20 PT)
- The fail was not a memory pause (no PAUSE; min MemAvailable 20.7%). Its 3 h wall time was a box suspension (sampler gap 18:04–20:52 PT with ≈90 CPU-s used); the run spent only 450 CPU-s.
- Root cause: **raw ADMM iterates are not monotone in the certificate.** The warm ψ=0.1617 dual already certified ψ=0.1875 (its cover reached 0.1915), and 16 iterations made it worse (λ_min −3.0e-7).
  At ψ=0.2075 the float32 estimate of λ_min(S + P_V(C − S)) every 4 iterations read: warm −1.21e-6; then +6.1e-7, **+1.90e-6**, −1.03e-6, +1.39e-6, −2.67e-6, +1.39e-6, −5.84e-6 (it 4..28).
  The sign oscillates (fixed ρ, α = 1.6) while the primal objective sits at μ ≈ 3.78e-6, so the SDP optimum is about 2× the certified λ_min.
- Fix: `psi_admm2.py` keeps and certifies the best iterate. At ψ=0.2075 (warm 0.1617, 31 it, 900 CPU-s budget, RSS ≤ 620 MiB) the best was it 8: float64 λ_min 1.8965e-6, resid 1e-10, **g_lower 0.00520**.
  `psi_cover2` from it covers **[0.1915, 0.2381]** (8 samples, radius ≈ 0.0046, 79 CPU-s): a gain of 0.0466 per step, about 2× v1.
- ETA for v2 at ≈0.045 per step: about 30 steps to π/2, ≈ 15 min wall each (600 CPU-s ADMM budget + check + ≈80 s cover), ≈ 8 h. Possible further gains: smaller budget (the best iterate came early), or averaging U / adapting ρ to damp the oscillation.
- v2 step ψ=0.2541 (warm 0.2075, 21 it; est: warm −1.7e-7, best +1.42e-6 at it 4): float64 λ_min 1.4231e-6, g_lower 0.00390; cover [0.2381, 0.2817], gain 0.0436, 18.3 min wall.
- v2 step ψ=0.2977 (warm 0.2541, 20 it; best +1.43e-6 at it 12): float64 λ_min 1.4259e-6, g_lower 0.00391; cover [0.2817, 0.3273], gain 0.0457 (wall 21:34–23:58 PT, including a ~2 h box pause 21:41–23:50).
- v2 step ψ=0.3433 (warm 0.2977, 18 it; best +1.28e-6 at it 4): float64 λ_min 1.2848e-6, g_lower 0.00353; cover [0.3273, 0.3572], gain 0.0299, reached_low true (wall 23:58–06:02 PT, including a ~3 h box pause 03:03–06:00). All 8 cover samples have λ_min ≥ 9.75e-7.
- v2 step ψ=0.3732 (warm 0.3433, 12 it; best +1.19e-6 at it 12): float64 λ_min 1.1930e-6, g_lower 0.00327; cover [0.3572, 0.4092], gain 0.0520, reached_low true (wall 06:02–07:58 PT, including a ~1 h 42 m box pause after a brief RAM pause at 06:13). All cover samples have λ_min ≥ 6.14e-7.
- v2 step ψ=0.4252 (warm 0.3732, 14 it; est: warm −1.04e-6, best +1.76e-6 at it 4): float64 λ_min 1.7583e-6, g_lower 0.00482; cover [0.4092, 0.4615], gain 0.0523, reached_low true (wall 07:58–08:54 PT). All cover samples have λ_min ≥ 1.56e-6.
- v2 step ψ=0.4775 (warm 0.4252, 12 it; best +1.60e-6 at it 8): float64 λ_min 1.5951e-6, g_lower 0.00438; cover [0.4615, 0.5106], gain 0.0491, reached_low true (wall 08:54–09:15 PT). All cover samples have λ_min ≥ 7.36e-7.
- v2 step ψ=0.5266 (warm 0.4775, 15 it; best +1.86e-6 at it 4): float64 λ_min 1.8556e-6, g_lower 0.00509; cover [0.5106, 0.5567], gain 0.0461, reached_low true (wall 09:15–12:05 PT, including a box pause). All cover samples have λ_min ≥ 1.52e-6.
- v2 step ψ=0.5727 (warm 0.5266, 20 it; best +1.97e-6 at it 4): float64 λ_min 1.9753e-6, g_lower 0.00542; cover [0.5567, 0.6046], gain 0.0479, reached_low true (wall 12:05–17:09 PT, including a box pause; ADMM process lstart 14:50 PT). All cover samples have λ_min ≥ 1.42e-6.
- v2 step ψ=0.6206 (warm 0.5727, 21 it; best +1.93e-6 at it 4): float64 λ_min 1.9315e-6, g_lower 0.00530; cover [0.6046, 0.6604], gain 0.0558, reached_low true (wall 17:09–17:22 PT). All cover samples have λ_min ≥ 1.00e-6.
- v2 step ψ=0.6764 (warm 0.6206, 20 it; best +1.63e-6 at it 8): float64 λ_min 1.6314e-6, g_lower 0.00448; cover [0.6604, 0.7029], gain 0.0424, reached_low true (wall 17:22–17:34 PT). All cover samples have λ_min ≥ 1.28e-6.
- v2 step ψ=0.7189 (warm 0.6764, 20 it; best +1.32e-6 at it 8): float64 λ_min 1.3164e-6, g_lower 0.00361; cover [0.7029, 0.7584], gain 0.0555, reached_low true (wall 17:34–17:47 PT). All cover samples have λ_min ≥ 6.22e-7.
- v2 step ψ=0.7744 (warm 0.7189, 21 it; best +9.33e-7 at it 12): float64 λ_min 9.324e-7, g_lower 0.00256; cover [0.7584, 0.8196], gain 0.0611, reached_low true (wall 17:47–18:02 PT). All cover samples have λ_min ≥ 6.05e-7.
- v2 step ψ=0.8356 (warm 0.7744, 21 it; best +1.05e-6 at it 4): float64 λ_min 1.0455e-6, g_lower 0.00287; cover [0.8196, 0.8998], gain 0.0802, reached_low true (wall 18:02–20:35 PT). All cover samples have λ_min ≥ 5.13e-7.
- v2 step ψ=0.9158 (warm 0.8356, 19 it; best +9.10e-7 at it 8): float64 λ_min 9.100e-7, g_lower 0.00250; cover [0.8998, 0.9592], gain 0.0594, reached_low true (wall 20:35–20:49 PT). All cover samples have λ_min ≥ 6.15e-7.
- v2 step ψ=0.9752 (warm 0.9158, 21 it; best +8.66e-7 at it 8): float64 λ_min 8.658e-7, g_lower 0.00238; cover [0.9592, 1.0214], gain 0.0622, reached_low true (wall 20:49–21:03 PT). All cover samples have λ_min ≥ 7.08e-7.
- v2 step ψ=1.0374 (warm 0.9752, 20 it; best +8.70e-7 at it 4): float64 λ_min 8.699e-7, g_lower 0.00239; cover [1.0214, 1.0982], gain 0.0769, reached_low true (wall 21:03–23:11 PT, including a ~1 h 54 m box pause 21:11–23:05). All cover samples have λ_min ≥ 3.89e-7.
- v2 step ψ=1.1142 (warm 1.0374, 21 it; best +8.79e-7 at it 4): float64 λ_min 8.785e-7, g_lower 0.00241; cover [1.0982, 1.1670], gain 0.0688, reached_low true (wall 23:11–00:02 PT, including a ~36 m box pause 23:15–23:51). All cover samples have λ_min ≥ 6.38e-7.
- v2 step ψ=1.183 (warm 1.1142, 21 it; best +8.76e-7 at it 8): float64 λ_min 8.763e-7, g_lower 0.00240; cover [1.1670, 1.2204], gain 0.0533, reached_low true (wall 00:02–04:50 PT, including a ~2 h 54 m box pause 00:02–02:56 PT). All cover samples have λ_min ≥ 4.03e-7.
- v2 step ψ=1.2364 (warm 1.183, 20 it; best +7.05e-7 at it 4): float64 λ_min 7.049e-7, g_lower 0.00193; cover [1.2204, 1.2936], gain 0.0732, reached_low true (wall 04:50–05:05 PT). All cover samples have λ_min ≥ 2.92e-7.
- v2 step ψ=1.3096 (warm 1.2364, 21 it; best +7.50e-7 at it 8): float64 λ_min 7.503e-7, g_lower 0.00206; cover [1.2936, 1.3478], gain 0.0543, reached_low true (wall 05:05–05:19 PT). All cover samples have λ_min ≥ 2.69e-7.
- v2 step ψ=1.3638 (warm 1.3096, 21 it; best +5.12e-7 at it 8): float64 λ_min 5.114e-7, g_lower 0.00140; cover [1.3478, 1.4072], gain 0.0594, reached_low true (wall 05:19–05:34 PT). All cover samples have λ_min ≥ 3.12e-7.
