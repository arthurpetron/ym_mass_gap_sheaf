# LADDER-INPUTS (2026-11-30): how far the width-ladder inputs for `hfine_Tmin_779_OPEN` can be pushed

Box-only math + numerics. Base `origin/main` 419a2ac2, branch `ladder-math-2026-11-30`.
No Lean in this commit. `docs/pdf_references` untouched. Scripts: `scripts/ladder_2026_11_30/`.

Labels: **PROVED** (paper proof here), **COMPUTED** (method + error stated), **HEURISTIC**, **OPEN**.
Every item is tagged **U(1)-true** (the matched U(1), q = w^3, Villain beta_V = 0.667, Coulomb side,
satisfies it, so it is not non-abelian evidence) or **U(1)-false**.

## 0. Target and conventions (as lifted on the real carrier, per the Prover update)

- `TS779 W a`: for all y in the vacuum complement, B(T^2 y, T^2 y) <= a B(y,y), i.e. lambda_1(W)^4 <= a, where
  lambda_1(W) is the top of spec(T_W) on the vacuum complement (normalised so lambda_0 = 1), and
  m_W := -log lambda_1(W). Needed: a = 1/5 (m >= 0.402) or, with E2 seed monotonicity, any a < 0.958 (m >= 0.0107).
- Geometry: spatial sites [0,W]^3, every site carries 3 outgoing spatial links, so baseLinks = 3(W+1)^3
  (3, 24, 81 at W = 0, 1, 2). Plaquettes need base coordinates < W. Heat-kernel weight
  f(U) = sum_s (s+1) w^{s(s+2)} chi_s(U), w = 779/1000 (heat time t = -ln w = 0.24974 in the unit-S^3 metric,
  Laplacian eigenvalue s(s+2) on chi_s, Ric(S^3) = 2).
- Ladder (Lean lift): base `TS779 2 eta0`; doubling `TS779 2^k a -> TS779 2^(k+1) (a + delta_k)` for k >= 1;
  monotonicity for 2 <= W <= W'; widths 0 and 1 are separate inputs. Budget eta0 + sum delta_k <= 1/5 (or < 0.958).

## 1. Verdict table

| # | item | verdict | numbers | U(1) |
|---|---|---|---|---|
| L0 | Fringe links (the 3(W+1)^2 links leaving [0,W]^3 from coordinate W outward) are gauge-trivial: no closed loop uses them, so the gauge-invariant carrier at width W is the one of the internal graph (cube graph at W = 1: 12 edges; 3x3x3 grid at W = 2: 54 edges) | **PROVED** (§2.1) | 24 = 12 internal + 12 fringe; 81 = 54 + 27 | true (plumbing) |
| L1 | **W = 0 is trivial**: on the 3-link star (a tree) every closed spatial loop has holonomy identically 1, every intrinsic expression is a constant, the vacuum complement is {0}, so `TS779 0 a` holds for every a >= 0 (a = 0 included) | **PROVED** (§2.2), needs one repo-side identification (B depends only on the evaluated function / backtracking reduction of loop words) | eta(0) = 0 | true |
| L2 | Width monotonicity as a *structural* (group-blind) theorem | **FALSE** (exact counterexample, §3.2) | Z2 LGT, 4D, free bc, isotropic: m(1x1x1) = 3.1741 < m(1x1x2) = 3.3570 < m(1x2x2) = 3.5455 at beta = 1.0; violation from beta ~ 0.7 (deconfined side) | — (Z2 instance of the same axioms) |
| L2' | Width monotonicity for SU(2) cubes, W >= 2, at w = 0.779 | **OPEN**; HEURISTIC support only | Z2 is monotone in 4D for beta <= 0.65 and in 2+1D at every beta tested; SU(2) MC m_var(W=2..6) = 2.52, 2.46, 2.49, 2.39, 2.44 (upper bounds on m, flat within errors) | U(1)-true as a statement (U(1) m_W decreases monotonically, MC 2.66 -> 1.52) |
| L2'' | **Replace monotonicity by asymmetric binary gluing** (all W, no monotonicity): Glue(delta) => F(W,W,W) <= F(1,1,1) + 6 sum_k delta(2^k) | **PROVED** (§3.3), group-blind, Lean-ready shape; needs anisotropic boxes in the carrier | factor 6 = 2 per direction | true (implication) |
| L3 | Base eta0 at **W = 2**, certified | **OPEN** (not certifiable with known tools on the box: 54 links, naive spin-network tail needs w^C <= 1e-25 / ||M||_inf with ||M||_inf = f(1)^36 ~ 6e23) | HEURISTIC eta0(2) ~ e^{-4m}, m ~ 2.5 +- 0.3 => eta0 ~ 1e-5 .. 1.5e-4 (MC gives only m <= 2.5-2.8, so even this is an extrapolation, not a measurement) | U(1)-true (U(1) also has eta0(2) ~ 1e-4) |
| L3' | Base at **W = 1** with a factor < 0.958 (certified) | **CERTIFIED** (§4.2): eta(1) <= 337/100000 (lambda_1/lambda_0 <= 0.2409), 322-state spin-network matrix (C = 46) + explicit tail; independent exact checker passes | float: eta ~ 2.8e-6; MC m_var = 3.26 +- 0.06 | U(1)-true |
| L3'' | Trace criterion: eta(W) <= tr(T_W^4)/lambda_0^4 - 1, and eta(W)^m <= tr(T_W^{4m})/lambda_0^{4m} - 1 | **PROVED** (§4.1); useful only for fixed small W (the trace counts all multi-particle states, ~exp(c W^3 e^{-4m}) - 1) | — | true |
| L4 | Doubling loss delta_k: exact fibred-product gluing formula and covariance split; delta_k is controlled by (i) boundary-pinned decay of each half (sup over interface trajectories) and (ii) the decay rate of the interface process | **PROVED** (formula, §5.1); the bounds (i), (ii) are **OPEN** | Z2 illustrations §5.3 | the requirement "sum delta_k converges, uniformly in transverse size" is **U(1)-false** (photon: m_W ~ c/W gives sum delta_k = 1 - eta0) |
| L4' | Telescoping: with exact losses sum_k delta_k = eta_inf - eta0, so the budget with exact losses *is* the conclusion; all content is in a local *bound* on delta_k, and only the tail k -> infinity matters (factor-space budget is lenient while m > 1) | **PROVED** (trivial, §5.2) | Z2 2+1D at criticality: factors 5.5e-5, 3.4e-4, 3.5e-3 at W = 1, 2, 4 | true |
| L5 | Curvature retention, **link metric**: no uniform (configuration-independent) lower bound on the interacting per-link curvature exists; inf (Ric + Hess V) <= 2 + 6 h_pi = **-58.67** | **PROVED** (§6), exact series | h_pi = Hess(-log f)(pi) = **-10.1119** (vs h_0 = +1.6687, Ric = 2) | true (U(1) has Ric = 0, so it fails even more) |
| L5' | Curvature retention, **orbit metric** | **HEURISTIC negative** (uniform version); a typical-set version is OPEN | horizontal circulating direction: -44.8 per unit |v|^2 at a (reducible) witness; at irreducible witnesses one anti-aligned plaquette gives -10.1*16/4 = -40.4 + O(1) | the free curvature 1 - w^2 = 0.393 is U(1)-false; the obstruction is U(1)-true |

**Budget, in one line.** With a heuristic eta0(2) ~ 1e-4, the allowed total loss is sum_{k>=1} delta_k <= 0.958 - eta0 ~ 0.958
(or <= 0.2 for 1/5). Numerically this is enormous (the gap may fall from ~2.5 to 0.0107). Logically it is the whole problem:
by L4', a bound on the tail of sum delta_k that holds uniformly in the transverse size is equivalent in strength to a
volume-uniform 4D mass gap, and the photon shows it must use a non-abelian input. Monotonicity (c) is not provable by
any group-blind argument (L2), but it can be dropped entirely at the cost of anisotropic boxes and a factor 6 (L2'').
W = 0 is free (L1). W = 1 is now certified: eta(1) <= 337/100000 (L3', §4.2). W = 2 is not certifiable by the
same method (L3), so a base at W = 2 stays heuristic unless the ladder is re-based at W = 1 via L2''.

## 2. Widths 0 and 1: what the carrier really is

### 2.1 Fringe links are gauge-trivial (PROVED, U(1)-true)
A link from a site x with x_i = W to x + e_i has its far endpoint outside [0,W]^3; that endpoint carries no other link of
the carrier and lies on no plaquette (plaquettes need base coordinates < W, so all four corners are in [0,W]^3).
A closed walk that uses such a link must return along it immediately (the far endpoint has degree 1), so its holonomy
contains U_l U_l^{-1} and equals the holonomy of the shortened walk. Hence every intrinsic expression is a function of
the internal links only, and the fringe links enter only through their own heat-kernel factor, which integrates to 1.
So the width-W carrier is the gauge-invariant carrier of the internal graph: no links at W = 0, the cube graph
(8 vertices, 12 edges, every vertex trivalent) at W = 1, the 3x3x3 grid (27 vertices, 54 edges) at W = 2.

### 2.2 W = 0 is trivial (PROVED, U(1)-true)
At W = 0 the three links form a star (a tree) and there are no plaquettes.
- *Backtracking lemma.* Every closed walk of positive length in a tree contains an immediate backtrack l l^{-1}.
  Proof: let v be a vertex of the walk at maximal tree distance from the base point; v != base (positive length, tree).
  The walk enters v from a neighbour u and leaves to a neighbour u'. Every neighbour of v except its parent p is farther
  from the base, so u = u' = p and the two steps traverse the same edge in opposite directions. Constructive (finite
  maximum over a list), induction on length gives: the holonomy of every closed walk in a tree is 1 *as a group element*
  (only U U^{-1} = 1 is used; no Haar integral is needed for this step).
- Hence every character chi_s(hol) equals s + 1 identically, every intrinsic expression (polynomial in such
  characters at finitely many time offsets) is a constant c(x), and x - c(x) U is the zero function.
- If B is the OS form E[Theta x . y] of the evaluated functions with B(U,U) = 1, then B(x,x) = |c|^2 and B(U,x) = c,
  so the vacuum complement {B(U,x) = 0} consists of B-null vectors only, i.e. it is {0} in the completion, and
  `TS779 0 a` holds for every a >= 0 (both sides are 0).
- **Repo-side input needed** (this is exactly the "Haar backtracking identity" the Prover flagged): the repo's B must be
  shown to depend on an intrinsic expression only through the function it evaluates to, or at least to satisfy
  B(x - (s+1)U, x - (s+1)U) = 0 for a backtracking loop word x. If loop words are evaluated by literal group
  multiplication of link variables, the backtracking lemma gives this pointwise; if B is defined by a symbolic
  spin/character formula, one needs the lemma int D^j(U) D^j(U^{-1}) dU-type cancellation for a backtrack, i.e.
  D^j(U) D^j(U)^{-1} = I, which is again pointwise (no orthogonality relation needed).

### 2.3 W = 1 (the cube graph)
Not trivial: 12 internal links, 5 independent loops, 6 face plaquettes. A certified factor < 0.958 is feasible (§4.2)
but was not built this round.

## 3. Width monotonicity (c)

### 3.1 What a proof would need
lambda_1(W) <= lambda_1(W') for W <= W'. The natural restriction argument (take y supported on the sub-box, use it as a
trial vector in the larger carrier) fails: the marginal of the W'-slab on the sub-box slab is mu_W reweighted by a
boundary density rho(zeta) depending on the whole interface trajectory zeta (all times), which is not a bounded
perturbation (log rho is extensive in time), so the Rayleigh quotients of the two carriers are not comparable
uniformly in time. Griffiths/GKS-type monotonicity is unavailable for SU(2) (Ginibre fails), and no RP argument
compares different free-bc boxes. So a proof must use group-specific input.

### 3.2 Exact counterexample to group-blind monotonicity (COMPUTED, exact diagonalisation)
`z2_ladder.py`: Z2 lattice gauge theory (isotropic Wilson action; for Z2 every positive class function is of this form,
so this is the heat-kernel family), same free-bc geometry (internal links only), transfer T = D^{1/2} K D^{1/2} on the
gauge-invariant space (maximal-tree gauge, cotree coordinates; a tree-link flip acts by flipping its fundamental cut).
Checked against a brute-force link-basis computation with explicit gauge projector (2+1D boxes 1x1, 2x1) and against an
independent face-flux computation on the 4D cube (1x1x1); agreement to 1e-15. Eigenvalues by ARPACK (tol 1e-12).

4D (3 spatial dimensions), m = -log(lambda_1/lambda_0):

| beta | 1x1x1 | 1x1x2 | 1x2x2 | 1x1x3 | 1x1x4 |
|---|---|---|---|---|---|
| 0.35 (confined) | 4.2489 | 4.1900 | 4.1263 | 4.1650 | 4.1534 |
| 0.4407 (transition) | 3.2163 | 3.0769 | 2.9132 | 3.0120 | 2.9807 |
| 0.50 | 2.6584 | 2.4513 | 2.1913 | 2.3475 | 2.2942 |
| 0.60 | 2.0301 | 1.7728 | 1.5029 | | |
| 0.65 | 1.9011 | 1.7044 | 1.6031 | | |
| 0.70 | 1.8990 | 1.8080 | **1.8720** | 1.7920 | 1.7885 |
| 0.80 | 2.1788 | **2.2751** | **2.4773** | | |
| 1.00 | 3.1741 | **3.3570** | **3.5455** | **3.3802** | **3.3838** |
| 1.50 | 5.6776 | **5.7594** | **5.8348** | | |

Bold = the gap *increases* when the box grows, i.e. TwoStep(W') a does **not** imply TwoStep(W) a. Z2 satisfies every
structural property used on the shadow/real carrier (compact group, positive class-function weight, RP, transfer
positivity, locality), so **no group-blind argument can prove width monotonicity**. Mechanism (HEURISTIC): on the
deconfined side the lowest excitation is a localised defect on low-coordination boundary links; small boxes have
relatively more, and better connected, such links, so the defect band is wider and the gap smaller. In 4D the gap decreases monotonically for
beta <= 0.65 (confined side and just past the transition). In 2+1D (squares 1x1..4x4, strips up to 1x16 and 2x8) it
decreases monotonically at every beta tested, on both sides of the transition (beta_c = 0.7613).

Relevance to SU(2) at w = 0.779: it is confining with no transition, so the Z2 evidence weakly suggests monotone
cubes, but nothing more. The MC data (DIRECT-779 T2) are variational upper bounds on m and are flat within errors for
W = 2..6. **Status for SU(2) cubes: OPEN.** U(1): monotone decrease is expected and seen (so monotonicity itself is
U(1)-true and carries no non-abelian content; it is a pure plumbing hypothesis).

### 3.3 Dropping monotonicity: asymmetric binary gluing (PROVED, group-blind)
Index carriers by boxes (a,b,c) (side lengths in links, sites [0,a]x[0,b]x[0,c]); let F(a,b,c) be any number with
`TwoStep(a,b,c) F(a,b,c)`. Hypothesis Glue(delta): for boxes B, B' with equal extents except in direction i,
TwoStep(B) x and TwoStep(B') x' imply TwoStep(B glued_i B') (max(x,x') + delta(min(ext_i B, ext_i B'))).

*Lemma (1D).* If g(n + n') <= max(g(n), g(n')) + delta(min(n, n')) for all n, n' >= 1, then
g(n) <= g(1) + 2 sum_{k>=0} delta(2^k) for all n >= 1.
Proof: by doubling, g(2^k) <= g(1) + sum_{j<k} delta(2^j). Write n = 2^{k_1} + ... + 2^{k_r} (k_1 > ... > k_r) and glue
N_1 = 2^{k_1}, N_i = N_{i-1} + 2^{k_i}; the smaller piece is 2^{k_i}, so
g(N_i) <= max(g(N_{i-1}), g(2^{k_i})) + delta(2^{k_i}) <= g(1) + sum_{j<k_1} delta(2^j) + sum_{l=2}^{i} delta(2^{k_l}),
and the last two sums are each <= sum_k delta(2^k). (No monotonicity of delta or of g is used.) Constructive: binary
recursion on Nat.

*Corollary (3D).* Applying the lemma in direction 1 (uniformly in the other two extents), then 2, then 3:
F(W,W,W) <= F(1,1,1) + 6 sum_{k>=0} delta(2^k) for every W >= 1.

So the ladder needs only (a') a base at W = 1 (the cube; certifiable, §4.2) and (b') a gluing loss delta that is
uniform in the transverse extents and summable over dyadic scales, with F(1,1,1) + 6 sum delta <= 0.958.
Monotonicity disappears. The cost: the carrier must be indexed by anisotropic boxes (baseLinks for (a,b,c)), which the
real carrier does not have yet. The doubling hypothesis of the current ladder is the special case of three gluings.
U(1): the implication is group-blind; Glue(delta) with summable delta is U(1)-false (§5).

## 4. Base factor (a)

### 4.1 Trace criterion (PROVED, U(1)-true)
T_W is positive and trace class on the gauge-invariant space (T ~ S = K^{1/2} M K^{1/2}, K diagonal in the spin-network
basis with summable weights w^{sum_e s_e(s_e+2)}, M bounded). With eigenvalues lambda_0 > lambda_1 >= lambda_2 >= ... >= 0:
lambda_1^n <= sum_{i>=1} lambda_i^n = tr T^n - lambda_0^n, so
  eta(W) = (lambda_1/lambda_0)^4 <= tr(T^4)/lambda_0^4 - 1, and more generally eta(W)^m <= tr(T^{4m})/lambda_0^{4m} - 1.
tr T^n is the partition function of the box x (periodic time n); lambda_0 needs a variational lower bound. This is a
legitimate base certificate for a *fixed small* W, but it can never be width-uniform: the trace counts all
multi-particle states, ~ exp(c W^3 e^{-4m}) - 1. For the heuristic SU(2) numbers at W = 2 it would be tiny
(36 plaquettes, e^{-4m} ~ 1e-4), but computing tr T^4 / lambda_0^4 at W = 2 to the needed accuracy is itself a
4D finite-lattice free-energy difference (MC-able by thermodynamic integration, not certifiable).

### 4.2 Certified W = 1 (cube graph): **TS779 1 (337/100000)** (CERTIFIED, computer-assisted; U(1)-true)
Code: `scripts/w1cert/` (su2.py, cube.py, build_matrix.py, certify.py, check_certificate.py). Certificate:
`scripts/w1cert/certificate_C46_t6.json` (every constant an exact rational string) + `certificate_C46_t6_data.npz`
(M~, Er, network list, c-values, trial vector). Result: **lambda_1/lambda_0 <= 0.240919, eta(1) = (lambda_1/lambda_0)^4
<= 337/100000 = 0.00337** (margin: 284x below 0.958, 59x below 1/5; certified gap m(1) >= -ln 0.2409 = 1.42).

**Basis.** On the cube every vertex is trivalent, so the gauge-invariant orthonormal basis of L^2(SU(2)^12, Haar)^G is the
admissible doubled-spin labellings s_e (parity + triangle at each vertex; unique intertwiner), normalised spin networks.
K sigma = w^{c(sigma)} sigma, c = sum_e s_e(s_e+2). Counts: c <= 12: 7, 24: 32, 36: 158, 46: 322, 55: 758; the next
value above 46 is C' = 48.

**Matrix elements.** <sigma| prod_p chi_{X_p}(U_p) |tau> computed by explicit per-edge Haar projection with exact
Clebsch-Gordan coefficients (Racah formula in Fractions, stored as sign*sqrt(rational)), factorised per vertex and
contracted over the intermediate spins (this is the 6j recoupling, done as an explicit CG/epsilon tensor network so no
6j sign convention is assumed). Validated: orthonormality 2e-15, <1|prod chi_X|1> = (X+1)^-4 exactly, pointwise identity
chi_X psi_tau = sum_sigma <sigma|chi_X|tau> psi_sigma at random U to 1e-14. The plaquette weight is truncated per face at
t0 = 6: M_<= = prod_p f_<=6(U_p). Floating error of every entry is bounded a priori (Higham gamma_n on the value and an
absolute-value network); ||M~ - P_L M_<= P_L|| <= eps_M = 1.27e-9 (Frobenius of the entrywise bounds).

**Inequality chain** (S = K^{1/2} M K^{1/2}, same nonzero spectrum as T = M^{1/2} K M^{1/2}; A = P_L S_<= P_L, L = {c<=46}):
1. lambda_0(A) >= 1.4263211689 (exact Rayleigh quotient with eps_M correction); lambda_0(A) <= 1.4263832954 and
   lambda_1(A) <= 0.0581991780 (PSD certificates of mu K^{-1} - M~ - eps_M I + tau u u^T, u = deflation vector).
2. High-spin block: ||P_H S_<= P_H|| <= d = w^48 f_<=6(1)^6 = 0.05574, off-diagonal ||B|| <= beta = sqrt(lambda_0(A) d)
   = 0.2820; with theta = 199/200, lambda_1(S_<=) <= max(lambda_1(A) + theta beta, d + beta/theta) = 0.339140
   (and the top eigenvalue provably stays in the L block).
3. Face truncation: sup|f - f_<=6| <= eps_6 = sum_{t>6}(t+1)^2 w^{t(t+2)} ~ 9.6e-6, f >= fmin = 0.0087364 (f(pi) =
   0.0087555), rho = eps_6/fmin ~ 1.1e-3; (1-rho)^6 S <= S_<= <= (1+rho)^6 S.
4. lambda_1(S)/lambda_0(S) <= [0.339140/(1-rho)^6] / [1.42632/(1+rho)^6] <= 0.240919; eta = ratio^4 <= 337/100000.
The tail is no longer dominant: the ratio is 0.339/1.426, of which lambda_1(A) contributes 0.058 and the block tail
(theta beta + ...) 0.28. (The C = 24 run gives eta ~ 1.3e4, because there w^26 f(1)^6 = 13.6; this is expected.)
Projections with the same tail bound: C = 36 -> eta ~ 0.28; C = 55 -> ~9e-5; C = 64 -> ~5e-6.

**Independent checker** `check_certificate.py` (shares no code with the builder/certifier): re-enumerates the networks
and C', re-checks eps_M, the Rayleigh bound in exact Fractions, each PSD claim **exactly** (dyadic Cholesky factor R
scaled by 2^60 as integers, exact remainder E = G - R R^T - sI, Gershgorin max_i sum_j |E_ij| < s), the character tail,
fmin on a separate 3e6-point theta grid with a Lipschitz allowance, and every step of the final chain: **ALL PASS**
(`check_C46_t6.log`). The only trusted floating input is the matrix M~ with its entrywise bound Er (from build_matrix.py);
a Lean-side check would recompute these entries or trust them as data. Everything downstream is integer/rational and
`decide`-friendly (322x322 dyadic matrices, rational constants).

**Sanity checks.** Float spectrum of A by cutoff (convergent; lambda_1(A) increases with C by interlacing):
C = 24: 1.40842 / 0.05222 (ratio 0.03708); C = 36: 1.42573 / 0.05772 (0.04048); C = 46: 1.42632 / 0.05820 (0.04080),
i.e. true m(1) ~ 3.20, true eta(1) ~ 2.8e-6. Monte Carlo (mc_width.py, su2 W=1 Lt=16, 16000 sweeps, seed 7701,
`mc_W1_seed7701.txt`): GEVP lam_var = 0.0383 +- 0.0024 (a Rayleigh lower bound for lambda_1/lambda_0 up to noise),
m_var = 3.26 +- 0.06, consistent with 0.0408 and with the certified bound 0.2409. <Re tr U_p/2> = 0.516.

**Assumptions (stated, not proved here).** (G1) the repo's B for the width-1 slab is the OS form
B(F,G) = <F psi0, (T/lambda0)^n G psi0>_{L^2(Haar)}, T = M^{1/2} K M^{1/2}, K the per-link heat kernel with eigenvalue
w^{s(s+2)} on spin s/2, M = prod over the 6 spatial plaquettes of f(U_p), f = sum_t (t+1) w^{t(t+2)} chi_t, w = 779/1000,
and TS779 1 eta means (lambda_1/lambda_0)^4 <= eta for the gauge-invariant sector; (G2) the intrinsic-expression carrier
is dense in L^2(internal links)^G (so its spectral data are those of the spin-network basis); (L0, PROVED) fringe links
decouple; (F) the a priori floating-error bounds in build_matrix.py are correct (they are standard Higham bounds,
but not machine-checked). **U(1)-true** (the method uses no non-abelian feature; U(1) at W = 1 is gapped too).

### 4.3 W = 2 (OPEN; not certifiable by this method)
54 internal links, 27 vertices of degree 3-6 (non-unique intertwiners), 36 plaquettes: ||M||_inf = f(1)^36 ~ 6e23, so the
same block tail would need w^C ~ 1e-25, C ~ 230, i.e. astronomically many networks. A W = 2 certificate needs a local
(not sup-norm) tail argument, which is a research step. HEURISTIC: eta0(2) ~ e^{-4m}, m ~ 2.5, so eta0 ~ 1e-4; but the
MC series (DIRECT-779 T2) resolved only the tau_0 = 0 ratio, i.e. m(2) <= 2.5-2.8; the needed *lower* bound on m(2)
is not even heuristically measured. Recommendation: re-base the ladder at W = 1 (via §3.3 or a doubling 1 -> 2 step)
rather than at W = 2.

## 5. Doubling / gluing losses (b)

### 5.1 Exact gluing formula (PROVED, U(1)-true)
Let B = B_1 glued_i B_2 along the shared face Sigma (a plane of sites with its in-plane links). Every plaquette and every
link of B lies in B_1 or B_2, and those lying in both are exactly the in-plane links/plaquettes of Sigma. Hence the
infinite-time slab action splits as S_B = S_{B_1} + S_{B_2} - S_Sigma, where S_Sigma depends only on the interface
trajectory zeta (the Sigma-links at all times, including their kinetic factors). Consequently
- given zeta, the two halves are conditionally independent, with laws mu_{B_j}( . | zeta) (the separate boxes' own
  conditional laws given their face trajectory);
- the interface marginal is nu_B(zeta) proportional to nu_{B_1}(zeta) nu_{B_2}(zeta) / nu_Sigma(zeta)
  (product of the two face marginals divided by the face's own weight);
- for gauge-invariant F (time 0) and G (time t): Cov_B(F, G_t) = E_nu[Cov(F, G_t | zeta)] + Cov_nu(E[F|zeta], E[G_t|zeta]).
So m_B >= min(m^pin, m^Sigma) where m^pin is the temporal decay rate of each half pinned to an arbitrary interface
trajectory (sup over zeta; time-inhomogeneous) and m^Sigma is the decay rate of the interface process under nu_B.
delta (in gap units) is the deficit m_{B_j} - min(m^pin, m^Sigma).

What must hold for sum delta_k < infinity (uniformly in the transverse size L^2 of Sigma):
(i) boundary-pinned decay deficit summable in the glued extent 2^k: a strong-spatial-mixing (sup over interface
trajectories) statement. For gauge theories the sup is spoiled by gauge orbits unless one conditions on gauge-invariant
interface data; this is the R1 / DS-COB wall (parked, Theorem A was U(1)-true);
(ii) the interface process (a 2+1-dimensional object with nonlocal induced interactions) has decay rate not below the
bulk one up to summable errors; by the same splitting run backwards, m^Sigma >= m_B - o(1) is essentially the gap of B
itself. So (ii) is circular unless supplied by a multiscale recursion of Martinelli-Olivieri / Dobrushin-Shlosman type,
eps(2L) <= C eps(L)^2 with a finite-scale seed C eps(L_0) < 1.
**U(1)**: on the Coulomb side both (i) and (ii) fail (pinned boxes have photon gap ~ 1/W; the interface process carries
the photon), and m_W ~ c/W gives exact losses with sum_k delta_k = 1 - eta0 > 0.958 - eta0. So any proof of a summable
delta must use non-abelian input; the natural candidate is the 't Hooft vortex / electric-flux free energy through
Sigma decaying exponentially in the box size (centre-vortex route R2, no small parameter: f_odd/f_even = 0.996).

### 5.2 Telescoping (PROVED, trivial)
With exact losses delta_k := eta(2^{k+1}) - eta(2^k), sum_{k<K} delta_k = eta(2^K) - eta0. So the ladder budget is
equivalent to the conclusion; it has content only through an a-priori bound on delta_k from local data. Because the
budget is additive in factor space (eta = e^{-4m}), the early rungs are almost free while m > 1 (a gap drop from 2.5 to
1.0 costs only 0.018 of budget); all the difficulty sits in the tail, consistent with the Lean no-go W16 (no finite
check certifies M0).

### 5.3 Z2 illustrations of delta_k (COMPUTED, exact diagonalisation; group-blind, illustration only)
- 2+1D at criticality (beta_c = 0.7613), squares W = 1, 2, 4: m = 2.453, 2.000, 1.411 (gap ~ 1/W, losses not summable);
  factors 5.5e-5, 3.4e-4, 3.5e-3, so delta_0 = 2.8e-4, delta_1 = 3.2e-3: tiny in factor space although the gap halves.
- 2+1D strips 1xN at beta_c (quasi-1D, gapped): m = 2.453, 2.260, 2.098, 2.031, 2.013 at N = 1, 2, 4, 8, 16; gap losses
  0.193, 0.162, 0.067, 0.018, decaying roughly exponentially in N: summable, as expected when the glued direction is
  long compared with a finite correlation length.
- 4D beta = 0.5 (just deconfined) strip 1x1xN: 2.658, 2.451, 2.348, 2.294 (N = 1..4): losses 0.21, 0.10, 0.05.
- For SU(2) at w = 0.779, no delta_k can be measured on the box: MC gives only upper bounds on m (DIRECT-779 T2).

## 6. Curvature retention (4)

Setting: the free per-link curvature is the Bakry-Emery/Ollivier constant of the heat kernel on S^3 = SU(2):
Ric = 2 in the unit-S^3 metric, contraction e^{-2t} = w^2 per step, curvature 1 - w^2 = 0.393. Retention asks for a
lower bound on Ric + Hess V for the interacting slab, V = -sum_p log f(U_p), at least 3% (eta = 0.958) or 87%
(eta = 1/5) of the free value. `hk_hessian.py`, `hk_hessian_exact.py`.

- Exact series (rational, tail < 3e-23): h_pi := Hess(-log f) at theta = pi equals B/(3A) with
  A = sum (-1)^s (s+1)^2 w^{s(s+2)} = 0.0087555, B = sum (-1)^s (s+1)^2 s(s+2) w^{s(s+2)} = -0.26560, so
  **h_pi = -10.1119** (isotropic at pi). At theta = 0: h_0 = +1.6687 (heat-kernel Gaussian value 1/(2t) = 2.00).
  Profile: Hess(-log f) turns negative at theta = pi/2 (tangential), radial at ~2.4.
- **Link metric, PROVED**: at the configuration U_e = -1, all other links 1, every one of the 6 plaquettes through e
  has holonomy -1, a critical point of log f (so the second-fundamental-form term of U -> U_p vanishes), and a unit
  tangent v on e moves each U_p isometrically. Ric + Hess V (v,v) = 2 + 6 h_pi = **-58.67**. Hence no uniform
  (configuration-independent) curvature lower bound exists for the interacting slab Langevin dynamics, and by the
  von Renesse-Sturm equivalence no uniform W_1-contraction rate. The 3% retention target fails by a factor ~30 in the
  worst case. This is the same order as the published Bakry-Emery ranges: SU(2) needs |beta| < 1/(16(d-1)) (Shen-Zhu-Zhu)
  or 1/(8d) (2610.00341), against beta = beta_W/4 = 0.56 here (factor 18-27).
- **Orbit metric, HEURISTIC**: the witness above is a reducible connection (singular orbit), where O'Neill terms can be
  large. The horizontal (divergence-free) circulating direction on a plaquette p0 through e gives
  (2*4 + 21 h_pi + 15 h_0)/4 = -44.8 per unit |v|^2; at an irreducible witness with a single anti-aligned plaquette one
  gets -10.1*16/4 = -40.4 plus bounded positive terms (Ric, neighbours <= 1.8 each, O'Neill O(1)). So the uniform
  orbit-metric version is also expected to fail.
- **Typical set** (HEURISTIC): under the single-plaquette marginal f(theta) sin^2(theta), P(theta > pi/2) = 0.115,
  P(theta > 2.5) = 1.2e-3, P(theta > 2.8) = 1.0e-4, and E[negative part of the minimal eigenvalue] = -0.095 per
  plaquette, against +1.6 on the bulk of the distribution. So curvature is positive *on average*; a viable curvature
  route must be non-uniform (curvature on a high-probability set plus a Peierls/defect estimate for anti-aligned
  plaquettes, weight ratio f(pi)/f(1) = 1.92e-3). That defect estimate is a polymer-type bound (the route that needed
  mu <= 3.2 against 14.98) and is OPEN.
- U(1): Ric = 0, so the free curvature is U(1)-false (good), but the obstruction (Hessian of -log f at anti-aligned
  plaquettes) is U(1)-true.

## 7. What this changes for the Lean ladder

1. Discharge W = 0 now: paper proof §2.2; the only repo input is the backtracking evaluation lemma.
2. Do not try to prove width monotonicity in general: it is false group-blind (§3.2). Either keep it as a named OPEN
   SU(2)-specific Prop or replace it by the binary gluing lemma (§3.3), which needs an anisotropic-box carrier.
3. Re-base at W = 1: certified, TS779 1 (337/100000) (§4.2, computer-assisted under G1/G2); W = 2 is not certifiable with the current tools.
4. The doubling/gluing loss hypothesis is the whole non-abelian content; it should be stated with delta uniform in the
   transverse size and tagged U(1)-false; its only plausible source is a multiscale (DS/MO-type) recursion seeded by a
   vortex/flux free-energy estimate. No proof exists.
5. Curvature: drop uniform-curvature formulations; only a typical-set curvature + defect bound could work.

## 8. Resources and limits

- Every job: `prlimit --as=1073741824`, `OMP_NUM_THREADS=1`, `python -P` (numpy/scipy from `/workspace/lhenv`), one job at a time.
- Z2 exact diagonalisation: series 1 = 28.0 s user + 2.8 s sys (31.6 s wall), series 2 about 15 s; peak RSS 95 MiB.
  The 4D 1x1x5 box (2^21 states) hit the 1 GiB address-space cap inside ARPACK and was dropped (no retry with a larger cap).
- Hessian / exact series / spin-network count: < 2 s each, < 70 MiB.
- Total about 1.5 CPU-min (cap 2 CPU-h). Monitor: available RAM >= 2.5 GiB at every sample (8.6 GiB typical), load1 <= 1.3.
- No Lean, no Mac, no push, nothing sent; `docs/pdf_references` untouched.
- W = 1 certificate (round 2): matrix build C = 46, t0 = 6: 59.4 CPU-min user (75 min wall; one job, `--cpu=7000`),
  peak RSS 86 MiB; certify.py 20 s; check_certificate.py 46 s; C = 24 test < 15 s; MC check 271 s CPU, 36 MiB.
  Monitor (`scripts/w1cert/monitor_46_6.log`): available RAM >= 2.7 GiB at every sample (other tenants), load1 <= 2.9.
