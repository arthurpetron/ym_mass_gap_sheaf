# PINNED-HALF (2026-11-30): pinned-half rates, adversarial boundary conditions, and what the gluing ladder really needs

Box-only math + numerics. Branch `pinned-half-2026-11-30` off `f0e44584` (ladder-math). No Lean build, nothing pushed,
`docs/pdf_references` untouched. Scripts and raw outputs: `scripts/pinned_half_2026_11_30/`.

Tags: **PROVED** (paper proof here), **CERTIFIED** (computer-assisted, rigorous error), **NUMERIC** (converged float
computation, no rigorous error), **CONJECTURE**, **FALSIFIED**. Each item is also tagged **U(1)-true** (the matched U(1):
q = w^3, Villain beta_V = 0.667 satisfies it as well, so it is not non-abelian evidence) or **U(1)-false**.
Conventions as in `audits/LADDER-INPUTS-2026-11-30.md`: w = 779/1000, f(U) = sum_s (s+1) w^{s(s+2)} chi_s(U),
per-link heat kernel w^{s(s+2)} on doubled spin s, T = M^{1/2} K M^{1/2}, m = -log(lambda_1/lambda_0), factor eta = e^{-4m}.

## 0. Summary

| # | item | tag | key numbers | U(1) |
|---|---|---|---|---|
| P1 | Precise definition of the pinned-half operator T_1(zeta), static and trajectory pinned rates (§1) | definition | — | — |
| P2 | Gauge covariance: T_1(g.zeta) = U_g T_1(zeta) U_g^{-1}; static spectra depend only on the gauge class [zeta] (for a 1-plaquette Sigma: one angle theta in [0,pi]; for a tree Sigma: nothing) | **PROVED** | — | true |
| P3 | Tree-Sigma trajectories = static zeta = 1 plus a deterministic Sigma-vertex rotation per step (unitary, cone-preserving) | **PROVED** | — | true |
| P4 | Sigma-vertex kinetic = heat kernel on the Sigma-vertex charge: perpendicular links act as w^{4 J_x(J_x+1)} on the coupled representation at x | **PROVED** | — | true (U(1): q^{Q_x^2}) |
| P5 | Reachability: the trajectory-sup pinned rate is <= the static *full-space* gap (all Sigma-charge sectors), not the singlet gap | **PROVED** (sketch §2.5) | — | true |
| P6 | Birkhoff/Hilbert-metric bound, uniform over **all** interface trajectories: tau(T_1(zeta)) = tau(K_W) | **PROVED** (cites Birkhoff–Hopf) | — | true |
| P7 | Half-square (2+1D, n = 1, L = 1): trajectory-uniform pinned rate >= 0.8831, eta_pin <= 1463/50000 = 0.02926 | **CERTIFIED** (exact rationals, Lean-ready) | R = f_{w^3}(0)/f_{w^3}(pi) <= 12051/5000 | true (U(1): rate >= 1.555) |
| P8 | Birkhoff route for larger halves | **FALSIFIED** as a route (volume-dependent): ungauged R1 = 520.5 per link, rate 0.0038 at 1 link, 7e-6 at 2, 3e-11 at 4 | — | true |
| N1 | 2+1D half-square: static pinned full gap 2.4715 (lowest = **J=1 boundary-adjoint**), singlet 3.0655; 1x1 box 3.7429; glued 2x1 box 3.6736 | **NUMERIC** (S-converged to 1e-8) | U(1): 2.3477 / box 3.0709 / glued 2.9867; Z2: 2.5513 / 3.2729 / 3.1843 | true (qualitative) |
| N2 | 2+1D n = 1 pinned strips, transverse L = 1,2,3: SU(2) full 2.4715, 2.2978, 2.2077; singlet 3.0655, 2.8649, 2.7568 (band-like decrease, saturating) | **NUMERIC** | U(1) 2.348, 2.159, 2.060, 2.008, 1.980, 1.963 (L=1..6); Z2 2.551 .. 2.090 (L=8) | true |
| N3 | Steering (zeta rotating by exp(i alpha sigma3) per step): SU(2) rate falls monotonically 2.4715 -> 2.1826 at alpha = pi | **NUMERIC** | U(1) 2.348 -> 2.139 (non-monotone: up to 2.593 at alpha = 0.26) | true |
| N4 | 3+1D half-cube (cube with one face pinned), static theta scan, SU(2) (S = 2): full gap 2.198 (theta=0) ... 1.691 (theta=pi); stabilizer-singlet gap 2.759 (0), 2.206, 2.179, 1.844, 1.718 (0.9 pi) and 2.463 at theta = pi exactly | **NUMERIC** (S = 2; S = 3 check §3.4: theta=0 2.1957, theta=pi 1.6926) | worst static bc = **centre twist** theta -> pi: inf_theta m = 1.69 vs cube m(1) = 3.20 | true (U(1): 2.026 -> 1.508, also worst at pi) |
| N5 | Z2 thick halves (n,1,1), n = 1..4: pinned rate saturates exponentially fast in n (confined beta = 0.35: 1.762, 1.702, 1.697, 1.697); transverse growth (1,2,2) lowers it to 1.359 | **NUMERIC** (exact diag.) | Sigma flux -1 *raises* the Z2 gap (1.914 vs 1.762) | Z2 illustration only |
| C1 | "Sigma-charged sectors are Casimir-suppressed, so the singlet gap governs" | **FALSIFIED** (N1, N4: charged J=1 states are the lowest excitations) | 2.47 vs 3.07; 1.69 vs 2.46 | — |
| C2 | "Centre symmetry protects the pinned half" | **FALSIFIED** (N4: the centre twist theta = pi is the most adversarial static bc) | — | — |
| C3 | "Gauge-rotating the pinned boundary reduces sup over zeta to static zeta" | **FALSIFIED** (N3: steering lowers the rate) | 2.47 -> 2.18 | — |
| R1 | **Reduction theorem**: summability of delta_k is not needed; a uniform positive lower bound m_0 on (a) the pinned unit cube and (b) the smoothed interface rate of every glued, face-pinned box gives TS779 W e^{-4 m_0} for every W | **PROVED** (§4, given the definitions; group-blind) | m_0 >= 0.0107 suffices for eta = 0.958, m_0 >= 0.402 for 1/5 | implication true; hypothesis (b) **U(1)-false** |
| O1 | Minimal OPEN remainder: the interface bound OPEN-IF(m_0) plus the pinned base OPEN-BASE(m_0) (§5) | **OPEN** | — | IF: U(1)-false; BASE: U(1)-true |

Bottom line. The pinned-half rate is finite and O(1) on every small box I could compute (>= 1.69 in rate units, i.e.
eta_pin <= 1.2e-3, far inside the 0.958 budget), the adversary is a centre flux through Sigma plus steering, and the
boundary-adjoint (Sigma-charged) states are what it excites. None of this is non-abelian evidence: U(1) behaves the
same at these sizes. The only trajectory-uniform *rigorous* bound (Birkhoff, P6/P7) is volume-dependent. The
structural gain is R1: the ladder can be closed by a *uniform interface-rate* bound with m_0 >= 0.0107; no dyadic
summability and no width monotonicity are needed. That interface bound is the whole non-abelian content and is OPEN.

## 1. Definitions on the carrier (P1)

Box B = B_1 glued_i B_2 along the face Sigma (sites with x_i = n and the in-plane links of that face). Temporal gauge;
internal links only (fringe links decouple, LADDER L0).

- Dynamic links of the half: E_1' = E(B_1) \ E(Sigma). Interior vertices V_1^int = V(B_1) \ V(Sigma).
- Pinned Hilbert space H_1 = L^2(SU(2)^{E_1'}, Haar)^{G(V_1^int)}: Gauss law at interior vertices only. The Sigma
  vertices carry no Gauss law: states may carry boundary charge J_x at x in Sigma.
- For zeta in SU(2)^{E(Sigma)}: M_1(zeta) = product of f(U_p) over plaquettes p of B_1 not contained in Sigma
  (Sigma links evaluated at zeta). K_1 = product of per-link heat kernels on E_1'.
  **T_1(zeta) = M_1(zeta)^{1/2} K_1 M_1(zeta)^{1/2}** on H_1.
- Trajectory propagator for zeta = (zeta_u): P_zeta(s,t) = prod_{u=s}^{t-1} M_1(zeta_{u+1})^{1/2} K_1 M_1(zeta_u)^{1/2}.
- **Static pinned rates.** m_full(zeta) = log(lambda_0/lambda_1) of T_1(zeta) on H_1.
  m_sing(zeta) is the same on H_1^{Stab(zeta)}, the sector seen by gauge-invariant observables of B when zeta is held
  fixed (Stab = Sigma-vertex gauge transformations fixing zeta).
- **Pinned-half rate (trajectory).** m^pin(B_1; Sigma) = sup{m : for all gauge-invariant local F, G of B there is C
  with |Cov(F_0, G_t | zeta)| <= C e^{-m t} for all t and all trajectories zeta}. This is the sup over boundary
  conditions in the LADDER §5.1 split.
- **Gauge-fixed coordinates used in the code** (P3/P4). Gauge-fix every perpendicular link (Sigma vertex x to interior
  v) to 1 using the gauge at v. Each remaining far link becomes W = U_{xv} V U_{wy}^{-1}, transported to Sigma.
  - The perpendicular-link heat kernel becomes a heat-kernel random rotation at the Sigma vertex x. It acts jointly
    on all W's at x.
  - Averaged, this is sum_J w^{4J(J+1)} P_J on the coupled representation at x (P4: the increment h acts as
    D(h) on every index at x; integrate against k(h)).
  - Side plaquettes become f(zeta_e W_e^{-1}).

## 2. Proved structure

### 2.1 P2 gauge covariance (PROVED, U(1)-true)
For g in G(V(Sigma)), U_g (acting on H_1 by the Sigma-vertex part of the gauge action) maps M_1(zeta) to
M_1(g.zeta) and commutes with K_1 (bi-invariant heat kernel), so T_1(g.zeta) = U_g T_1(zeta) U_g^{-1}. Spectra depend on
[zeta] only. A 1x1 Sigma (the cube's face): [zeta] = conjugacy class of the Sigma plaquette, angle theta in [0, pi]
(zeta_0 = zeta_1 = zeta_2 = 1, zeta_3 = exp(i theta sigma3)). A tree Sigma (every 2+1D Sigma): every zeta ~ 1.

### 2.2 P3 trajectories on a tree Sigma (PROVED, U(1)-true)
zeta_u = g_u . 1 with g_u in G(V(Sigma)), so P_zeta(s,t) = U_{g_t} [prod_u T_1(1) U_{g_u^{-1} g_{u+1}}] U_{g_s}^{-1}.
Adversarial trajectories are therefore exactly adversarial sequences of Sigma-vertex rotations interleaved with the
static T_1(1). Rotations are unitary and positivity-preserving.

### 2.3 P6 Birkhoff (PROVED, cites Birkhoff–Hopf; U(1)-true)
- Diagonal positive factors do not change cross-ratios, so the projective diameter of D_1 K D_2 equals that of K.
  Rotations are Hilbert-metric isometries.
- Hence for every trajectory the contraction of P_zeta(0,t) in the Hilbert metric of the positive cone is
  <= tau^t, with tau = tanh(Delta(K_W)/4) <= (R-1)/(R+1), R = sup K_W / inf K_W, K_W the gauge-fixed kinetic kernel.
- The Dobrushin coefficient is <= the Birkhoff coefficient (Seneta 1981, Thm 3.12), and |lambda_1|/lambda_0 <= tau
  (Hopf). So conditional covariances of bounded observables decay at rate >= -log tau, uniformly in zeta, and the static
  spectral ratio is <= tau.

### 2.4 P7 certified half-square (CERTIFIED, U(1)-true)
- 2+1D half with n = 1, transverse 1: K_W(W,W') = f_{w^3}(W W'^{-1}) exactly (three class-law heat kernels compose).
- f_{w^3} is radially decreasing on S^3 (classical; grid-checked on 2e5 points). Hence:
  - R = f_{w^3}(0)/f_{w^3}(pi) in [2.4100447848, +tail]; tail < 6e-31 (`birkhoff.py`, exact Fractions).
  - R <= 12051/5000, tau <= 7051/17051 = 0.41350, rate >= 0.8831, eta_pin = tau^4 <= 1463/50000.
- This holds for every interface trajectory (time-dependent, arbitrary weight). It is the only trajectory-uniform
  rigorous pinned bound in hand. True values: static full gap 2.4715; steering lowers it to 2.18 (N3).

### 2.5 P5 reachability (PROVED, sketch; U(1)-true)
- Take zeta = 1 for t < 0 and t > n, with one Sigma-vertex rotation g at time 0 and one h at time n.
- Then, for gauge-invariant F (before 0) and G (after n), the conditional covariance is
  <U_g phi_F, (T/lambda_0)^n U_h phi_G> minus its ground-state part, with phi_F, phi_G stabilizer-singlets.
- U_g of a singlet has components in every sector J that occurs at the Sigma vertices (for the half-square,
  tr(gW) has a J = 1 part). So the decay rate is at most the full-space static gap.
- Consequence: the relevant pinned gap is m_full, i.e. including the boundary-adjoint ("gluelump-like") states, not
  m_sing.

### 2.6 Centre-flux transport (PROVED, SU(2) statement; its U(1) analogue holds for every angle, so U(1)-true)
- In the half-cube, the unitary (V psi)(W) = psi(..., -W_e, ...) flips the sign of the arguments of the two
  plaquettes containing W_e (side e and the far face), because chi_s(-U) = (-1)^s chi_s(U).
- Hence a theta = pi pinned Sigma plaquette is unitarily equivalent to theta = 0 with any single other face of the
  half-cube twisted.
- A pinned centre flux through Sigma is therefore one frustrated plaquette that can sit anywhere on the half's
  boundary. This is the mechanism behind N4: vortex placement is quasi-degenerate, so the gap is small.

## 3. Numerics (all NUMERIC; machinery validated)

**Machinery** (`rotor.py`, `network.py`, tests `test_*.py`):
- Peter–Weyl basis sqrt(s+1) D^{s/2}_{mm'}; chi_1 multiplication via closed-form j x 1/2 Clebsch–Gordan; exact
  compression of f, f(zeta W^{-1}) and loop potentials via the CG product rule (`Ymat`).
- Generators checked: [G_x, G_y] = G_z. f commutes with conjugation. <0|f(loop)|0> = 1. Two independent L = 1
  implementations agree to 1e-15.
- Convergence in the spin cutoff S is extremely fast: 2+1D L = 3 gives the same 5 digits at S = 3, 4, 5. This is the
  w^{s(s+2)} kinetic damping, multiplied by the vertex Casimirs.

### 3.1 2+1D, n = 1 (N1, N2): `half_square_output.txt`, `strips_2p1_output.txt`, `u1_chains_output.txt`

| object | SU(2) full | SU(2) singlet | U(1) | Z2 |
|---|---|---|---|---|
| pinned half-square (L = 1) | 2.47150 (J = 1) | 3.06549 | 2.34768 | 2.55130 |
| pinned strip L = 2 | 2.29784 | 2.86490 | 2.15924 | 2.34299 |
| pinned strip L = 3 | 2.20768 | 2.75677 | 2.05968 | 2.22581 |
| 1x1 box (gauge-invariant) | — | 3.74286 | 3.07087 | 3.27293 |
| glued 2x1 box (gauge-invariant) | — | 3.67355 | 2.98670 | 3.18434 |

- The gluing bound m_B >= min(m^pin, m^Sigma) is consistent but loose by about 1.2 in rate at the first gluing
  (3.67 actual vs <= 2.47 pinned).
- In factor space this is harmless (e^{-4 x 2.47} = 5e-5).

### 3.2 Steering (N3): `steer_output.txt`
- The periodic protocol rotates zeta by exp(i alpha sigma3) per step. The rate falls from 2.4715 (alpha = 0) to
  2.1826 (alpha = pi).
- The nu-cost of the protocol is -log(f(alpha)/f(0)) per step: 6.25 at alpha = pi. The adversary is expensive but
  the sup ignores weights.
- U(1): 2.348 -> 2.139.

### 3.3 3+1D half-cube, static theta scan (N4): `half_cube_S2_output.txt`, `abelian_halves_output.txt`

| theta | SU(2) full | SU(2) stabilizer-singlet | U(1) |
|---|---|---|---|
| 0 | 2.19774 (J = 1) | 2.75864 (SU(2)-singlet) | 2.02641 |
| pi/4 | 2.05357 | 2.20588 (U(1)-singlet) | 2.03677 |
| pi/2 | 1.89646 | 2.17864 | 1.91801 |
| 3pi/4 | 1.75460 | 1.84435 | 1.62889 |
| 0.9 pi | 1.70272 | 1.71823 | — |
| pi | 1.69139 | 2.46346 (SU(2)-singlet; the J = 1, M = 0 level 1.691 is the theta -> pi limit of the U(1)-singlet gap) | 1.50754 |

- inf over static zeta of the singlet-relevant gap is about 1.69, against the cube's own gap of about 3.20 (float)
  and >= 1.42 (certified).
- Worst static boundary condition: Sigma plaquette at the centre element.
- SU(2) runs at S = 2; the S = 3 check is in §3.4.

### 3.4 S = 3 convergence check of N4
`half_cube_S3_output.txt`, S = 3 (810,000 states, matrix-free Lanczos):

| theta | full S=2 | full S=3 | singlet S=2 | singlet S=3 |
|---|---|---|---|---|
| 0 | 2.19774 | 2.19565 | 2.75864 | 2.73854 |
| pi | 1.69139 | 1.69260 | 2.46346 | 2.46575 |

- Changes are <= 0.1% (full gap) and <= 0.7% (singlet), so the N4 conclusions stand.
- The planned theta = 0.95 pi leg (complex, about 40 CPU-min more) was stopped deliberately to stay within budget.

### 3.5 Z2 thick halves (N5): `abelian_halves_output.txt`
- Isotropic beta = 0.35, confined (q_k = e^{-2beta}, q_p = tanh beta):
  - (n,1,1) for n = 1..4: 1.762, 1.702, 1.697, 1.697.
  - (1,2,2): 1.359.
- beta = 0.60, deconfined: 3.354, 3.287, 3.282, 3.282; (1,2,2): 2.812.
- SU(2)-matched weights: 1.936, 1.810, 1.781, 1.775; (1,2,2): 1.524.
- At transverse size 1 the dependence on the glued extent n is summable (quasi-1D).
- Transverse growth is the real loss, and it cannot be tested at sizes the box can diagonalise.

## 4. Reduction theorem (R1, PROVED given the definitions, group-blind)

**Definitions.**
- For a box B and a set P of its faces, write g(B;P) for the trajectory pinned rate of B with faces P pinned
  (definition of §1, sup over the P-trajectories). Write g(B;∅) = m(B), the gauge-invariant gap.
- For a gluing B = B_1 glued_Sigma B_2 with outer pinned faces P, write m^Sigma_*(B;P) for the decay rate, uniform
  over P-trajectories, of Cov_nu(E[F|zeta_Sigma], E[G_t|zeta_Sigma]) over gauge-invariant local F, G. Here nu is the
  law of the Sigma trajectory under the P-pinned law of B.

**Step.** g(B;P) >= min(g(B_1; P_1 ∪ {Sigma}), g(B_2; P_2 ∪ {Sigma}), m^Sigma_*(B;P)).
- Proof: apply the covariance split of LADDER §5.1 to the P-pinned law.
- Given zeta_Sigma, the halves are independent inhomogeneous chains. The conditional covariance of an observable on
  both halves therefore decays at the slower of the two half rates (second singular value of A (x) B is
  max(s1(A)s2(B), s2(A)s1(B))).
- The second term decays at m^Sigma_* by definition.

**Theorem.** Suppose the following hold:
- BASE(m_0): g((1,1,1); P) >= m_0 for every nonempty face set P.
- IF(m_0): m^Sigma_*(B;P) >= m_0 for every box B in the binary gluing tree of (W,W,W) (anisotropic boxes, as in
  LADDER §3.3) and every P.

Then by induction on the gluing tree, m(W,W,W) >= min(m(1,1,1), m_0) for every W, i.e.
TS779 W max(337/100000, e^{-4 m_0}).

**What this changes.**
- No dyadic summability is needed: the losses delta_k of LADDER §5 are replaced by one uniform rate.
- No width monotonicity is needed.
- The required rate is tiny: m_0 >= -(1/4) log 0.958 = 0.01073 for eta = 0.958, and m_0 >= 0.4024 for 1/5.

**Caveat (honest).** If m^Sigma is instead defined by window-local interface observables, the crude truncation argument
only gives m_B >= m^pin m^Sigma / (m^pin + 2 m^Sigma). That form would lose a factor of 3 per gluing and not iterate.
R1 avoids this by defining m^Sigma_* on the smoothed functionals E[.|zeta] directly, which moves all the difficulty
into IF.

## 5. Minimal OPEN remainder

- **OPEN-IF(m_0)** (U(1)-false; this is the non-abelian content). For every box B = B_1 glued_Sigma B_2 in the gluing
  tree and every outer face set P, and for all gauge-invariant local F, G, there is C_{F,G,B}, independent of t and
  of the P-trajectory, with |Cov_nu(E[F|zeta_Sigma], E[G_t|zeta_Sigma])| <= C e^{-m_0 t}, for some fixed
  m_0 >= 0.01073.
  - In U(1) (Coulomb side) this fails: pinned boxes have photon rate ~ c/size.
  - The natural non-abelian input is a uniform bound on centre-flux (vortex) free energy through Sigma, R2-type.
    N4 shows that the centre flux is exactly what the adversary uses.
- **OPEN-BASE(m_0)** (U(1)-true; finite but not yet certified). g((1,1,1);P) >= m_0 for all nonempty P, uniformly
  over trajectories.
  - NUMERIC: static inf about 1.69 (one face).
  - Birkhoff is too weak for 8 dynamic links: R up to 521^4.
  - A certificate needs a trajectory-uniform finite-dimensional bound, e.g. a joint-spectral-radius certificate on the
    S <= 3 Peter–Weyl truncation plus a tail. This is feasible in principle; only 0.0107 is needed against about
    1.69 numerically.
- Everything else (P2–P7, R1) is proved or certified above.

## 6. Lean-ready statements (for the Lean plumbing bot; plain text, Mathlib-free, `decide` only, no native_decide)

The full numeric definitions are in `scripts/pinned_half_2026_11_30/lean_ready_birkhoff.lean.txt`, generated by
`lean_ready_gen.py`; both inequalities were re-checked in exact Python integers.
```lean
-- (B1) half-square Birkhoff ratio, cleared denominators; phP0, phPpiEven, phPpiOdd, phTail defined in the .txt file
theorem ph_birkhoff_R : 5000 * (phP0 + phTail) + 12051 * (phPpiOdd + phTail) ≤ 12051 * phPpiEven := by decide
-- (B2) ((R-1)/(R+1))^4 at R = 12051/5000 is (7051/17051)^4 <= 1463/50000
theorem ph_birkhoff_eta : 7051^4 * 50000 ≤ 1463 * 17051^4 := by decide
-- (B3) monotone Moebius map, cross-multiplied form over Nat (x = a/b >= 1, y = c/d, x <= y):
theorem ph_mono (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (h1 : b ≤ a) (hxy : a * d ≤ c * b) :
    (a - b) * (c + d) ≤ (c - d) * (a + b)
-- (R1-budget) the reduction needs only m_0 with e^{-4 m_0} <= 958/1000; at the certified base:
theorem ladder_budget_base : (337 : Nat) * 1000 ≤ 958 * 100000 := by decide
-- (CF) centre flip of characters: Chebyshev U_s(-x) = (-1)^s U_s(x), as polynomials (induction on s, recursion
--      U_{s+2} = 2x U_{s+1} - U_s); this is the finite identity behind §2.6.
-- (R1-step) abstract: for reals/rationals, min-induction: if g B ≥ min (g B1) (min (g B2) i) and all leaves ≥ m0 and all
--      interface values i ≥ m0 then g B ≥ m0 (structural recursion on the binary gluing tree).
```
(B1)+(B2)+(B3)+P6 give: the half-square pinned contraction is <= 7051/17051 per step, uniformly in zeta, i.e. a
factor <= 1463/50000. P6 itself (Birkhoff–Hopf) is analysis and is not Lean-ready. B3 needs care with Nat
subtraction; the plumbing bot may prefer Int.

## 7. Resources
- Every job: `prlimit --as=1073741824`, OMP_NUM_THREADS=1, `python -P`, one heavy job at a time.
- Peak RSS: 694 MiB (dense L = 1, S = 20); 330 MiB for the strips; about 300 MiB for the half-cube.
- CPU: half-square 12 s; strips + glued 93 s; U(1)/Z2 < 15 s; steering 2 s; half-cube S = 2 scan 644 s;
  half-cube S = 3 33 CPU-min (two theta values; RSS 401 MiB).
- Monitor lines (load1, MemAvailable) are in the outputs. MemAvailable >= 3.9 GiB at every sample, load1 <= 2.6
  (other tenants).
- No Lean, no Mac, no push, nothing sent.

---

# Round 2 (2026-11-30, late): OPEN-BASE certificate attempt (A) and vortex free energy vs OPEN-IF (B)

Scripts: `scripts/pinned_half_2026_11_30/base/` and `scripts/pinned_half_2026_11_30/vortex/`. Same box limits;
resource lines are in the outputs.

## 8. Summary of round 2

| # | item | tag | key numbers | U(1) |
|---|---|---|---|---|
| A1 | Pinned-face patterns of the unit cube up to the 48 cube symmetries: 10 classes; 5 have dynamics (|P| = 1; 2 opposite; 2 adjacent; 3 "U"; 3 corner; 4 with adjacent complement = a single free link) | **PROVED** (finite enumeration, `base/patterns.py`) | gauge-fixed SU(2)^4, ^4, ^3, ^2, ^2, ^1 | true |
| A2 | Adversary parametrisation: after P2/P3, a trajectory is a per-step face-holonomy class plus Sigma-vertex rotations; the rotations commute with K and are cone isometries, so for block certificates only the classes matter (P4adj: one angle theta) | **PROVED** | — | true |
| A3 | **Cap theorem**: any certificate valid for *arbitrary* per-step positive multipliers (Birkhoff, maximal correlation over reweightings, Doeblin) is capped at tau_B(K_W) = tanh(Delta(K_W)/4); the 2x2 reweighting on {1,-1}^2 attains it | **PROVED** (elementary) | P4adj: R = f(1)/f(pi) >= 520 (Lean-ready), tau >= 519/521, eta >= 0.9847 > 0.958 | true |
| A3' | Consequence: the plan "JSR on the S <= 3 truncation + generic tail" cannot certify OPEN-BASE for P4adj if the tail or the step treats the potentials as arbitrary multipliers; any certificate must use the *form* of the plaquette potentials | **PROVED** (from A3) | rate cap 0.00384 < 0.01073 | true |
| A4 | Structure-aware 2-step Birkhoff for P4adj: tau(P_{2n}) <= sup_theta tau(K D_theta K)^n for every trajectory; numerically sup_theta Delta(K D K) = 4.433 (theta = pi), so tau ~ 0.803 and the per-step rate is ~ **0.109** | **PROVED** (reduction) + **NUMERIC** (the sup) | theta = 0: 3.835 / 0.148; pi/2: 4.032 / 0.134; pi: 4.433 / 0.109 | true |
| A5 | OPEN-BASE at m_0 >= 0.01073 for P4adj | **NUMERIC only** (A4 margin 10x); **not certified**: a rigorous sup of the 12-dim cross-ratio was out of reach on the box (§9.3) | — | true |
| A6 | OPEN-BASE at m_0 >= 0.4024 (the 1/5 target) | **not reached even numerically** by 2-step blocks (0.109 < 0.402); the static gaps (>= 1.69) suggest longer blocks would do it | — | true |
| A7 | Patterns other than P4adj (|P| = 1, 2, 3) | **OPEN** (no trajectory-uniform estimate; static values only, §3.3 for |P| = 1) | — | true |
| B1 | Literature status: Tomboulis–Yaffe (CMP 100 (1985) 313): rigorous <tr U(C)> <= (1 - e^{-F_mg(-1)})^{A_C/A} for reflection-positive actions on periodic boxes; Kovács–Tomboulis (PRL 2000, hep-lat/0002004): numerical evidence that e^{-F_mg} -> 1 (vortex condensation) at weak coupling; Tomboulis (arXiv:0707.2179): claimed proof of confinement for all couplings; Ito–Seiler (arXiv:0711.4930): the key inequality A(alpha) > A^+(alpha) is unproved at large beta | literature (read: KT in full; Tomboulis abstract, sections 1 and 6; Ito–Seiler in full) | — | KT classification: U(1) is case (b) Coulomb |
| B2 | No known argument goes from a vortex free-energy bound (case (c)) to a mass gap: TY/KT control the Wilson-loop (electric-flux) sector, while the gap lives in the zero-flux sector | **PROVED** as a statement about the literature/argument structure (the implication VF => IF is **OPEN**) | — | — |
| B3 | Exact bridge statement that would imply OPEN-IF (and OPEN-BASE): a Dobrushin–Shlosman / Martinelli–Olivieri finite-size mixing condition DS(L_0, eps) for the temporal-gauge link system, tested on gauge-invariant observables with the sup over pinned boundary links (§10.2) | **CONJECTURE** (the gauge-invariant version of the DS theorem is itself unproved) | — | DS fails for U(1) Coulomb: **U(1)-false** |
| B4 | Pinned twist free energy per unit time f_tw(theta) = log(lambda_0(0)/lambda_0(theta)) on reachable boxes | **NUMERIC** | SU(2) half-cube (S=2): f_tw(pi/2) = 0.1517, f_tw(pi) = 0.3445; U(1) half-cube: 0.0883, 0.1973 | at these sizes U(1) and SU(2) are not separated: **U(1)-true** |
| B5 | Z2 pinned halves: f_tw *grows* with the Sigma area (1 -> 4): 0.0300 -> 0.0447 (beta=0.35), 0.112 -> 0.155 (0.60), 0.121 -> 0.217 (matched) | **NUMERIC** | free outer faces let the flux escape, so pinned free-boundary boxes do not exhibit the KT large-volume regime | illustration |
| B6 | Positivity piece: for every static class theta, 0 < lambda_0(theta) and the twisted partition function is positive (positive weights); |Z(zeta)| <= Z(1) holds for the character-positive pieces (one pinned link) | **PROVED** for one pinned link; in general **NUMERIC** (U(1) and SU(2): f_tw(theta) >= 0 on every theta tested, monotone in theta) | — | true |

## 9. (A) OPEN-BASE

### 9.1 Patterns (A1, PROVED, U(1)-true)
`base/patterns_output.txt`: the 64 face subsets fall into 10 classes under the cube group.

| class | dynamic links | interior vertices | gauge-fixed | unpinned plaquettes on dynamic links | pinned cycle rank |
|---|---|---|---|---|---|
| none (gauge-invariant cube, certified m >= 1.42) | 12 | 8 | SU(2)^4 | 6 | 0 |
| 1 face (half-cube) | 8 | 4 | SU(2)^4 | 5 | 1 |
| 2 opposite | 4 | 0 | SU(2)^4 | 4 | 2 |
| 2 adjacent | 5 | 2 | SU(2)^3 | 4 | 2 |
| 3 "U" | 2 | 0 | SU(2)^2 | 3 | 3 |
| 3 corner | 3 | 1 | SU(2)^2 | 3 | 3 |
| 4, complement adjacent (P4adj) | 1 | 0 | SU(2)^1 | 2 | 4 |
| 4 ring, 5, 6 | 0 | 0 | trivial (rate +inf) | 0 | 5 |

### 9.2 Cap theorem (A3, PROVED, U(1)-true)
- Let K be a positive kernel. For x, x', y, y' put c = K(x,y)K(x',y')/(K(x,y')K(x',y)).
- The 2x2 law pi_ij proportional to a_i K_ij b_j, with weights optimised, has maximal correlation (sqrt c - 1)/(sqrt c + 1).
  (A 2x2 table has rank-one deviation; optimising a, b gives the Birkhoff value.)
- Hence a contraction bound that holds for every choice of positive multipliers between steps is at least
  sup tanh(log c / 4) = tau_B(K).
- P4adj: the free link has no Gauss law, so K = k(x y^{-1}) at w with R = f(1)/f(pi) = 520.54 and
  tau_B = (R-1)/(R+1) >= 519/521. Two-step factor >= 0.9847 > 0.958.
- Lean-ready: `base/lean_ready_cap.lean.txt` (`cap_R`, `cap_eta`).
- So the 2+1D P7 trick, which worked only because three heat kernels compose (R = 2.41), fails as soon as a dynamic
  link has both ends on pinned vertices.

### 9.3 Structure-aware two-step blocks (A4)
- **PROVED.** Group P_zeta as ... (K D_u K) D_{u+1} (K D_{u+2} K) ... The D's between blocks are diagonal, and the
  rotations commute with K. So for every trajectory, tau(P_{2n}) <= (sup_{D in family} tau(K D K))^n.
- For P4adj the family is D_theta(W) = f(W) f(b W), b ~ exp(i theta sigma3) (A2).
- **NUMERIC** (`base/two_step_birkhoff_output.txt`, `base/refine_p4_output.txt`):
  - Kernel G = K D K is evaluated in the Peter–Weyl basis (S = 10, conventions validated pointwise in
    `base/test_dmat.py`).
  - Sup log cross-ratio: grid-sampled, then Nelder–Mead refined. The refined values are lower bounds on the true sup,
    so the true two-step Birkhoff rate is <= the quoted rate (numerically close to it).
  - Results: 3.835 (theta = 0), 4.032 (pi/2), 4.433 (pi): tau ~ 0.803, per-step rate ~ 0.109 (eta per two steps ~ 0.65).
  - Always Delta(G) <= 2 log(max G / min G). At theta = pi this crude bound is nearly tight (2 log(0.6081/0.06649) = 4.43
    vs refined 4.433), so a rigorous bound near theta = pi needs only sup G and inf G over SU(2)^2.
  - Near theta = 0, max G / min G = 231 >> sqrt(cross-ratio), so the crude bound fails there and a genuine
    cross-ratio certificate over (SU(2)^2)^2 would be needed.
- **Why it was not certified in round 2 (superseded by §13).**
  - A plain Lipschitz grid on the 12-dim cross-ratio domain was not attempted.
  - The round-2 note said "about 3e8 points per SU(2) factor"; that figure was not derived and is withdrawn.
  - What made the certificate feasible (§13): the exact identity Delta = -2 log min rho, which turns a 12-dim cross
    ratio into a 6-dim two-point minimum; U(1) symmetry (5 dims); one log-Lipschitz constant L_k for x, y and theta;
    and an exact-degree cubature for G. That gives 20480 cells x 32768 y-nodes, about 3.4 CPU-min.
  - The log-Lipschitz cone route proposed here was **not** needed in this form; the Lipschitz step of §13.2 is its
    elementary version.

### 9.4 Status
- OPEN-BASE remains **OPEN**. For P4adj it is NUMERIC with a 10x margin over 0.01073.
- The structure-blind route is **FALSIFIED** (A3).
- Nothing is yet known trajectory-uniformly for the |P| <= 3 patterns. A single static adversary already gives
  rates down to 1.69 (|P| = 1), and steering lowers 2+1D rates by about 12% (N3).

## 10. (B) Vortex free energy and OPEN-IF

### 10.1 What is rigorous (B1, B2)
- Kovács–Tomboulis define the magnetic-flux (vortex) free energy e^{-F_mg(tau)} = Z(tau)/Z: a centre twist tau on a
  coclosed plaquette set winding a periodic box. In the large-volume limit they distinguish three behaviours:
  - (a) Higgs: e^{-alpha L};
  - (b) Coulomb: e^{-c L/A};
  - (c) confinement: e^{-c L e^{-rho A}}.
- The electric-flux free energy is e^{-F_el} = 1 - e^{-F_mg(-1)}. Tomboulis–Yaffe prove (reflection positivity)
  <tr U(C)> <= (e^{-F_el})^{A_C/A}. So (c) => area law. This direction is rigorous and is stated as such by KT ("confining behavior (c) for the
  vortex free energy implies area-law ... a sufficient condition").
  - For necessity, KT's own wording (abstract, and the paragraph after their (4)) is narrower. Constraining the measure
    to forbid thick vortices gives behaviour (a) ([7] in KT), and perimeter law for the Wilson loop in that constrained
    model was proven for large beta ([8] in KT).
  - So "thick vortices are necessary for confinement at weak coupling" is rigorous only in this constrained-model
    sense. It is **not** a theorem that failure of (c) in the unconstrained theory implies loss of the area law.
  - KT's abstract does call the condition "rigorously known ... necessary and sufficient"; we read that in the
    constrained sense above.
- Tomboulis 2007 obtains (c) by interpolating Migdal–Kadanoff upper/lower bounds under decimation. Ito–Seiler show
  that the step "A(alpha) > A^+(alpha)" (their (3.5)) is proved only where high-temperature expansions converge. So
  the claimed all-coupling result is not established.
  - Ito–Seiler also note that the MK recursion does not distinguish SU(2) from U(1) except through convergence
    speeds: an RG argument would have to be U(1)-false through rates, not structure.
- **None of these results bounds a spectral gap.** F_mg and F_el control the twisted and Wilson-loop sectors; the
  mass gap is the decay rate in the zero-flux sector. A vortex-condensation bound (c) therefore does not imply
  OPEN-IF by any known argument (B2).

### 10.2 The statement that would imply OPEN-IF (B3, CONJECTURE, U(1)-false)
- **DS(L_0, eps).** There is L_0 such that for the 4D box Lambda = [0, L_0]^3 x [0, L_0] (time included), in temporal
  gauge with all boundary links pinned to arbitrary values eta, the following holds: for every boundary link b and
  every gauge-invariant local observable O supported at distance >= L_0/2 from b,
  sup_{eta, eta' differing only at b} |E_eta[O] - E_eta'[O]| <= eps ||O||_inf, with eps < eps_DS(L_0, d = 4).
  Here eps_DS is the Dobrushin–Shlosman / Martinelli–Olivieri finite-size threshold.
- **Bridge.** For finite-range bounded-spin systems, DS(L_0, eps) implies strong spatial mixing with uniform
  exponential decay rate m(L_0, eps) > 0 at all scales and for all boundary conditions (DS 1985–87; MO 1994).
  Applied to the link system with the sup over pinned faces, this gives OPEN-BASE and OPEN-IF with
  m_0 = m(L_0, eps), and R1 closes the ladder.
- **Gaps in the bridge.**
  - (i) The DS/MO theorems are for observables of all kinds. A gauge-invariant-only version, in which gauge-variant
    influences are allowed to be large, is not in the literature and is OPEN.
  - (ii) The sup over eta includes the centre twist; N4 and B4 show it is the worst static bc.
  - (iii) Checking DS at L_0 >= 2 is a 4D finite-volume computation far beyond the box (W = 2 already has 54 links).
- **Role of the vortex free energy.** The worst-case influence in DS is through the twist sectors, so DS(L_0, eps)
  requires the twist influence |E_twist[O] - E[O]| to decay in the distance from the twist. In the confined phase (c)
  this is natural (flux spreads and condenses). In U(1) Coulomb (b) the twist's influence decays only as a power, so
  DS fails. This is the U(1)-false content.
- **Conjecture VF => DS.** If e^{-F_mg} satisfies (c) uniformly for all pinned sub-boxes (with the twist through
  their cross-section), then DS(L_0, eps) holds for large L_0. Status: CONJECTURE. No proof route is known; it is the
  same multiscale step that Tomboulis attempted.

### 10.3 Numerics (B4, B5): `vortex/vortex_fe_output.txt`
- f_tw(theta) = log(lambda_0(0)/lambda_0(theta)) is the free energy per unit Euclidean time of a static Sigma twist.

| box | f_tw(pi/2) | f_tw(pi) |
|---|---|---|
| SU(2) half-cube (S = 2) | 0.1517 | 0.3445 |
| U(1) half-cube (N = 3) | 0.0883 | 0.1973 |

- Z2 halves, one zeta = -1:

| weights | (1,1,1) | (2,1,1) | (3,1,1) | (1,2,2) |
|---|---|---|---|---|
| beta = 0.35, confined | 0.0300 | 0.0325 | 0.0326 | 0.0447 |
| beta = 0.60 | 0.1119 | 0.1202 | 0.1208 | 0.1555 |
| matched | 0.1213 | 0.1404 | 0.1429 | 0.2166 |

- Reading: in pinned boxes with free outer faces the twist is not topologically trapped (it can leave through a free
  face, §2.6). So f_tw measures a boundary effect and grows with the Sigma area at these sizes; the KT regime (c)
  needs transversally periodic or pinned-trivial outer faces and much larger cross-sections.
- At reachable sizes SU(2) and U(1) are **not** separated (U(1)-true). The SU(2) twist is about 1.7x costlier.
- The test of the U(1)-false statement (decay of twist influence with distance, SU(2) vs U(1)) needs at least
  (n,2,2) halves with n >= 2 for SU(2). That is out of reach for exact diagonalisation (8+ gauge-fixed SU(2) links)
  and would need MC with multihistogram reweighting as in KT.

### 10.4 Finite pieces (B6, PROVED, U(1)-true)
- Positive weights give Z_T(zeta) > 0 and lambda_0(theta) > 0 for every static class, so e^{-F_mg}, the pinned twist
  ratio, lies in (0, infinity).
- For a single pinned link g entering one plaquette f(g V): Z(g) = sum_s (s+1) a_s chi_s(g) I_s with
  I_s = Haar integral of the rest. When the rest is again a heat-kernel convolution, I_s >= 0, so |Z(g)| <= Z(1) and
  Z(-1) <= Z(1).
  - Finite identity behind it: chi_s(-g) = (-1)^s chi_s(g) (the Chebyshev parity of §6).
  - Its consequence: e^{-F_el} = 1 - e^{-F_mg(-1)} lies in [0, 1) whenever Z(-1) > 0.
- General pinned boxes: NUMERIC only. f_tw(theta) >= 0 and monotone in theta in all runs (U(1) at 5 angles, SU(2)
  at 3).

## 11. Lean-ready (round 2)
```lean
-- (C1),(C2): structure-blind cap for P4adj; definitions in base/lean_ready_cap.lean.txt (w = 779/1000, s <= 12)
theorem cap_R : 520 * (cpEven + cpTail) ≤ cpEven + cpOdd + 520 * cpOdd := by decide
theorem cap_eta : 958 * 521^4 ≤ 519^4 * 1000 := by decide
-- (A1) finite enumeration: the 64 subsets of the 6 cube faces form exactly 10 orbits under the 48-element
--      cube group (decide over Fin 6 subsets and an explicit list of 48 permutations of the faces).
-- (A2') two-step grouping, abstract: for positive kernels and Birkhoff coefficient tau (submultiplicative,
--      invariant under diagonal positive scalings), tau(prod) <= prod tau(blocks): pure order theory, no numerics.
-- (B-KT) electric flux identity for N = 2: sum_{tau=±1} tau * r(tau) = 1 - r(-1) when r(1) = 1 (trivial algebra).
-- (B6) chi parity: U_s(-x) = (-1)^s U_s(x) for the Chebyshev recursion U_{s+2} = 2x U_{s+1} - U_s (induction).
```

## 12. Resources (round 2)
- All jobs: 1 GiB address-space cap, OMP_NUM_THREADS = 1, `python -P`, one job at a time.
- Patterns: < 1 s. Two-step scan: 4 s CPU, RSS 106 MiB. Nelder–Mead refinement: 655 s CPU.
  Twist free energies: 3 s (SU(2) S = 2 at k = 1).
- MemAvailable >= 11.3 GiB and load1 <= 0.6 at every logged sample.
- Literature fetched: arXiv 0707.2179, hep-lat/0002004, 0711.4930. Tomboulis–Yaffe 1985 is cited via KT (not
  fetched, paywalled).

---

# Round 3 (2026-11-30, night): P4adj certificate, multi-link estimates, tidy-ups

Scripts: `scripts/pinned_half_2026_11_30/base/cert_p4/` (certificate) and `base/traj/` (multi-link numerics).

## 13. OPEN-BASE for P4adj: CERTIFIED (trajectory-uniform, two-step blocks)

### 13.1 Result
**CERTIFIED** (U(1)-true: the argument uses positivity, heat-kernel Lipschitz bounds and Cauchy–Schwarz only).
- For the pattern P4adj (4 faces pinned, complement two adjacent faces; one dynamic link, no Gauss law), every
  interface trajectory satisfies tau(P_{2n}) <= tau_*^n with tau_* <= 0.969256.
- Equivalently the per-step pinned rate is m >= -(1/2) log tau_* >= **0.01561** and eta = tau_*^2 = e^{-4m} <= **0.939457**
  per two steps.
- Against R1: 0.01561 > 0.01073, i.e. eta <= 0.9395 < 0.958, so the P4adj slot of hypothesis (a) holds with about
  45% margin in m. The 1/5 target (m_0 >= 0.4024) is not reached: the numerical value of the same bound is about 0.11.
- Final rational witness (checker output): min rho >= rho_* = 3903/250000, tau_* <= (1-rho_*)/(1+rho_*), and
  1000 (250000-3903)^2 <= 958 (250000+3903)^2.

### 13.2 Proof chain
Tags: (P) = PROVED by hand in this note; (M) = machine-checked in exact rationals by `check_p4.py`;
(F) = float stage, checked only by an independent recomputation.

1. (P, round 2 A2/A4) **Block reduction.**
   - Group P_zeta = ... (K D_u K) D_{u+1} (K D_{u+2} K) ... into two-step blocks. Diagonal D's between blocks do not
     change Hilbert-metric contraction, and tau is submultiplicative.
   - In each block D_u(z) = f(a_u z) f(b_u z). The substitution z -> a_u^{-1} z, applied jointly to x, y, z (K is
     bi-invariant), maps it to D_theta(z) = f(z) f(b_theta z) with theta the class of b_u a_u^{-1}, without changing tau.
   - Hence tau(P_{2n}) <= sup_theta tau(G_theta)^n, where G_theta = K D_theta K, i.e.
     G_theta(x,y) = int f(x z^-1) f(z) f(b_theta z) f(z y^-1) dz.
2. (P) **rho-bound.**
   - G(x,y) = <k_x, k_y>_{L^2(D dz)} with k_x(z) = f(x z^{-1}). Cauchy–Schwarz gives
     rho(x,y) = G(x,y)/sqrt(G(x,x)G(y,y)) <= 1.
   - Each log cross-ratio is phi(x,y) + phi(x',y') - phi(x,y') - phi(x',y) with phi = log rho <= 0, so it is
     <= -2 log min rho.
   - Hence Delta(G) <= -2 log rho_min and tau(G) = tanh(Delta/4) <= (1 - rho_min)/(1 + rho_min).
   - This reduces the 12-dim cross-ratio sup to a 6-dim two-point minimum, and loses **nothing**: the cross-ratio at
     (x, y, x', y') = (x, x, y, y) equals 1/rho(x,y)^2, so Delta(G) = -2 log rho_min **exactly** for every symmetric PSD
     kernel G (PROVED).
   - Numerically -2 log rho_min = 3.76 / 4.01 / 4.40 at theta = 0 / pi/2 / pi. The round-2 sampled Delta of
     3.83 / 4.03 / 4.43 came from another sample set; it agrees within sampling.
3. (P) **Symmetry.** Conjugation by the U(1) commuting with b_theta preserves D_theta and K, so x can be taken on the
   half great 2-sphere {x2 = 0, x1 >= 0}; y ranges over all of S^3; theta in [0, pi].
4. (P) **Lipschitz.**
   - log f is L_k-Lipschitz in the bi-invariant geodesic metric (|psi(g) - psi(g')| <= d(g,g')).
   - Convolution preserves log-Lipschitz bounds, so log G is L_k-Lipschitz in x, in y and in theta (only f(b_theta z)
     moves, and d(b_theta z, b_theta' z) = |theta - theta'|).
   - Hence log rho is 2 L_k-Lipschitz in each of x, y and theta.
   - Gnomonic cells: S^2 cells of half-width h have radius <= sqrt2 h, S^3 cells <= sqrt3 h, because the gnomonic
     projection is 1-Lipschitz onto the sphere's geodesic metric.
5. (M) **Constants**, re-derived independently (`check_p4.py` part 1):
   - L_k <= 1653193/500000 = 3.306386 (independent bound 3.304758; numerical sup 3.2983 at psi = 2.40). Method: 5000
     c-intervals, C^2 interpolation bounds, Gegenbauer bounds sup|U_s^{(k)}| = U_s^{(k)}(1).
   - Truncation tails: eps_8 = sum_{s>=9} (s+1) w^{s(s+2)} (s+1) <= 1.85e-9 (U_s itself) and 6.1e-8 (U_s').
   - sup f <= 4.5575799.
6. (F) **Float stage** (`p4_cert.py`).
   - G is computed with f -> f_8 (spins <= 8). The cubature (Hopf coordinates: 33 x 33 equispaced angles x 9-point
     Gauss–Legendre in u = sin^2 eta) is exact for polynomials of degree <= 32, which is the degree of
     f_8 D_8 f_8 = 8 + 16 + 8. The exactness was checked numerically: character orthonormality to 1.6e-15.
   - All cubature weights and terms are positive, so the float rounding is relative and of order 1e-13.
   - |G - G_8| <= 4 eps_8 (sup f + eps_8)^3 (four factors).
   - Grid: 16 theta-cells x 5 x 16^2 x-cells x 8 x 16^3 = 32768 y-nodes, giving min rho_hat = 0.109686 (theta-cell
     next to pi).
   - **Not machine-checked:** the float stage itself (as in w1cert: the matrix stage is trusted). It was independently
     recomputed at 3 leaves, including the worst one: own f via sin((s+1)psi)/sin psi to spin 20, own degree-40
     cubature, own grids. Agreement to 1.2e-12. The checker adds a 1e-6 relative slack, about 1e6 times the observed
     error.
7. (M) **Coverage and the exact-rational chain** (`check_p4.py` parts 2 and 4).
   - Every (theta-cell, x-cell) pair has a leaf (20480 leaves).
   - The face -x1 is not needed, since a point with x1 >= 0 never has -x1 as its dominant coordinate.
   - For every leaf: rho >= rho_hat * (1 - E/gmin)/(1 + E/dmin) * (1 - 1e-6) * exp(-2 L_k (sqrt2/16 + sqrt3/16 + pi/32)),
     with sqrt2, sqrt3 and pi replaced by rational upper bounds and exp by a rational series upper bound.
     The minimum over leaves is rho_* >= 3903/250000.

### 13.3 What this is, and what it is not
- It is the **trajectory-uniform** pinned rate in the Birkhoff sense of §1/P6: a sup over all interface trajectories,
  not a static gap. Via Seneta's Dobrushin <= Birkhoff and Hopf, conditional covariances of bounded observables decay
  at rate >= 0.01561 per step, uniformly in the trajectory. Odd step counts cost one extra factor of at most 1.
- It covers **only P4adj**. R1's hypothesis (a) needs the same for all 5 dynamic pattern classes (§9.1).
- R1's hypothesis (b), the interface rate (OPEN-IF), is untouched.
- The 1/5 target would need tau_* <= e^{-0.805} = 0.447. Two-step Birkhoff blocks top out at about 0.80, so longer
  blocks or an L^2 argument would be needed.

### 13.4 Lean-ready
```lean
-- final witness (decide-only, Nat): rho_* = 3903/250000, eta = ((1-rho_*)/(1+rho_*))^2 <= 958/1000
theorem p4adj_eta : 1000 * (250000 - 3903)^2 ≤ 958 * (250000 + 3903)^2 := by decide
-- the per-leaf chain (20480 leaves) and the L_k bound (5000 intervals) are exact-rational but too large for `decide`;
-- they are checked by check_p4.py.  The L_k interval lemma per interval is a single Nat inequality of the same shape
-- and could be emitted per interval if a Lean audit of the constants is wanted.
```

## 14. Multi-link patterns: two-step trajectory-uniform estimates (NUMERIC)
`base/traj/pattern_rho.py`, outputs `*_output.txt`.
- Method: the same exact Birkhoff identity Delta(K D K) = -2 log rho_min.
- rho_min is estimated by Powell minimisation over (x, y) from random starts, on a grid of adversaries plus random
  ones. Integrals use Hopf cubature with the full f; convergence was checked between two degrees (agreement 1e-15
  for P3U, 5e-9 for P2opp).
- A numerical min is an **upper** estimate of rho_min, so the true two-step tau is at least the quoted value: the
  quoted rates are optimistic.
- Validation: P4adj reproduces the certificate's grid (rho_min ~ 0.1090 at theta = pi vs grid 0.1097).

| pattern | adversary parameters | worst found | two-step tau | rate per step | eta | vs 0.958 | tag |
|---|---|---|---|---|---|---|---|
| P4adj (1 link) | theta | theta = pi | 0.803 | 0.109 | 0.646 | passes (certified §13: 0.9395) | CERTIFIED |
| P3U (2 links, no interior vertex) | (A,B) in SU(2)^2 / conj, 3 params | A ~ 1, B ~ -1 (and others at 0.0076) | 0.9849 | 0.0076 | 0.970 | **fails** | NUMERIC |
| P2opp (4 links, ring) | (theta0, theta1) | (pi, pi) | 0.99995 | ~3e-5 | 0.9999 | **fails** | NUMERIC |
| P3corner (3 links, 1 interior vertex) | 3 params | — | not computed | — | — | — | OPEN |
| P2adj (5 links, 2 interior vertices) | 2 classes + relative | — | not computed | — | — | — | OPEN |
| P1 half-cube (8 links, 4 interior vertices) | theta | — | not computed (static gap >= 1.69, §3.3) | — | — | — | OPEN |

- **Reading.**
  - Two-step Birkhoff blocks, which suffice for P4adj, are numerically **insufficient** for P3U and badly so for P2opp.
    Since Delta = -2 log rho_min is exact, this is a property of the two-step block itself, not of the rho-bound:
    the route "two-step Birkhoff" is FALSIFIED (NUMERIC) for P3U and P2opp, U(1)-true.
  - P2opp, heuristic (CONJECTURE): at theta1 = 0 the potential is invariant under the common right translation
    z_a -> z_a g of all four links. Along that mode only K mixes, and the Birkhoff diameter of a 4-fold product of
    heat kernels after two steps is large (rho ~ (k2(-1)/k2(1))^4-ish ~ 1e-4). The worst case found, (pi, pi), is just as
    small, so the twist does not remove the slow mode.
- **Does the certificate method extend?**
  - **Machinery: yes**, for every pattern without interior vertices (P3U, P2opp). That machinery is: exact Delta = -2 log
    rho_min for symmetric PSD blocks, U(1)/translation reductions, one log-Lipschitz constant per variable, and
    exact-degree cubature. The only additions are a 2-link (P3U) or 4-link ring (P2opp) cubature contraction and the
    larger adversary space. For P3U it is a 12-dim (x, y) domain plus 3 adversary dimensions, so cell counts grow
    like (1/h)^15. That is beyond this box for a direct grid and needs symmetry/monotonicity reductions first.
  - **Block length: no.** Two-step blocks cannot work there. Longer blocks K D_1 K D_2 K ... are needed; their kernels
    are not symmetric PSD for unequal D's, so the exact rho identity is lost and a genuine cross-ratio bound is
    required again.
  - **Interior vertices** (P3corner, P2adj, P1): the Gauss-law projection adds one SU(2) integral per interior vertex
    to each pointwise kernel value. With the current code this is beyond 20 CPU-min per run even numerically, so they
    are OPEN.
- **OPEN-BASE status after round 3:**
  - P∅ certified earlier (m >= 1.42; no pins, no adversary).
  - P4adj CERTIFIED trajectory-uniformly (m >= 0.01561).
  - P3U and P2opp: two-step route numerically fails; longer blocks needed.
  - P3corner, P2adj, P1: no trajectory-uniform estimate.
  - Hypothesis (a) of R1 therefore remains **OPEN**, now for 5 of the 6 nontrivial classes.
  - The §8 table entries A5–A7 are superseded by §13–§14.

## 15. Resources (round 3)
- All runs: 1 GiB address-space cap, OMP/OpenBLAS threads = 1, `python -P`.

| step | CPU | RSS | notes |
|---|---|---|---|
| exact constants | 62 s | — | |
| certificate float stage | 205 s | 510 MiB | |
| checker | 1002 s | 531 MiB | of which 3 independent leaf recomputations about 970 s |
| P4adj numerics | 9 s | — | |
| P3U numerics | 99 s | 807 MiB | |
| P2opp numerics | 156 s | 184 MiB | |

- MemAvailable >= 10.7 GiB and load1 <= 2.2 at all logged samples. One heavy job at a time.
- The checker's leaf sample contains the worst leaf twice (two records tie at rho_hat = 0.109685538) and one random
  leaf.

## 16. P2opp: slow mode or weak method? (round 4)
Scripts: `scripts/pinned_half_2026_11_30/base/p2opp/`, with outputs alongside.
- Model: Peter–Weyl, spins s <= 2 per link (38416 states).
  - K = prod_a w^{cas(z_a)}; M = f(z1 z2^-1) f(z2 z3^-1) f(z3 z4^-1) f(z4 b1 z1^-1 b0).
  - The product of compressed plaquette operators is Hermitian-symmetrised. Without this, the adjoint test fails at
    the truncation edge; with it, it passes to 2e-15 and the gaps move by < 1e-3.
- Truncation: S = 2 only. For the half-cube, S = 2 vs S = 3 differed by about 0.1% (§3.4); this was not re-checked here.

### 16.1 (a) Static spectra (NUMERIC, SU(2), S = 2)
Labels: C_R, C_L are the collective Casimirs at the x=1 and x=0 faces.

| (theta0, theta1) | m_full | lowest level, (C_R, C_L) | m in the collective-singlet sector |
|---|---|---|---|
| (0, 0) | 0.2892 | (3/4, 3/4): the (1/2,1/2) multiplet | > 1.576 (none in the top 10) |
| (pi, pi) | 0.2892 | (3/4, 3/4) | > 1.576 |
| (0, pi) | 0.4582 | (3/4, 3/4) | > 0.826 |
| (pi/2, pi/2) | 0.1649 | mixed: Stab is only U(1)^2, collective SU(2) broken | > 0.986 (SU(2)-singlet label; the physical U(1)^2-neutral sector was not separated) |

### 16.2 (a) k-step contraction along trajectories, including steering (NUMERIC)
- Steering: a collective rotation at the x=1 or x=0 face per step, i.e. a time-dependent Sigma-vertex gauge rotation
  (note P3).
- Proxy: r_k = sigma_2/sigma_1 of the k-step propagator. For static trajectories this equals (lambda_1/lambda_0)^k
  exactly, and that was checked.
- Per-step rate = -log(r_k)/k:

| trajectory | k=2 | k=4 | k=8 |
|---|---|---|---|
| static (0,0) | 0.289 | 0.289 | 0.289 |
| static (pi/2,pi/2) | 0.165 | 0.165 | 0.165 |
| (pi/2,pi/2) + steer Rx(pi/2) | 0.185 | 0.340 | 0.337 |
| (pi/2,pi/2) + steer Rx(pi/4) | 0.169 | 0.197 | 0.287 |
| alternate (0,0)/(pi,pi) + steer | 0.289 | 0.289 | 0.289 |
| **(pi/2,pi/2), steer alternating Rx/Lx** | 0.185 | **0.146** | **0.136** |
| greedy adversary (12-letter alphabet), k = 4, repeated to 8 | — | 0.208 | 0.216 |

- **Result (NUMERIC):** the worst trajectory found has an L^2 per-step rate of 0.136, 13 times the R1 threshold
  0.01073, and even that is in the full space including Stab non-singlets.
- No trajectory-uniform slow mode was found. Steering lowers the rate below the static minimum (0.165 -> 0.136),
  as in N3, but stays far from 0.

### 16.3 (b) The collective mode
- **PROVED, U(1)-true.**
  - The common translation z_a -> z_a g (all four links, x=1 end) is a Sigma-vertex gauge transformation at the x=1
    face. It fixes the pinned links iff g commutes with the x=1 face holonomy b1, so it is exactly the x=1 part of
    Stab(zeta). The same holds at x=0 with z_a -> h z_a.
  - For theta_i in {0, pi} (central holonomy), it commutes with M and K (checked numerically: [M, R] = 5e-16;
    ~0.4 at pi/2), and Stab = SU(2) x SU(2).
  - Gauge-invariant observables of B, with zeta held fixed, are Stab-invariant, so they live in the
    collective-singlet sector, which T preserves.
  - Steering rotations at central theta lie in Stab and commute with T, so they act trivially on that sector.
  - **The collective mode is a gauge (stabilizer) direction, quotiented out by the gauge-invariant carrier at central
    holonomies.**
- **NUMERIC.** The lowest full-space excitation, m = 0.289, is exactly the (j_R, j_L) = (1/2, 1/2) collective
  multiplet: a charge line through the box from the x=0 face to the x=1 face. It is a Stab non-singlet and invisible
  to gauge-invariant observables. In the singlet sector the static gap is > 1.58.
- At non-central theta the collective rotations are not symmetries (Stab = U(1) x U(1)). The mode is then pinned by
  the potential: the gap is 0.165 static and >= 0.136 under steering (NUMERIC).
- **The round-3 explanation is FALSIFIED (NUMERIC).** It said "the two-step Birkhoff failure is carried by the
  collective mode". In `collective_test_output.txt`, rho along pure collective translations y = h x g is 5.7e-3 to
  5.2e-2, the same as for unrelated pairs (6.6e-3 to 8.9e-2). The optimised minimum 3e-5 (§14) is generic, not
  collective.
- **Correct explanation (heuristic, NUMERIC-consistent).**
  - The Hilbert projective metric is **extensive** over weakly coupled factors (Delta adds over tensor factors),
    while L^2 gaps are not (s_2(A (x) B) = max(s_1 s_2, s_2 s_1)).
  - For 4 decoupled links with k kinetic steps, rho_min ~ R_k^{-4}, where R_k = f_{w^k}(1)/f_{w^k}(-1):

    | k | R_k | rho_min | tau | Birkhoff rate per step |
    |---|---|---|---|---|
    | 2 | 7.87 | 2.6e-4 (observed 3e-5, same order) | 0.9995 | 2.6e-4 |
    | 4 | 1.497 | — | 0.668 | 0.10 |
    | 8 | 1.020 | — | 0.040 | 0.40 |

  - So **longer Birkhoff blocks should work**. Pointwise k-step kernels of the real P2opp (k >= 3) were not
    computed: the time-chain contraction costs N^{k-1}.

### 16.4 (c) Consequences for R1
- **P2opp is unavoidable (PROVED, combinatorial).**
  - In any binary gluing tree of a box with side >= 3 along an axis, some unit cube has gluing interfaces on both of
    its faces along that axis. Its left face is cut at one level and its right face at an ancestor level, so
    BASE(m_0) is needed for P2opp.
  - It already arises only at the leaf (base) level, so neither "different gluing order" nor "P2opp only at leaves"
    removes it.
- **No genuine obstruction found (NUMERIC).** L^2 trajectory rates are >= 0.136 in the full space and >= 0.8 static
  in the gauge-invariant sector.
- **Recommended change: the method, not R1's statement.**
  - R1 needs covariance decay of bounded gauge-invariant F, G, and its step already uses second singular values.
    Uniform decay of the **maximal correlation** of the pinned conditional chain therefore suffices for BASE and is
    not extensive in the number of links.
  - Either certify BASE for multi-link patterns by (i) L^2 maximal correlation on the Stab-quotient, or (ii) Birkhoff
    with k-step blocks, k >= 4–8.
  - The P4adj Birkhoff certificate (§13) implies the covariance statement directly and stays valid.
- **OPEN:** a trajectory-uniform bound on the maximal correlation of the Doob-transformed (trajectory-dependent)
  pinned chain. The per-step normalised kernels depend on the whole trajectory through the forward/backward ground
  states, so the static gap does not bound it by itself. Steering N3/§16.2 shows this matters at the 20% level.
- **Tags:** U(1)-true for the structural statements (Stab argument, extensivity, unavoidability). The numerics are
  SU(2) only; U(1) was not run.

### 16.5 Resources
- Static spectra: 7 s. Trajectory and greedy run: 807 s CPU (13.5 min). Collective test: 2 s.
- RSS <= 86 MiB, MemAvailable >= 10.2 GiB, load1 <= 2.4. One heavy job at a time, each run < 20 CPU-min.

## 17. Round 5: trajectory-uniform maximal correlation for P2opp (2026-12-01)

Outcome: **not certified.** Route (ii) with 8-step blocks is the one viable route found (NUMERIC). Route (i) is obstructed (PROVED). No Lean witness this round.

### 17.1 Structural lemmas
- **(PROVED, U(1)-true) Tensorisation.** For a product of independent Markov kernels, the maximal correlation is the max of the factors' maximal correlations (Witsenhausen). This does not apply to P2opp: the potentials couple the links, and the trajectory reweights α_u = D_u·Kα_{u−1} are not products.
- **(PROVED, U(1)-true) Reweight obstruction to route (i).** The sup over arbitrary positive reweights of the L² maximal correlation of a reweighted kernel equals the Birkhoff coefficient τ (cap theorem A3). A trajectory-uniform maximal-correlation bound that holds over all adversarial reweights is therefore no better than the Birkhoff bound. For coupled reweights, Birkhoff is extensive across links (doubled-link example, §16). So per-link tensorisation cannot be made uniform over steering without using the specific structure of the reweights.
- **(PROVED, U(1)-true) Quotient at central twists.** At θ ∈ {0, π}² the Stab(ζ) collective translations z_a → z_a g and z_a → h z_a are exact symmetries. The gauge-invariant quotient is the Stab-singlet sector. Also (π,π) ≡ (0,0), because the two central twists cancel in f(z4 b1 z1⁻¹ b0).

### 17.2 Route (ii): sampled k-step Birkhoff diameters (NUMERIC, U(1)-false)
Script: `base/p2opp/kstep_birkhoff.py`, output in `kstep_birkhoff_output.txt`.
- Model: Peter–Weyl with s ≤ 2 per link. Block B = K M_1 K … M_{k−1} K.
- Δ is a **lower bound** from the maximal log cross-ratio over 60×60 sampled configurations (identity, collective translations, link-wise antipodes, random).
- "Route ceiling" is the per-step rate −log(τ)/k, where τ = tanh(Δ/4). It is the best this block length could certify.
- Calibration at k = 2 against the cubature: 23% relative error. s ≤ 2 is too coarse at k = 2. At k ≥ 4 the s = 3 weight is w^{4·15} ≈ 3·10⁻⁷, so truncation is negligible there.

| k | static (0,0) | static (π/2,π/2) | steering Rx/Lx at (π/2,π/2) | free (M=1) |
|---|---|---|---|---|
| 2 | Δ ≥ 18.5, ceiling 1e-4 | 18.7, 1e-4 | 17.5, 2e-4 | 14.6, 7e-4 |
| 4 | 6.30, 0.0215 | 7.68, **0.0108** | 7.16, 0.0140 | 2.94, 0.117 |
| 8 | 1.60, 0.121 | 2.81, 0.0625 | 2.84, 0.0615 | 0.145, 0.414 |

Reading:
- 4-step blocks are borderline: the ceiling of 0.0108 at (π/2,π/2) is right at the target 0.01073, and Δ is only sampled from below. So **4-step blocks are expected to fail** as a certificate.
- 8-step blocks leave a margin of about 6× (sampled Δ ≈ 2.8, versus the Δ ≤ 4·artanh(e^{−8·0.01073}) ≈ 7.3 that the target needs).
- **Remaining certifiable target (OPEN):** sup over trajectories (θ_u, steering)_{u<8} of Δ(B_8) ≤ 7.3, i.e. ρ_min(B_8) ≥ e^{−3.65}.
  - A rigorous version needs (a) an interval bound on the pointwise kernel of B_8 over (S³)⁴×(S³)⁴, and (b) a compact sup over 7 intermediate potentials with Lipschitz control in the steering parameters.
  - The P4adj log-Lipschitz cone method does not scale to this: 24-dim configuration space × 7 steering parameters, far beyond the 20-CPU-min limit.
  - Most plausible certifiable form: an operator bound on the singlet quotient (L² gap ≥ 0.136/step numerically, §16), combined with a one-time Birkhoff/L∞ conversion. This is the suggested next round.

### 17.3 P3U side task
Not done. A k-step block for P3U carries a 2-link (6-dim) intermediate state. The cubature kernel at n = 20 is already 9801² per link pair, and an s ≤ 4 Peter–Weyl model was not built within limits. P3U stays at 0.0076/step (NUMERIC, 2-step Birkhoff, U(1)-false). By analogy with P2opp, longer blocks are expected to raise it.

### 17.4 Resources
One run, 167 CPU-s, peak RSS 198 MiB, MemAvailable ≥ 11.0 GiB, load ≤ 1.7.
