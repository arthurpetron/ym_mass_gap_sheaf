# P2opp: truncation tail at S ≤ 4 by non-norm routes, and analytic θ-transport (2026-12-04)

Follows `P2OPP-SLICE-AND-TAIL-2026-12-02.md` (B1, B2, L1, L2 there) and `P2OPP-BIRKHOFF-SHARP-2026-12-01.md`.
Code and data: `computations/p2opp_tail_transport_2026_12_04/`. Every job was tiny: ≤ 250 MiB AS, ≤ 3 CPU-min, nice 19, 1 thread, `python3 -P`.
The ψ-march (the box's heavy job) was not touched.
Model: P2opp ring, w = 779/1000, B = K m K m … K (8 K, 7 m), m = f(z1z2⁻¹)f(z2z3⁻¹)f(z3z4⁻¹)f(z4 b1 z1⁻¹ b0), f = k = Σ_s (s+1) w^{s(s+2)} χ_s.
Here s = 2j, so the s ≤ 2 model has 14 features per link.

**Status labels.** *proved* = complete elementary proof given here. *rigorous* = arb interval arithmetic. *HP-numeric* = 40–50-digit
quadrature, not interval-verified (re-checkable in arb). *numeric* = Monte Carlo or float. *conjectural* = no proof.
**U(1)-true/false** says whether the statement (method) also holds for the U(1) analogue. Every lemma below uses only positivity,
Hölder/Young and class-function calculus, so all are **U(1)-true**. The numbers are SU(2)-specific.

## SUMMARY  (see ADDENDUM at the end for the T0 quantification and the R_S sizing; **ADDENDUM 4 (10 Dec): vertex-cancellation lemma, S = 4 K-truncation tail E ≤ 0.1805 with one numeric single-link input γ_4; S = 4 model certificate still needed**)
- **(A) No rigorous S ≤ 4 tail was obtained. All three suggested routes fail at S = 4, and each failure is quantified.**
  - **New fully rigorous tail at S = 6 (T1, arb).** It has none of B2's numeric inputs (λ0, D_min, B̃_min): Δ shifts by ≤ 0.186 at S = 6 and ≤ 0.0034 at S = 7.
  - **Hölder-localised B2 (T2).** The end term improves 5.25× under the square root and the internal term about 2.8×. S = 5 now closes with room (ε_T ≈ 0.143 against tolerance 0.62); B2 was marginal at 0.33. S = 4 does not (end 7.29 → 3.18).
  - **Local CS lemma (T3, proved).** It removes λ0, D_min and B̃_min altogether: ε_T ≤ (2√R_S + R_S)e^{Δ(B)/2}. Monte Carlo puts the local ratio R_S at about 1e-6 (S = 4) and ≤ 4e-4 (S = 3); if that were proved, S = 3 would close.
    The only rigorous bounds on R_S available here (pointwise domination, or domination plus Harnack) give R_4 ≤ 35, a loss of about 10⁷ against the numerics. The loss sits entirely at **relative antipodes**, where k(π) = 0.00825 while |k_>(π)| is 0.0058 at S = 4.
  - **New gap found (T0).** The computed s≤S model compresses each plaquette separately: M_t = sym ∏(P f_e P) ≠ P(∏ f_e)P. No tail bound so far (B2 or T1–T3) covers that difference. It is not suppressed by K-weights.
- **(B) Certificate-level θ-transport cannot beat Δ-level transport (Θ3 and the Bernstein obstruction).** With an h-margin of 0.68 → 0.9178 the best provable h-level radius is 3.95e-4 (L1); L2 gives 0.0323.
  - **New count.** Diamond (L1-ball) lattice plus the L3 symmetry group of order 4: **36 centres** at c = 0.68 cover [π/2 ± 0.255]² (was 289 at c = 0.70 on a square grid without symmetry).
    With the S = 6 tail allowance it is 45; with the S = 5 Hölder allowance (numeric inputs) it is 55.
  - Each centre needs a full-SU(2)^4 certificate (a ψ-march), so **the bottleneck is the per-centre march, not the transport.**
- **(C) Direct corrected-model ψ-march (DONE, 6 Dec 10:35 PM PT).** Gap transfer dropped; direct re-run at c = 0.715 (`ex_march.sh`, `results/k3/ex_c715/`) finished with `DONE hi=1.5709287564214418` (past π/2). All 22 logged steps (ψ = 0 through 1.4865) join end to end with reached_low and min lmin > 0 (smallest 3.92e-8 at ψ = 0.7744). No FAIL. The first 21 steps are mode=transport; after transport of the code-model dual at ψ = 1.4232 was killed at the 1 GiB cap, the march fell back as designed to ADMM at ψ = 1.4865 (warm from c68/psi_admm_1.497.npz), then transported that exact-model dual to cover [1.4705, 1.5709]. **h ≤ 0.715 on all of SU(2)^4 at the centre twist**, hence **Δ ≤ 4 artanh(0.715) = 3.589** (rigorous*, s≤2 float exact-compression model, centre twist only, no arb). The tail is still not controlled at S ≤ 4. See Addendum 3.

## (A) Truncation tail

### T0. The computed model is not P T P (structural; proved; U(1)-true)
`p2opp_net.P2.M` applies ½(P4P3P2P1 + P1P2P3P4) with P_e = P f_e P (exact compression of ONE plaquette: characters t ≤ 2S).
The exact compression is P f1 f2 f3 f4 P = P f1 (1) f2 (1) f3 (1) f4 P. The difference consists of terms P f_e P^⊥ f_{e'} ⋯, with P^⊥ acting on the shared link.
No K sits between plaquette factors, so these terms are not damped by w^{c(S+1)}. They are damped only by the f-coefficient of the jump (for example 2w³ = 0.95 at t = 1) and by the K^{1/2}-weights of the boundary spin s = S on both sides of M.
B2 and the internal-K bound of 2 Dec compare the exact B with K_S(PmP·K_S)^7, which contains the exact compression PmP, **not** the computed M_t. **So there is a third, uncovered truncation error.**
Remedy: build the model with the exact compression P m P. That needs the PW coefficients of the product m up to 2S per link, as convergent sums with rigorous tails. Not done.
The S2→S3 numerics (Δ_CS 3.29 → 3.79) bound all three effects together, numerically only.

### T1. Pointwise positivity comparison (route i) — proved; constants rigorous (arb); U(1)-true
**Lemma.** Let ε ≥ sup_{SU(2)} |k_S − k|/k. Let B^{[S]} be B with any subset of its 8 K's replaced by K_S (per-link truncation s ≤ S), with m exact.
Then |B^{[S]}(x,y) − B(x,y)| ≤ ((1+ε)^{32} − 1)·B(x,y) pointwise.
*Proof.* Per K, |∏_a k_S − ∏_a k| ≤ ((1+ε)^4 − 1)∏_a k and |∏_a k_S| ≤ (1+ε)^4 ∏_a k. Telescope over the 8 K's. In each term the
absolute value can be moved inside the integrals, because m ≥ 0 and the remaining K's are positive kernels. The term with j−1 replaced factors is ≤ (1+ε)^{4(j−1)}((1+ε)^4 − 1)B. Summing gives (1+ε)^{32} − 1. ∎
With B1's kernel form, Δ(B^{[S]}) ≤ Δ(B) + 2 log((1+E)/(1−E)) for E < 1. Unlike B2 this needs **no numeric input** (no λ0, D_min, B̃_min).
`eps_pointwise.py` (arb, Chebyshev form in x = cos θ, 4000 interval cells, series to s = 60 plus a tail bound) gives:

| S | ε_S (upper) | E = (1+ε)^{32} − 1 | Δ shift |
|---|---|---|---|
| 2 | 48.1 | ∞ | – |
| 3 | 8.53 | ∞ | – |
| 4 | 0.821 | 2.2e8 | – |
| 5 | 0.0448 | 3.06 | – |
| **6** | **1.42e-3** | **0.0464** | **0.186** |
| 7 | 2.68e-5 | 8.6e-4 | 0.0034 |

The sup always sits at the relative antipode (cos θ → −1), where k_min = 0.00825.
**Obstruction:** at S = 4, |k_>(π)| = 36w³⁵ ≈ 0.0058 is comparable to k(π) = 0.0083. No positivity comparison that dominates k_> by translates of k can beat this; T3 below shows the Harnack variant does not either.
T1 covers the K-truncation only (T0 is separate).

### T2. Hölder-localised B2 (route iii, first form) — proved; constants HP-numeric; U(1)-true
**Lemma.** Let g_x = (K − K_S)δ_x, i.e. g_x(y) = ∏k(x_a⁻¹y_a) − ∏k_S(x_a⁻¹y_a), and Y = m(Km)^6.
(a) Since Y = m^{1/2}X^6 m^{1/2} ≼ λ0^6 m with X = m^{1/2}Km^{1/2}: ⟨g_x, Y g_x⟩ ≤ λ0^6 ∫|g_x|² m ≤ λ0^6 ‖g‖_{2p}² ‖m‖_q for 1/p + 1/q = 1. The right-hand side is x-independent.
(b) Young plus Hölder give ‖m^{1/2}(P^⊥K)m^{1/2}‖ ≤ ‖a_S‖_s ‖m‖_q with 1/s = 1 − 1/q, where a_S is the convolution kernel of P^⊥K.
(c) Ring reduction (proved by class-function convolution, χ_s∗χ_t = δ_st χ_s/(s+1) and ∫χ_t(z b z⁻¹ b') dz = χ_t(b)χ_t(b')/(t+1)):
‖m‖_q^q = Σ_t a_t(q)^4 χ_t(b0)χ_t(b1)/(t+1)^4 with a_t(q) = ∫ f^q χ_t. At the centre twist only even t contribute.
`holder.py` gives ‖m‖_q = 1.0003 (q=1), 1.803 (4/3), 2.316 (3/2), 4.305 (2), 10.12 (3), 17.79 (4), against ‖m‖_∞ = 431.46.
τ_S = ‖g‖_2² agrees with arb and with Monte Carlo. Only p = 2 is used below; the p = 3,4 values at S ≥ 4 in holder.json may be digit-limited by cancellation. Gains:

| S | end: B2 τ‖m‖_∞ → best Hölder (p=2) | end gain (under √) | internal per K: B2 ‖m‖_∞w^{c(S+1)} → ‖a‖_2‖m‖_2 |
|---|---|---|---|
| 2 | 137.7 → 36.7 | 3.75 | 10.19 → 2.43 |
| 3 | 2.389 → 0.530 | 4.50 | 1.076 → 0.320 |
| 4 | 0.01409 → 0.00268 | 5.25 | 0.0690 → 0.0246 |
| 5 | 2.90e-5 → 5.24e-6 | 5.53 | 2.68e-3 → 1.12e-3 |

Using B2's formula, with the same **numeric** inputs λ0 = 2.6236, D_min = 0.01126, B̃_min = 0.25, H = 0.74:
- **S = 4:** relative end error 7.29 → **3.18**; 6 internal K's 0.158 → 0.056. **Fails** (tolerance 0.62).
- **S = 5:** end 0.33 → **0.140**; internal 6.1e-3 → 2.6e-3. So ε_T ≈ 0.143 and Δ grows by ≤ 2 log(1.143/0.857) = 0.576.
  This closes with room at S = 5, conditional on the numeric inputs and on T0.
- **S = 3:** end 95 → 44.8. Fails.

**Quantified obstruction for every x-uniform route** (numeric, `meff_mc.py`, 240k importance samples per point, chunk spread ≤ 1%).
Write m_eff(x) = ∫|g_x|² m / τ_S. At the configuration x* where all four plaquettes are trivial (m(x*) = ‖m‖_∞), m_eff = 18.4 / 13.1 / **11.2** (S = 2/3/4).
At the slice h-argmax it is 12.0 / 8.9 / 8.1; at a random point ≈ 1.0. So **sup_x m_eff ≥ 11.2** at S = 4.
Any bound that controls sup_x ⟨g_x, Y g_x⟩ separately from D_min therefore improves B2's end term by at most √(431.46/11.2) = 6.2, which leaves S = 4 at ≥ 1.17 > 0.62.
Hölder already gets 2.3 of that 6.2. The rest of the loss is the separate use of D_min and B̃_min.

### T3. Local Cauchy–Schwarz tail lemma (route iii, sharp form) — proved; U(1)-true
**Lemma.** Let B^P = K_S Y K_S (both end K's truncated), a(x)² = ⟨g_x, Y g_x⟩, b(x)² = ⟨K_x, Y K_x⟩ = B(x,x), and R_S := sup_x a(x)²/b(x)². Then
  |B^P(x,y)/B(x,y) − 1| ≤ (2√R_S + R_S)·e^{Δ(B)/2}.
*Proof.* B − B^P = gYK + KYg − gYg. Y ≽ 0, so CS in the Y-semi-inner product gives |B − B^P|(x,y) ≤ a(x)b(y) + b(x)a(y) + a(x)a(y)
≤ b(x)b(y)(2√R + R). The cross-ratio with (x,y),(y,x) against (x,x),(y,y) gives B(x,x)B(y,y) ≤ e^{Δ(B)}B(x,y)², so b(x)b(y) ≤ e^{Δ/2}B(x,y). ∎
(Δ(B) is for the exact kernel; bootstrap through Δ(B) ≤ Δ(B^P) + 2 log((1+ε)/(1−ε)).) **No λ0, no D_min, no B̃_min, no ‖m‖_∞.**
The internal K's have the same structure: P^⊥K ≽ 0, so CS in its semi-inner product applies, with ratios ⟨X_x, P^⊥K X_x⟩/⟨X_x, K X_x⟩ for X_x = m(Km)^{j−1}K_x.
- **Numerics** (`meff_mc.py`). The proxy R̃_S(x) = ∫|g_x|²m / ∫|K_x|²m replaces Y by m (Y ≼ λ0^6 m), so it is not an upper bound on R_S. It is about 1.0e-6–2.1e-6 (S = 4), 1.9e-4–3.7e-4 (S = 3) and 0.014–0.020 (S = 2) at all 5 sample points, x* included.
  With e^{Δ/2} ≈ 5.25 (Δ = 3.317): **if R_4 ≤ 1e-5, then ε_T ≤ 0.034; if R_3 ≤ 1e-3, then ε_T ≤ 0.34. Both close. S = 2 does not (ε ≈ 1.6).** Status: **conjectural/numeric.**
- **Best rigorous R_S bounds available.**
  - Pointwise domination |g_x| ≤ ((1+ε_S)^4 − 1)K_x gives R_S ≤ ((1+ε_S)^4 − 1)². With the float sup ε_4 = 0.624 (arb upper 0.821) that is R_4 ≤ 35 at best: no closure.
  - Split domination |k_>| ≤ αk + βk' with a smoother heat kernel k', plus the Harnack bound B(u,u) ≤ e^{2L d_1(u,x)}B(x,x) (L = 3.3028, from positivity): `harnack_split.py` finds the optimum at β → 0, i.e. no gain at any S.
    The log-gradient of k is largest exactly at the relative antipode, so moving weight there costs more than it saves.
- **What would close S = 3 or 4:** an upper bound on the Y-form ⟨g_x, Y g_x⟩ that sees the L²-smallness of g_x near relative antipodes (for example a moment/SOS certificate of r·B(x,x) − ⟨g_x, Y g_x⟩ ≥ 0, which is the Goal-A machinery applied to the ratio R_S). Not attempted. Plus T0.

### T4. Temple / Kato / Lehmann–Goerisch (route ii) — quantified obstruction (proved estimates; U(1)-true)
For the s≤S Perron vector u of T_S, the full-space residual is r = (T − ρ)u = P^⊥TPu + (PTP − T_S)u. The second term is T0, which is not small.
For the first, ‖P^⊥K^{1/2}m K^{1/2}u‖ ≤ w^{c(S+1)/2}‖m‖_∞^{1/2}⟨v, m v⟩^{1/2} (v = K^{1/2}u), relative to λ0: 12.8·w^{c(S+1)/2} = 1.97 / 0.64 / **0.16** (S = 2/3/4).
The Hölder form does not help, because ‖m‖_2‖v‖_∞ ≈ 4.3·16.9 is comparable.
- Temple (gap (λ0 − λ1)/λ0 = 0.152) gives a λ0 enclosure of relative width ≈ r²/gap ≈ 0.17 at S = 4.
- Davis–Kahan gives sin∠(u, u_exact) ≤ r/gap ≈ 1.05, i.e. no eigenvector control.
- L1 needs **pointwise** control of B/(s0 u0 u0) with weight 1/D_min ≈ 89. An L²-eigenvector error δ becomes a pointwise error ≤ 16.9δ/√D_min ≈ 159δ, so δ ≲ 4e-3 would be needed, against ≈ 1 available.
- Lehmann–Goerisch needs an ordered comparison operator with known spectrum. Neither K_S nor T_S is ordered against T, because m does not commute with P.
**Conclusion:** two-sided eigenvalue enclosures can make λ0 rigorous (useful for B2/T2 inputs) but cannot give the kernel ratio. Route (ii) fails at S ≤ 4 by about 2 orders of magnitude.

## (B) θ-transport

### Θ1. Twist-polynomial degree (proved; U(1)-true)
In the s≤S model each compressed twisted plaquette has entries Σ_{t≤2S} c_t e^{i t1(2c−t)} e^{i t0(2a−t)}, so T(θ) is a trig polynomial of degree ≤ 2S in each of t0, t1.
The static block B̂(θ) has degree ≤ 14S (= 28 at S = 2). Bernstein gives ‖∂_{t_i}B̂(θ)‖ ≤ 14S·sup_{T²}‖B̂‖.
### Θ2. Ratio form of h (proved; U(1)-true)
In the exact model (B ≽ 0), take Q := R = B − s0u0u0* ≽ 0 in L1. Then **1 + h(x) = B(x,x)/(s0 u0(x)²)**. This is the h used in all certificates, since Σ|s_k| = Σ s_k when B ≽ 0.
### Θ3. h-level twist transport (proved, exact model; U(1)-true) — and why it loses to L2
Assume Δ(B_θc) ≤ 4 artanh c (a full-SU(2)^4 bound at the centre) and |Δθ|_1 ≤ r, with κ = 7L r.
- L2's pointwise ratio gives B'(x,x) ≤ e^κ B(x,x) and s0' ≥ e^{−κ}s0.
- Birkhoff contraction gives d_H(u0', u0) ≤ 2κ + τ(B)d_H(u0', u0), with τ(B) = tanh(Δ/4) ≤ c. Unit normalisation then gives |log(u0'/u0)| ≤ d_H ≤ 2κ/(1−c).
- Hence 1 + h'(x) ≤ (1 + h(x))·exp((2 + 4/(1−c))κ).
To stay below c_t = 0.9178 from c = 0.68: κ ≤ log(1.9178/1.68)/14.5 = 0.00913, so **r_h = 3.95e-4 (L1)**. L2 gives Δ ≤ 6.30 up to **r = 0.0323**, 82× more.
**Certificate-level (S-fixed) transport obstruction.** The certificate margin is μ = λ_min − allowances ≈ 1.6e-6, on Gram matrices of unit scale.
- G(θ) enters through Perron data, so it is not polynomial. Its polynomial part B̂/s0 has degree 28 and sup ≥ 1 on the torus.
- A Lipschitz bound gives r ≤ μ/28 ≈ 6e-8. Even if the first-order term vanished exactly, the Bernstein second-order remainder gives r ≤ √(2μ/28²) ≈ 6.4e-5, i.e. ≳ 10⁷ centres.
- The empirical S-fixed success up to 0.04 (§8.3 of 2 Dec) means the bottom eigenvector of F(θ) is insensitive to θ. Proving that needs a computed first-order term and a second-order bound localised to that eigenvector, not norms. **Not available; conjectural.**
### Θ4. New centre count (geometry exact, `cover_count.py`; uses L2 + L3, both proved; needs a full-SU(2)^4 bound at each centre)
ρ(c, δΔ) = (6.30 − 4 artanh c − δΔ)/(28L). L1-balls are diamonds, which tile the plane, so a diamond lattice halves the square-grid count.
The L3 symmetries (θ0,θ1) ↦ (θ1,θ0) and (π−θ0, π−θ1) form a group of order 4 acting on the box, and the symmetric lattice splits into orbits of size 4.

| centre level c | tail allowance δΔ | ρ (L1) | square grid | diamond lattice | **orbits (centres to certify)** |
|---|---|---|---|---|---|
| 0.68 | 0 (s≤2 model) | 0.03226 | 256 | 144 | **36** |
| 0.70 | 0 | 0.03061 | 289 | 162 | 45 |
| 0.68 | 0.186 (T1, S = 6, rigorous) | 0.03025 | 289 | 162 | 45 |
| 0.68 | 0.576 (T2, S = 5, numeric inputs) | 0.02617 | 400 | 220 | 55 |

Sup h at the box corners is ≈ 0.672 (2 Dec), so c = 0.68 is plausible at every centre.
Cost per centre: transport the centre's ψ-march duals S-fixed (empirically valid to 0.04 ≥ ρ). If they certify, that is ≈ 40 duals × ≈ 90 CPU-s ≈ 1 CPU-h per centre; otherwise ADMM steps at ≈ 15 min each.
So 36 centres ≈ 36–100 CPU-h. **Not started** (light-work constraint).

## Files
`eps_pointwise.py/.json` (T1, arb) · `holder.py/.json` (T2, HP) · `meff_mc.py/.json` (T2/T3 numerics) · `harnack_split.py/.json` (T3 split, numeric; C1 at w_d→1 is inflated by series truncation, irrelevant since the optimum has β→0 and C1 ≥ 1 always) · `cover_count.py/.json` (Θ4).


## ADDENDUM (4 Dec, 21:30 PT): the compression gap quantified; the R_S certificate sized
Light checks again. mgap S'=4: 139 MiB RSS, 12 CPU-s. **mgap S'=5: 276 MiB RSS (over the 250 MiB guideline), 31 CPU-s.** Address space was capped at 450 MiB, because OpenBLAS reserves virtual memory.

### T0 quantified (`mgap.py`, `mgap_kernel.py`; NUMERIC float; centre twist)
**Construction.** The exact compression P m P = P f1 f2 f3 f4 P is applied in the order tw(3,0) → f(2,3) → f(1,2) → f(0,1) with dense pair matrices.
A link is projected back to s ≤ 2 as soon as no later plaquette touches it, so at most two links are extended (intermediate spins ≤ S') at any time.
Check: with S' = S = 2 this reproduces the code's ordered product to 6e-16, and λ0(T_t) = 2.623524, which matches.

| S' (intermediate cutoff) | λ0(T_ex)/λ0(T_t) − 1 | ‖K^{1/2}(M_ex − M_t)K^{1/2}‖/λ0 | ‖ΔT u_t‖/λ0 | Perron overlap ⟨u_t, u_ex⟩ |
|---|---|---|---|---|
| 2 (one ordering of the code's own product) | −1.5e-4 | 0.0226 | 0.0137 | 0.99979 |
| 3 | +0.00913 | 0.0404 | 0.0231 | 0.99961 |
| 4 | +0.00925 | 0.04173 | 0.02354 | 0.999594 |
| 5 | +0.00925 | 0.04173 | 0.02354 | 0.999594 |

Converged at S' = 4 (to 1e-6). **The gap is perturbative but not small:** a 4.2% operator-norm change of T, against the spectral gap (λ0 − λ1)/λ0 = 0.152.
Kernel level, on the 10 points of the 1 Dec truncation check plus 5 random points:
- B_ex/B_t ∈ [1.021, 1.139]. After removing the scale (λ0 ratio^7 = 1.067) that is ±5.6% about the geometric centre.
- **Sampled 4-point Δ: 2.945 (code model) → 3.104 (exact compression).** The S = 3 code model gives 3.230.
- So **about 56% of the observed S2→S3 shift (+0.285) is the compression gap**; the rest is genuine s = 3 content.

**Verdict on the s≤2 certificates.**
1. **Not fatal.** The certificates are rigorous* statements about the code model B_t. A ±6% kernel-level effect moves Δ by about 0.16–0.22, against a margin of 2.98 (3.317 → 6.30).
2. **But they do not transfer to the corrected model by any norm margin argument.**
   - B1 with E = ‖ΔB̂‖·I needs ‖ΔT‖/λ0 ≲ 1.4e-6, using the weight |K^{1/2}Φ|²/D_min = 285.7/0.0113 and the factor 7 from T^7. We have 0.042, a shortfall of about 3e4.
   - The CS-split majorant ±(X^7 − Y^7) ≼ Σ_j t_j X^j|D|X^j + t_j⁻¹ Y^{6−j}|D|Y^{6−j} with |D| ≼ ‖D‖ is still off by about 10² (the j = 0 terms carry |K^{1/2}Φ|²/(λ0 D) ≈ 5.7e3).
   - A sharp transfer needs a **ratio certificate**: ε := sup |B_ex/(γB_t) − 1| ≤ e^{Δ_t/2}·sup_x E(x,x)/B_t(x,x) with E ≽ ±(B̂_ex − γB̂_t) (T3's argument). That is one more family SDP of the existing 2744-dim size, plus E from the charge-block eigendecomposition of B̂_ex − γB̂_t.
     It gives Δ_ex ≤ Δ_t + 2 log((1+ε)/(1−ε)). The sampled ε ≈ 0.056 would give +0.22.
3. **Corrected model, precisely:** B_S^{ex} := K_S(m K_S)^7 = K^{1/2}(P T P)^7 K^{1/2}, with m the exact multiplication and P = ⊗_a P_{s≤S}.
   In the PW basis this is the matrix of m between s ≤ S states, computed with intermediate cutoff S' ≥ S + 2 (converged at S' = 4 for S = 2).
   Its only remaining difference from the exact B is K-truncation, which is exactly what T1/T2/T3 control. **For the code model M_t that chain is not available.**
4. **What must be re-run for a tail-consistent chain.**
   - (a) Replace `twisted_loop`/`loop_pot` products by the exact-compression pair matrices (this file's `pair()`), inside `blocks.py` charge-block assembly.
   - (b) The 153 slice-grid certificates (1 Dec), the k = 3 family certificates (S0 = 0..3, c = 0.68), and the ψ-march at the centre (~45 duals).
   - Cheapest path: S-fixed warm transport of the existing duals (λ_min(S + P_V(G_ex − S)), about 1–2 CPU-min per dual at ~600 MiB, so a heavy job), with ADMM only where transport fails.
     Estimate 5–15 CPU-h if most duals transfer (a 4% change is comparable to θ-offsets that transported fine), up to the original ~30 CPU-h if not. **Not started:** heavy, and must wait for the ψ-march.
5. **Status:** quantification numeric; the corrected-model definition and the transfer lemma proved; transfer of the certificates **not done**.

### T3 continued: can R_S be certified? (sizing; one new lemma; and a correction)
**Correction to the main text.** The Monte Carlo quantity R̃ = ∫|g_x|²m/∫|K_x|²m replaces Y by m in **both** numerator and denominator. Y ≼ λ0^6 m bounds the numerator but **not** the denominator, so R̃ is neither an upper bound nor a controlled estimate of R_S.
Heuristically R_S ≲ R̃: g_x pairs with high-frequency eigenvectors of X = m^{1/2}Km^{1/2}, whose eigenvalues are damped by K, while K_x pairs with the Perron vector. That is **heuristic only**.
"If R_3 ≤ 1e-3 then the end term closes at S = 3" remains a correct conditional, but the numerical support for R_3 ≤ 1e-3 is weak. Also, S = 3 needs the internal-K terms too (the local internal ratios are unknown; the norm and Hölder versions fail at S = 3: 2.46 and 0.73).
**Lemma T3a (proved; U(1)-true).** ⟨g, Y g⟩ = ⟨a, T^5 a⟩ with a = K^{1/2} m g, so ⟨g, Y g⟩ ≤ λ0^5 ⟨m g, K m g⟩ ≤ λ0^6 ∫|g|²m.
The middle form puts one extra K on the high-frequency product m·g_x, which should gain about w^{c(S+1)} (S = 3: 2.5e-3) wherever m does not shift frequencies down. It is not computed: estimating it is a 24-dim, strongly cancelling integral, out of reach for Monte Carlo. Exactly, it is the s > S block of K(mKm)K, i.e. the same size problem as below.
**Sizing a moment/SOS certificate for sup_x R_S(x) ≤ r** (r·B(x,x) − ⟨g_x, Y g_x⟩ ≥ 0, A1 machinery, link 0 at q(ψ) by the reduction lemma, three free links):
- The numerator lives on spins in (S, S′] on at least one link, plus a tail beyond S′ (T1 is rigorous only for S′ ≥ 6). The minimal model is S′ = S + 1 on the three free links.
- Per-link features: d_S = 1, 5, 14, 30, 55, 91 for S = 0..5.

| target | free-link features (fixed ψ) | Gram dim | complex64 Gram | with Z2×Z2 stabiliser (ψ > 0) | at ψ = 0 (U(1) charge blocks) |
|---|---|---|---|---|---|
| main certificate, s ≤ 2 (current) | 14³ | 2,744 | 60 MB | – | blocks ≤ 630 |
| main certificate, s ≤ 3 | 30³ | 27,000 | 5.8 GB | ≈ 4 blocks of 6.75k: 0.36 GB each, ×(ADMM ≈ 6 copies) ≈ 2.2 GB | largest block ≈ 3.3k (est.) |
| R_3 (S = 3, S′ = 4) | 55³ | 166,375 | 221 GB | ≈ 41.6k blocks: 14 GB each | largest block ≈ 11k (est.): 1.9 GB |
| R_4 (S = 4, S′ = 5) | 91³ | 753,571 | 4.5 TB | – | – |

Y in the certificate must itself be modelled at s ≤ S′ (its compression error is the internal-K problem again). **So the smallest R_S certificate (S = 3) is at least 166k-dim, about 4 orders of magnitude beyond the box (1 GiB per job), and even its ψ = 0 slice block (~11k) exceeds the box by ~10×.**
It is workstation/cluster scale: roughly 15–30 GB RAM per ψ-sample with the Z2×Z2 blocks, times about 40–80 ψ-samples, times eigen-decompositions of 41.6k blocks (≈ 2–4 h each at 1 thread). **Not run; route (iii) is closed only conditionally.**
A cheaper intermediate, an S = 2 → S′ = 3 ratio certificate (27k-dim), would only certify R_2, and R_2 cannot close (ε ≈ 1.6 even at the heuristic value).

## ADDENDUM 2 (5 Dec, 13:40 PT): gap-transfer certificate attempted; NOT certified (obstruction quantified)
Code: `computations/p2opp_gap_transfer_2026_12_05/`. Big files (`*.bin`, `*.npy`, `*.npz`) are gitignored. Jobs ran with 1 GiB address space, nice 19, 1 thread.

**Corrected model in charge blocks (`texb.py`, S' = 4; NUMERIC float).**
- Construction: every pair operator is restricted to the (Q_L, Q_R) sector in each intermediate space (≤ 11,784 states), so all 145 blocks (≤ 1468) take 38 CPU-s at 571 MiB RSS.
- Block assembly vs the dense mgap M_ex: 1.8e-14.
- Before symmetrisation, the ordered product with intermediate cutoff has Hermiticity defect 4.2e-3 (absolute; entries ≤ 16). **The corrected model is defined as its Hermitian part.**
- λ0(T_ex)/λ0(T_t) − 1 = 0.00920, from exact dense blocks: λ0_t = 2.623656.
  - Correction: the 4 Dec value λ_t = 2.623524 came from an unconverged 40-step power iteration.

**E and γ (`estore.py`; exact per block up to float eigh, reconstruction error 1.6e-15).**
- γ = (λ0_ex/λ0_t)^7 = 1.066196.
- E := |B̂_ex − γB̂_t|, the blockwise matrix absolute value, so E ≽ ±D̂ exactly. max ‖D̂_b‖ = 8.57, and s0 = 855.75.
- The most negative eigenvalue of T_t is −0.00632, so negative modes contribute ≤ 4.0e-16·|K^{1/2}Φ|². Hence B_t(x,x) ≥ s0|u0|² up to 1e-13.

**Sampled (NUMERIC; `escan.py`, 3000 Haar points / 300 for pairs).**
- B_ex/B_t over pairs ∈ [1.0104, 1.0916]. Sampled 4-point Δ: 2.638 (code model) → 2.753 (corrected).
- γ scan: max E/B_t at Haar points is 0.138, 0.123, 0.097, **0.066**, 0.076, 0.096 for γ = 1.00, 1.03, 1.05, 1.067, 1.08, 1.10.
- Local maximisation (`rsearch.py`) gives **sup_x E(x,x)/B_t(x,x) ≈ 0.1140**:
  - attained near the slice (ψ ≈ 0.006) in the large-B region (B_t/s0 ≈ 36.7);
  - away from the slice, ≤ 0.076 (ψ ≈ 1).

**What a certificate would give (lemma of Addendum 1, item 2: ε ≤ r e^{Δ_t/2}/γ, Δ_t = 3.317):**

| certified r | ε bound | Δ_ex bound |
|---|---|---|
| 0.114 (sampled sup, cannot be certified exactly) | 0.5615 | 5.857 |
| 0.120 | 0.591 | 6.034 |
| 0.125 | 0.616 | 6.189 |
| 0.128 | 0.630 | 6.286 |

So even an ideal certificate uses most of the 3.317 → 6.30 margin. The loss comes from the worst-case factor e^{Δ_t/2} = 5.25, not from E.

**Certificate attempt (`grt_admm.py`; ψ = 0, the sampled-worst slice; r = 0.12).**
- Setup: the moment SDP on the three free links (2744 dims; 13 U(1) blocks at ψ = 0, used only for speed; the final check is on the full matrix).
- Certified statement sought: g(x) = r B_t(x,x)/s0 − E(x,x)/s0 ≥ 0 for every x with link 0 = q(0), via λ_min(S + P_V(C − S)).
- Construction check: C contracted vs a direct full-space evaluation agrees to 7e-15.
- Run 1: cold start, ρ = 1.42e-3. 884 iterations in 1087 CPU-s, 595 MiB: best est −2.52e-6; float64 check λ_min = −2.524e-6 (**not certified**).
- Run 2: warm, ρ halved. 948 more iterations (it 1832), 1086 CPU-s, 595 MiB: best est −1.457e-6; float64 check λ_min = −1.4566e-6, g_lower −0.0040 (**not certified**).
- **Point evaluation caps the attainable margin:** sampled min g = 0.00117, so λ* ≤ 4.27e-7.
  - It lies in the small-B region (B_t/s0 ≈ 0.03), where r B_t − E is tiny in absolute terms.
  - Against ‖C‖_F = 0.074, ADMM needs accuracy ~1e-7. It improves est by about 1–1.7e-9 per iteration and the rate is decaying, so on this trend it would take ≫ 2000 more iterations.

**Obstruction (status: NOT certified; the transfer remains open).**
1. **Correction to Addendum 1, item 2.** "One family SDP of the existing size" was wrong. sup over SU(2)^4 needs, as for h, the ψ-cover over link-0 ψ ∈ [0, π/2] (reduction lemma §8.2, U(1)-true); one fixed-ψ SDP covers one ψ plus a transport radius.
2. **The cover is march-scale.** The margin is λ ≤ 4.3e-7, the same size as the march's (3.9e-7 at ψ = 1.5507, where Λ_F = 4.2e-4 gave radius 9.4e-4). If Λ_F here is comparable (not computed), the cover needs ~30 duals and ~10^3 λ-evaluations: about 15–30 CPU-h, plus cold duals that take > 40 CPU-min each. That is outside this pass.
3. **The dual is ill-conditioned for the same reason as the march.** The uniform |Φ|² slack is set by the small-B region, while the ratio sup sits in the large-B region.
   Possible remedies (not attempted):
   - (a) a weighted slack S + P_V(C − S) ≽ λ W with a per-link W = w1^{⊗3}, which needs the projector onto w1^{1/2} span{Y} w1^{1/2};
   - (b) warm starts from the march duals;
   - (c) the sharper two-point lemma below.

**Lemma T0b (proved; U(1)-true).** Suppose h ≤ c (certified, with |s_k| weights) and E ≽ ±D̂. Then
  |B_t(x,y)| ≥ s0|u0(x)u0(y)|(1 − √(h(x)h(y))) ≥ s0|u0(x)u0(y)|(1 − c)
by Cauchy–Schwarz on the non-Perron modes, and
  |D(x,y)| ≤ √(E(x,x)E(y,y)).
Hence ε ≤ ρ'/(γ(1 − c)) with ρ' := sup_x E(x,x)/(s0|u0(x)|²). With c = 0.68 the factor is 1/(1 − c) = 3.125 instead of e^{Δ_t/2} = 5.25.
The certificate for ρ' has exactly the march's form (N = E in place of N_abs), so it shares obstruction 2. ρ' has not been sampled; since ρ' ≥ r(1 + h) pointwise, the gain is likely smaller than 5.25/3.125.

**Verdict.** The gap-transfer bound is **not certified**. The s≤2 certificates remain rigorous* for the code model only. Sampling suggests Δ_ex ≈ 2.75 (pairs); an ideal certified bound would be ≤ 5.86–6.03. Closing it needs either a march-scale cover (≈ 15–30 CPU-h) or the direct exact-compression re-run of Addendum 1, item 4 (5–30 CPU-h). That decision is the parent's.


## ADDENDUM 3 (6 Dec, 10:35 PM PT): direct corrected-model ψ-march DONE — h ≤ 0.715 at the centre twist

The gap-transfer route of Addendum 2 was dropped. A direct re-run of the link-0 ψ-march on the corrected (exact-compression) model has finished: `computations/p2opp_slice_tail_2026_12_02/ex_march.sh ex_c715 600 0.016`, with `P2OPP_MODEL=ex`, c = 0.715, centre twist, 1 GiB cap. Results (small json) live in `results/k3/ex_c715/`. The march warm-started by transporting the existing code-model c = 0.68 duals (`psi_cover2` of `results/k3/c68/psi_admm_*.npz`); it fell back to ADMM only when a transport step did not join.

**Covered (DONE, 10:35 PM PT):** link-0 ψ ∈ [0, 1.5709287564214418], past π/2 by 1.32e-4. The 22 logged covers join with no gaps from the ψ = 0 slice through hi = 1.5709. Every certified step has reached_low and min lmin > 0 (smallest 3.92e-8 at ψ = 0.7744). There have been no FAILs.

The transport of the code-model dual at ψ = 1.4232 was killed by the 1 GiB address-space cap (exit 137, about 9:56 PM PT) before writing a cover json. As designed, `ex_march.sh` fell back to ADMM at P = round(1.4705+0.016, 4) = 1.4865, warm from `results/k3/c68/psi_admm_1.497.npz`. That ADMM step finished at 10:14 PM PT and is certified: lmin = 3.618e-7, eig_err = 5.42e-14, resid = 1.01e-10, 19 iterations (`psi_admm_1.4865.json`). Transport of this new exact-model dual (`psi_cover2` of `psi_admm_1.4865.npz`, starting from hi = 1.4705) finished at 10:35 PM PT and certified [1.4705304316701524, 1.5709287564214418] (mode=admm, min lmin = 1.95e-7, `psi_cover2_1.4865.json`). The log then recorded `DONE hi=1.5709287564214418`.

| step | mode | covered interval | min lmin |
|---|---|---|---|
| ψ = 0 | transport | [0, 0.04922] | (cover json; no pts list) |
| 0.06 | transport | [0.04922, 0.1393] | 8.41e-7 |
| 0.1331 | transport | [0.1393, 0.2060] | 5.50e-7 |
| 0.2075 | transport | [0.2060, 0.2794] | 5.06e-7 |
| 0.2541 | transport | [0.2794, 0.3103] | 3.76e-7 |
| 0.2977 | transport | [0.3103, 0.3596] | 6.37e-7 |
| 0.3732 | transport | [0.3596, 0.4463] | 3.75e-7 |
| 0.4252 | transport | [0.4463, 0.4702] | 7.12e-7 |
| 0.4775 | transport | [0.4702, 0.5297] | 3.78e-7 |
| 0.5266 | transport | [0.5297, 0.5595] | 6.88e-7 |
| 0.5727 | transport | [0.5595, 0.6145] | 1.97e-7 |
| 0.6206 | transport | [0.6145, 0.6653] | 6.99e-8 |
| 0.6764 | transport | [0.6653, 0.7244] | 4.17e-8 |
| 0.7189 | transport | [0.7244, 0.7903] | 4.12e-8 |
| 0.7744 | transport | [0.7903, 0.8764] | 3.92e-8 |
| 0.8356 | transport | [0.8764, 0.9193] | 3.69e-7 |
| 0.9158 | transport | [0.9193, 1.0174] | 3.95e-8 |
| 0.9752 | transport | [1.0174, 1.1083] | 4.08e-8 |
| 1.1142 | transport | [1.1083, 1.2498] | 2.90e-7 |
| 1.2364 | transport | [1.2498, 1.3670] | 2.23e-7 |
| 1.3638 | transport | [1.3670, 1.4705] | 1.02e-7 |
| 1.4865 | admm | [1.4705, 1.5709] | 1.95e-7 |

The march has reached π/2. **h ≤ 0.715 on all of SU(2)^4 at the centre twist**, hence **Δ ≤ 4 artanh(0.715) = 3.589**. This is rigorous* only for the s≤2 float exact-compression model, at the centre twist, with no arb re-evaluation. The truncation tail is still not controlled at S ≤ 4, and other twist centres are still open.


## ADDENDUM 4 (10 Dec, 01:50 PT): vertex-cancellation tail lemma; the S = 4 K-truncation tail closes (one numeric single-link input)
Code and data: `computations/p2opp_tail_s4_2026_12_10/`. Every job: 1 GiB address space, nice 19, 1 thread, `python3 -P`; peak RSS ≤ 345 MiB; box MemAvailable 6.9–11.9 GiB of 16 GiB throughout (other tenants' use varied); load ≈ 1–2.

**Summary.**
- **Lemma V (vertex cancellation) and Lemma C (combinatorial sum): proved, U(1)-true.** Together they give |B_S^ex(x,y)/B(x,y) − 1| ≤ E(γ_S, γ2_S, ε_S) pointwise, where the constants are **single-link** quantities on SU(2). No λ0, D_min, B̃_min, ‖m‖_∞ or h-certificate enters. This replaces T1's (1+ε_S)^32 − 1 with an expression whose first-order term is 32·γ_S. Here γ_S uses the cancellation of k_> against a product of three heat kernels, rather than the pointwise ratio ε_S.
- **S = 4:**
  - ε_4 ≤ 0.6391 (**rigorous, arb**; this sharpens T1's 0.821).
  - γ_4 = 3.32520e-3 and γ2_4 = 1.171e-5 (**numeric**: global multistart optimisation over the 6-parameter configuration space).
  - The γ_4 value at the optimiser (three coincident centres at the antipode) is enclosed in arb as 0.00332519961373177148 ± 1e-37. That enclosure is a **rigorous lower bound** on γ_4 and the conjectured exact value.
  - Hence **E_4 = 0.1805 and Δ(B) ≤ Δ(B_4^ex) + 0.730** (rigorous given γ_4, γ2_4; **numeric** overall, because of the γ suprema).
  - T1 gave E = 2.2e8 at S = 4.
- **What this does not give.** It does not give a Δ bound for the exact kernel by itself. The only certified model is s ≤ 2 (Addendum 3, Δ(B_2^ex) ≤ 3.589), and the S = 2 tail is **not** controlled: γ_2 = 1.343 > 1.
  - To use the S = 4 tail we need Δ(B_4^ex) ≤ 5.570, which needs a certificate for the S = 4 exact-compression model.
  - That certificate is **not feasible on the box.** Per-link features are 55, so the march Gram matrix with three free links is 55³ = 166,375-dimensional (221 GB dense complex64), and T itself has 55⁴ = 9.15M states.
- **S = 3: not closed.** γ_3 = 0.0990 (arb at the coincident configuration; numeric sup), so the first-order term is 32γ_3 = 3.17.
  - Depth-2 blocks (both ends of an interior step integrated; end steps integrated together with their three neighbours) have coincident-configuration constants 3.857e-3 (edge) and 0.0212 (end-2). That gives a first-order estimate of 24·0.00386 + 8·0.0212 = 0.262. **Conjectural**: the block combinatorics are not written, and the block suprema are only spot-checked.
  - If that held, an **S = 3** certificate (27,000-dim Gram matrix; ≈ 2.2 GB with the Z2×Z2 blocks, i.e. workstation scale) plus Δ(B_3^ex) ≲ 4.4 would close the chain.
- **S = 2 cannot be closed by any local block of depth ≤ 2.** The end-2 constant is 0.421, so the 8 end steps alone contribute ≥ 3.4.

### Setting (exact path-integral form)
B(x,y) = ∫ ∏_{a=0}^{3} ∏_{i=1}^{8} k((u_a^{i−1})⁻¹u_a^i) ∏_{i=1}^{7} m(u^i) du, with u^0 = x, u^8 = y, m(u) = k(u0u1⁻¹)k(u1u2⁻¹)k(u2u3⁻¹)k(u3 b1 u0⁻¹ b0).
- Vertices: (a,i), a ∈ Z/4, i = 1..7.
- Steps: (a,i), i = 1..8, joining (a,i−1) and (a,i).
- Edges of the interaction graph: temporal (a,i)–(a,i+1), and spatial (a,i)–(a±1,i). The spatial edges are the plaquettes; the ring is bipartite, and links a and a+2 share no plaquette.

B_S^ex is the same integral with k → k_S on all 32 steps. Since K_S has kernel ∏_a k_S, this is exactly K_S(mK_S)^7, the corrected model of Addendum 1 (item 3). The computed s ≤ 2 version uses intermediate cutoff S′ = 4 and its Hermitian part; that existing caveat is unchanged.

Constants (c0 = e by left invariance; k(c⁻¹u) depends only on ⟨c,u⟩_{R⁴}):
- ε_S = sup|k_>|/k;
- γ_S = sup_{c1,c2,c3} |∫k_>(u)∏_{i=1}^{3}k(c_i⁻¹u)du| / ∫k(u)∏k(c_i⁻¹u)du;
- γ2_S = sup |∫k_>(u)k_>(c1⁻¹u)k(c2⁻¹u)k(c3⁻¹u)du| / ∫k(u)∏k(c_i⁻¹u)du.

### Lemma V (vertex cancellation) — proved; U(1)-true
Write k = k_S + k_> on every step and expand: B_S^ex − B = Σ_{A≠∅} (−1)^{|A|} T_A, where T_A has k_> on the steps in A and k elsewhere.
Let V be a set of vertices that are pairwise non-adjacent in the interaction graph. Require each v ∈ V to be incident to 1 or 2 steps of A, and every A-step incident to some v ∈ V to be counted at that v. Let n1 (n2) be the number of v ∈ V with exactly one (two) incident A-steps, and n0 the number of A-steps incident to no vertex of V. Then
  |T_A(x,y)| ≤ γ_S^{n1} γ2_S^{n2} ε_S^{n0} B(x,y).
*Proof.*
1. Fix every variable outside V (Fubini; all integrands are bounded and continuous).
2. A vertex v = (a,i) occurs in exactly four factors: its two temporal steps and the two plaquette kernels of slice i that contain link a.
   - Each is a translate k(c⁻¹u_v) (or k_>(c⁻¹u_v)): k is a class function with k(g) = k(g⁻¹), and the twist is absorbed, since k(u3 b1 u0⁻¹ b0) = k(u0(b0u3b1)⁻¹) and k(u3 · b1u0⁻¹b0) are translates in u0 and u3.
   - V is independent, so no factor contains two V-variables, and the integrand is ∏_{v∈V} F_v(u_v) × R.
3. After the substitution u ↦ c0 u, each ∫F_v is one of the ratios defining γ_S (one k_> among the four factors) or γ2_S (both temporal factors k_>). Hence |∫F_v| ≤ γ ∫F_v^{exact}, or the same with γ2. The plaquette factors are always exact, since m is never truncated.
4. R contains the n0 uncovered k_> factors, with |k_>| ≤ ε_S k pointwise; every other factor is > 0 (k ≥ k_min > 0.0066 by arb, T1). So |R| ≤ ε^{n0} R^{exact}.
5. Integrating the remaining variables gives the bound. ∎

Hypotheses checked: positivity of k and m (k_min > 0, arb); each vertex lies in exactly two plaquettes (ring of 4); f = k with the same w on plaquettes and temporal steps; the twisted plaquette is a translate in each variable. Nothing non-abelian is used.

### Lemma C (summing over A) — proved; U(1)-true
B_S^ex/B − 1 = Σ_{A≠∅} (−1)^{|A|} T_A/B, so the error is ≤ Σ_{A≠∅} c(A), with c(A) from any admissible choice of V for each A.

**Rule** (`comb_bound.py`):
- V_odd = {(a,i): a+i odd}. This is a checkerboard of the bipartite graph C4 × P7, hence independent.
- On even links, the vertices i = 1, 3, 5, 7 each own their two temporal steps, which covers all 8 steps. On odd links, i = 2, 4, 6 own steps 2–7, and steps 1 and 8 are orphans.
- An owner is used iff it owns an A-step. It gets γ (one A-step, the other temporal step exact) or γ2.
- An orphan (a,1), a odd, is added to V iff (a,2), (a−1,1) and (a+1,1) are all unused; it then gets γ, because its other temporal step, step 2, is owned by the unused (a,2) and so is exact. Otherwise it gets ε. The same holds at slice 7.
- The two orphans of one slice are not adjacent (links 1 and 3 share no plaquette).

Summing in closed form: E = F² (1+2γ+γ2)^6 − 1, where F is the 2^10-term sum over the start region (owners (0,1), (2,1), (1,2), (3,2) and the two orphans). Its first-order term is 32γ.

**Then Δ(B) ≤ Δ(B_S^ex) + 2 log((1+E)/(1−E))** (B1, kernel form).

**Toy check** (`toy_u1_check.py`). An exactly computable U(1) analogue: 2-link ring, 6 steps, 64-point exact quadrature, constants computed for the same measure. The lemma's bound holds in all 5 cases. For example, w = 0.6, S = 2: the true max|B_S/B − 1| is 1.19e-3 against E = 0.772. The bound is valid and, as expected, worst-case loose.

### Constants
| S | ε_S (arb upper) | γ_S (vertex) | γ2_S | edge (depth 1, coincident) | end-2 (depth 2, coincident) |
|---|---|---|---|---|---|
| 2 | 48.1 (T1) | 1.3431 | – | 0.1241 | 0.4207 |
| 3 | 6.657 | 0.09902 | – | 3.857e-3 | 0.0212 |
| 4 | **0.6391** | **3.3252e-3** | **1.171e-5** | 4.58e-5 | 4.55e-4 |

Status of each column:
- ε_S: arb, rigorous (`arb_consts.py`). The cells near x = −1 are 5e-5 wide; the float sup is 0.6237.
- γ_S:
  - The value at the coincident antipodal configuration (c1 = c2 = c3 = −c0) is enclosed in arb (acb.integral; the series beyond s = 60, < 1e-390, is not in the ball).
  - Its status as the supremum is **numeric**. 12 + 40 Nelder–Mead starts (S = 4) from five start families, both signs, on 27,648-point quadrature (converged to 1e-15 against 65k and 170k points), all reach |ratio| ≤ 3.32520e-3, attained at the coincident antipode. The positive-side maximum is 3.1e-4.
  - At S = 3 the 12-start search gives the same picture (0.0990).
- γ2_4: numeric, from 12 starts; attained with the second k_> centre also at the antipode.
- Edge and end-2: HP (mpmath, 40 digits) class-function values in the coincident configuration. The general-configuration spot check (`block_check.py`, 24 edge / 18 end-2 configurations per S, 18,522-point quadrature) reproduces the coincident value as the maximum: edge S = 3 gives 3.8569e-3 at spread 0, and 3.836e-3 at spread 0.05. End-2 at S = 3: 0.021203 at spread 0 (equal to the HP value), then 0.021044 at spread 0.05 and 0.020876 at spread 0.15. No sampled configuration exceeds the coincident value. The S = 4 part of the spot check was stopped after 30 CPU-min to stay within the light-job budget; the S = 3 results are in `block_check_S3.json`. **Numeric** (a spot check, not an optimisation).

E as a function of the γ_4 input (ε_4 = 0.6391, γ2 scaled ∝ γ²; `comb_bound_S4.json`):

| γ_4 | 3.3252e-3 (numeric sup) | 4e-3 | 5e-3 | 6e-3 | 7e-3 | 8e-3 |
|---|---|---|---|---|---|---|
| E | **0.1805** | 0.2203 | 0.2813 | 0.3448 | 0.4110 | 0.4799 |
| Δ shift | **0.730** | 0.896 | 1.156 | 1.438 | 1.747 | 2.091 |
| Δ(B_4^ex) needed for 6.30 | **5.570** | 5.404 | 5.144 | 4.862 | 4.553 | 4.209 |

### Why the γ suprema are not yet rigorous (quantified)
γ_S is a supremum over 4-point configurations on S³ modulo SO(4), which is 6-dimensional.
- A Lipschitz bound that does not use cancellation (|∂J| ≤ ε·L·I with L ≈ 3.3) gives a relative Lipschitz constant ≈ 6 per radian. Certifying γ_4 ≤ 4e-3 against the true 3.33e-3 then needs cells of ≈ 1e-4 rad, i.e. ~1e22 cells.
- A cancellation-aware derivative bound is again a supremum of the same type, so the argument is circular.
- Candidate analytic routes, not completed:
  - (a) Heat-semigroup divisibility: if ∏_{i}k_τ(c_i⁻¹·) = H_{τ′}ψ with ψ ≥ 0, then γ_S ≤ ε_S(τ+τ′), a 1-D arb quantity. Closing at S = 4 needs τ′ ≳ 0.3τ, against the flat-space limit τ/3, so curvature corrections decide it.
  - (b) Hamilton's matrix Harnack on S³ gives ∇² log ∏k ≥ −(3/2τ)g, i.e. the product is (τ/3)-semi-log-concave. Whether that class is extremised by a single heat kernel is open.
  - (c) A moment/SOS certificate of γ·I ± J ≥ 0 in the three centres: trilinear in per-centre features, so of march size or larger.
- **So the S = 4 tail is controlled at the numeric level only, with a single-link 6-parameter input and a 2.5× margin.** The bound still closes for any Δ(B_4^ex) ≤ 4.0 even if γ_4 were 8.5e-3.

### Side result: correction to T3's sampling
`anti_mc.py` (Monte Carlo with an antipode-aware sampler, 320k samples per point, ≤ 4% relative error) finds the T3 proxy R̃_S largest at the all-plaquettes-antitrivial configuration x = (z, −z, z, −z), which T3 did not sample.
- Values there: R̃ = 0.149 / 2.58e-3 / 1.66e-5 / 3.5e-8 at S = 2 / 3 / 4 / 5 (x* gives 0.0169 / 2.07e-4 / 1.06e-6).
- So T3's "R_4 ~ 1e-6" understates the sup of R̃ by 16×. T3's conditional thresholds (R_4 ≤ 1e-5, R_3 ≤ 1e-3) are violated by the proxy at this x: 1.66e-5 and 2.58e-3. **Numeric.**
- The small value at the antipodal configuration comes from the Haar factor sin²θ → 0 at the relative antipode. That same mechanism is what makes γ_S ≪ ε_S in Lemma V.

### Status table (Addendum 4)
| item | status | U(1) |
|---|---|---|
| Lemma V (vertex cancellation) | proved | U(1)-true |
| Lemma C + closed-form E(γ, γ2, ε) | proved | U(1)-true |
| ε_4 ≤ 0.6391, ε_3 ≤ 6.657 | rigorous (arb) | numbers SU(2) |
| γ_4 ≥ 3.32519961e-3, γ_3 ≥ 0.099019, γ_2 ≥ 1.34313 (coincident value) | rigorous (arb), lower bounds | SU(2) |
| γ_4 = 3.3252e-3, γ2_4 = 1.171e-5 as suprema | numeric | SU(2) |
| |B_4^ex/B − 1| ≤ 0.1805, Δ(B) ≤ Δ(B_4^ex) + 0.730 | rigorous given the numeric γ inputs, i.e. numeric | method U(1)-true |
| Δ(B_4^ex) ≤ 5.570 (needed) | **open**; not certifiable on the box (166k-dim Gram) | – |
| S = 3 closure via depth-2 blocks (first order 0.262) | conjectural | U(1)-true method |
| S = 2 tail | not controllable by blocks of depth ≤ 2 (end-2 = 0.421, × 8 ≥ 3.4) | – |
| End-to-end Δ bound for the exact kernel | **none yet** | – |


## ADDENDUM 5 (10 Dec, 02:40 PT): γ_4 and γ2_4 made rigorous — the S = 4 tail is now conditional only on Δ(B_4^ex)
Files: computations/p2opp_tail_s4_2026_12_10/`rig_gamma4.py` → `rig_gamma4.json` (arb), `rig_E.py` → `rig_E.json`; float explorations `hess_dp_explore.py`, `convex_dp_explore.py`, `affine_cert_explore.py`, `gamma2_cs_explore.py`.

### Result
- **γ_4 ≤ 3.45e-3** — rigorous (arb). Precisely: −3.45e-3 · I ≤ J ≤ 3.40e-3 · I for every configuration (c_1, c_2, c_3). Against the arb lower bound 3.32519961e-3 (Addendum 4) the bound is within 3.8%.
- **γ2_4 ≤ 2.9e-3** — rigorous (arb), via Cauchy–Schwarz. Lossy: the numeric value is 1.171e-5.
- **E_4 ≤ 0.26749**, so Δ(B) ≤ Δ(B_4^ex) + 1.0967 — rigorous, using ε_4 ≤ 0.6391 (arb, Addendum 4) and exact rational evaluation of the monotone polynomial E_bound.
- **Closure against 6.30 needs Δ(B_4^ex) ≤ 5.2033.** With the numeric γ2_4 instead, E = 0.1878 and the requirement would be Δ(B_4^ex) ≤ 5.5398.
- So the S = 4 K-truncation tail is now rigorous, conditional only on the S = 4 model bound Δ(B_4^ex).

### Step 1: radial reduction — proved; U(1)-false (uses S³ geometry)
Use left-invariance to set c_0 = e, and write φ = ∏_{i=1}^3 k(c_i⁻¹·). In polar coordinates u = exp(θω) the Haar measure is ∝ sin²θ dθ dω, so
- J = C ∫_0^π k_>(θ) Φ(θ) sin²θ dθ and I = C ∫_0^π k(θ) Φ(θ) sin²θ dθ,
- where Φ(θ) = ∫_{S²} φ(exp θω) dω.

### Step 2: semi-log-concavity — proved, with κ_1 rigorous (arb); U(1)-false
- On unit S³ the Hessian of a radial function f(d(·,c)) has eigenvalues f''(r) (radial) and f'(r) cot r (tangential, twice).
- Write x = cos r and k = K(x). Then (log k)'' = (−xK′ + (1−x²)K″)/K − (1−x²)(K′/K)², and (log k)' cot r = −xK′/K. Both are polynomial in x, so they are smooth on [0, π] and the endpoints need no special care.
- arb over 40000 θ-cells, with K > 0 checked on every cell, gives κ_1 := max(−eigenvalues) ≤ **1.6687153** (used: 1.66872). For comparison, Hamilton's matrix Harnack gives 1/(2τ) = 2.0020; the bound here is sharper.
- Consequences:
  - Along any geodesic, (log φ)'' ≥ −κ with κ = 3κ_1 ≤ 5.00616.
  - Φ e^{κθ²/2} is an average of log-convex functions, so it is log-convex.
  - Φ is even about θ = 0 and about θ = π, because exp((π+s)ω) = exp((π−s)(−ω)). Hence g = log Φ satisfies g'' ≥ −κ and g'(0) = g'(π) = 0, which gives g' ∈ [−κθ, κ(π−θ)].
- Call this class of profiles C'(κ).

### Step 3: verification functions (dual certificates) — proved lemma; rigorous (arb) evaluation; U(1)-false
Lemma. Let M be continuous, and let w(θ, p) = a(θ) + b(θ)p with a, b continuous and piecewise C¹, b ≥ 0, a(π) = 0 and a(0) ≥ 0. Suppose that for every θ,
a'(θ) ≥ −min_{p ∈ [−κθ, κ(π−θ)]} [ b p² + (a + b')p + M − κb ].
Then ∫_0^π M Φ ≥ 0 for every Φ ∈ C'(κ).

Proof. Put p = g'. Since b g'' ≥ −κb,
d/dθ[Φ w(θ, g')] = Φ[a' + b'p + p(a + bp) + b g''] ≥ −MΦ.
Integrate over [0, π] and use a(π) = 0, a(0) ≥ 0. ∎

The lemma is applied with M = (γk ± k_>) sin²θ. Both signs holding gives |J| ≤ γI.

Certificate construction:
- a is piecewise linear on N = 524288 θ-cells, built backward from a(π) = 0.
- On each cell the slope is the arb upper bound of the right-hand side, using:
  - a θ-ball for the cell;
  - the p-range superset [−κθ_i, κ(π−θ_{i−1})];
  - an enclosure of a that is checked self-consistently;
  - for the quadratic in p, the endpoint values and the vertex value, with b p² dropped wherever b can vanish.
- The certificate holds iff the final a(0) has a lower bound ≥ 0.

| check | b | γ | a(0) enclosure |
|---|---|---|---|
| γI + J ≥ 0 (negative J; binding) | 0 | 3.45e-3 | 9.9841e-4 ± 4e-9 ✓ |
| γI − J ≥ 0 (positive J) | 17-knot piecewise linear (in json), ≥ 0 | 3.40e-3 | 9.5405e-4 ± 3e-9 ✓ |
| γ2 · I − ∫(k_>²/k)Φ sin² ≥ 0 | 0 | 2.9e-3 | 8.2969e-4 ± 2e-9 ✓ |

Series: s ≤ 30 plus a tail ball (≤ Σ(s+1)⁶ w^{s(s+2)} for s > 30); precision 110 bits. The run took **14.1 s CPU and 228 MiB max RSS**, single-threaded under nice 19 and ulimit -v 1 GiB.

Why b is needed on the positive side (numeric, float):
- The slope envelope alone (b = 0, i.e. no interior convexity) allows cusp profiles and gives only 7.596e-3 for positive J.
- The full class C' has supremum ≈ 9.5e-4 for positive J, from a 2-D DP in the state (θ, g'). For negative J it gives ≈ 3.436e-3, attained by a Gaussian centred at π.
- So for negative J the γ_4 bound is essentially the exact supremum over C'. The remaining gap to 3.3252e-3 comes from relaxing the true Φ to C'.

### Step 4: γ2 via Cauchy–Schwarz — proved; U(1)-true step (the bound on each factor is U(1)-false)
Write k_0 = k(c_0⁻¹u) and k_1 = k(c_1⁻¹u). Then
|∫k_>(c_0⁻¹u) k_>(c_1⁻¹u) ψ| ≤ (∫ρ²(c_0⁻¹u) k_0 k_1 ψ)^{1/2} (∫ρ²(c_1⁻¹u) k_0 k_1 ψ)^{1/2}, with ρ = k_>/k.
- Each factor is a radial integral about one centre, whose profile is a product of 3 kernels and so lies in C'(κ).
- Hence each factor is ≤ γ2* · I, with γ2* ≤ 2.9e-3 from row 3 of the table.
- The float supremum is 2.864e-3 = E_{G_π}[ρ²]. The bound is lossy (true value 1.17e-5) because Cauchy–Schwarz discards the cancellation. Possible improvements: a signed-profile version of Step 3, or assigning doubly-hit owners to neighbouring vertices.

### Notes
- The obstruction from Addendum 4 (6-D supremum) is removed. The supremum over (c_1, c_2, c_3) is never taken; only the profile class is used.
- S = 3: the same machinery gives a rigorous γ_3 bound if wanted (same κ, Kg from s ≥ 4). The S = 3 block combinatorics are unchanged and still conjectural; no better route was found this session.

### Status table (Addendum 5)
| item | status | U(1) |
|---|---|---|
| radial reduction + C'(κ) membership | proved | U(1)-false |
| κ_1 ≤ 1.6687153 (Hess log k ≥ −κ_1 on S³) | rigorous (arb) | U(1)-false |
| verification lemma (Step 3) | proved | U(1)-false |
| γ_4 ≤ 3.45e-3 (J/I ∈ [−3.45e-3, 3.40e-3]) | rigorous (arb) | SU(2) |
| γ2_4 ≤ 2.9e-3 | rigorous (arb); CS step proved | CS U(1)-true |
| E_4 ≤ 0.26749; Δ(B) ≤ Δ(B_4^ex) + 1.0967 | rigorous (arb + exact rational) | method U(1)-true |
| Δ(B_4^ex) ≤ 5.2033 (needed for 6.30) | **open** | – |
| C' suprema 3.436e-3 / 9.5e-4; slope-only 7.596e-3 | numeric | – |


## ADDENDUM 6 (10 Dec, 03:55 PT): γ2_4 ≤ 4e-4 rigorous (per-great-circle periodic certificate); Δ(B_4^ex) requirement 5.4964; box routes to Δ(B_4^ex) obstructed
Files in computations/p2opp_tail_s4_2026_12_10/: rig_gamma2_circle.py → rig_gamma2_circle_{1e-3,5e-4,4e-4}.json; arb_g2_lower.py → arb_g2_lower.json; rig_gamma3.py → rig_gamma3.json; exploration gamma2_circle_explore.py (committed in a33b68ee).

### Correction to Addendum 4/5 (numeric value of γ2_4)
The numeric "γ2_4 = 1.171e-5" (vtx_opt) was an optimiser miss. At c0 = c1 = e, c2 = c3 = −e (the integrand k_>(u)² k(−u)² sin² is positive, so this is a genuine configuration value):
**γ2_4 ≥ 4.98825011e-5** — rigorous (arb lower bound; arb_g2_lower.py, series to s = 60 plus tail ball). A coplanar scan (25 × 49 configurations, float) finds nothing larger. Numeric γ2_4 ≈ 5.0e-5.

### Result
- **γ2_4 ≤ 4.0e-4** — rigorous (arb + arb-built lookup tables); U(1)-false (S³ great circles, Hessian bound). Also certified: ≤ 5e-4 and ≤ 1e-3.
- With γ_4 ≤ 3.45e-3 and ε_4 ≤ 0.6391: **E_4 ≤ 0.19824, Δ(B) ≤ Δ(B_4^ex) + 0.8036, so closure at 6.30 needs Δ(B_4^ex) ≤ 5.4964** (was 5.2033 in Addendum 5; the ideal with γ2 → 0 is ≈ 5.54). Rigorous (exact rational E_bound, monotone).

### Lemma P (periodic verification) — proved; U(1)-false in its use (geodesic circles of S³)
Let ψ > 0 be smooth and 2π-periodic with (log ψ)'' ≥ −κ. Let M be continuous, β > 0, and a continuous, piecewise C¹ on [−π, π] with a(π) ≤ a(−π) and a' ≥ κβ + a²/(4β) − M. Then ∫_{−π}^{π} Mψ dt ≥ 0.
*Proof.* With g = log ψ and w = a + βg': (ψw)' = ψ[a' + g'a + βg'² + βg''] ≥ ψ[a' − a²/(4β) − κβ] ≥ −Mψ (minimise over g'; use β > 0, g'' ≥ −κ). Integrating, by periodicity of ψ and g', ψ(π)(a(π) − a(−π)) ≥ −∫Mψ, so ∫Mψ ≥ ψ(π)(a(−π) − a(π)) ≥ 0. ∎

### Reduction (checked) — proved; U(1)-false
1. |J2| ≤ ∫|k_>(c0⁻¹u)||k_>(c1⁻¹u)| ψ(u) du with ψ = k(c2⁻¹u)k(c3⁻¹u) ≥ 0, and I = ∫k(c0⁻¹u)k(c1⁻¹u)ψ.
2. Great circles through c0: u = cos t·c0 + sin t·ω (ω ⊥ c0 unit, t ∈ [−π, π)); Haar = const·sin²t dt dω (each point counted twice over ω ∈ S², the same constant in J2 and I).
3. cos d(u, c1) = ⟨u, c1⟩ = cos δ cos t + ⟨ω, c1⟩ sin t = r cos(t − φ) with r² = cos²δ + ⟨ω,c1⟩² ≤ 1. So each circle is labelled by (r, φ) ∈ [0,1] × (−π, π]; t → −t reverses the circle and maps φ → −φ (k0 is even in t), so φ ∈ [0, π] suffices.
4. On each circle ψ is smooth, periodic and, being a product of two kernels restricted to a geodesic, satisfies (log ψ)'' ≥ −2κ1 ≥ −2·1.66872 (κ1 from Addendum 5, arb).
5. Apply Lemma P per circle with M = (γ k(t) k(d1) − |k_>(t)||k_>(d1)|) sin²t: ∫(γB − A)ψ dt ≥ 0 on every circle, and integrating over ω gives |J2| ≤ γ I.

### Certificate and check (rig_gamma2_circle.py)
- The (r, φ) square is covered by adaptive rectangles. Initial 4 × 8; splits at float midpoints, so neighbours share edges exactly. The top edge uses arb π, not float π; this was fixed and all three runs were redone after the fix. Area check = π.
- Per cell, a float design at the centre: a constant-β Riccati lap a' = KF·κβ + a²/(4β) − M_GF, with GF < γ and KF ∈ {1.5, 1.2, 1.08, 1.04}, started just above the forward-attracting periodic orbit, so a_N < a_0. Its node values (exact floats) define a piecewise-linear a.
- The check is purely local, per t-cell, in arb. It requires slope ≥ κβ + hull(a)²/(4β) − M_low, where M_low uses:
  - the t-ball for the cell;
  - the (r, φ)-ball for x1 = r cos(t − φ);
  - lower bounds on k and upper bounds on |k_>| from an arb table over 2^15 x-bins, with range min/max by sparse tables, outward-widened on float conversion;
  - plus the exact end check a_N < a_0.

  Because nothing is propagated, the design's floating-point error affects only the slack, never validity.
- t-grid: 2400 base cells on [−π, π], refined ×8 for |t| < 0.45, giving 4808 cells. Arb endpoints; the first and last nodes are ±π exactly.

| γ2 target | cells | max depth | CPU | max RSS |
|---|---|---|---|---|
| 1e-3 | 106 | 6 | 67 s | 59 MiB |
| 5e-4 | 233 | 10 | 189 s | 60 MiB |
| **4e-4** | 550 | 14 | 580 s | 60 MiB |

All complete; no failed cells.

Limits of the method (numeric, float): the constant-β Riccati per circle reaches 3.31e-4 at the worst circles (r = 1, φ ≈ 1.3). Gaussian-on-circle test profiles give 2.4e-4 there, and the actual 3-D supremum is about 5.0e-5. Going from 4e-4 down to 3.5e-4 would change the allowed Δ by 0.006 only, so it was not pursued.

### Route search for an upper bound on Δ(B_4^ex) (priority 2) — obstruction quantified
- **S = 2 → S = 4 comparison.** Any vertex-cancellation or positivity comparison between B_2^ex and B_4^ex expands in the band kernel k_(2,4] = Σ_{s=3,4}. Its coincident-antipodal vertex value is 1.3398 (numeric), essentially γ_2 ≥ 1.34313 (arb lower bound, Addendum 4), and the first-order sum is 32 × 1.34 ≈ 43 ≫ 1. A pointwise comparison needs ε_2 = 48.1. **No S = 2 → S = 4 transfer of Δ(B_2^ex) ≤ 3.589 is possible by these tools.** U(1)-true obstruction (structure); numbers SU(2).
- **Monotonicity in S.** No structural monotonicity: B_S^ex = K_S m K_S ⋯ is not a compression of B, and K_S is not positive. Data: Δ_CS 3.29 → 3.79 (S = 2 → 3; the computed, older model; numeric) and Δ(B_2^ex) ≤ 3.589 (rigorous*). An extrapolation to Δ(B_4^ex) ≈ 4.3–4.6 sits below 5.4964 with about 1 unit of room, but that is **conjectural**.
- **S = 3 route.**
  - **γ_3 ≤ 0.103** — rigorous (arb), with J/I ∈ [−0.0995, 0.103], against the arb lower bound 0.099019. Same radial machinery (b = 0); rig_gamma3.py, 12.7 s CPU, 228 MiB. U(1)-false.
  - The depth-1 rule fails anyway: with ε_3 ≤ 6.657, E_3 ≈ 6.8e3 even with γ2_3 = 0.0029, because the orphan term F_start ≈ 47 dominates. Cauchy–Schwarz γ2_3 is only ≤ 1.
  - The depth-2 block route (first order 0.262, Addendum 4) remains **conjectural**.
  - The S = 3 model certificate is a 27,000-dim Gram (30 features per link). Even one Z2×Z2 block, about 6,750² complex64 = 0.36 GB, plus eigh workspace sits at the 1 GiB cap. A march needs tens of steps × 4 blocks, at about 3e11 flops per eigh single-threaded. **Not feasible on the box as a march; the S = 3 tail is not closed either.**
- **Reduced representation (S = 4).** 55 features per link, so the Gram with 3 free links is 166,375-dim. Z2×Z2 brings it to about 41.6k per block, which is 13.8 GB complex64 dense. That is out of reach by more than an order of magnitude.
- **Conclusion.** The chain is now rigorous conditional on Δ(B_4^ex) ≤ 5.4964. No box-sized route to that bound was found. The cheapest complete route is an S = 4 march at workstation or cluster scale, or the S = 3 route if the depth-2 block lemma is proved and a ~27k-dim march is run off-box.

### Status table (Addendum 6)
| item | status | U(1) |
|---|---|---|
| Lemma P (periodic verification) | proved | U(1)-false (use) |
| great-circle reduction for γ2 | proved | U(1)-false |
| γ2_4 ≤ 4.0e-4 (also 5e-4, 1e-3) | rigorous (arb + arb tables) | SU(2) |
| γ2_4 ≥ 4.98825011e-5 (corrects 1.171e-5) | rigorous (arb), lower bound | SU(2) |
| E_4 ≤ 0.19824; Δ(B) ≤ Δ(B_4^ex) + 0.8036 | rigorous | method U(1)-true |
| Δ(B_4^ex) ≤ 5.4964 (needed for 6.30) | **open** | – |
| γ_3 ≤ 0.103 | rigorous (arb) | SU(2) |
| S = 3 depth-1 E_3 ≈ 6.8e3 (fails) | rigorous arithmetic on rigorous inputs | U(1)-true method |
| S = 2 → 4 comparison obstruction (band 1.34) | numeric value; obstruction structural | U(1)-true |
| Δ(B_4^ex) ≈ 4.3–4.6 by extrapolation | conjectural | – |


## Addendum 7 (2026-12-10): S = 3 depth-2 block route — block lemma proved, block constants rigorous, route fails combinatorially (quantified)

Branch tail-s4-2026-12-10, on top of b77f0f22. Files: computations/p2opp_tail_s4_2026_12_10/{rig_block.py, rig_block_edge_S3.json, rig_block_end2_S3.json, design_b_block.py, pair_block_check.py, pair_block_check2.py, block_comb_S3.py, block_comb_S3.json}.

### Summary
- **Lemma K (convolution class): proved.** U(1)-false in its use (the curvature bookkeeping uses the SU(2)/S³ geometry); the statement holds on any compact group with a bi-invariant metric.
- **Lemma V2 (depth-2 block cancellation): proved.** U(1)-true framework (Fubini plus positivity, as in Lemma V).
- **Block constants at S = 3: rigorous (arb).** Edge: J/I ∈ [−0.0038, 0.0066], so γ_e,3 ≤ 0.0066. End-2: J/I ∈ [−0.0327, 0.0365], so γ_end2,3 ≤ 0.0365. SU(2).
  - Coincident values for comparison: 3.857e-3 and 0.0212. The class suprema are not tight, because C'(κ) contains Gaussians centred at π, which give 5.86e-3 (edge) and 0.0360 (end-2), numeric. So these certificates are within about 1.1× and 1.01× of what the radial class can give.
- **The S = 3 route fails at the combinatorial level, not at the block constants.**
  - With the Addendum-4 block types (vertex, edge, end-2, orphan), any admissible assignment has E_3 ≥ 8·γ_3·ε_3. That is ≥ 5.27 with the technique's constants (γ_3 ≥ 0.099019 arb, ε_3 = 6.657), or ≥ 5.15 with the float sup ε_3 = 6.498. The cause is the adjacent end-step pairs. This is a rigorous lower bound on what the technique can give; it says nothing about the model.
  - Optimal-cover enumeration over all |A| ≤ 3 (partial sums are lower bounds, since every c(A) ≥ 0):
    - rigorous constants: E_3 ≥ 22.75;
    - numeric constants: E_3 ≥ 8.97;
    - even with hypothetical end-pair and end-chain blocks at their numeric coincident values: E_3 ≥ 2.34 > 1.
  - The route needs cluster blocks of every shape, with multiplicative decay. Then the ideal numeric estimate is E_3 ≈ 0.340, which needs Δ(B_3^ex) ≤ 4.88. Conjectural.
- **Other structural ideas (spectral / transfer-operator, Lipschitz coarse certificate): quantified, and both fail on the box.** See the last section.

### Lemma K (convolution class) — proved
Let G be a compact Lie group with a bi-invariant metric, and let A, B > 0 be smooth with (log A)'' ≥ −a and (log B)'' ≥ −b along every unit-speed geodesic (a, b > 0). Put Φ(z) = ∫_G A(v)B(vz) dv. Then (log Φ)'' ≥ −ab/(a+b) along every unit-speed geodesic.

*Proof.*
1. The geodesics are t ↦ z0 e^{tX} with |X| = 1. Fix z0 and X, put Y = Ad(z0)X (also of unit length, since the metric is Ad-invariant), and fix c ∈ [0,1].
2. Substitute v = w e^{−ctY} (right Haar invariance). Then e^{−ctY} z0 = z0 e^{−ctX}, so
   Φ(z0 e^{tX}) = ∫ A(w e^{−ctY}) B(w z0 e^{(1−c)tX}) dw.
3. For fixed w, the two arguments run along geodesics at speeds c and 1−c. So the log of the integrand has t-second derivative ≥ −(a c² + b (1−c)²).
4. With c = b/(a+b) this equals −ab/(a+b) =: −κ. So each integrand times e^{κt²/2} is log-convex in t.
5. An integral of log-convex functions is log-convex. Hence Φ(z0e^{tX}) e^{κt²/2} is log-convex. ∎

Translates, inverses and twisted translates of k are isometric images, so they keep the same bound. G(u) = ∫H(y)k(y⁻¹u)dy is of the form Φ with A = H∘inv.

### Lemma V2 (depth-2 block cancellation) — proved; U(1)-true framework
Setting and notation as in Lemma V (Addendum 4): T_A has k_> on the steps of A and k elsewhere, and m is never truncated. A *block* β is a vertex set V_β with a set cov(β) ⊆ A of covered steps.

Admissibility:
- (i) Different blocks have disjoint vertex sets, and no vertex of one block is adjacent to a vertex of another.
- (ii) Every A-step incident to a vertex of β is in cov(β).
- (iii) The A-steps covered by no block (orphans) are incident to no block vertex.

Block types used:
- **Vertex v** (Lemma V): covers one incident step; the other incident step is not in A. Constant γ_S, from the class C'(3κ1).
- **Edge** for an interior step s = (a,i), 2 ≤ i ≤ 7: V = {(a,i−1),(a,i)}, cov = {s}; requires (a,i−1), (a,i+1) ∉ A.
  - The block integral is ∫∫F(u1)k_>(u1⁻¹u2)G(u2) = ∫k_>(z)Φ(z)dz, with Φ(z) = ∫F(v)G(vz)dv.
  - F and G are products of three full translates of k, so each has Hessian ≥ −3κ1.
  - By Lemma K, Φ ∈ class(1.5κ1).
- **End-2** for an end step s = (a,1) (and the mirror at slice 8): V = {(a,1),(a,2),(a−1,1),(a+1,1)}, cov = {s}; requires A ∩ {(a,2),(a,3),(a±1,1),(a±1,2)} = ∅.
  - u = u_(a,1) appears in exactly four factors: k_>(x⁻¹u) and one full kernel to each of y1 = (a,2), y2 = (a+1,1), y3 = (a−1,1).
  - Each y_j has three further full kernels, to fixed non-block vertices. On Z/4, (a±1,1) are not adjacent to each other, and both meet the fixed vertex (a+2,1).
  - So the block integral is ∫k_>(x⁻¹u)∏_j G_j(u)du, with G_j = H_j ⋆ k, where H_j has Hessian ≥ −3κ1 and k has Hessian ≥ −κ1.
  - By Lemma K each G_j is in class(0.75κ1), so the product is in class(2.25κ1).

Statement: |T_A(x,y)| ≤ ∏_β γ_β · ε_S^{n0} · B(x,y), where n0 is the number of orphans.

*Proof.*
1. Fix all variables outside the blocks. By (i)–(iii), the integrand factors as ∏_β F_β(u_{V_β}) × R. Factors from a block vertex to a fixed vertex belong to F_β; R contains no block variable.
2. For each block, |∫F_β| ≤ γ_β ∫F_β^{exact}. For the edge and end-2 blocks this holds by the reduction above together with the radial reduction and the dual certificate (Addendum 5, Steps 1–3). Those steps use only Φ > 0 smooth with Hessian ≥ −κ along geodesics, centred at the k_> centre.
3. |R| ≤ ε^{n0} R^{exact}, since all other factors are positive (k ≥ k_min > 0).
4. Integrate the remaining variables. ∎

### Rigorous block constants (rig_block.py; arb, prec 110; N = 131072 cells; κ1 ≤ 1.66872 rigorous)
Verification functions are w = a + b p, with b piecewise linear on 17 exact-decimal knots (float-designed by design_b_block.py, then checked in arb).

| block, S = 3 | κ | certified J/I range | coincident value | Gaussian-at-π class lower bound (numeric) | CPU / RSS |
|---|---|---|---|---|---|
| edge | 1.5κ1 = 2.50308 | [−0.0038, **0.0066**] | 3.857e-3 | 5.86e-3 | 5.2 s / 75 MiB |
| end-2 | 2.25κ1 = 3.75462 | [−0.0327, **0.0365**] | 0.0212 | 0.0360 | 5.1 s / 75 MiB |

Status: rigorous (arb), SU(2); method U(1)-false.

- The float design was first done at 2048 cells and was over-optimistic (edge 6.39e-3, end-2 0.0360 failed in arb); a re-check at 16384 cells fixed the targets.
- Second moments (Cauchy–Schwarz γ2 of the blocks) were not certified: the CS bound fails at 0.02 / 0.1, and the route fails before second moments matter.
- S = 4 block constants were not run; they are not needed (see below).

### Combinatorics: E_3 for the block route (block_comb_S3.py)
For each A, take the minimal c(A) over all admissible block assignments (exhaustive search). E_3 = Σ_{A≠∅} c(A) ≥ any partial sum.

**Proposition (technique obstruction; rigorous arithmetic, U(1)-true structure).**
- Take A = {(a,1),(a+1,1)}, two adjacent end steps.
- Each step has a single free endpoint, the slice-1 vertex, and these two vertices are adjacent. So at most one of them lies in a vertex block.
- End-2 at either step is excluded by its hypothesis (the other step is in A).
- So c(A) ≥ γ_3·ε_3. Eight such A (4 per end) give E_3 ≥ 8γ_3ε_3 ≥ 5.27, or ≥ 5.15 with the float sup ε_3 = 6.498.

Order-by-order sums of the optimal c(A) (numeric arithmetic; exhaustive over |A| ≤ 3):

| constants | order 1 | order 2 | order 3 | E_3 ≥ |
|---|---|---|---|---|
| rigorous (v 0.103, γ2_v ≤ 1 (CS), edge 0.0066, end-2 0.0365, ε 6.657) | 0.4504 | 11.85 | 10.45 | 22.75 |
| numeric coincident (v 0.0990, γ2_v 7.99e-3, edge 3.857e-3, end-2 0.0212) | 0.2622 | 6.060 | 2.644 | 8.97 |
| numeric + hypothetical end-pair (4.77e-3) and end-chain-3 (1.69e-4) blocks | 0.2622 | 0.8254 | 1.250 | 2.34 |

Even with the hypothetical blocks, order 2 is still dominated by close pairs, where the cheap blocks are excluded and the cover falls back to two vertex blocks (γ_v² ≈ 0.0098):
- end step with step 3 on the same link: 52 pairs × 0.0098 = 0.51;
- end step with step 2 (γ2_v): 28 × 0.0080 = 0.22;
- end with far end (end-2 × vertex): 90 × 0.0021 = 0.19;
- distance-3 pairs: 318 × 3.8e-4 = 0.12;
- adjacent end pairs: 8 × 0.0048 = 0.04.

Order 3 exceeds order 2. With fixed local block types the expansion behaves like (1 + γ_v)^{#crowded steps}, so it does not converge to anything small.

**Numeric pair / cluster values** (pair_block_check*.py, coincident configuration, x = −e (worst), S = 3; class-function convolution, 20000-point quadrature):
- vertex 0.09902;
- end pair (both k_>) 4.770e-3;
- end chain-3 1.69e-4;
- vertex γ2 at x = y = −e: 7.99e-3.

The end pair is **not multiplicative**: 4.77e-3 ≈ γ_v²/2, against end-2² = 4.5e-4. Numeric, SU(2).

**What would be needed (conjectural).** A polymer / cluster bound c(A) ≤ ∏_{s∈A} δ_s for all A. It would need merged blocks for every cluster shape, each with a rigorous constant from a class argument on SU(2)^n (not available: Lemma K is one-dimensional in the convolution variable, and two signed k_> factors in one block do not reduce to a radial profile).
- With ideal numeric cluster values: Z_end = 1 + 4(0.0212) + 2(0.0212)² + 4(4.77e-3) + 4(1.69e-4) = 1.10545 per end, and the interior factor (1.003857)^24. So E_3 ≈ 0.3403, the shift is 1.418, and **Δ(B_3^ex) ≤ 4.882** would be needed.
- With the rigorous edge and end-2 constants and the numeric pair: E_3 ≈ 0.5987, shift 2.764, and **Δ(B_3^ex) ≤ 3.536** would be needed.
- Status: conjectural (the cluster lemma is not proved).

### Δ(B_3^ex) requirement and S = 3 certificate plausibility
- Comparison data (numeric, earlier addenda): S = 3 code-model sampled 4-point Δ = 3.230; Δ_CS = 3.79 (older S = 3 model); Δ(B_2^ex) ≤ 3.589 (rigorous*).
- Under the ideal cluster scenario (≤ 4.88) there is about 1.1–1.6 of room. Under rigorous-constant blocks (≤ 3.54) there is no reliable room.
- The S = 3 model certificate is a 27,000-dim Gram (≈ 2.2 GB with the Z2×Z2 blocks): workstation scale, off-box.
- **Verdict: an S = 3 certificate is plausible off-box only if a cluster-expansion lemma for multi-k_> blocks is proved first.** Without one, the S = 3 tail is not closed, even in principle, by depth-2 blocks.
- The S = 4 route (Δ(B_4^ex) ≤ 5.4964 needed, E_4 ≤ 0.19824 rigorous) stays the better target.

### Other structural ideas for Δ(B_S^ex), quantified
1. **Spectral / transfer operator.**
   - Write B = K^{1/2} T'^7 K^{1/2}, with T' = K^{1/2} m K^{1/2} ≥ 0. Then B(x,y) = Σ_j λ_j^7 g_j(x)g_j(y). The rank-one part has Δ = 0, so Δ(B) ≤ 2 log((1+η)/(1−η)) with η = sup|B/(λ0^7 g0⊗g0) − 1|. Closing 6.30 needs only η ≤ 0.918.
   - Bounding η without individual modes uses Cauchy–Schwarz with Σ_j λ_j² g_j(x)² = (KmKmK)(x,x), a low-dimensional diagonal integral, and the trace bound λ1^p ≤ Tr(T'^p) − λ0^p (periodic p-slice integrals). Together: η ≤ (λ1/λ0)^5 · sup_x (KmKmK)(x,x)/(λ0² g0(x)²).
   - In the m ≡ 1 analogue (heuristic, numeric): (λ1/λ0)^5 = 0.473^5 = 0.024, and the diagonal factor is ≈ (Σ_s (s+1)^4 w^{2s(s+2)})^4 ≈ 1.5e3, so η ≈ 35. That fails by about 40×.
   - The exact mode sum gives η ≈ 0.17 there, but it needs the eigenfunctions, which is the full Gram again.
   - U(1)-true structure; numbers heuristic.
2. **Lipschitz coarse certificate.**
   - |∇_x log B| ≤ sup|∇ log k| per boundary link, since log B is a log of a positive average (proved, U(1)-true). Here sup|d log k/dθ| ≈ 3.30 (numeric) and k_max/k_min ≈ 520.
   - The 4-point Δ lives on a ≈ 42-dimensional configuration space (48 minus the global left/right SU(2)).
   - A mesh error of 0.1 on Δ needs h ≈ 1.9e-3, which is about 10^135 cells. Even a 1-D reduction to the worst direction lacks a proof of where the sup sits.
   - Not viable. U(1)-true obstruction.
3. **Birkhoff contraction.** Δ(K) per link is 2 log(k_max/k_min) ≈ 12.5, so 50 for 4 links. tanh(Δ/4) ≈ 1, so there is no contraction from crude factors. Not viable (numeric).

### Status table (Addendum 7)
| item | status | U(1) |
|---|---|---|
| Lemma K (convolution class ab/(a+b)) | proved | statement general; use U(1)-false |
| Lemma V2 (depth-2 blocks: edge, end-2) | proved | U(1)-true framework |
| γ_e,3 ≤ 0.0066 (J/I ∈ [−0.0038, 0.0066]) | rigorous (arb) | SU(2) |
| γ_end2,3 ≤ 0.0365 (J/I ∈ [−0.0327, 0.0365]) | rigorous (arb) | SU(2) |
| E_3 ≥ 5.27 for any Addendum-4-type assignment | rigorous arithmetic (technique obstruction) | U(1)-true |
| E_3 ≥ 22.75 / 8.97 / 2.34 (orders ≤ 3; three constant sets) | numeric arithmetic on stated constants | U(1)-true method |
| end-pair 4.77e-3, chain-3 1.69e-4, γ2_v 7.99e-3 (coincident) | numeric | SU(2) |
| ideal cluster E_3 ≈ 0.340, needs Δ(B_3^ex) ≤ 4.882 | conjectural | – |
| S = 3 tail closed | **no** | – |
| spectral (CS) route: η ≈ 35 vs 0.918 needed (m ≡ 1 heuristic) | numeric/heuristic obstruction | U(1)-true |
| Lipschitz coarse certificate: ~10^135 cells | obstruction (numeric) | U(1)-true |

CPU/RAM this addendum:
- rig_block runs: 5.2 s and 5.1 s CPU, 75 MiB each.
- design_b_block: 4 × ~55 s, 72 MiB.
- block_comb_S3 (|A| ≤ 3): 2 s, 11 MiB.
- Quadrature checks: < 10 s each.
- All runs single-threaded, nice 19, ulimit -v 1 GiB.


## Addendum 8 (2026-12-10, 07:32 PT onwards): absorbed-L1 blocks (Lemma V3) — E_4 ≤ 0.0181 rigorous, S = 4 model target relaxed to Δ(B_4^ex) ≤ 6.227; S = 3 still fails; Gram-free routes quantified; S = 4 certificate sized for a 64 GiB / 16-core Mac

Branch tail-s4-2026-12-10 (on 96d5dbff). Files: computations/p2opp_tail_s4_2026_12_10/{rig_epsl1.py, rig_epsl1_S3.json, rig_epsl1_S4.json, rig_block_edge_S4.json, rig_block_end2_S4.json, block_comb_hybrid.py, block_comb_v3.py, block_comb_v3_S4*.json, block_comb_v3_S3*.json, design_b_cd.py, check_b_design.py}.

### Summary
- **Lemma V3 (two-stage integration: cancellation blocks, then absorbed L1 vertices): proved.** U(1)-true framework. The constants are SU(2) (radial machinery, U(1)-false use).
  - New constant ε_L1(κ) = sup over C'(κ) of ∫|k_>|Φ / ∫kΦ. It replaces the pointwise ε_S for every A-step whose free endpoint can be integrated after the cancellation blocks.
  - Rigorous (arb), at κ = 3κ1: **ε_L1,4 ≤ 0.0198** (Gaussian-at-π lower bound 0.019667, so tight to 0.7%). **ε_L1,3 ≤ 0.254** (lower bound 0.2534). The pointwise values are 0.6391 and 6.657.
- **S = 4 depth-2 block constants: rigorous (arb).** Edge J/I ∈ [−3.2e-4, 2.4e-4]; end-2 J/I ∈ [−9.7e-4, 6.0e-4].
- **E_4 ≤ 0.018142 (rigorous, exact rational arithmetic plus one float order with a 1e-9 margin).** Hence **Δ(B) ≤ Δ(B_4^ex) + 0.07258**, and closure against 6.30 needs only **Δ(B_4^ex) ≤ 6.2274**, i.e. h ≤ tanh(6.2274/4) = 0.91491. This replaces E_4 ≤ 0.19824, the shift 0.8036 and the target 5.4964 (h ≤ 0.87962).
  - The bound is two-sided: |B_4^ex/B − 1| ≤ E_4 pointwise, so also Δ(B_4^ex) ≤ Δ(B) + 0.0726. The S = 4 model is within 0.073 of the exact kernel in Δ.
- **S = 3: fails even with L1 blocks.** With rigorous constants the optimal-cover order sums are 0.4504, 0.8733, 1.4426 (so E_3 ≥ 2.77 for this method). With numeric best-case constants they are 0.2622, 0.5644, 0.2348 (≥ 1.06). See below.
- **A true cluster lemma (joint cancellation of several k_> in one block) is not available non-abelianly.** The obstruction is quantified below; it is U(1)-false (the abelian analogue holds).
- **Gram-free rigorous bounds on Δ(B_S^ex): none found.** Three routes are quantified (Hilbert-metric monotonicity, Lipschitz test sets, semi-convexity).
- **S = 4 exact-compression certificate on a 64 GiB / 16-core Mac: sized.** A direct port of the S = 2 march is infeasible (≈ 50–110 days). A restructured version (iterative T-modes, U(1)/Z2×Z2 blocks, exploiting the new large margin c = 0.9149) is plausibly 2–5 days, contingent on a box-sized margin pilot. Details at the end.

### Lemma V3 (absorbed L1 vertices) — proved; U(1)-true framework
Setting as in Lemmas V and V2. Fix A. An admissible two-stage assignment consists of:
- (a) Cancellation blocks β (vertex, vertex2, edge, end-2 of Lemma V2) with vertex sets V_β, pairwise disjoint and non-adjacent, satisfying V2(ii): every A-step incident to a vertex of β is covered by β.
- (b) A set X of absorbed vertices with X ∩ (∪V_β) = ∅ and X pairwise non-adjacent. Each x ∈ X carries one designated A-step s_x incident to x, whose other endpoint c_x lies outside ∪V_β ∪ X (slice 0 or 8, or an unused vertex). The other incident step o_x of x is either not in A, or is covered by a single-step vertex block at the far endpoint of o_x.
- (c) Each block β is adjacent to at most one x ∈ X, and each x is adjacent to at most one vertex of each β.
- (d) The remaining A-steps (orphans) are incident to no vertex of ∪V_β ∪ X.

Statement: |T_A(x,y)| ≤ ∏_β γ_β · ε_L1(3κ1)^{|X|} · ε_S^{n0} · B(x,y).

*Proof.*
1. Fix all variables outside W = ∪V_β ∪ X. Every factor has ≤ 2 variables. By (a)–(d) the factors touching W are of five kinds:
   - internal to one block;
   - block–fixed;
   - block–x (at most one per pair, by (c); it is a full kernel, or k_>(o_x) with centre x when o_x is covered by the vertex block at its far end);
   - x–fixed (s_x and full kernels);
   - none between two blocks or two X-vertices.
2. **Stage 1.** With u_X fixed, each block integrand is exactly a Lemma-V2 block whose fixed neighbours include u_x. So |∫F_β| ≤ γ_β Ĝ_β, where Ĝ_β = ∫F_β^ex > 0 depends on at most one x (by (c)).
3. Hence |T_A| ≤ ∏γ_β ∫ ∏_{x∈X} [ |k_>(c_x⁻¹u_x)| Ψ_x(u_x) ] du_X × |R|. Here Ψ_x = H_x ∏_{β~x} Ĝ_β, and H_x is the product of x's full kernels to fixed vertices. The X-integrals decouple, because X is independent and each Ĝ_β sees one x.
4. **Class of Ψ_x.** Each Ĝ_β is of Lemma-K form ∫F'(u_y) k(rel(u_y, u_x)) du_y, with y the unique vertex of β adjacent to x:
   - vertex or vertex2 block: F' is 3 kernels, so κ_β = 3·1/(3+1)κ1 = 0.75κ1;
   - edge block: F' is 2 kernels times (k ⋆ 3 kernels), so 2.75κ1, giving κ_β = 2.75/3.75 κ1 = 0.733κ1;
   - end-2 block (x adjacent to one y_j): F' is 2 kernels times k ⋆ (1 + 2·0.75)κ1, so 2.714κ1, giving κ_β = 0.731κ1.
   - x has 4 factors, one of which is s_x, so Ψ_x ∈ C(n_x κ1 + Σ_β κ_β) ⊆ C(3κ1). The classes are nested in κ.
5. **Stage 2.** The radial reduction about c_x (Addendum 5, Steps 1–2) and the one-sided dual certificate with M = (ε k − |k_>|) sin²θ give ∫|k_>(c_x⁻¹u)|Ψ_x ≤ ε_L1 ∫k(c_x⁻¹u)Ψ_x.
6. The orphans lie in R with |k_>| ≤ ε_S k. Everything left is the exact positive integrand; integrating gives B. ∎

Remarks:
- The absorbed vertex needs no cancellation, only positivity of the remaining weight. That is why it can sit next to cancellation blocks, which an ordinary vertex block cannot.
- In U(1) the same proof works with Prékopa (U(1)-true framework); only the numerical constants are SU(2).

### Constants (rigorous, arb, prec 110; κ1 ≤ 1.66872; 131072 radial cells)
| constant | κ | certified | class lower bound (Gaussian, numeric) | coincident | CPU / RSS |
|---|---|---|---|---|---|
| ε_L1,4 | 3κ1 | ≤ 0.0198 | 0.019667 | – | 4 s / 75 MiB |
| ε_L1,3 | 3κ1 | ≤ 0.254 | 0.2534 | – | 4 s / 75 MiB |
| edge, S = 4 | 1.5κ1 | J/I ∈ [−3.2e-4, 2.4e-4] | 1.35e-4 (pos.), 7.6e-5 (neg.) | 4.58e-5 | 5 s / 75 MiB |
| end-2, S = 4 | 2.25κ1 | J/I ∈ [−9.7e-4, 6.0e-4] | 8.73e-4 (neg., at π), 4.54e-4 (pos.) | 4.55e-4 | 5 s / 75 MiB |

- The b-knots were designed by coordinate descent (design_b_cd.py) and Powell (design_b_block.py), re-checked in float at 16384 cells, and then certified in arb. Knots are stored in the json files.
- A certificate at κ' ≥ κ is valid at κ (nested classes). So the vertex bound γ_4 ≤ 3.45e-3 also caps both block constants.

### E_4 (block_comb_v3.py; exhaustive optimal two-stage assignment per A)
E_4 ≤ Σ_{n≤3} O_n (exact rationals) + O_4 (float, ×(1+1e-9)) + Σ_{n≥5} R_n. Here R_n are the degree-n coefficients of the Addendum-4 rule polynomial F(t)²(1+2γt+γ2t²)^6 − 1, which is admissible for every A.

Constants: γ_4 ≤ 0.00345, γ2_4 ≤ 0.0004, edge ≤ 0.00032, end-2 ≤ 0.00097, ε_4 ≤ 0.6391, ε_L1,4 ≤ 0.0198 (all rigorous).

| order n | 1 | 2 | 3 | 4 | ≥ 5 (rule tail) | E_4 |
|---|---|---|---|---|---|---|
| sum | 0.01544 | 0.0018527 | 6.078e-5 | 4.13e-6 | 7.840e-4 | **0.0181417** |

- Shift: 2 log((1+E)/(1−E)) = **0.072575**. Needed: **Δ(B_4^ex) ≤ 6.22743** (h ≤ 0.91491).
- For comparison:
  - Addendum-4/6 rule alone: E_4 = 0.19824 (target 5.4964);
  - depth-2 blocks without L1 (orders ≤ 3 exact plus rule tail; block_comb_hybrid_S4_noL1.json): E_4 ≤ 0.04183, where order 2 is 0.02187, dominated by adjacent end pairs at γ_4·ε_4.
- What dominates now: first-order end-2 (8 × 9.7e-4 = 0.0078) and edge (24 × 3.2e-4 = 0.0077), then the rule tail (orders ≥ 5).
- CPU: 45 s, 12 MiB (orders ≤ 4).
- Status: rigorous (arb constants; exact arithmetic; float order 4 with margin). The method is U(1)-true; the constants are SU(2).

### S = 3 with L1 blocks — fails (quantified)
| constants | order 1 | order 2 | order 3 | E_3 ≥ |
|---|---|---|---|---|
| rigorous (v 0.103, γ2 ≤ 1 (CS), edge 0.0066, end-2 0.0365, ε 6.657, ε_L1 0.254) | 0.4504 | 0.8733 | 1.4426 | 2.77 |
| numeric best case (v 0.099, γ2 7.99e-3, edge 3.857e-3, end-2 0.0212, ε 6.498, ε_L1 0.2534) | 0.2622 | 0.5644 | 0.2348 | 1.06 |
| hypothetical ε_L1 = 0.05, numeric rest | 0.2622 | 0.1857 | 0.0660 | 0.51 |

- Order sums are lower bounds for the method (every c(A) ≥ 0).
- The Addendum-4 rule cannot supply a tail at S = 3 (its polynomial sums to 1.7e8, because ε_3 > 1), so even a successful low-order sum would not give a rigorous E_3.
- Close pairs dominate: the end step with steps 2–3 on the same link, and adjacent end steps. They need either a rigorous γ2_v,3 ≲ 0.01 (Cauchy–Schwarz gives only 1) or ε_L1,3 ≲ 0.05 (certified 0.254, tight). **S = 3 is not closable with the available constants.** The S = 4 route is strictly better.

### Why no true cluster lemma (joint cancellation of several k_>) — U(1)-false obstruction
- Lemma K works because, along a geodesic z0 e^{tX}, one can move the integration variable along a geodesic so that both factors stay on geodesics.
- For a block with several integrated vertices joined by temporal factors k(u_i⁻¹u_j) and plaquette factors k(u_a u_b⁻¹), a simultaneous choice needs Ad(u_i⁻¹u_j)X_j ∥ X_i on temporal edges and X_a ∥ X_b on plaquette edges. Around a lattice square this is generically inconsistent: non-abelian holonomy.
- Tree-shaped blocks are fine, and that is exactly what Lemma V3 uses (blocks attached to absorbed vertices by single factors).
- A joint cancellation of two signed k_> factors also needs a 2-D profile class and a 2-D dual certificate (a PDE inequality on [0,π]²). The class exists only with a commutator correction |∇log k|·|[X1,X2]| (|∇log k| ≤ 3.30, numeric) in the 2×2 Hessian bound.
- In U(1) everything commutes, Prékopa–Leindler gives Schur-complement class bounds for any marginal, and the cluster lemma reduces to n-D dual certificates. So the obstruction is U(1)-false.
- Quantified need at S = 3: the numeric end-pair value is 4.77e-3 ≈ γ_v²/2, not multiplicative (end-2² = 4.5e-4). Multiplicative per-step factors would have to be ≥ 0.069 at the end slice, giving E_3 ≥ (1.069)^8 − 1 ≈ 0.70 from the ends alone. That would need Δ(B_3^ex) ≤ 2.83, below the sampled 3.23. **So even an ideal multiplicative cluster lemma would not close S = 3** (numeric, conjectural-level reasoning).

### Gram-free bounds on Δ(B_S^ex) — none found (quantified)
1. **Hilbert-metric monotonicity (proved, U(1)-true).**
   - For positive kernels, Δ(PQ) ≤ min(Δ(P), Δ(Q)): columns of PQ are mixtures of columns of P.
   - k_4 ≥ (1 − ε_4)k > 0 (rigorous), so B_4^ex is positive and Δ(B_4^ex) ≤ Δ(K_4) ≤ 4 · 2 log(max k_4 / min k_4) = 4 · 11.54 = 46.2 (numeric max 4.5515, min 0.01422). That is 7× above 6.23.
   - Birkhoff contraction tanh(Δ(K)/4) ≈ 1 − 1e-10 per factor; m is diagonal and does not contract. Not viable.
2. **Finite test set + Lipschitz (structure used).**
   - |∇_x log B| ≤ sup|∇log k| per boundary link (proved: log of a positive mixture of translates). Numeric constant 3.30.
   - With the new target the Δ-margin is about 6.23 − 3.2 ≈ 3.0. A 4-point Δ error ≤ 3.0 needs per-link radius δ ≤ 3.0/(4 points · 4 links · 2 terms · 3.30) = 0.028.
   - Even after the reduction lemma (link 0 at q(ψ), 3 free links), that is about (2π²/(4.19 · 0.028³))³ ≈ 1e16 configurations × 50 ψ-samples, each needing the S = 4 T-modes. Infeasible by more than 10^10.
3. **Semi-convexity.** Hess_x log B ≥ −κ1 per link (proved). The cross-ratio involves differences of semi-convex functions, so there is no one-sided control of the maximum. Not viable.
4. **Spectral / Cauchy–Schwarz** (Addendum 7): η ≈ 35 against 0.918 needed. Not viable.

**Useful structural consequence.** The certificate target is now h ≤ 0.9149, against an expected sup h ≈ tanh(3.2/4) ≈ 0.66 (sampled Δ ≈ 2.75–3.23). The certificate margin is therefore far larger than in the S = 2 march (c = 0.715). The sizing below exploits this.

### Sizing an S = 4 exact-compression certificate for a 64 GiB / 16-core Mac (not run)
Counts (exact enumeration, /tmp/blk.py logic; numbers here):
- Per-link features d = 55 (s ≤ 4). T_ex acts on 55⁴ = 9,150,625 states in 545 charge blocks (Q_L, Q_R). The largest is 124,325 (dense complex128: 230 GiB; all blocks: 8.65 TB). **Dense eigh of T, as in kern.py, is impossible.**
- Intermediate cutoff for the exact compression: S' = S + 2 = 6 (same tail as S = 2, S' = 4) or S' = 8. Per link 140 / 285 features. The largest charge sector of a 4-link intermediate vector is 2.7e6 / 2.9e7 entries (0.04 / 0.43 GiB complex128). **Matrix-free T-matvecs fit easily.**
- Number of T-modes kept (λ^8 ≥ cut·λ0^8): heuristic count by K-weights. Σ_a s_a(s_a+2) ≤ 10.4 for cut 1e-9 gives ≈ 405 modes; cut 1e-12 gives ≈ 1.1e3. Each is computed per charge block by Lanczos/LOBPCG.
- Free-link Gram: 55³ = 166,375.
  - ψ = 0 slice (single U(1) charge blocks): largest 15,735, i.e. 1.84 GiB complex64 / 3.69 GiB complex128.
  - ψ > 0: Z2×Z2 stabiliser, about 4 blocks of ≈ 41.6k (estimate). That is 12.9 GiB complex64 / 25.8 GiB complex128 per block, and 51.6 GiB complex64 for a full dual (it must be streamed block by block from SSD; about 52 GB per dual on disk).

Memory per job on the Mac:
- ADMM on one 41.6k block in complex64: C block 12.9, S/U 12.9, plus eigh workspace (eigenvectors 12.9 plus about 12.9). That is ≈ 52 GiB peak: borderline. With partial-spectrum zheevr (only the negative part) ≈ 39 GiB.
- Verification λ_min: float64 is required, since n·u at complex64 ≈ 1e-2 is far above the margins. Shifted Cholesky/LDLᵀ in place on 25.8 GiB complex128 gives ≈ 30 GiB peak. The Cholesky backward-error allowance n·u‖A‖ ≈ 2e-11 is far below the margins.

Time (16-core Apple-silicon class; assumed effective 0.3–0.6 TFLOP/s complex64 eigh, 0.2–0.4 TFLOP/s float64 Cholesky):
- eigh of a 41.6k complex block ≈ 1.2e15 flop ≈ 35–65 min. Shifted complex Cholesky ≈ 2e14 flop ≈ 8–16 min.
- **Direct port of the S = 2 march** (about 31 ADMM steps as in the c = 0.68 march, about 20 iterations × 4 blocks each): ≈ 40–85 h per step, i.e. **≈ 50–110 days. Infeasible.**
- **Restructured route:**
  - (i) T-modes by matrix-free Lanczos per charge block, 1–2 days (dominant new cost; about 10³ modes, each matvec 4 plaquette contractions at about 1e11–1e12 flop).
  - (ii) ψ = 0 slice ADMM in U(1) blocks (≤ 15.7k): a few hours.
  - (iii) transport-only march: the λ_min of S + P_V(G(ψ) − S) per ψ-sample is ≈ 4 × 12 min ≈ 0.8 h with Cholesky. If the c = 0.9149 margin gives transport radii ≳ 0.1 (versus 0.03–0.09 at c = 0.715), that is about 20–60 samples ≈ 16–48 h, with ADMM fallback only where transport fails.
  - **Total ≈ 2–5 days** (conjectural, contingent on the margin).
- Disk: a few duals of 52 GB (keep only the current one), T-modes about 1e3 × 124k × 16 B ≈ 2 GB per block, and the C(ψ) blocks streamed.

Code changes needed (starting from p2opp_slice_tail_2026_12_02 and kern.py / p2opp_gap_transfer texb.py):
1. **Feature basis.** Replace d = 14 hard-coding (to_T / from_T reshapes 14^6, Pi1 on 196 = 14², mode_tensor shape (14,)*4, FP.phis) by d = 55, with Pi1 on 55² = 3025 and moment span rank 285 per link (s ≤ 8 products).
2. **T-modes.** Replace the dense eigh in Kern.__init__ (and ex_block, which reads precomputed texb_SP4.bin) by a matrix-free exact-compression matvec, P f01 Π f12 Π f23 Π f_tw P at S' = 6 or 8 per charge sector, plus block Lanczos for the top modes. Keep the dropped-mode tail allowance (tail/n · I in gc_blocks) from the Lanczos residuals.
3. **Symmetry blocks at ψ > 0.** Implement the Z2×Z2 projectors (the current ψ > 0 code is full-space 2744). Build C(ψ) and S block by block, with memory-mapped storage.
4. **Solvers.** ADMM with partial eigensolves (zheevr range) or a low-rank-plus-diagonal dual ansatz. Use G's low rank (about 10³ modes plus the tail multiple of I).
5. **Verification.** A float64 shifted-Cholesky λ_min test per block with an explicit backward-error allowance, replacing full eigvalsh. Keep the Weyl/residual terms of psi_check.
6. **Twists.** As in Addendum 3, this is centre twist only. If all 36 twist centres are needed, multiply (iii) by up to 36. The new margin also enlarges the twist-transport radius.
7. **Pilot first (box-sized, recommended).** Rerun the S = 2 ex ψ = 0 slice certificate and two ψ > 0 steps at c = 0.9149 instead of 0.715 (2744-dim, ≈ 700 MiB, about 1 CPU-h). Measure how λ_min and the transport radius scale with c. This decides between the 2–5 day and the infeasible scenario. Not run here: the old dual npz checkpoints are no longer in the worktree, so it needs a fresh ψ = 0 ADMM.

### Status table (Addendum 8)
| item | status | U(1) |
|---|---|---|
| Lemma V3 (two-stage: cancellation blocks + absorbed L1 vertices) | proved | U(1)-true framework |
| ε_L1,4 ≤ 0.0198, ε_L1,3 ≤ 0.254 (κ = 3κ1) | rigorous (arb) | SU(2) |
| edge_4 J/I ∈ [−3.2e-4, 2.4e-4]; end-2_4 J/I ∈ [−9.7e-4, 6.0e-4] | rigorous (arb) | SU(2) |
| E_4 ≤ 0.0181417; Δ(B) ≤ Δ(B_4^ex) + 0.072575 (and the reverse) | rigorous | method U(1)-true |
| Δ(B_4^ex) ≤ 6.22743 (h ≤ 0.91491) needed | **open** | – |
| S = 3 with L1: E_3 ≥ 2.77 (rigorous constants), ≥ 1.06 (numeric best case) | numeric arithmetic on stated constants | U(1)-true method |
| joint multi-k_> cluster lemma | not available (holonomy obstruction) | U(1)-false obstruction |
| Gram-free Δ bounds (monotonicity 46.2; Lipschitz ~1e16 configs; semi-convexity) | obstructions quantified | U(1)-true |
| Mac sizing: direct port 50–110 days; restructured 2–5 days | estimate (conjectural; needs the margin pilot) | – |


## ADDENDUM 9 (10 Dec, PT): box margin pilot at c = 0.9149 (S = 2 exact compression), twist-centre count, Mac verdict

All numbers are from the s<=2 float exact-compression model (P2OPP_MODEL=ex), centre twist, link 0 on the off-diagonal slice. Pilot driver: computations/p2opp_tail_s4_2026_12_10/pilot_margin.sh, pilot_cont.sh, pilot_cont2.sh; data in computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149 (npz not committed). All of this is U(1)-true (the slice certificate uses the gauge lemma; no U(1) fixing of the charge is assumed beyond what Addenda 3 and 8 already use).

### A. Pilot: psi = 0 slice certificate at c = 0.9149 (rigorous* float; U(1)-true)
- Fresh solve (G 23 CPU-s / 329 MiB; vbuild 7 s; ADMM chunks of 1100 CPU-s at 456 MiB RSS, one thread, nice 19). No warm start (old duals are gone).
- **Certified at iteration 12540** (about 6.9e3 CPU-s, 1.9 CPU-h): verify_admm.json certified = true, lmin = 2.1926e-7, eig_err 1.6e-14, resid_F 8.9e-16, g_lower 6.0e-4. Statement: h <= 0.9149 for every x with link 0 on the slice, any other three links in SU(2). **rigorous*** (float s<=2 model, no arb). Kept as verify_admm_it12540.json (the continuation overwrites verify_admm.json).
- The float estimate lmin_cert_float was negative for about 12000 iterations: -3.2e-5 (it 50), -1.5e-5 (it 1000), -6.1e-6 (it 3300), -2.5e-6 (it 7170), -1.2e-6 (it 8970), -4.4e-7 (it 10760), +1.05e-7 (it 12050).
- ADMM objective per dimension mu_obj (the attainable lambda_min): 2.5e-5 (it 50), 1.0e-5 (it 1250), 7.6e-6 (it 3610), 6.7e-6 (it 7170), 6.0e-6 (it 10950), 5.83e-6 (it 12540), 5.55e-6 (it 16450). So the attainable lambda is about 5.5e-6 and still falling slowly; the certified lambda trails it by a factor 25 at it 12540.
- Continuation (pilot_cont2.sh, same checkpoint, no restart): lmin_cert_float 4.9e-7 (it 13650), 7.4e-7 (it 14650), 8.8e-7 (it 15350), 1.05e-6 (it 16450), about 1.1e-6 (it 17000). Gain slows to about 1.4e-7 per 1000 iterations (numeric).

### B. Comparison with other margins (numeric, from logs in results/k3)
| run | c | first certified it | lmin at that point | mu_obj | final lmin / it |
|---|---|---|---|---|---|
| code model c68 | 0.68 | 8000 | 7.4e-7 | 3.76e-6 | 1.77e-6 / 9660 |
| code model c80 | 0.80 | 4700 | 1.0e-8 | 4.71e-6 | 1.75e-6 / 6330 |
| code model c9178 | 0.9178 | 2350 | >0 | 5.97e-6 | 1.63e-6 / 4650 |
| **ex model ex9149** | 0.9149 | 12540 | 2.19e-7 | 5.83e-6 | 1.1e-6 / 17000 (still running) |
| ex model ex_c715 (Add. 3) | 0.715 | not logged here (duals deleted) | 1.43e-6 | – | – |
Findings:
- mu_obj grows only 1.5x from c = 0.68 to 0.9178 (3.7e-6 to 5.4e-6 in the code model; 5.5e-6 in the ex model at 0.9149). The attainable lambda_min does not scale with the margin: the binding configurations have small Perron overlap, as expected. **numeric**.
- The ex model needs about 5x more iterations than the code model at the same c to reach a certified positive value. The ADMM cost of a fresh psi = 0 certificate at c = 0.9149 is 2.5 to 3 times the cost at c = 0.68.

### C. Transport radius (measured Lambda_F; numeric / rigorous* per sample)
- psi_lip.py ex9149: **Lambda_F = 1.9829e-3**, against 4.663e-4 (ex_c715) and 4.16e-4 (c68). It is **4.25x larger** at c = 0.9149, because the mode weights sigma -> c enter the Lipschitz coefficients (fro_Gm of coefficient 0 is 0.2917).
- Radius = lmin / Lambda_F. psi_cover.py at the it-12540 dual: radius 1.065e-4 at psi = 0.0199 (lmin 2.112e-7); it falls slowly with psi (1.0617e-4 at psi = 0.0207). In the S = 2 march at c = 0.715 the radius was 3.07e-3 (psi = 0) to 1.7e-3 (psi = 0.92).
- Even at the converged lambda (about mu_obj = 5.5e-6) the radius is 5.5e-6 / 1.98e-3 = 2.8e-3 (extrapolation, numeric), the same as c = 0.715. **The larger margin buys nothing in S-fixed transport radius: lambda gains 1.5x, Lambda_F loses 4.25x.**
- The measured covering effort for c = 0.715: 843 lambda-evaluations over 21 duals (psi up to 1.4865), plus about 22 ADMM duals. At c = 0.9149 it would be at least that many, with a fresh dual (about 2 CPU-h) at each of the 22 steps instead of about 15 CPU-min.
- psi > 0 steps at c = 0.9149 were not run: at 1.1e-4 radius a transport to psi = pi/2 needs about 15000 samples at the it-12540 dual, and about 560 at the converged dual (against 843 at c = 0.715). Both are worse than c = 0.715; the pilot's purpose (does the margin help) is answered.

### D. Twist-centre count (cover_count_A9.py, cover_count_A9_c.py; geometry exact; uses L2, L3 and E_4)
Setting: Delta(B_theta) <= Delta(B_theta_c) + 28 L r (L2, proved, L = 3.3028 arb; r is the L1 distance), and Delta(B_theta_c) <= Delta(B_4^ex,theta_c) + 0.072575 (Addendum 8, rigorous). A centre certified h <= c gives Delta(B_4^ex) <= 4 artanh c. Radius rho(c) = (6.30 - 4 artanh c - 0.072575) / (28 L). The box is [pi/2 +- 0.255]^2 with the L3 symmetry group of order 4.
| centre level c | rho (L1) | square grid | diamond lattice | orbits (centres to certify) |
|---|---|---|---|---|
| 0.66 | 0.03305 | 256 | 144 | 36 |
| 0.68 | 0.03148 | 289 | 162 | 45 |
| 0.70 | 0.02983 | 324 | 180 | 45 |
| 0.715 | 0.02853 | 324 | 180 | 45 |
| 0.75 | 0.02526 | 441 | 242 | 66 |
| 0.80 | 0.01982 | 676 | 364 | 91 |
| 0.84 | 0.01452 | 1296 | 684 | 171 |
| 0.87 | 0.00968 | 2809 | 1458 | 378 |
| 0.89 | 0.00584 | 7744 | 3960 | 990 |
| 0.90 | 0.00366 | 19600 | 9940 | 2485 |
- The S = 4 tail allowance 0.072575 costs 3% of rho (0.03226 to 0.03148 at c = 0.68) and leaves the count at 45 orbits (36 at c <= 0.66). **rigorous arithmetic** on proved constants; it only yields a covering if each centre has an S = 4 certificate at level c, which is **open** (the S = 4 certificate itself is not computed).
- At c = 0.9149 the radius is **zero**: 4 artanh(0.9149) + 0.072575 = 6.30. The new margin cannot pay for twist transport. The centres must sit at c <= about 0.72 to keep the count at 45 orbits, where the margin is smallest. Hence **c = 0.9149 does not make twist-centre transport cheaper for S = 2 or S = 4; it makes it impossible** by the L2 route (rigorous arithmetic). The pilot twist data (code model, c70, offset 0.02, lmin -8.5e-5) already showed the S-fixed twist transport fails at one offset; that is unchanged.
- Count of sampling work: 45 centres x (about 840 lambda-evaluations plus about 22 duals) at S = 2 is already about 45 x 6 CPU-h or more.

### E. Verdict on the restructured S = 4 certificate on the 64 GiB / 16-core Mac
**Infeasible as sized in Addendum 8 (2 to 5 days). Estimate, conjectural, from the pilot.**
- Addendum 8 assumed transport radii of 0.1 or more, giving 20 to 60 lambda-samples. The pilot gives 2.8e-3 at best (30x smaller than 0.1), the same as c = 0.715.
- The march needs at least 843 lambda-evaluations (c = 0.715 data), each about 0.8 h at S = 4 (4 shifted Cholesky of about 41.6k blocks): about 670 h = 28 days for one twist centre, before the 22 fresh duals at about 1 to 2 days each (about 1 month) and before the 45 twist centres. The T-modes alone take 1 to 2 days. Total at least 2 months for the centre twist, several years for 45 centres. (Memory per block is the same as in Addendum 8; no change to the 52 GiB peak.)
- A rank-aware route (low-rank G plus transport of only the negative eigenspace) could lower the per-sample cost by an order of magnitude, but that is untested and would not close the factor 30 in radius.
- The S = 4 certificate also needs the S = 4 attainable lambda, which is unknown; the pilot's mu_obj stays near 5e-6 at S = 2, so the S = 4 value is probably not larger.
- What would change the verdict: (i) an h-level transport with radius at least 0.05, (ii) a reduced model bound (Delta(B_4^ex) target above 6.2274), or (iii) a direct Delta bound for B_4^ex not via the Gram certificate. None is available; no new math was found this round.

### Status table (Addendum 9)
| item | status | U(1) |
|---|---|---|
| psi = 0 slice certificate, ex model, c = 0.9149, lmin 2.19e-7 at it 12540 | rigorous* (float s<=2) | U(1)-true |
| Lambda_F(0.9149) = 1.983e-3 (4.25x c = 0.715); radius 1.07e-4 at lmin 2.2e-7 | numeric (rigorous* per sample) | U(1)-true |
| radius at converged lambda about 2.8e-3 (equal to c = 0.715) | numeric extrapolation | U(1)-true |
| mu_obj scales only 1.5x with c | numeric | U(1)-true |
| twist centres: 45 orbits at c in [0.68, 0.715], 36 at 0.66; rho = 0 at c = 0.9149 | rigorous arithmetic given L2, L3, E_4; certificates at centres open | U(1)-true |
| rig_epsl1_S4.json now stores gamma = 0.0198 (rerun, a0 lower 0.0055292) | rigorous (arb) | SU(2) |
| Mac S = 4 certificate in 2 to 5 days | **withdrawn; infeasible estimate (conjectural)**; at least 2 months per centre | – |


## ADDENDUM 10 (10 Dec, 12:40–12:56 PT): twist transport with an averaged Lipschitz constant (Lemma T); free-vector h-lemma; mixed truncation fails; Gram-free Δ(B_4^ex) routes re-quantified

Branch tail-s4-2026-12-10, on 13808c67. Files: computations/p2opp_tail_s4_2026_12_10/a10/{rig_leff.py, rig_leff_KM*.json, cover_count_A10.py, cover_count_A10_*.json, block_comb_mixed.py, consts_*.json, bcm_*.json, rig_gamma3_g2_*.json, leff_explore.py, pilot_ex9149_psi006_admm.json}.
Every job: ulimit -v 1 GiB, nice 19, one thread, python3 -P (venv2 python for python-flint). Peak RSS ≤ 228 MiB; every arb run ≤ 13 CPU-s; the combinatorics ≤ 42 CPU-s.

### Summary
- **Lemma T (proved; U(1)-true framework, SU(2) constant).** In L2 the pointwise constant L = sup|d log k/dθ| ≤ 3.3028 can be replaced by an averaged constant L_eff(κ) = sup over C'(κ) of ∫|k'|Φ sin² / ∫kΦ sin². Rigorous (arb): **L_eff(2.5κ1) ≤ 3.015** and L_eff(3κ1) ≤ 3.09. So Δ(B_θ) ≤ Δ(B_θc) + 28·3.015·r.
  - The gain is only 8.7%, because the class C'(κ) contains Gaussians centred at the antipode. Lower bounds: Gaussian-at-π class value 2.997 at 2.5κ1 (numeric), and the real three-antipodes configuration gives 3.0496 at 3κ1 (numeric).
  - Twist-centre count with the S = 4 tail (rigorous arithmetic on proved constants): **36 orbits for every c ≤ 0.70** (was 45 for c from 0.68 to 0.715). At c = 0.715: 45 (unchanged). At c = 0.80: 78 (was 91).
- **No Δ-additive transport can avoid vanishing at c = 0.9149 (proved, elementary; U(1)-true).** See section B.
- **Free-vector h-lemma (proved; U(1)-true).** For B = FFᵀ, R_e = B − (Fe)(Fe)ᵀ is PSD for every unit e, with no spectral input. The S = 4 certificate therefore needs no rigorous T-modes. It does not make the Gram matrix any smaller.
- **Mixed truncation (S = 3 ends, S = 4 interior; Gram size 30³ = 27,000 instead of 55³) fails (rigorous arithmetic).** With rigorous constants, E_{3,4} ≥ 0.6502 for the V3 method (orders 1 to 3). That would need Δ(B_{3,4}^ex) ≤ 3.20. With numeric best-case constants, E ≥ 0.4666, which needs ≤ 4.28. In both cases the rule tail is unusable, because ε_3 > 1.
- **New constant: γ2*_3 ≤ 0.45 (rigorous, arb)**, replacing ≤ 1. Hence the mixed vertex2 constant is ≤ √(0.45 · 0.0029) ≤ 0.0362.
- **Gram-free Δ(B_4^ex): still none.** See section E.
- **ψ = 0.06 warm run (psi_admm2.py ex9149 0.06; finished 12:50 PT, not rerun): NOT certified.** λ_min = −8.84e-6 after 36 iterations warm from the ψ = 0 checkpoint (1031 CPU-s, 569 MiB RSS), g_lower = −0.0242. This is consistent with the 1.1e-4 transport radius of Addendum 9. Numeric.

### A. Lemma T (averaged twist Lipschitz constant) — proved; U(1)-true framework (constant U(1)-false in use, S³ radial class)
Setting as in L2 (Birkhoff-sharp, 1 Dec) and Lemma V: B_θ(x,y) = ∫ ∏(temporal k) ∏_{i=1}^{7} m_θ(u^i) du. Only the twisted plaquette factor of each slice depends on θ:
k(u_3 b_1 u_0⁻¹ b_0) = k(c⁻¹u_0) with c = b_0 u_3 b_1. Here u_0 = u_(0,i) and u_3 = u_(3,i); this is a translate in u_0, as in Lemma V step 2. As in L2, the centre c moves at geodesic speed ≤ |θ̇_0| + |θ̇_1|.

**Statement.** For any path θ(t) in the twist box, |d/dt log B_θ(t)(x,y)| ≤ L_eff Σ_i |θ̇_i|_1, where L_eff = L_eff(2.5κ1). Hence:
- static twists: Δ(B_θ') ≤ Δ(B_θ) + 28 L_eff |θ' − θ|_1;
- non-static (unsteered) twists: the same bound with 4 L_eff Σ_j |θ_j − θ'_j|_1.

*Proof.*
1. k > 0, so d/dt log B = Σ_i E_μ[g_i]. Here μ is the positive path measure, and g_i = ∂_t log k(c_i(t)⁻¹ u_(0,i)).
2. Fix i and let W = {(0,i), (1,i), (0,i−1), (0,i+1)} ∩ {interior vertices}. The three vertices of W other than (0,i) are pairwise non-adjacent and are not adjacent to (3,i).
3. Condition on all variables outside W (tower property). The conditional expectation of g_i is ∫∂_t k(c⁻¹u)Ψ(u)du / ∫k(c⁻¹u)Ψ(u)du, where Ψ = ∏_j G_j. Each G_j(u) = ∫k(rel(u, v_j))F_j(v_j)dv_j, and F_j is the product of the three other factors at v_j. Those factors are full translates of k, including the twisted factor of slice i±1, which is not differentiated in this term.
4. By Lemma K (Addendum 7), each G_j has Hess log ≥ −0.75κ1. If a temporal neighbour is the boundary x_0 or y_0 (i = 1 or 7), that factor is a plain kernel with bound −κ1.
   So Ψ has Hess log ≥ −2.25κ1 for 2 ≤ i ≤ 6 and ≥ −2.5κ1 for i ∈ {1, 7}. Both lie in the class 2.5κ1 (classes are nested).
5. |∂_t k(c⁻¹u)| ≤ |k'(d(c,u))|·|ċ|. The radial reduction about c (Addendum 5, steps 1–2) and the one-sided dual certificate with M = (λk − |k'|)sin²θ give ∫|k'(d(c,u))|Ψ ≤ λ ∫k(d(c,u))Ψ, with λ = L_eff.
6. Integrate along the straight segment. The cross-ratio has 4 terms, which gives the factor 4·7. ∎

**Constants** (rig_leff.py, a copy of the rig_epsl1.py machinery; arb prec 110; 131072 radial cells; κ1 ≤ 1.66872 recomputed in-run; |k'| = sinθ|K_x| with a tail ball):

| κ | certified L_eff ≤ | a(0) lower | not certified at | class lower bound (Gaussian at π, numeric) | configuration lower bound (numeric) |
|---|---|---|---|---|---|
| 3κ1 | **3.09** | 0.6022 | 3.08 | 3.0581 | 3.0496 (three centres at the antipode) |
| 2.5κ1 | **3.015** | 0.6446 | 3.01 | 2.9970 | – |

Each run took 7.4 CPU-s and 74 MiB.
For comparison, pointwise L = 3.2983 (float sup at θ = 2.40) ≤ 3.3028 (arb).

**Centre counts** (cover_count_A10.py, a copy of cover_count_A9_c.py with L as a parameter; tail allowance 0.072575; diamond lattice with the L3 orbits):

| c | ρ (L) | orbits (L = 3.3028) | ρ (L_eff = 3.015) | **orbits (L_eff)** |
|---|---|---|---|---|
| 0.66 | 0.03305 | 36 | 0.03620 | 36 |
| 0.68 | 0.03148 | 45 | 0.03448 | **36** |
| 0.70 | 0.02983 | 45 | 0.03267 | **36** |
| 0.715 | 0.02853 | 45 | 0.03125 | 45 |
| 0.75 | 0.02526 | 66 | 0.02767 | 55 |
| 0.80 | 0.01982 | 91 | 0.02171 | 78 |
| 0.84 | 0.01452 | 171 | 0.01591 | 153 |
| 0.90 | 0.00366 | 2485 | 0.00401 | 2080 |

Status: rigorous arithmetic on proved constants. The counts are a covering only once each centre carries an S = 4 certificate at level c, which is **open**.
A deeper tree smoothing (Lemma K iterated) cannot go below class 2κ1, the fixed point a = 3κ1a/(κ1 + a) on this lattice. That class still contains the Gaussian at π, so L_eff ≳ 2.9 (numeric at 3.34: 2.895). **No large gain is available from this route.**

### B. Why no replacement of 28·L·r can avoid vanishing at c = 0.9149 — proved (elementary); U(1)-true
- Any Δ-additive transport has the form Δ(B_θ) ≤ Δ(B_θc) + Λ r with Λ > 0. A centre certified at h ≤ c has Δ(B_θc) ≤ 4 artanh c + 0.072575 (S = 4 tail). So the radius is (6.30 − 4 artanh c − 0.072575)/Λ.
- That radius is 0 at c = tanh((6.30 − 0.072575)/4) = 0.91491 for every Λ. Lemma T, or any sharper Λ, only rescales the radius.
- A non-vanishing radius at c = 0.9149 needs slack that the centre does not certify, i.e. certificate-level (S-fixed) transport. Its radius is λ_min/Λ_F:
  - 1.07e-4 at the it-12540 dual (Addendum 9);
  - ≤ 2.8e-3 extrapolated to the converged λ (Addendum 9);
  - and the ψ = 0.06 warm step above fails (λ_min = −8.8e-6).
  These are numeric (rigorous* per sample).
- Conclusion: twist centres must be certified at c ≲ 0.70–0.715, where 36–45 orbits are needed. The large margin at c = 0.9149 helps only the centre twist itself.

### C. Free-vector h-lemma — proved; U(1)-true
Let B = FFᵀ (real F, any kernel signs) and let e be any unit vector with (Fe)(x) > 0 for all x. Put h_e(x) = B(x,x)/(Fe)(x)² − 1. If sup h_e < 1, then Δ(B) ≤ 4 artanh(sup h_e).

*Proof.* R_e = F(I − eeᵀ)Fᵀ ≽ 0, because I − eeᵀ is a projection. Cauchy–Schwarz gives |R_e(x,y)| ≤ (Fe)(x)(Fe)(y)√(h_e(x)h_e(y)). This is L1 with Q = R_e. ∎

- It applies to B_S^ex = FFᵀ with F = K_S(mK_S)³m^{1/2}. K_S is real symmetric (k_S(g⁻¹) = k_S(g)) and m ≥ 0. Positivity of K_S is **not** needed.
- So an S = 4 certificate can use any float e, for example power-iterated from S = 2 data. The certified statement is B(x,x) ≤ (1 + c)(Fe)(x)² for all x. No spectral enclosure (C), no dropped-mode tail allowance and no Lanczos accuracy enter. The Gram size is unchanged (55³ free-link features).
- h-level twist transport with e fixed: 1 + h' ≤ (1 + h)e^{14 L_eff r}. That is 3.5 twisted slices in F (half the factor for m^{1/2}), counted twice, plus 7 in B(x,x). It still loses to Δ-level transport near c, because dΔ/dh = 4/(1 − h²).

### D. Mixed truncation (S_e at the ends, S_i in the interior) — quantified failure (rigorous arithmetic on stated constants; U(1)-true method)
- The x-feature dimension (Gram size) is set by the end steps only. So S_e = 3 with S_i = 4 would cut the free-link Gram from 166,375 to 27,000.
- block_comb_mixed.py generalises block_comb_v3.py: each block constant is attached to the S of the step it covers. Validation: S_e = S_i = 4 reproduces Addendum 8 exactly (orders 0.01544, 0.0018527, 6.078e-5, 4.13e-6; rule tail 7.840e-4; E_4 = 0.0181417; target 6.22743).
- New rigorous input: **γ2*_3 ≤ 0.45** (rig_gamma3.py, b = 0; a(0) ≥ 0.1288; 0.40 fails). Hence the mixed vertex2 constant is ≤ √(0.45 · 0.0029) ≤ 0.0362 (Cauchy–Schwarz step of Addendum 5).

| constants | order 1 | order 2 | order 3 | E_{3,4} ≥ | Δ(B_{3,4}^ex) needed ≤ |
|---|---|---|---|---|---|
| rigorous (v3 0.103, end-2_3 0.0365, ε_3 6.657, ε_L1,3 0.254, v2_34 0.0362, v2_33 0.45; S = 4 as Add. 8) | 0.29968 | 0.28503 | 0.06550 | 0.6502 | 3.20 |
| numeric best case (coincident/class values) | 0.17070 | 0.25274 | 0.04317 | 0.4666 | 4.28 |

- These order sums are lower bounds for the method (every c(A) ≥ 0). The rule tail is unusable (rule sum 397), because ε_3 > 1.
- Order 2 is dominated by adjacent end pairs at γ_3·ε_L1,3 ≈ 0.026 each. The second k_> sees only the positive bound of the first: the sign is lost, which is the cluster obstruction of Addendum 8 (U(1)-false).
- The sampled S = 3 Δ is 3.23, so **the mixed model does not close** with rigorous constants and is marginal even in the best case.

### E. Gram-free bounds on Δ(B_4^ex) — routes re-quantified (none closes)
1. **Comparison with S = 2.** Every V/V2/V3 block treats the end step's band k_(2,4] by its own cancellation constant: end-2_2 = 0.4207 (coincident) × 8 steps ≥ 3.4. The same holds for the mixed (2,4) model. Lemma T-type averaging does not help, because cancellation constants are already averaged. Δ is insensitive to factors a(x)b(y), so first-order end errors would largely cancel in the cross-ratio. But a rigorous version needs the y-dependence of the slice-1 marginal, i.e. a Hilbert-metric bound on the subchain from slice 2 to y, which is the open quantity again. Conjectural; U(1)-true structure.
2. **Hilbert/Birkhoff on a split chain (proved; U(1)-true).**
   - m is a Hilbert-metric isometry and B = Q4 m Q4 with Q4 = K(mK)³, so Δ(B) ≤ tanh(Δ(Q4)/4)·Δ(Q4). This needs Δ(Q4) ≤ 6.7471.
   - The heuristic Δ(B_n) ∝ (λ1/λ0)^n with λ1/λ0 = 0.848 gives Δ(Q4) ≈ 6.19 from Δ ≈ 3.2, or 6.94 from 3.589 (conjectural).
   - Q4 has the same end structure as B, so its certificate has the same Gram size. No cost reduction. The splits B = QmQmQmQ (Q = KmK) and K ⊗ m ⊗ K … give tanh ≈ 1 (Addendum 8, 46.2).
3. **Test configurations + oscillation bound.** Lemma T lowers the per-link log-gradient bound from 3.30 to 3.015 when that link's end vertex is integrated. The Addendum-8 count (~1e16 configurations × 50 ψ-samples, each needing S = 4 T-modes) improves by (3.015/3.3028)⁹ = 0.44 (with δ ∝ 1/L in 9 free dimensions). Still infeasible by > 10^10.
4. **Free-vector lemma (C)** removes the spectral part of the certificate, but the sup over x ∈ SU(2)³ × ψ remains. That sup is what the Gram/SOS certificate is for. No Gram-free alternative to it was found.

### Status table (Addendum 10)
| item | status | U(1) |
|---|---|---|
| Lemma T (averaged twist Lipschitz; conditional expectation + Lemma K class 2.5κ1) | proved | U(1)-true framework; constant U(1)-false |
| L_eff(2.5κ1) ≤ 3.015, L_eff(3κ1) ≤ 3.09 | rigorous (arb) | SU(2) |
| L_eff lower: 2.997 (class), 3.0496 (configuration, 3κ1) | numeric | SU(2) |
| twist orbits 36 for c ≤ 0.70 (S = 4 tail, L_eff) | rigorous arithmetic; centre certificates open | U(1)-true |
| any Δ-additive transport vanishes at c = 0.91491 | proved | U(1)-true |
| free-vector h-lemma (no spectral input) | proved | U(1)-true |
| γ2*_3 ≤ 0.45; mixed vertex2 ≤ 0.0362 | rigorous (arb); CS step proved | CS U(1)-true |
| block_comb_mixed reproduces E_4 = 0.0181417 | rigorous (exact rationals + float order 4) | method U(1)-true |
| mixed (3,4): E ≥ 0.6502 (rigorous constants), ≥ 0.4666 (numeric) | rigorous / numeric arithmetic (method lower bounds) | U(1)-true method |
| Birkhoff split: Δ(B) ≤ tanh(Δ(Q4)/4)Δ(Q4), needs Δ(Q4) ≤ 6.7471 | proved; no cost reduction | U(1)-true |
| Δ(Q4) ≈ 6.2–6.9 | conjectural (spectral-ratio heuristic) | – |
| ψ = 0.06 warm step at c = 0.9149: λ_min −8.84e-6 | numeric (not certified) | U(1)-true |
| Δ(B_4^ex) ≤ 6.2274 | **open** | – |


## ADDENDUM 11 (10 Dec, 13:00–13:25 PT): Gram-free branch-and-bound for sup h_e (S = 2 pilot) and the optimal free vector e

Branch tail-s4-2026-12-10, on 97de5acc. Files: computations/p2opp_tail_s4_2026_12_10/a11/{common11.py, landscape.py, landscape_ex9149.json, bb.py, bb_ex9149_c0.9149_6000.json, bb2.py, bb3.py, probe.py, probe_c0.9149.json, opt_e.py, opt_e.json, mtest*.py, run11.sh}.
Model: s ≤ 2 float exact-compression model (P2OPP_MODEL=ex, results/k3/ex9149/X.npz: 134 kept modes, tail 3.14e-5), ψ = 0 slice, centre twist, link 0 contracted; free links x1, x2, x3 ∈ SU(2).
Every job: ulimit -v 1 GiB, nice 19, one thread, python3 -P. Peak RSS ≤ 273 MiB; total CPU ≈ 6 min.

### Summary
- **Landscape (numeric; U(1)-true method).** With the Perron e, sup h = **0.71026** (40,000 Haar points plus BFGS; best Haar point 0.70269). So the 0.715 march certificate was tight to 0.005. f = log(1+h) is very flat: |∇f| median 0.298, max 0.552; ‖Hess f‖ median 0.455, max 2.68 (1,500 points). The maximum is broad (Hessian eigenvalues in [−0.046, 0]). u0 > 0, max/min 32.4. Margin in f to c = 0.9149: ≥ 0.124.
- **Box count from the true variation alone (model, numeric):** about 12–19 boxes at c = 0.9149 and 71–1,000 at c = 0.715, against about 2.7e9 / 5e16 for a global-Lipschitz cover. So sup h_e is cheap to cover in principle. The whole cost of a rigorous branch-and-bound lies in the enclosure.
- **Rigorous* enclosures (3 versions).**
  - **v1 (bb.py)** used an absolute-coefficient remainder in δ = q − e0. Certified boxes only at link radius ≈ 0.13, depth 27–31; 4.3e-9 of the Haar volume after 6,000 boxes (163 CPU-s). Extrapolated ≈ 7e11 boxes.
  - **v2 (bb2.py)** used exponential coordinates, an exact 2-jet (the δ0 = −|t|²/2 terms enter the Hessian exactly, so they cancel) and a global spin-graded third-derivative bound. It is worse: the global M_3 ≈ 37 (sup over SU(2)³, unitary invariance) against local values ≈ 0.12, i.e. the dynamic range of u0. Not used.
  - **v3 (bb3.py, final).**
    - Ratio Taylor model of v = u_{≥1}/u0 with the exact 2-jet at the box centre.
    - The δ0 cancellation is exact.
    - The remainder is local, from the box-centre feature expansion: per-link degree-graded bounds |sin r − r| ≤ r³/6 and |cos r − 1 + r²/2| ≤ r⁴/24.
    - The quotient remainder is N/u0_min, with ℓ²-over-modes vector norms.
    - Each positive bound is rigorous* (float64, no directed rounding). U(1)-true method.
- **v3 pilot at c = 0.9149 (probe.py; numeric extrapolation, each bound rigorous*).**
  - Largest certifiable product-ball radius r* at 150 Haar centres: min 0.123, median 0.153, max 0.199.
  - Extrapolation: ≈ 3.0e9 balls, i.e. **≈ 6.0e10 gnomonic boxes** for the ψ = 0 slice, at 0.031 CPU-s per box. That is **≈ 1.8e9 CPU-s, against 6.9e3 CPU-s (1.9 CPU-h) for the ADMM certificate of the same slice (Addendum 9). Not competitive, by ≈ 2.6e5.**
  - 46 CPU-s, 104 MiB.
- **What limits r*.** The linear lower bound on the denominator, u0_min = u0 − Σ‖∇_a u0‖r_a − ‖Q0‖r² − ρ0, collapses at r ≈ 0.2 (|∇ log u0| · Σ r_a ≈ 1), while the true ratio margin there is still ≈ 0.37 (sampled). The local remainder ρ_k (degree ≥ 3 monomials of the centre expansion) is the second contributor.
  - Parity with ADMM at S = 2 would need r* ≳ 0.5 (≈ 1e6 boxes × 0.03 s). The true function allows r ≈ 1.
  - A log-Lipschitz lower bound on u0 would fix the first contributor, but needs a positive kernel. That holds at S = 4 (k_4 ≥ (1 − ε_4)k > 0) but not at S = 2. Open.
- **Optimal free vector e (opt_e.py; numeric; U(1)-true).**
  - max_e min_x ⟨e, f_x⟩ over the unit vectors f_x = F(x,·)/‖F(x,·)‖ ∈ R^268 is the distance from 0 to conv{f_x}. Computed by NNLS min-norm point plus 6 rounds of cutting planes (local maximisation of h_e).
  - **sup h_e(opt) = 0.6001** (converged: 0.60015 → 0.60013; fresh 20,000-point check 0.5885), against **0.71026** for Perron (fresh check 0.6982). Overlap ⟨e_opt, e_Perron⟩ = 0.9926.
  - Hence Δ ≤ 4 artanh(0.6001) = **2.773**, against 3.546 with Perron (S = 2, ψ = 0 slice, numeric). The margin to 0.9149 grows from 0.205 to 0.315 in h, and from 0.113 to 0.180 in f.
  - 27.5 CPU-s, 236 MiB.
  - Consequence: any certificate (Gram/ADMM or branch-and-bound) should use e_opt, not the Perron vector. By the free-vector lemma (Addendum 10C) this is legitimate whenever Fe > 0. At S = 2 this means the ψ = 0 slice could plausibly be certified at c ≈ 0.62 instead of 0.715 (conjectural until run).
- **S = 4 sizing of the branch-and-bound (estimate; conjectural).**
  - With v3 as is: spin ≤ 4 doubles the derivative scales, so r* ≈ 0.075, giving ×2⁹ ≈ 512 more boxes (≈ 3e13).
  - Per box, the local expansion is X(55³ × m₄ ≈ 1e3 modes) contracted with 55 × 70 monomial matrices, ≈ 1e10 flop. Total ≈ 3e23 flop: **infeasible**.
  - Only if the enclosure reaches the intrinsic count (≲ 1e6 boxes per slice) would S = 4 cost ≈ 1e16 flop per slice (hours on the 64 GiB Mac). That needs the rigorous T-mode values per box (or the full B(x,x) contraction), plus a rigorous dropped-mode bound (e.g. trace of the PSD remainder). Not shown.
- **Pointwise feature inequality for h_e (item 2b).** Not run. A bound of the form B(x,x) ≤ sup_z(F(x,z)/e(z)) · (Fe)(x) loses the L² structure: it is ≥ exp(Hilbert distance) ≈ e^{Δ(Q4)/2} ≈ 22 ≫ 1.91 (conjectural, from the Addendum 10 Δ(Q4) heuristic). Not viable.

### Status table (Addendum 11)
| item | status | U(1) |
|---|---|---|
| sup h (Perron e) = 0.71026, S = 2 ex, ψ = 0 slice | numeric | U(1)-true method |
| landscape: |∇ log(1+h)| ≤ 0.55, ‖Hess‖ ≤ 2.7 (samples) | numeric | – |
| v3 ratio Taylor-2 enclosure (exact δ0 cancellation, local remainder) | method proved; bounds rigorous* | U(1)-true |
| v3 r* median 0.153 → ≈ 6.0e10 boxes, ≈ 1.8e9 CPU-s vs 6.9e3 CPU-s ADMM | numeric extrapolation | – |
| optimal e: sup h_e = 0.6001 (Δ ≤ 2.773) vs Perron 0.71026 (3.546) | numeric | U(1)-true |
| B&B at S = 4 with v3: ≈ 3e23 flop, infeasible | estimate | – |
| Δ(B_4^ex) ≤ 6.2274 | **open** | – |



## ADDENDUM 12 (10 Dec, 13:25–14:25 PT): free-vector e — slice certificates at c = 0.62 / 0.65 are valid but not usable; G-invariance kills the gain; Lemma P (h-level single-link transport) and L_4

Branch tail-s4-2026-12-10, on 4fc7db0c (Addendum 11). Files: computations/p2opp_tail_s4_2026_12_10/a12/{modeinfo.py, opt_e2.py, opt_e2.json, cert_chain.sh, after_chain*.sh, a12_exe6{2,5}.log, verify_exe6{2,5}.json, psi_lip_e.py, psi_lip_e_exe6{2,5}.json, delta_sample.*, lipu0.*, bb3*.py, probe*.py/json, inv_check.*, inv_modes.*, opt_e3.*, circ_check.*, rig_Lk.*, psi_grid_P.*, logs/}. npy/npz not committed.
Every job: run12.sh / run_capped.sh (prlimit AS 1 GiB, one thread, nice 19, python3 -P), one heavy job at a time. Peak RSS: ADMM 468 MiB, psi_lip_e 507 MiB (sampled; getrusage 553 MiB), inv_* ≤ 305 MiB, opt_e3 336 MiB, arb 23 MiB. Box memory available stayed ≥ 12.4 GiB of 15.6 GiB (77% at 14:10 PT); load ≤ 2.1.

### Summary
- **exe65 and exe62 slice certificates: certified (rigorous*, float s ≤ 2 ex model; U(1)-true method).** Statement: B(x,x) ≤ (1+c)(Fe)(x)² for e = e_opt_inv (fixed, 36 Perron-block modes) and every x with **link 0 = j exactly** (q(0) = (0,0,1,0)) and links 1–3 in SU(2).
  | tag | c | it | lmin | eig_err | resid_F | g_lower | Λ_F (psi_lip_e, e fixed) | S-fixed ψ radius lmin/Λ_F |
  |---|---|---|---|---|---|---|---|---|
  | exe65 | 0.65 | 23,400 | 1.2200e-6 | 1.4e-14 | 4.5e-16 | 0.0033476 | 3.6144e-3 | 3.38e-4 |
  | exe62 | 0.62 | 25,200 | 1.1869e-6 | 1.4e-14 | 5.6e-16 | 0.0032569 | 3.8726e-3 | 3.06e-4 |
  exe62 was warm-started from the exe65 checkpoint; one 1100-CPU-s chunk was enough (lmin_cert_float was positive from the start of the chunk). Λ_F is numeric/rigorous* per coefficient as in Addendum 9 (trig degree ≤ 4 in ψ; coefficients 5–8 vanish to 1.5e-16).
- **But e_opt_inv is not invariant under the full collective symmetry, so these certificates do not feed any Δ bound — not even at S = 2 (numeric finding; the logic is proved).** See A. The ψ=0 "slice" of the reduction lemma is the circle link 0 = j e^{iφ}; for this e the sup of h_e over that circle is ≈ 1.047 > 1 (numeric), so the free-vector h-lemma (which needs sup h_e < 1 over all x) cannot even start.
- **Lemma G (proved; U(1)-true): the best free vector for any G-invariant set of x is G-invariant.** With the fully invariant modes (8 of the 36), the optimum is **sup h_e = 0.71010** (numeric), against **0.71026** for Perron. **The free-vector optimisation gains ≤ 1.6e-4 in h at S = 2.** The Addendum 11 "0.6001 / c ≈ 0.62" consequence is withdrawn.
- **Lemma P (proved; U(1)-true): h-level transport in one link with a nonnegative e**, |Δ log(1+h_e)| ≤ 4 L_S r, with **L_4 ≤ 3.3909** (arb), L ≤ 3.3010 (full kernel, arb, consistent with 3.3028), L_2 ≤ 5.5577 (arb). It covers ψ ∈ [0, π/2] at S = 4 with **98 independent slice certificates at c_k = 0.715 (90 at 0.70)** and no S-fixed λ-sampling. It is a cost-structure change, not a closure.
- **What this means for S = 4: nothing rigorous transfers from S = 2.** Δ(B_4^ex) ≤ 6.2274 stays **open**. See C.

### A. Why the free-vector certificates at c = 0.62 / 0.65 are slice-only (numeric facts, proved logic; U(1)-true)
1. **Mode charges (inv_modes.py; numeric, fit residual 2.9e-15, off-diagonal 4.2e-12).** Every kept mode is a charge eigenvector of the collective U(1)² action q ↦ e^{ia} q e^{ib} (all links). The Perron block of modeinfo.npz (36 modes) has diagonal charge (a = b) 0 but **anti-diagonal charges (a = −b) −4…4**. Only **8 of the 36 modes are fully invariant**; the Perron column is among them.
2. **Invariance test (inv_check.py; numeric).** B(x,x) is invariant to 1.6e-15 (relative). Fe for e = e_opt_inv is invariant under a = b (2.7e-16), **not** under a = −b: relative change 4.7e-2 (a = 0.7) and 3.4e-2 (general (a,b)).
3. **Consequence for the reduction lemma (SLICE-AND-TAIL §8.2).** That lemma kills both phases of link 0 using the full U(1)². For h_e it needs Fe to be invariant. With e_opt_inv only the z1 phase can be removed. Link 0 then keeps a free z2 phase φ, and the ψ = 0 set is the circle j e^{iφ}, not the point j. The certificates cover only φ = 0.
4. **Sup over the circle (circ_check.py; numeric; lower bounds).** u_k(g x) = e^{i n_k 2a} u_k(x), so the circle is scanned by rotating ζ. Sampled sup h_e over the link 0 = j slice (3000 Haar points plus 6 BFGS ascents per angle), at a = 0, π/12, …, 11π/12: **0.6001, 0.722, 0.856, 0.966, 1.027, 1.045, 1.047** (maximum at a = π/2), symmetric in a ↦ π − a. Fe does not change sign on the samples, but h_e > 1 means R_e-Cauchy–Schwarz gives no Hilbert bound.
5. So exe62/exe65 are correct rigorous* statements about a 9-dimensional set that is not G-invariant. They combine with **no** reduction or transport into a Δ bound. Their S-fixed ψ radius (≈ 3e-4) is moot: the missing direction is φ, along which h_e rises from 0.60 to 1.05.

### B. Lemma G — the optimal free vector is G-invariant (proved; U(1)-true)
Setting: B = FFᵀ, a compact group G acting on x with F(gx, g·z) = F(x, z) (the collective symmetry; gauge lemma). Then f_{gx} = U_g f_x with U_g unitary, where f_x = F(x,·)/‖F(x,·)‖. X is any G-invariant set of x.
**Statement.** If a unit e has ⟨e, f_x⟩ ≥ t > 0 on X, then so does the unit G-invariant vector ē/‖ē‖ with ē = ∫_G U_g* e dg. Hence min_e sup_X h_e is attained by an invariant e.
*Proof.* ⟨U_g* e, f_x⟩ = ⟨e, f_{gx}⟩ ≥ t, because gx ∈ X. Averaging gives ⟨ē, f_x⟩ ≥ t, and ‖ē‖ ≤ 1. ∎ (h_e = 1/⟨e, f_x⟩² − 1.)
- **opt_e3.py (numeric; U(1)-true method)** is opt_e2 restricted to the 8 invariant modes. Converged at round 1 to **sup h_e = 0.710096** (fresh 20,000-point check 0.6981, the same as Perron's 0.6982). Δ ≤ 4 artanh(0.7101) = 3.5458 against 3.546 (Perron). 26.5 CPU-s, 336 MiB.
- For the invariant e the sup over the ψ = 0 circle equals the sup on the point slice, so 0.7101 is (numerically) the free-vector optimum for the whole ψ = 0 set. Any e has sup_{SU(2)^4} h_e ≥ 0.7101 (numeric lower bound, by Lemma G applied to the ψ = 0 set).
- The Perron march at c = 0.715 (Addendum 3; Δ(B_2^ex) ≤ 3.589, rigorous*) is therefore within 0.005 in h of what the free-vector lemma can ever give at S = 2. **No S = 2 gain is available from choosing e.** The exg73 tag (invariant e at c = 0.73) was prepared by opt_e3 but **not run**: it would only reproduce the Perron level.

### C. What a certified c < 0.91491 buys, and what transfers (precise)
1. **Free-vector h-lemma, slice → all ψ.** The lemma needs one fixed e with h_e(x) ≤ c for **all** x ∈ SU(2)^4, and Fe > 0 everywhere. It does not transfer from a slice automatically. It reduces to link 0 = q(ψ), ψ ∈ [0, π/2], **only if Fe is invariant under the full collective U(1)²** (then the §8.2 reduction applies verbatim to h_e, because B(x,x) is invariant). Otherwise the cover is 2-parameter (ψ, φ). With an invariant e, the ψ-cover still needs either S-fixed transport (radius λ_min/Λ_F ≈ 3e-4 here) or Lemma P (D). **Proved (logic); U(1)-true.**
2. **S = 2 → S = 4.** No rigorous implication. B_S^ex = K_S(mK_S)^7 is not monotone in S (Addendum 6). The only rigorous link between a truncated model and B is the tail E_S, and that is unusable below S = 4 (ε_3 ≤ 6.657 > 1, rule tail diverges; Addendum 10D). k_3 is not even positive (float min ≈ −0.048, rig_Lk.json; numeric). **The c = 0.62/0.65 results are S = 2, link-0 = j slice results only.**
3. **If an S = 4 certificate gave h_e ≤ c on all ψ with an admissible e** (rigorous arithmetic on proved lemmas):
   - Δ(B_4^ex) ≤ 4 artanh c: 2.900 at c = 0.62, 3.100 at 0.65, 3.589 at 0.715, 6.2274 at 0.91491.
   - Twist centres (Addendum 10, L_eff): 36 orbits for every c ≤ 0.70, 45 at 0.715. Lemma G says a free vector will not push the S = 4 level below Perron's. So there is **no change in centre counts** from this round (conjectural that S = 4 behaves like S = 2 here).
4. **Twist-centre transport.** Unchanged. Any Δ-additive transport vanishes at 0.91491 (Addendum 10B, proved). The free vector does not lower c, so it does not enlarge ρ(c).

### D. Lemma P — h-level single-link transport with a nonnegative free vector (proved; U(1)-true)
Setting: B_S^ex = FFᵀ, F = K_S(mK_S)³m^{1/2}, where K_S has kernel ∏_a k_S(x_a⁻¹u_a) (Addendum 4, line "K_S(mK_S)^7"). So link 0 of x enters F only through the single factor k_S(x_0⁻¹u_0).
Assume k_S > 0 and L_S := sup_θ |d log k_S/dθ| < ∞. Let e ≥ 0 be a function on the z side (not a mode vector) with Fe > 0.
**Statement.** If x and x' differ only in link 0, by S³-geodesic distance r, then |log(1+h_e(x')) − log(1+h_e(x))| ≤ 4 L_S r.
*Proof.*
- F(x,z) = ∫ k_S(x_0⁻¹u_0) R(u_0, z; x̂) du_0, with R ≥ 0 independent of x_0.
- Along a unit-speed geodesic x_0(t), θ(x_0(t)⁻¹u_0) is 1-Lipschitz (bi-invariance), so |∂_t k_S| ≤ L_S k_S. Hence |∂_t F(x,z)| ≤ L_S F(x,z) for every z.
- ∂_t log B(x,x) = 2∫F∂F/∫F² ∈ [−2L_S, 2L_S], and ∂_t log Fe = ∫∂F e/∫Fe ∈ [−L_S, L_S] (this is where e ≥ 0 is used).
- log(1+h_e) = log B(x,x) − 2 log Fe. Integrate. ∎
- **Admissible e at S = 4 (proved).** k_4 ≥ (1 − ε_4)k > 0 and m ≥ 0, so F ≥ 0. Then e = ∫_G Σ_i λ_i F(g x_i, ·) dg with λ_i ≥ 0 is nonnegative and G-invariant. That is the NNLS min-norm construction of opt_e, followed by projection onto invariant modes. The certified vector must be built this way, or shown ≥ 0, and not just taken from a truncated mode expansion. The S = 2 computed (compressed) model does not satisfy this, so Lemma P is **not** applied at S = 2.
- **Constants (rig_Lk.py; arb prec 110, 200,000 θ-cells, 7 CPU-s, 23 MiB; rigorous):**
  | kernel | L_S ≤ | argmax θ | min k_S ≥ |
  |---|---|---|---|
  | k_2 | 5.5577 | 1.985 | 0.04384 (positive) |
  | k_3 | – (not positive) | – | float min −0.0481 (numeric) |
  | k_4 | **3.3909** | 2.341 | 0.014215 |
  | k (full) | 3.3010 | 2.402 | 0.008755 |
- **ψ-slice counts (psi_grid_P.py; rigorous arithmetic on proved constants; U(1)-true).** Target c_t = 0.91491 at S = 4. Radius r = log((1+c_t)/(1+c_k))/(4L_4). h is even about ψ = 0 and π/2, so N = 1 + ⌈(π/2 − r)/(2r)⌉.
  | c_k | 0.60 | 0.62 | 0.65 | 0.70 | 0.715 | 0.75 | 0.80 | 0.85 |
  |---|---|---|---|---|---|---|---|---|
  | r_ψ | 0.01325 | 0.01233 | 0.01098 | 0.00878 | 0.00813 | 0.00664 | 0.00456 | 0.00254 |
  | slices | 60 | 65 | 73 | 90 | **98** | 119 | 173 | 310 |
- **Comparison.**
  - S-fixed transport: r = λ_min/Λ_F ≈ 3e-4 (this round); 1.1e-4 to 2.8e-3 (Addendum 9). Covering [0, π/2] took 22 duals plus 843 λ-evaluations at S = 2, c = 0.715.
  - §8.2 Cauchy–Schwarz interpolation: 406 to 1193 points, worst at small D.
  - Lemma P is relative, so it has no small-D problem, and its slices are independent (parallel). Each slice is still a fresh ψ > 0 Gram/ADMM certificate with no U(1) splitting (Z2×Z2 only).
  - At S = 4, 98 slices × (1 to 2 days per slice, Addendum 9E estimate) is 3 to 6 months serial on the Mac. That is **comparable to, not better than**, the ≥ 2 months of Addendum 9E for the S-fixed march, but it needs no rigorous λ-sampling. Estimate; conjectural.
- **Conservatism.** The rigorous 4L_4 = 13.56 compares with the sampled |∂_ψ log(1+h)| ≲ 0.43 (§8.2, S = 2; numeric), a factor of about 30. A Birkhoff-oscillation sharpening (osc_z ∂ log F(x,z) ≤ 2L · tanh(Δ(R)/4)) needs Δ of the remaining chain, which is the open quantity. **Conjectural, not pursued.**

### E. Other A12 items (from the WIP commits, now squashed)
- modeinfo.py: the ex model has **no negative modes**; the Perron (diagonal-charge-0) block has 36 modes. Numeric.
- bb3l.py / lipu0.py: a log-Lipschitz u0 lower bound in the Addendum 11 B&B gives no gain. The sampled max |∇_link log u0| is 1.23 (q99 1.15), and the probes give r* ≤ 0.2 at L = 1.35 and 3.30 (probe_llip*.json). Numeric (bounds rigorous* per box).
- delta_sample.py: sampled Δ of the S = 2 slice kernel is 2.7219 (local ascent from 1,530 points; a lower bound on the slice Δ). Compare the e_opt bound 2.7734 (slice-only, see A) and the Perron bound 3.5508. Numeric.

### Status table (Addendum 12)
| item | status | U(1) |
|---|---|---|
| exe65: h_e ≤ 0.65 on link0 = j (e = e_opt_inv), lmin 1.22e-6, g_lower 3.35e-3 | rigorous* (float s ≤ 2) | U(1)-true |
| exe62: h_e ≤ 0.62 on link0 = j, lmin 1.187e-6, g_lower 3.26e-3, it 25,200 | rigorous* (float s ≤ 2) | U(1)-true |
| Λ_F (e fixed) 3.614e-3 (0.65), 3.873e-3 (0.62); S-fixed ψ radius 3.4e-4 / 3.1e-4 | numeric (rigorous* per coefficient) | U(1)-true |
| e_opt_inv not invariant under anti-diagonal U(1) (charges −4…4; Fe changes 4.7%) | numeric (structural, fit 1e-12) | U(1)-true |
| sup h_e over the ψ = 0 circle for e_opt_inv ≈ 1.047 > 1 | numeric (lower bound) | U(1)-true |
| exe62/exe65 give a Δ bound | **no** (slice-only; withdrawn A11 consequence) | – |
| Lemma G: optimal free vector may be taken G-invariant | proved | U(1)-true |
| invariant-optimal sup h_e = 0.71010 vs Perron 0.71026 (S = 2, ψ = 0) | numeric | U(1)-true |
| free-vector lemma transfers slice → all x only with a G-invariant e plus a ψ-cover | proved (logic) | U(1)-true |
| S = 2 results imply anything about B_4^ex | **no** (no monotonicity; ε_3 > 1) | – |
| Lemma P: |Δ log(1+h_e)| ≤ 4 L_S r (one link, e ≥ 0, k_S > 0) | proved | U(1)-true |
| L_4 ≤ 3.3909, L ≤ 3.3010, L_2 ≤ 5.5577, min k_4 ≥ 0.014215, min k_2 ≥ 0.04384 | rigorous (arb) | SU(2) |
| k_3 not positive (min ≈ −0.048) | numeric | SU(2) |
| S = 4 ψ-cover by Lemma P: 98 slices at c_k = 0.715, 90 at 0.70, 65 at 0.62 | rigorous arithmetic; slice certificates open | U(1)-true |
| S = 4 cost via Lemma P: 3–6 months serial (Mac) | estimate (conjectural) | – |
| Δ(B_4^ex) ≤ 6.2274 | **open** | – |


## ADDENDUM 13 (10 Dec, 14:25–15:00 PT): χ²-transport (Lemma P′) — single-link h-transport sharpened by 2.2×, S = 4 ψ-slice count 98 → 44 (rigorous arithmetic); e ≥ 0 no longer needed; averaged L² constant ≈ 2.15 (numeric, would give 29); twist h-transport still loses to Δ-transport

Branch tail-s4-2026-12-10, on e41db5eb. Files: computations/p2opp_tail_s4_2026_12_10/a13/{psi_grid_P13.py, psi_grid_P13.json, chi2_check.py, chi2_check.json, l2_config.py, l2_config.json, l2_config_rad.json, l2_config*.log, twist_h_vs_delta.py, twist_h_vs_delta.json, run13.sh, res13.log}.
Every job: ulimit -v 1 GiB, nice 19, OMP_NUM_THREADS=1, python3 -P (venv2 for numpy/scipy). Peak RSS ≤ 105 MiB; longest job 387 CPU-s (l2_config dir). Box free memory ≥ 11.5 GiB during the runs (res13.log), load ≤ 2.2.

### Summary
- **Lemma P′ (χ² transport; proved; U(1)-true).** Same setting as Lemma P (A12 D), but e may be any unit vector with Fe ≠ 0 (no sign condition). If x and x′ differ only in link 0, by S³-geodesic distance r, then
  **|arctan√h_e(x′) − arctan√h_e(x)| ≤ L_S r.**
  Locally, |∂_t log(1+h_e)| ≤ 2√h_e · sd_μ(a) ≤ 2√h_e L_S, against 4L_S in Lemma P. At h ≈ 0.8 this is a factor 2.2.
- **The constant is sharp given only the inputs sup|a| ≤ L_S and h_e (proved).** Any further gain must come from the spread of a = ∂F/F under μ ∝ F².
- **S = 4 ψ-slice count (rigorous arithmetic on proved constants; U(1)-true):** **44 slices at c_k = 0.715** (was 98), 41 at 0.70 (was 90), 27 at 0.60 (was 60). L_4 ≤ 3.3909 (arb) is unchanged. The slice certificates themselves are **open**.
- **Averaged L² constant (numeric; not proved; the direction factor is U(1)-false).** The conditional density of u_0 is a product of four radial kernels. Over the three free centres, sup E[g²]^{1/2} = **L2\* ≈ 2.147**, against L_4 = 3.391. That would give **29 slices at 0.715** (17 at 0.60). Status: conjectural, because a proof needs a rigorous 9-dimensional sup or a non-radial class argument. Without the direction factor, the radial value is 3.010, which is the Lemma T regime. So a radial (Lemma T style) proof gains at most 11%.
- **Twist direction (proved; U(1)-true framework).** χ² transport also gives |∂ arctan√h_e| ≤ 3.5 L |θ̇|_1 for the twist (was 14 L in log(1+h), A10 C). It still loses to Δ-level transport for every centre level c_k > (3 − √5)/2 = 0.382 (proved, elementary). At c_k = 0.715 the ratio of radii is 5.9. **Twist-centre counts are unchanged:** 36 orbits for c ≤ 0.70, 45 at 0.715 (A10).
- **Δ(B_4^ex) ≤ 6.2274 (h ≤ 0.91491): open.** No S = 2 number is used for S = 4 here.

### A. Lemma P′ — χ² transport of h_e in one link (proved; U(1)-true)
Setting (A12 D): B_S^ex = FFᵀ, F = K_S(mK_S)³m^{1/2}. Link 0 of x enters F only through k_S(x_0⁻¹u_0), so F(x,z) = ∫ k_S(x_0⁻¹u_0) R(u_0,z; x̂) du_0, with R ≥ 0. Assume k_S > 0 and L_S = sup_θ |∂_θ log k_S| < ∞. Let e be a unit vector in L²(z) (any sign), and put h_e = ‖F_x‖²/⟨F_x,e⟩² − 1 ≥ 0.

**Statement.** Let x(t) move link 0 along a unit-speed S³ geodesic. While ⟨F_{x(t)}, e⟩ ≠ 0:
(i) ∂_t log(1+h_e) = 2 E_μ[(1 − w)(a − E_μ a)], where μ(z) ∝ F(x,z)², a = ∂_tF/F, and w = e‖F‖²/(F⟨F,e⟩);
(ii) |∂_t log(1+h_e)| ≤ 2√h_e · sd_μ(a) ≤ 2√h_e · L_S;
(iii) |∂_t arctan√h_e| ≤ sd_μ(a) ≤ L_S, so |arctan√h_e(x′) − arctan√h_e(x)| ≤ L_S r.

*Proof.*
1. F > 0, because k_S > 0 and R ≥ 0 with R ≢ 0. As in Lemma P, |∂_t k_S(x_0(t)⁻¹u_0)| ≤ L_S k_S, so a(z) is a ν_z-average of g = ∂_t log k_S(x_0⁻¹u_0) ∈ [−L_S, L_S], where ν_z ∝ k_S R(·,z).
2. ∂_t log‖F‖² = 2∫F∂F/∫F² = 2E_μ[a].
   ∂_t log⟨F,e⟩ = ∫a F e/∫Fe = E_μ[wa].
3. E_μ[w] = ∫Fe/⟨F,e⟩ = 1 and E_μ[w²] = ‖e‖²‖F‖²/⟨F,e⟩² = 1 + h_e. So E_μ[(1−w)²] = h_e: **the χ²-divergence of the signed measure Fe/⟨F,e⟩ from μ is exactly h_e.** This gives (i).
4. Cauchy–Schwarz gives (ii). Var_μ(a) ≤ L_S², because |a| ≤ L_S.
5. Where h_e > 0, ∂_t arctan√h_e = ∂_t log(1+h_e)/(2√h_e). Points with h_e = 0 are handled with arctan√(h_e+ε), whose derivative is bounded by the same quantity, and then ε → 0.
6. Integrate along the geodesic. The bound keeps h_e finite while arctan√h_e < π/2, so ⟨F,e⟩ cannot vanish along the way. ∎

Remarks:
- **Sign of e (proved).** No e ≥ 0 is needed (A12 D required it). On a connected set where h_e < ∞, Fe ≠ 0 and so has constant sign. Replacing e by −e makes it positive, which is all the free-vector lemma (A10 C) needs. So **a G-invariant e from a truncated mode expansion is admissible**; the NNLS construction is not required.
- **Sharpness (proved).** Given only |a| ≤ L and E_μ(1−w)² = h, the sup of 2|E_μ[(1−w)a]| is 2√h L. It is attained by the two-point law w = 1 ± √h (each with mass 1/2) and a = ±L. Lemma P′ is therefore optimal among bounds that use the pointwise L_S. Lemma P (4L) is the special case "Var ≤ L², w ≥ 0, TV ≤ 1", without the correlation.
- This is candidate 1 of the brief (bound ∂ log(B/(Fe)²) directly), done exactly. The two terms are correlated through the common μ, and the correlation is measured by χ² = h_e.

**Numeric check (chi2_check.py; numeric; U(1)-true).** Discrete positive kernels on S³: 30,000 Haar u-points, 48 z-points, k_4, signed e, geodesic exp(t i). The lemma is measure-agnostic, so each run is an exact instance.
| family | h range | max \|a\|/L_4 | max \|∂ arctan√h\|/L_4 | max \|∂ log(1+h)\|/(4L_4) | max \|∂ log(1+h)\| / (2√h sd_μ a) | max sd_μ(a)/L_4 |
|---|---|---|---|---|---|---|
| smooth | 0.10–0.44 | 0.31 | 0.060 | 0.019 | 0.50 | 0.13 |
| spiky (mass near θ ≈ 2.34 on the axis) | 0.10–0.44 | 0.92 | 0.056 | 0.015 | 0.72 | 0.090 |
| mixed | 0.10–6.7 | 0.88 | 0.28 | 0.14 | 0.79 | 0.36 |
- All ratios are ≤ 1, and finite differences match the analytic derivative to ≤ 8e-6 (relative).
- The Cauchy–Schwarz step is tight (it reaches 0.5–0.8). The slack is in sd_μ(a) ≤ L: even with |a| near L, the spread is 0.09–0.36 L.

### B. ψ-slice counts at S = 4 (psi_grid_P13.py; rigorous arithmetic on proved constants; U(1)-true)
Target c_t = 0.91491. The radius is r = (arctan√c_t − arctan√c_k)/L_4 with L_4 = 3.3909 (arb, rounded up), and r is rounded down at 6 decimals. q(ψ) = (sin ψ, 0, cos ψ, 0) is unit speed, and h is even about 0 and π/2, so N = 1 + ⌈(π/2 − r)/(2r)⌉.
| c_k | 0.60 | 0.65 | 0.70 | **0.715** | 0.75 | 0.80 | 0.85 | 0.88 | 0.90 |
|---|---|---|---|---|---|---|---|---|---|
| r (Lemma P, A12) | 0.01325 | 0.01098 | 0.00878 | 0.00813 | 0.00664 | 0.00456 | 0.00254 | 0.00136 | 0.00058 |
| slices (Lemma P) | 60 | 73 | 90 | 98 | 119 | 173 | 310 | 580 | 1365 |
| r (Lemma P′) | 0.03070 | 0.02496 | 0.01960 | 0.01806 | 0.01458 | 0.00986 | 0.00541 | 0.00286 | 0.00121 |
| **slices (Lemma P′)** | **27** | 32 | 41 | **44** | 55 | 81 | 146 | 275 | 651 |
| slices with L2\* = 2.147 (numeric, not proved) | 17 | 21 | 26 | 29 | 35 | 51 | 93 | 175 | 412 |
- Gain in radius: 2.10–2.32×.
- Cost (estimate; conjectural): 44 independent ψ > 0 slice certificates × 1–2 days (A9 E) is **1.5–3 months serial on the Mac** (was 3–6 months). It needs no S-fixed λ-sampling, and the slices are parallel. It is still far beyond the box limits, and still not a closure.

### C. The other candidates, tested
1. **Oscillation of ∂ log F weighted by F² and Fe (candidate 2) — this is sd_μ(a) in (ii); proved form.**
   - Law of total variance: Var_μ(a) ≤ Var_P(g) ≤ E_P[g²]. Here P is the path measure of B(x,x), and g = (log k_4)′(θ)·∂_tθ, with ∂_tθ = −⟨n, ė⟩ (n is the unit direction from x_0 to u_0).
   - Given everything else, the conditional density of u_0 = u_0^1 is ∝ k_4(d(x_0,u)) k_4(d(u,c_1)) k(d(u,c_2)) k(d(u,c_3)): temporal in and out, plus the two spatial plaquettes of m, which are k-translates. So E_P[g²] ≤ sup_{c_1,c_2,c_3} E[g² | c].
2. **Heat-kernel weight / averaged L² constant (candidates 3–4; l2_config.py; numeric, NOT rigorous).**
   - Quadrature: 140 θ-midpoints × 1200 Fibonacci directions. Nelder–Mead from 5 structured and 6 random starts.
   - | functional | sup over centres, √E[g²] | maximiser | Haar weight (no centres) |
     |---|---|---|---|
     | directional, g² = (log k_4)′² n_x² | **2.1467** | all three centres at θ ≈ 2.366 along the motion axis | 1.035 |
     | radial, g² = (log k_4)′² (bound \|n_x\| ≤ 1) | 3.0095 | centres at the antipode (Gaussian-at-π, as in Lemma T) | 1.793 |
     | pointwise | 3.3885 (grid), ≤ 3.3909 (arb) | θ = 2.341 | – |
   - So the S³ weight alone (radial) gains only 11%. The rest of the gain (to 2.15) comes from the **direction factor n_x²**, because the four-kernel weight cannot concentrate on a single direction. That factor is trivial for U(1) (one dimension), so **this gain is U(1)-false**.
   - What a proof needs:
     - a rigorous sup over the 9-dimensional centre space (Lipschitz-in-centre grid; the gradients are bounded by the L's, but 9 dimensions at the needed resolution is large); or
     - a Lemma T-type class argument extended to a non-radial (ℓ = 0 plus ℓ = 2 harmonic) functional, together with a semi-log-concavity constant for k_4, which is not yet computed.
   - Status: **conjectural**, at 29 slices (c_k = 0.715) if proved.
3. **Log-concavity of k_4 (candidate 3).** Not available: |∂_θ log k_4| peaks at θ = 2.341 < π (A12 rig_Lk argmax; arb sup), so log k_4 is not concave on [0, π]. Positivity (min k_4 ≥ 0.014215, arb) is what Lemma P′ uses.
4. **Two-sided or interval-averaged bounds between slices (candidate 4).** These give nothing beyond the radius: arctan√h ≤ min_k (φ_k + L|ψ − ψ_k|) is exactly the covering rule. The Lemma T L¹ average does not enter Cauchy–Schwarz; an L² average is needed (item 2).
5. **A different certificate quantity (candidate 5).** arctan√h_e is exactly such a quantity: it is L_S-Lipschitz in each link, with no h-dependence in the constant. Δ itself has no comparable single-link estimate: the cross-ratio derivative involves the measures π_xy ∝ F_xF_y, and their density ratios are not Gram quantities (no χ² identity). **Conjectural, not pursued.**
6. **Twist direction (twist_h_vs_delta.py; proved; rigorous arithmetic).**
   - Proof: same as A, with a = ∂_θF/F and |a| ≤ 3.5 L |θ̇|_1 (3.5 twisted m-factors in F, full k, L = 3.3028 arb; Lemma T's 3.015 is proved only for the full-kernel chain). This gives arctan√h_e(θ′) ≤ arctan√h_e(θ) + 3.5 L |θ′ − θ|_1.
   - Compared with Δ-level transport, d(4 artanh h)/dr = 28 L √h/(1 − h) against 28 L. So h-level is better only for h < 0.382.
   - | c_k | 0.40 | 0.60 | 0.70 | 0.715 | 0.80 |
     |---|---|---|---|---|---|
     | ρ_h (h-level) | 0.01723 | 0.00901 | 0.00575 | 0.00530 | 0.00289 |
     | ρ_Δ (A10) | 0.05369 | 0.04092 | 0.03267 | 0.03125 | 0.02171 |
   - Centre counts are unchanged (A10: 36 orbits for c ≤ 0.70).

### D. What changes for S = 4
- The ψ-cover of an S = 4 free-vector certificate now needs 44 slice certificates at c_k = 0.715 (rigorous arithmetic), with any G-invariant e such that Fe ≠ 0. Each slice certificate (S = 4 Gram/ADMM at ψ_k > 0, Z2×Z2 symmetry only) is **open** and was not run (box limit 1 GiB; A8/A9 sizing).
- Nothing here uses S = 2 numerics for S = 4. The constant L_4 is a property of k_4 alone.
- **Δ(B_4^ex) ≤ 6.2274: open. Twist centres (36 orbits for c ≤ 0.70): open.**

### Status table (Addendum 13)
| item | status | U(1) |
|---|---|---|
| Lemma P′: \|Δ arctan√h_e\| ≤ L_S r (one link, k_S > 0, any unit e with Fe ≠ 0) | proved | U(1)-true |
| χ² identity E_μ(1−w)² = h_e; local bound 2√h·sd_μ(a) | proved | U(1)-true |
| P′ is sharp given (sup\|a\|, h) only | proved | U(1)-true |
| e ≥ 0 hypothesis of Lemma P dropped (constant sign of Fe by connectivity) | proved | U(1)-true |
| S = 4 ψ-slices: 44 at c_k = 0.715, 41 at 0.70, 27 at 0.60 (L_4 ≤ 3.3909) | rigorous arithmetic; slice certificates open | U(1)-true |
| chi2_check: all ratios ≤ 1; CS tight (0.5–0.8), sd_μ(a)/L = 0.09–0.36 | numeric | U(1)-true |
| averaged L² constant L2\* ≈ 2.147 (directional); radial 3.010; Haar 1.035 | numeric (config sup, not rigorous) | U(1)-false (direction factor) |
| 29 slices at 0.715 with L2\* | conjectural | U(1)-false |
| log k_4 not concave on [0, π] (peak of \|∂ log k_4\| at 2.341) | rigorous (arb, A12) | SU(2) |
| twist h-transport \|Δ arctan√h_e\| ≤ 3.5 L \|Δθ\|_1 | proved | U(1)-true |
| h-level twist beats Δ-level only for c_k < 0.382; ratio 5.9 at 0.715; counts unchanged | proved / rigorous arithmetic | U(1)-true |
| S = 4 cost via P′: 1.5–3 months serial on the Mac | estimate (conjectural) | – |
| Δ(B_4^ex) ≤ 6.2274; twist centres | **open** | – |


## ADDENDUM 14 (10 Dec, 15:00–15:20 PT): directional transport constant made rigorous — Lemma D gives sd_μ(a) ≤ 2.675 at S = 4 (arb), so ψ-slices 44 → 35 at c_k = 0.715; the same device on Lemma T gives L_eff ≤ 2.61 (arb), so twist-centre orbits 36 → 28 for c ≤ 0.70; Δ(B_4^ex) ≤ 6.2274 open

Branch tail-s4-2026-12-10, on 33efe4eb. Files: computations/p2opp_tail_s4_2026_12_10/a14/{rig_L2dir.py, rig_L2dir.json, rig_L2dir.log, rig_Leffdir.json, rig_Leffdir.log, bknots25.json, bknots0.json, beta_check.py, beta_check.json, beta_check.log, psi_grid_P14.py, psi_grid_P14.json, cover_count_A14.py, cover_count_A14_Ldir261.json, explore_a14_float.py, run14.sh, run14b.sh, res14.log, res14b.log} (the .log files are force-added text).
Every job: ulimit -v 1 GiB, nice 19, OMP_NUM_THREADS=1, python3 -P (venv2 for python-flint/numpy). Each arb run: 60–67 CPU-s, peak RSS 105 MiB. Box available memory ≥ 10.4 GiB and load ≤ 1.8 throughout (res14.log, res14b.log).

### Summary
- **Lemma S (sphere concentration; proved; U(1)-false: it is about the S² of directions in S³).** Take a positive Ψ on S³ with |∇ log Ψ| ≤ G₀ and Hess log Ψ ≥ −κ. Then on the geodesic sphere of radius θ about a point p, for every unit direction X at p,
  E[⟨n,X⟩^m | θ] ≤ β*_m(κ′(θ), G(θ)) for m = 1, 2.
  Here κ′ = sin²θ κ + sinθ|cosθ| G₀, G = sinθ G₀, and β*_m is an explicit one-dimensional ratio.
- **Lemma D (directional averaged transport constant; proved; constant rigorous, arb; U(1)-false).** The setting is Lemma P′ at S = 4, for any x, any link, any unit geodesic motion and any admissible e. Then
  **sd_μ(a) ≤ (sup_c E[g² | c])^{1/2} ≤ L_D := 2.675 (arb)**, against L_4 = 3.3909. Hence **|arctan√h_e(x′) − arctan√h_e(x)| ≤ 2.675 r**.
  - The proof combines Lemma S (m = 2, Ψ = k_4·k·k translates, κ = κ_4 + 2κ_1 ≤ 4.99448, G₀ = L_4 + 2L ≤ 9.9929) with the radial class C′(κ) of A5 Step 2 and an A5 Step 3 dual certificate with w = a + b p (25-knot b).
  - Without b (b = 0, cusp profiles allowed): L_D ≤ 2.77 (arb).
- **ψ-slice count at S = 4 (rigorous arithmetic on proved constants; U(1)-false through L_D): 35 slices at c_k = 0.715 (was 44), 33 at 0.70 (was 41), 21 at 0.60 (was 27).** The slice certificates themselves are open.
- **Floor of this route (numeric).** Gaussian profiles in C′(κ) with the same pointwise β* give 2.6556. So the certificate sits within 0.7% of what the "pointwise β*, then radial class" decoupling can ever give.
  - Getting to the configuration value 2.147 needs a coupled bound: the worst radial profile (a Gaussian at the antipode) is radial and so has β = 1/3, not β*.
  - Status of 2.147: still **conjectural** (numeric sup only).
- **Lemma T-dir (twist transport; proved; constant rigorous, arb; U(1)-false).** The same Lemma S (m = 1, three factors, κ = 2.5κ_1, G₀ = 3L) applied inside Lemma T (A10 A) gives **L_eff ≤ 2.61 (arb)**, against 3.015.
  - Twist-centre counts (A10 covering code, unchanged): **28 orbits for every c ≤ 0.70** (was 36), 36 at c = 0.715 (was 45), 66 at 0.80 (was 78).
  - Each centre still needs an S = 4 certificate: **open**.
- **Δ(B_4^ex) ≤ 6.2274 (h ≤ 0.91491): open.** No S = 2 number is used for S = 4.

### A. Lemma S — direction concentration on a geodesic sphere (proved; U(1)-false)
**Setting.** Ψ > 0 is smooth on S³, with |∇ log Ψ| ≤ G₀ and Hess log Ψ ≥ −κ as a quadratic form. Fix p ∈ S³ (by translation, p = 1), θ ∈ (0, π), and write u = cosθ + sinθ ω with ω in the unit S² of imaginary quaternions. Put ψ(ω) = Ψ(u) and V = log ψ. Fix a unit X and let s(ω) = arccos|⟨ω,X⟩| ∈ [0, π/2].

**Statement.** For m ∈ {1, 2},
∫ |⟨ω,X⟩|^m ψ dω / ∫ ψ dω ≤ β*_m(κ′, G) := ∫_0^{π/2} cos^m s · sin s · e^{−λ(s)} ds / ∫_0^{π/2} sin s · e^{−λ(s)} ds,
where λ(s) = ∫_0^s min(κ′σ, G) dσ, κ′ = sin²θ κ + sinθ|cosθ| G₀ and G = sinθ G₀.

*Proof.*
1. **Speed and acceleration.** Let ω(s) be a unit-speed great circle in S² and u(s) = (cosθ, sinθ ω(s)). Then |u̇| = sinθ. The tangential part of ü is −sinθ cosθ ∂_θ, where ∂_θ = (−sinθ, cosθ ω) is the unit radial field about p. (Indeed ü = (0, −sinθ ω), ⟨ü,u⟩ = −sin²θ, and ü − ⟨ü,u⟩u = −sinθcosθ(−sinθ, cosθω).)
   Hence V′ = sinθ⟨∇log Ψ, e⟩ and V″ = sin²θ Hess log Ψ(e,e) − sinθ cosθ ∂_θ log Ψ.
   So |V′| ≤ G and V″ ≥ −κ′ along every great circle.
2. **Profile.** Let ρ(s) be the average of ψ over the two circles {s(ω) = s} (around +X and −X). Then ∫F(s(ω))ψ dω = 4π∫_0^{π/2} F(s)ρ(s) sin s ds, and ρ is an average of the functions s ↦ ψ(ω_±(s,φ)) along meridians.
   - Each meridian function is κ′-semi-log-convex. A mixture of κ′-semi-log-convex functions is κ′-semi-log-convex (e^{κ′s²/2}ψ is log-convex, and sums of log-convex functions are log-convex). So (log ρ)″ ≥ −κ′.
   - (log ρ)′ is a weighted average of the meridian slopes, so (log ρ)′ ≥ −G.
   - ρ extends evenly through s = 0 (ω_±(−s,φ) = ω_±(s,φ+π)), so (log ρ)′(0) = 0.
   - Hence (log ρ)′(s) ≥ −min(κ′s, G) on [0, π/2].
3. **Chebyshev.** Write ρ = e^{−λ}q. Then (log q)′ ≥ 0, so q is nondecreasing, while cos^m s is decreasing on [0, π/2]. Chebyshev's integral inequality for the measure e^{−λ} sin s ds gives E_ρ[cos^m s] ≤ E_{e^{−λ}}[cos^m s] = β*_m. ∎

**Monotonicity (proved).** β*_m is nondecreasing in κ′ and in G. Raising either one makes the ratio of the new weight to the old one, e^{−λ₂}/e^{−λ₁}, nonincreasing; apply Chebyshev again. So upper bounds of κ′ and G on a θ-cell give an upper bound of β*_m on that cell.

**Remarks.**
- The coupled variant, which uses (∂_θ log Ψ)² + (V′/sinθ)² ≤ G₀² in step 1 (the constraint class stays closed under mixtures by Jensen), gains only 0.6% in β at θ = 2.32 (float). Not used.
- U(1): S¹ has no sphere of directions, so the gain does not exist there. **U(1)-false.**

### B. Lemma D — rigorous directional L² constant for Lemma P′ at S = 4 (proved; constant rigorous, arb; U(1)-false)
**Statement.** Let B_4^ex = FFᵀ with F = K_4(mK_4)³m^{1/2}. Take any x ∈ SU(2)^4 (any twist), any link a of x, any unit-speed geodesic x_a(t), and any unit e with Fe ≠ 0. Then sd_μ(a) ≤ L_D = 2.675, and so
**|arctan√h_e(x′) − arctan√h_e(x)| ≤ 2.675 · r** when x and x′ differ only in link a, by geodesic distance r.

*Proof.*
1. **Reduction to E_P[g²].** Lemma P′ (A13 A, step 1) writes a(z) as a ν_z-average of g = ∂_t log k_4(x_a(t)⁻¹u) at u = u_a¹. So Var_μ(a) ≤ E_μ[a²] ≤ E_μ E_{ν_z}[g²] = E_P[g²], with P ∝ F(x,z)·k_4(x_a⁻¹u)·R(u,z) ≥ 0.
2. **Conditioning on everything except u = u_a¹.** The ring of 4 has every link in exactly two plaquettes, each a translate in u_a (A4 hypotheses; the twisted plaquette is a translate in each variable). F has K_4 before slice 1 and K_4 after it, and m (not m^{1/2}) on slice 1, since F = K m K m K m K m^{1/2} and slice 1 is interior.
   So the conditional density of u is k_4(d(x_a,u)) · Ψ(u), with Ψ = k_4(d(u,c₁)) k(d(u,c₂)) k(d(u,c₃)) and the c_j fixed by the rest. Translate x_a to 1 and rotate (conjugation fixing 1) so that the motion is along X = i. Then g = ℓ_4(θ)·(−n_x), with ℓ_4 = (log k_4)′, θ = d(1,u) and n the direction of u.
   Nothing here depends on x, a, the twist, e or the slice index: **the bound is uniform over x and over all links**, as the slice transport needs.
3. **Polar decomposition.** E[g² | c] = ∫ ℓ_4² β_Ψ(θ) k_4(θ) Φ(θ) sin²θ dθ / ∫ k_4 Φ sin²θ dθ. Here Φ is the S²-average of Ψ (A5 Step 1) and β_Ψ(θ) = E[n_x² | θ].
4. **Constants of Ψ.** |∇log Ψ| ≤ G₀ = L_4 + 2L, since each factor has log-gradient ≤ its L_S. Hess log Ψ ≥ −κ with κ = κ_4 + 2κ_1 (A5 Step 2 formula; k_4 > 0).
   - Lemma S (m = 2) gives β_Ψ ≤ β*_2(κ′(θ), G(θ)).
   - Φ ∈ C′(κ) (A5 Step 2: three positive factors, each κ_j-semi-log-convex).
5. **Certificate.** E[g² | c] ≤ ∫ f k_4 Φ sin² / ∫ k_4 Φ sin², with f = ℓ_4² β*_2. The A5 Step 3 lemma with M = (λ − f) k_4 sin²θ and w = a + b p, b ≥ 0, a(π) = 0 and a(0) ≥ 0 gives ∫MΦ ≥ 0 for every Φ ∈ C′(κ). That is, sup_c E[g² | c] ≤ λ. Take λ = 2.675². ∎

**Constants and certificate (rig_L2dir.py; arb prec 110; rigorous).**
- (A) 200,000 θ-cells, K > 0 on every cell:
  - κ_4 ≤ 1.65704 (new; k_4 exact finite sum); κ_1 ≤ 1.66872 (A5, recomputed); L_4 ≤ 3.3909 and L ≤ 3.3010 (A12, recomputed).
  - So κ ≤ 4.99448 and G₀ ≤ 9.9929.
- (B) β*_2 upper bounds on 8192 coarse θ-cells, using cell upper bounds of κ′ and G (monotonicity). Each is an arb Riemann bound on 4096 s-cells: upper of cos²s·sin s times e^{−λ(left)} for the numerator, lower of sin s times e^{−λ(right)} for the denominator, with λ increasing. The max over θ is 0.7986.
- (C) On 262,144 fine θ-cells, f = (upper of ℓ_4²) × β*_2(coarse cell). The pointwise sup_θ ℓ_4√β*_2 ≤ 3.0078, so Lemma S alone, without the radial class, already gives 3.008.
- (D) Backward certificate, as in A5/A10 (self-consistent slope enclosure):

| λ^{1/2} | b | a(0) | certified |
|---|---|---|---|
| 2.665 | 25 knots | diverged | no |
| 2.67 | 25 knots | diverged | no |
| **2.675** | 25 knots (bknots25.json) | [1.80878 ± 1.1e-6] | **yes** |
| 2.68–2.77 | 25 knots | ≥ 1.817 | yes |
| 2.76 | 0 | diverged (−4.3e6) | no |
| 2.77 | 0 | [1.95746 ± 1.5e-6] | yes |

- The b-knots come from a float Nelder–Mead/Powell search (explore_a14_float.py; numeric), but only their certified values matter.
- The run was reproduced with the final script (res14.log, second block).

### C. ψ-slice counts at S = 4 (psi_grid_P14.py; arb arithmetic: r = lower((atan√c_t − atan√c_k)/L) floored at 6 decimals, N = 1 + ⌈upper((π/2 − r)/(2r))⌉; c_t = 0.91491)
| c_k | 0.60 | 0.65 | 0.70 | **0.715** | 0.75 | 0.80 | 0.85 | 0.88 | 0.90 |
|---|---|---|---|---|---|---|---|---|---|
| L_4 = 3.3909 (A13) | 27 | 32 | 41 | 44 | 55 | 81 | 146 | 275 | 651 |
| L_D = 2.77 (b = 0) | 22 | 27 | 34 | 37 | 45 | 66 | 119 | 225 | 531 |
| **L_D = 2.675 (proved)** | **21** | 26 | **33** | **35** | 43 | 64 | 115 | 217 | 513 |
| r (L_D = 2.675) | 0.038921 | 0.031643 | 0.02485 | 0.022898 | 0.018485 | 0.012502 | 0.006863 | 0.00363 | 0.001533 |
| route floor 2.6556 (numeric) | 21 | 26 | 32 | 35 | 43 | 63 | 115 | 216 | 510 |
| L2* = 2.1467 (A13, numeric) | 17 | 21 | 26 | 29 | 35 | 51 | 93 | 175 | 412 |

- Status: rigorous arithmetic on proved constants for the first three rows; numeric for the last two.
- Cost estimate (conjectural; A9 E per-slice estimate): 35 slices × 1–2 days, about **1.2–2.4 months serial on the Mac** (was 1.5–3). The slices are still independent and parallel.

### D. Lemma T-dir — the direction factor inside Lemma T (proved; constant rigorous, arb; U(1)-false)
**Setting.** A10 A, the twisted factor k(c⁻¹u_0) of slice i. Conditional on everything outside W, the density of u_0 is k(d(c,u))Ψ(u). Ψ is a product of three factors (G_j, or a plain k at the boundary), each with |∇log| ≤ L (an average of translates of k) and Hess log ≥ −κ_1. So Ψ ∈ C′(2.5κ_1) and G₀ = 3L.
**Change.** ∂_t log k(d(c(t),u)) = ℓ(d)·(−⟨n,ċ⟩), where n is the direction from c to u and ċ is fixed by the conditioning (through u_3, b_0, b_1), with |ċ| ≤ |θ̇_0| + |θ̇_1|. So E|g| ≤ |ċ| · E[|ℓ(d)| |⟨n, ċ/|ċ|⟩|]. Lemma S (m = 1) about c, then the radial certificate with f = |ℓ| β*_1, M = (λ − f) k sin²θ and b = 0, gives **L_eff,dir ≤ 2.61** (rig_Leffdir.json, mode twist; the "L2" field there is λ itself, not squared).
- 2.60 is not certified (diverged); 2.61 is certified with a(0) = [0.591700 ± 3.8e-7]. Float b = 0 value: 2.5915 (numeric).
- **Hence Δ(B_θ′) ≤ Δ(B_θ) + 28 · 2.61 · |θ′ − θ|_1** (static twists; non-static: 4 · 2.61 · Σ|Δθ_j|_1). Proved.
- **Centre counts** (cover_count_A14.py, a copy of A10's code with L as the argument; float covering geometry as in A10; S = 4 tail allowance 0.072575):

| c | 0.66 | 0.68 | 0.70 | 0.715 | 0.75 | 0.80 | 0.84 | 0.90 |
|---|---|---|---|---|---|---|---|---|
| ρ (L_eff = 3.015, A10) | 0.03620 | 0.03448 | 0.03267 | 0.03125 | 0.02767 | 0.02171 | 0.01591 | 0.00401 |
| orbits (A10) | 36 | 36 | 36 | 45 | 55 | 78 | 153 | 2080 |
| ρ (L_eff,dir = 2.61) | 0.04182 | 0.03983 | 0.03774 | 0.03610 | 0.03196 | 0.02508 | 0.01837 | 0.00463 |
| **orbits (A14)** | **28** | **28** | **28** | **36** | 36 | 66 | 105 | 1596 |

- Each centre still needs an S = 4 certificate at level c: **open**.

### E. What does not work, or is capped (quantified)
1. **Decoupling floor (numeric).** Any bound of the form "β_Ψ(θ) ≤ β*(θ) pointwise, then sup over Φ ∈ C′(κ)" is ≥ 2.6556, attained by the Gaussian at the antipode (beta_check.json). The certificate 2.675 is within 0.7% of that.
   The gap to 2.147 exists because that radial extremal is exactly radial, so its true β is 1/3. Closing it needs a **coupled (θ, anisotropy) class**, for example a 2-D dual certificate in (θ, tangential slope). Not attempted; **conjectural** that it reaches ≈ 2.2.
2. **Lemma S alone (no radial class): 3.008 (arb).** The radial class alone (b = 0, no direction factor): 3.12 (float). Neither suffices on its own; the combination gives 2.675.
3. **Lemma S is nearly tight pointwise (numeric).** At the A13 maximiser, β_Ψ(θ) comes within 0.011 of β*_2(θ) at its worst θ. Over 46 configurations (A13 maximiser, 40 random, 5 axis-aligned), β_Ψ − β* ≤ −0.0078 everywhere, so there is no violation, and the largest √E[g²] is 2.1467 (beta_check.json; numeric).
4. **Sign of a, Var vs second moment.** The bound uses E_μ[a²] ≥ Var_μ(a). In the worst configuration E[g] is not forced to vanish, so no rigorous gain was identified. Not pursued.
5. **Twist h-level transport still loses to Δ-level transport** (A13 C6). The 2.61 constant applies to the Δ-level Lemma T, which is what the counts above use.

### F. Toward Δ(B_4^ex) ≤ 6.2274
- **Combined S = 4 plan (conjectural cost).** 28 twist-centre orbits (c ≤ 0.70), each covered in ψ by 33 slices at c_k = 0.70. Alternatively, 36 orbits at c = 0.715 with 35 slices.
  - That is about 924–1260 slice certificates if every centre needs its own ψ-cover, against 36 × 41 = 1476 before (A13 numbers).
  - It is still far beyond the box (1 GiB) and beyond a reasonable Mac budget (A9 E), so it is **not a closure route as it stands**.
- **Δ(B_4^ex) ≤ 6.2274: open. Twist centres: open (28 orbits for c ≤ 0.70).**

### Status table (Addendum 14)
| item | status | U(1) |
|---|---|---|
| Lemma S: E[⟨n,X⟩^m \| θ] ≤ β*_m(κ′,G) on geodesic spheres (m = 1, 2); monotone in (κ′, G) | proved | U(1)-false |
| κ_4 ≤ 1.65704 (S³ semi-log-concavity of k_4) | rigorous (arb) | SU(2) |
| Lemma D: sd_μ(a) ≤ sup_c E[g²\|c]^{1/2} ≤ 2.675 at S = 4, uniform over x, links, twists, e, directions | proved; constant rigorous (arb) | U(1)-false |
| same with b = 0: ≤ 2.77; Lemma S alone (no radial class): ≤ 3.008 | rigorous (arb) | U(1)-false |
| \|Δ arctan√h_e\| ≤ 2.675 r per link at S = 4 | proved | U(1)-false (constant) |
| S = 4 ψ-slices: 35 at c_k = 0.715, 33 at 0.70, 21 at 0.60 | rigorous arithmetic on proved constants; slice certificates open | U(1)-false |
| decoupled-route floor 2.6556 (Gaussian at π) | numeric | U(1)-false |
| L2* ≈ 2.147, 29 slices | conjectural (numeric sup) | U(1)-false |
| β_Ψ ≤ β* on 46 configurations; max √E[g²] = 2.1467 | numeric | – |
| Lemma T-dir: L_eff,dir ≤ 2.61 (was 3.015), Δ-transport 28·2.61·\|Δθ\|_1 | proved; constant rigorous (arb) | U(1)-false |
| twist-centre orbits: 28 for c ≤ 0.70, 36 at 0.715, 66 at 0.80 | arithmetic on proved constants (A10 float covering code) | – |
| coupled (θ, anisotropy) class toward ≈ 2.2 | conjectural, not attempted | U(1)-false |
| S = 4 cost via P′ + L_D: 1.2–2.4 months serial per centre | estimate (conjectural) | – |
| Δ(B_4^ex) ≤ 6.2274; twist-centre certificates | **open** | – |


## ADDENDUM 15 (10 Dec, 15:20–18:20 PT): quotient-sphere coupling (Lemma Q + Lemma Q-dual) — the coupled (θ, direction) bound is certified: sd_μ(a) ≤ 2.536 at S = 4 (arb; was 2.675), ψ-slices 35 → 34 at c_k = 0.715 (33 → 31 at 0.70); route floor ≥ 2.4335 (numeric); twist constant unchanged (2.61); Δ(B_4^ex) ≤ 6.2274 open

Branch tail-s4-2026-12-10, on 172c1a5c. Files: computations/p2opp_tail_s4_2026_12_10/a15/{q2_primal_float.py, q2_primal_float.json, q2_float_eval.py, q2_dual_lp.py, q2_dual_lp2.py, q2_dual_lp3.py, rig_q2_verify.py, cert_q2_v3_12.json, verify4_cert_json.json, verify4_v3_12.json, verify4_v2_12.json, verify4_t12.json, verify3_v3_12_depth6.json, verify2_t12.json, verify2_t12e2.json, lp12_summary.json, lp12e2_summary.json, lp2_12_summary.json, lp3_12_summary.json, psi_grid_P15.py, psi_grid_P15.json, diag_viol.py, run15.sh, *.log} (the .log files are force-added text; no npz).
Every job: ulimit -v 1 GiB, nice 19, taskset one CPU, OMP/OPENBLAS threads 1, python3 -P (venv2). One heavy job at a time. Free memory logged every 30 s in res15.log: ≥ 10.3 GiB available during the final LP and all verifications (a dip to 3.2 GiB at 17:01 PT was another agent's job; the LP itself is capped at 1 GiB). The arb verifications take 2–160 CPU-s and ≤ 60 MiB RSS.

### Summary
- **Lemma Q (quotient sphere; proved; U(1)-false).** The S¹ of rotations about the motion axis X acts on S³ fixing θ and n_x. Averaging over it turns E[g² | c] into a problem on a great 2-sphere that carries θ and the direction factor jointly, with the same constants (κ = 4.99448, G₀ = 9.9929).
- **Lemma Q-dual (proved)** + a piecewise-bilinear certificate on a 12 × 24 (α, η) grid, checked in arb with adaptive splitting (rig_q2_verify.py v4, depth ≤ 12): **sup_c E[g² | c] ≤ 2.536², so sd_μ(a) ≤ L_Q := 2.536 at S = 4 (rigorous, arb)**, against 2.675 (A14).
  - So **|arctan√h_e(x′) − arctan√h_e(x)| ≤ 2.536 r** per link, uniform over x, links, twists, e and directions (proved; constant rigorous, arb).
  - **ψ-slices at S = 4 (rigorous arithmetic): 34 at c_k = 0.715 (was 35), 31 at 0.70 (was 33), 20 at 0.60 (was 21).**
- **Floor of the quotient route (numeric).** The ridge profile in the relaxed class C₂(κ, G₀) has value 2.4335, so no certificate of this relaxation can go below 2.4335 (32 slices at 0.715). The configuration value 2.1467 (29 slices) stays conjectural. The LP optimum on this grid is 2.5347 (float), and the certificate is within 0.05% of it.
- **No-go (numeric, quantified).** Even the route floor changes the S = 4 slice count by only 35 → 32 at c_k = 0.715. **The transport constants are now within a few slices of anything a single-link transport bound can deliver; further work on them has low value.**
- **Twist constant L_eff,dir ≤ 2.61: unchanged.** The quotient device applies there too (first moment), but it was not run (see D).
- **Δ(B_4^ex) ≤ 6.2274 (h ≤ 0.91491): open.** No S = 4 slice or twist-centre certificate has been computed.

### A. Lemma Q — quotient by the rotations about the motion axis (proved; U(1)-false)
**Setting.** As in Lemma D (A14 B): the conditional density of u = u_a¹ on S³ is k_4(θ)Ψ(u), with θ = d(1,u), Ψ = k_4(d(u,c₁))k(d(u,c₂))k(d(u,c₃)), |∇log Ψ| ≤ G₀ = 9.9929 and Hess log Ψ ≥ −κ, κ = 4.99448. The motion is along X = i, and g = ℓ_4(θ)(−n_x).

**Statement.** Write u = (u₀, u_x, u_y, u_z) and let Σ = {u_z = 0} ≅ S², a totally geodesic great 2-sphere with coordinates b = (b₀, b₁, b₂) = (u₀, u_x, u_y). Define ρ(b) = (1/2π)∫₀^{2π} Ψ(b₀, b₁, b₂cosφ, b₂sinφ) dφ. Then:
1. ∫_{S³} F(u₀,u_x) k_4 Ψ du = π ∫_Σ F(b₀,b₁) K_4(b₀) |b₂| ρ(b) dA(b) for every F. Hence E[g² | c] = ∫ f w ρ / ∫ w ρ, with **f = (K_4′(b₀)/K_4(b₀))² b₁²** (= ℓ_4² n_x²) and **w = K_4(b₀)|b₂|**.
2. ρ ∈ C₂(κ, G₀): ρ > 0 is smooth on Σ, |∇log ρ| ≤ G₀, and log ρ is κ-semi-convex along every great circle of Σ. So Hess log ρ ≥ −κ and Δ_Σ log ρ ≥ −2κ.
3. Without loss of generality ρ is even in b₁ and in b₂.

*Proof.*
1. In the coordinates u = (b₀, b₁, b₂cosφ, b₂sinφ) with b on the half-sphere b₂ ≥ 0, the volume of S³ is b₂ dA dφ. Integrating over φ gives 2π∫_{b₂≥0}; the full Σ with |b₂| counts each fibre twice, so the factor is π. Also k_4(θ) = K_4(cosθ) = K_4(b₀). And ℓ_4 = −sinθ K_4′/K_4, n_x = u_x/sinθ, so ℓ_4²n_x² = (K_4′/K_4)²b₁².
2. Let R_φ be the rotation by φ in the (u_y, u_z) plane, an isometry of S³ fixing 1 and i. Then ρ = (1/2π)∫ (Ψ∘R_φ)|_Σ dφ. Each Ψ∘R_φ has the same gradient and Hessian bounds as Ψ. Because Σ is totally geodesic, a unit-speed great circle of Σ is a geodesic of S³, so each (Ψ∘R_φ)|_Σ is κ-semi-log-convex along it with |∇ log| ≤ G₀.
   A mixture of κ-semi-log-convex functions is κ-semi-log-convex (A14 A step 2). ∇log ρ is a weighted average of the ∇log(Ψ∘R_φ) restricted to Σ, so |∇log ρ| ≤ G₀.
3. Evenness in b₂: R_π maps (b₂ cosφ, b₂ sinφ) to minus itself. Evenness in b₁: reflection b₁ ↦ −b₁ is an isometry of Σ that fixes f and w, and the class is closed under isometries and mixtures. Replacing ρ by its symmetrisation changes neither ∫ f w ρ nor ∫ w ρ. ∎

**Why this is coupled.** A14's decoupling bounded β_Ψ(θ) by β*(θ) and then took the worst radial profile Φ separately. Here one function ρ carries both, so the antipodal Gaussian that made A14 sharp (radial, true β = 1/3) is no longer paired with the extremal anisotropy. U(1): there is no S² of directions, so there is nothing to couple. **U(1)-false.**

### B. Lemma Q-dual and the certificate (proved; constant rigorous, arb)
**Lemma Q-dual (proved).** Let a be a Lipschitz vector field and b ≥ 0 a Lipschitz function on Σ, both piecewise C¹. Suppose that for every b ∈ Σ,
E(b) := div a + min_{|q| ≤ G₀} [q·(a + ∇b) + b|q|²] − 2κ b + (Λ − f) w ≥ 0.
Then ∫ (Λ − f) w ρ ≥ 0 for every ρ ∈ C₂(κ, G₀), and so sup_c E[g² | c] ≤ Λ.

*Proof.* Put V = log ρ and q = ∇V, so |q| ≤ G₀.
- By the divergence theorem, 0 = ∫ div(aρ) = ∫ ρ(div a + a·q).
- Also 0 = ∫ div(b∇ρ) = ∫ ρ(∇b·q + bΔV + b|q|²) ≥ ∫ ρ(∇b·q + b|q|² − 2κb), using b ≥ 0 and ΔV ≥ −2κ.
- Adding both to ∫(Λ − f)wρ gives ∫(Λ − f)wρ ≥ ∫ ρ E ≥ 0. ∎

**Certificate.** Work on the quarter sphere b₂ = cos α, b₀ = sin α cos η, b₁ = sin α sin η, with α ∈ [0, π/2] and η ∈ [0, π]. Here a = A e_α + C e_η, and A, C, b are bilinear on each cell of a 12 × 24 grid (continuous, so Lipschitz).
- Boundary conditions: A = 0 on α = π/2 and C = 0 on η = 0, π, so the even reflections across b₂ = 0 and b₁ = 0 stay continuous. A = C = 0 and b is constant on rows i ≤ 2, so the fields are smooth at the pole α = 0. b ≥ 0 at the nodes.
- div a = (1/sin α)[∂_α(sin α A) + ∂_η C] and ∇b = (∂_α b, ∂_η b / sin α).
- The certificate is cert_q2_v3_12.json: 975 nodal values, from q2_dual_lp3.py, a cutting-plane LP (float; numeric). The LP's own convergence check did not close: 398 samples still fell short of the LP's *extra* margin ε + 0.03w, and HiGHS returned status Unknown/Feasible. Only the arb check below matters.

**arb verification (rig_q2_verify.py v4; prec 80; rigorous).**
- For every cell, subcells are split adaptively (4 × 4 start, depth ≤ 12). On each subcell a lower bound of E is computed in arb:
  - The field ranges are exact: a bilinear field takes its extreme values at the corners, and its partial derivatives are linear in the other variable. Hulls are padded by 1e-15 relative.
  - φ(v, b) = min_{|q|≤G}[q·v + b|q|²] is decreasing in |v|, increasing in b and decreasing in G. So φ ≥ φ(v̄, b̲; 9.993), with the closed forms −G v̄ + b̲G² when v̄ ≥ 2b̲G is proved in arb, and −v̄²/(4b̲) otherwise.
  - A subcell is accepted only if arb proves E ≥ 0.
- The boundary conditions are asserted exactly on the nodal data.
- **Result: certified at Λ^{1/2} = 2.675, 2.54, 2.538 and 2.536** (verify4_v3_12.json), and reproduced from the committed JSON at 2.536 (verify4_cert_json.json): 588,628 subcells, 0 failed, max depth 10, worst lower margin +1.8e-8.

**Verifier fixes made during A15 (they matter for reading the earlier rejections):**
1. **v2 → v3.** v2 computed |v| as sqrt of a ball for v_α² + v_η² that could straddle 0, which gave NaN, and NaN counted as a failure. That rejected about 5,000 subcells in row i = 2 spuriously. This was conservative, never unsound. v3 uses |v_α|_up and |v_η|_up.
2. **v3 → v4.** At depth 6 the 16:11 and 17:10 PT certificates failed only on the equator strip (row i = 11, where w → 0 and Λ has no effect). There the true margin is about +1.7e-3 (float, at node (12, 2)), which wrapping at 1/256 cells cannot resolve; a 1/4096 subcell gives +5e-4 in arb. Depth 12 resolves it. v4 also decides acceptance in arb rather than through float(E.lower()) ≥ 0.

With v4, the earlier certificates read as follows:
| certificate | float √λ | arb result |
|---|---|---|
| eps 0.002, 16:11 PT | 2.5288 | certified at 2.6; **fails at 2.54** (worst −0.029, row 8 at η ≈ 0) |
| EPSR 0.03, 17:10 PT | 2.5347 | **fails at 2.54** (2.6 million bad subcells, worst −0.30, row 8 at η ≈ π/12) |
| v3, 18:02 PT (+ equator samples) | 2.5347 | **certified at 2.536** |

The earlier "−0.0176 at L = 2.6" rejection was therefore verifier resolution, not a defect of the certificate.

### C. ψ-slice counts at S = 4 (psi_grid_P15.py; same rule as A14 C)
| c_k | 0.60 | 0.65 | 0.70 | **0.715** | 0.75 | 0.80 | 0.85 | 0.88 | 0.90 |
|---|---|---|---|---|---|---|---|---|---|
| L_D = 2.675 (A14, arb) | 21 | 26 | 33 | 35 | 43 | 64 | 115 | 217 | 513 |
| **L_Q = 2.536 (A15, arb)** | **20** | 25 | **31** | **34** | 41 | 61 | 109 | 206 | 487 |
| quotient-route floor 2.4335 (numeric) | 19 | 24 | 30 | 32 | 40 | 58 | 105 | 198 | 467 |
| L2* = 2.1467 (A13, numeric) | 17 | 21 | 26 | 29 | 35 | 51 | 93 | 175 | 412 |

- Status: rigorous arithmetic on proved constants for the first two rows; numeric for the last two.
- Slice certificates: **open**.

### D. Other items (brief)
1. **Twist constant (not improved).** Lemma Q applies verbatim to Lemma T-dir: the first moment, with f = |K′/K||b₁|, κ = 2.5κ₁, G₀ = 3L and the full kernel k. It was not run, because under the time bound an LP plus verification takes about 25 min.
   - **Low value (estimate, not computed):** at c ≤ 0.70, A14's twist cover has 28 orbits at ρ = 0.03774. Going from 2.61 to the A14 float b = 0 value 2.5915 raises ρ by only 0.7%. Even a gain like this addendum's 5% would at best move the orbit count by a few. L_eff,dir ≤ 2.61 (A14, arb) stands.
2. **What a better quotient certificate would need.** It would need finer (α, η) grids. The 12 × 24 LP optimum is 2.5347, against the class floor of at least 2.4335. It would also need an exact cone formulation: φ ≥ t is a rotated second-order cone with one multiplier μ ≥ 0, since φ(v,b) = max_{μ≥0}[−|v|²/(4(b+μ)) − μG²]. The cutting-plane LP stalls at about 400 samples short of its margin. No SOCP solver is installed in venv2. The best possible gain is 34 → 32 slices at 0.715, so this is **not worth pursuing**.
3. **Below 2.4335** one needs information beyond (κ, G₀) on ρ, for example the three-factor product structure of Ψ, where the configuration sup is 2.1467. This is **conjectural**, and gains at most 5 slices.

### E. Toward Δ(B_4^ex) ≤ 6.2274
- Combined S = 4 plan (conjectural cost, A14 F rule): 28 twist-centre orbits × 31 ψ-slices (c_k = 0.70) = **868**, or 36 × 34 = 1224 at c_k = 0.715. A14 had 924–1260.
- The transport side is now within about 10% of its numeric floor. **The bottleneck is entirely the cost and number of the S = 4 slice certificates.**
- **Δ(B_4^ex) ≤ 6.2274: open.**

### Status table (Addendum 15)
| item | status | U(1) |
|---|---|---|
| Lemma Q: quotient by rotations about the motion axis; E[g²\|c] = ∫fwρ/∫wρ on a great S² with ρ ∈ C₂(κ, G₀) | proved | U(1)-false |
| Lemma Q-dual: pointwise E ≥ 0 for (a, b ≥ 0) ⇒ sup_c E[g²\|c] ≤ Λ | proved | U(1)-true (method); used on S² |
| sd_μ(a) ≤ 2.536 at S = 4 (cert_q2_v3_12.json, rig_q2_verify.py v4) | proved; constant rigorous (arb) | U(1)-false |
| \|Δ arctan√h_e\| ≤ 2.536 r per link at S = 4 | proved | U(1)-false (constant) |
| S = 4 ψ-slices: 34 at c_k = 0.715, 31 at 0.70, 20 at 0.60 | rigorous arithmetic on proved constants; slice certificates open | U(1)-false |
| 12 × 24 LP optimum 2.5347; LP-side convergence not reached | numeric | – |
| quotient-route floor ≥ 2.4335 (ridge profile in C₂) | numeric | U(1)-false |
| earlier rejections (−0.0176 at 2.6) were verifier resolution / NaN, not certificate defects | rigorous (arb re-check) | – |
| L2* ≈ 2.147 (29 slices) | conjectural (numeric sup) | U(1)-false |
| L_eff,dir ≤ 2.61 (twist) unchanged; quotient version not run | proved (A14); improvement not attempted | U(1)-false |
| combined S = 4 cover 868–1224 slice certificates | estimate (conjectural) | – |
| Δ(B_4^ex) ≤ 6.2274; twist-centre and slice certificates | **open** | – |


## ADDENDUM 16 (10 Dec, 18:22–19:00 PT): the combined S = 4 cover recounted. The A14 F / A15 E count (868–1224) used the margin twice; the correct count is 3510 at c_k = 0.70 and 4235 at c_k = 0.715. A joint (twist, ψ) h-level cover loses by 25× or more. The S = 4 Gram-slice route is quantified as infeasible. Δ(B_4^ex) ≤ 6.2274 is still open.

Branch tail-s4-2026-12-10, on c4418391. Files: computations/p2opp_tail_s4_2026_12_10/a16/{cover_joint_A16.py, cover_joint_A16.json, cover_joint_A16.log, sens_A16.py, sens_A16.json, sens_A16.log, run16.sh, res16.log}.

Every job ran under ulimit -v 1 GiB, nice 19, one CPU (taskset), OMP/OPENBLAS threads 1, python3 -P (venv2, python-flint). The two runs took 217 s and 3 s wall. The first attempt of cover_joint_A16.py was stopped by the 1 GiB cap: a 373 MiB lattice array was refused at ρ ≈ 1e-4. It was rerun with the twist-radius scan starting at 0.1·ρ_max. Box available memory was ≥ 11.56 GiB and load ≤ 1.22 throughout (res16.log, every 30 s). No certificate and no ADMM were run.

### Summary
- **Correction (proved, logic; U(1)-true).** A14 F and A15 E multiplied two quantities: twist-centre orbits at centre level c (Δ-transport radius ρ(c) needs **sup over all x** of h_e at the centre ≤ c), and ψ-slices counted for transport from c_k to the final target **c_t = 0.91491**, with c_k = c. That uses the margin c → c_t twice. If the ψ-transport takes h up to c_t on the centre's ψ-line, the centre is certified only at c_t, and the Δ-radius ρ(c_t) is 0 (A10 B). **The "868 / 1224" counts are not covers. They are withdrawn.**
- **Correct composition (Lemma C16; proved; U(1)-true framework, constants U(1)-false).** Slices at level c_k on the ψ-line of each twist centre, Lemma P′ with L_Q from c_k up to c, then Lemma T-dir Δ-transport in twist from c to the target:
  **N_A(c_k) = min over c ∈ (c_k, c_t) of orbits(ρ_Δ(c)) × slices(c_k → c).**
  - Rigorous arithmetic on proved constants (L_Q = 2.536, L_D = 2.61, tail 0.072575): **N_A = 2070 (c_k = 0.65), 3510 (0.70; best c = 0.7775: 45 orbits × 78 slices), 4235 (0.715; c = 0.795: 55 × 77), 6864 (0.75).** The 0.70 figure is 4.0× the withdrawn 868; the 0.715 figure is 3.5× the withdrawn 1224.
- **The transport constants cannot repair this (numeric, hypothetical rows).** Every constant at its known floor or conjectured value (L_Q = 2.1467, the conjectural configuration sup; L_D = 2.45) still gives ≥ 2970 at c_k = 0.70 and ≥ 3575 at 0.715. That is a gain of 15% at most. The brief's guidance not to squeeze sd_μ(a) or L_eff stands.
- **Joint (twist, ψ) h-level covers (candidate 1) lose by 25–60×.**
  - Product of twist cells × ψ-slices with h-level twist transport (A13 C6, proved pointwise constant 3.5 × 3.3010): ≥ 1.0e5 cells (rigorous arithmetic).
  - Volume lower bound for **any** cover by joint Lemma-P′ cells {L_Q|Δψ| + L_tw|Δθ|_1 ≤ R} (proved, elementary): ≥ 88,281 orbits at c_k = 0.70.
  - Break-even: the joint route can beat N_A only if the total h-level twist constant satisfies L_tw ≤ 2.30 at c_k = 0.70 (2.24 at 0.715), i.e. ≤ 0.66 per twisted factor. The proved constant is 11.55, so this needs a 5× gain. Conjectural that it is unreachable; see B.
- **What the slice level can be (direction 3; proved inequality, numeric inputs).** For every admissible e, Δ(B) ≤ 4 artanh(sup h_e), so **sup h_e ≥ tanh(Δ(B)/4)**. The figure "expected sup h ≈ 0.66" (A8, tanh(3.2/4)) is therefore a **lower bound** on any certifiable level, not an estimate of it. The S = 2 free-vector optimum is 0.7101 (A12, numeric), so c_k ≈ 0.70–0.72 is the realistic S = 4 range (conjectural). N_A is nondecreasing in c_k (proved), so **any c_k ≥ 0.65 needs ≥ 2070 slice certificates** on proved constants (≥ 1755 even with the conjectural constants).
- **Cost (direction 4; estimate, conjectural).**
  - One S = 4 ψ > 0 slice certificate is an ADMM on 4 Z2×Z2 blocks of about 41.6k. Each ADMM iteration needs 4 eigendecompositions, about 1.2e15 flop each, or 35–65 min each (A8 sizing). That is **2.3–4.3 h per iteration** at a 52 GiB peak.
  - At S = 2 a fresh slice needed about 1.25e4 iterations (A9), and a warm ψ-step of 36 iterations was not enough (A10). So 30–100 iterations per slice is optimistic. That is **3–18 days per slice**, and **≥ 2070 × 3 days ≈ 17 years serial** on the 64 GiB Mac.
  - A9 E's "1–2 days per fresh dual" corresponds to about 10 iterations and is optimistic.
  - **The S = 4 Gram-slice route is infeasible by 2–3 orders of magnitude**, whichever transport constants are used.
- **Δ(B_4^ex) ≤ 6.2274 (h ≤ 0.91491): open. The S = 4 target did not move.** No certificate was computed. The S = 4 route must change the certificate type, not the cover (see D).

### A. Lemma C16 — composing the ψ-cover with Δ-transport in twist (proved; U(1)-true framework)
**Statement.** Let c_k < c < c_t = 0.91491. Suppose there are twist centres θ_j whose diamonds of L1 radius ρ_Δ(c) = (6.30 − 4 artanh c − 0.072575)/(28 L_D) cover the twist box [π/2 ± 0.255]², up to the L3 symmetries. Suppose also that for each j there is one admissible G-invariant e_j and certificates h_{e_j} ≤ c_k on the slices link 0 = q(ψ_{j,k}), with ψ-spacing 2r and r = (atan√c − atan√c_k)/L_Q. Then Δ(B_θ) ≤ 6.30 for every θ in the box.

*Proof.*
1. Lemma P′ with L_Q (A15) gives h_{e_j} ≤ c on all of ψ ∈ [0, π/2] at θ_j. The bound is uniform over the other links, and the reduction lemma (§8.2) uses e_j G-invariant (A12 C1). So sup_x h_{e_j} ≤ c.
2. The free-vector lemma (A10 C) gives Δ(B_4^ex,θ_j) ≤ 4 artanh c.
3. A8 gives Δ(B_θ_j) ≤ 4 artanh c + 0.072575.
4. Lemma T-dir (A14 D) gives Δ(B_θ) ≤ Δ(B_θ_j) + 28 L_D |θ − θ_j|_1 ≤ 6.30. ∎

Each centre needs uniform level c over x, which only the ψ-transport from c_k supplies. So c_k < c is forced, and the ψ-margin is atan√c − atan√c_k, not atan√c_t − atan√c_k. This is what the A14 F / A15 E rule got wrong.

**Counts (cover_joint_A16.py; rigorous arithmetic).**
- r and ρ are arb lower bounds floored at 1e-6, and N = 1 + ⌈upper((π/2 − r)/(2r))⌉, as in A14 C.
- Twist geometry is the A14 diamond lattice. Its diamonds tile the plane exactly, a centre is kept iff its diamond meets the closed box, and orbits are taken under the L3 group of order 4. This reproduces A14's 28 orbits (c = 0.70) and 36 (0.715).
- The c-scan steps by 0.0025.

| c_k | best c | ρ_Δ(c) | orbits | r_ψ | slices | **N_A** | withdrawn A15 E rule |
|---|---|---|---|---|---|---|---|
| 0.60 | 0.75 | 0.031959 | 36 | 0.021556 | 37 | 1332 | – |
| 0.65 | 0.7775 | 0.028343 | 45 | 0.017397 | 46 | **2070** | – |
| 0.70 | 0.7775 | 0.028343 | 45 | 0.010231 | 78 | **3510** | 868 (28 × 31) |
| 0.715 | 0.795 | 0.025833 | 55 | 0.01035 | 77 | **4235** | 1224 (36 × 34) |
| 0.72 | 0.795 | 0.025833 | 55 | 0.009673 | 82 | 4510 | – |
| 0.75 | 0.8225 | 0.021475 | 78 | 0.009029 | 88 | 6864 | – |

The full c-tables are in cover_joint_A16.json. At c_k = 0.715, for example: c = 0.75 gives 36 × 170 = 6120, c = 0.80 gives 66 × 73 = 4818, and c = 0.84 gives 105 × 51 = 5355. The minimum is flat over c ≈ 0.77–0.82.

**Sensitivity to the constants (sens_A16.py).** Only the first row uses proved constants; the other rows are hypothetical (numeric).

| L_D (twist) / L_Q (ψ) | N_A(0.65) | N_A(0.70) | N_A(0.715) |
|---|---|---|---|
| 2.61 / 2.536 (proved) | 2070 | 3510 | 4235 |
| 2.61 / 2.4335 (quotient floor) | 1980 | 3375 | 4070 |
| 2.5915 / 2.536 (twist float) | 2070 | 3465 | 4125 |
| 2.45 / 2.536 | 1836 | 3105 | 3780 |
| 2.45 / 2.4335 | 1764 | 3015 | 3630 |
| 2.61 / 2.1467 (L2*, conjectural) | 1755 | 2970 | 3575 |

### B. Joint (twist, ψ) covers at h-level (candidate 1)
1. **Structured product (rigorous arithmetic; U(1)-true framework).** Twist cells of L1 radius ρ, each with its own e_j, times ψ-slices at the cell centre with radius (R − L_tw ρ)/L_Q, where R = atan√c_t − atan√c_k. Here L_tw is the h-level twist constant of A13 C6: |a| ≤ 3.5 L |θ̇|_1, which is proved with L = 3.3010 (arb), so L_tw = 11.5535. Optimised over ρ:

| c_k | L_tw = 11.55 (proved) | 3.5 × 2.4335 (hyp.) | 3.5 × 1.0 (hyp.) |
|---|---|---|---|
| 0.65 | 100,170 | 54,600 | 9,520 |
| 0.70 | 208,740 | 113,475 | 19,404 |
| 0.715 | 261,997 | 144,045 | 25,116 |

2. **Volume lower bound for any joint cover (proved, elementary; rigorous arithmetic).**
   - The cell {L_Q|Δψ| + L_tw|Δθ|_1 ≤ R} is a cross-polytope of volume 4ab²/3, with a = R/L_Q and b = R/L_tw.
   - Folding at ψ = 0 and π/2 (h is even there) never increases a cell's volume inside the fundamental domain [0, π/2] × box. So the number of cells is at least (π/2)(0.51)²/vol, and the number of orbits is at least that divided by 4.
   - This holds even with one global e for all cells, which is the only way a non-product joint cover is consistent with the free-vector lemma at each θ.
   - Lower bounds on orbits: **42,755 / 88,281 / 112,840** at c_k = 0.65 / 0.70 / 0.715 (L_tw proved). With L_tw = 3.5 × 2.4335 (hypothetical): 23,236 / 47,977 / 61,324.
3. **Break-even (rigorous arithmetic).** The volume bound falls below N_A only if L_tw ≤ 2.542 / 2.304 / 2.238, i.e. ≤ 0.726 / 0.658 / 0.640 per twisted factor.
   - Why: Δ-level transport, seen at h-level, has effective constant 28 L_D (1 − h)/(8√h) ≈ 2.1 at h ≈ 0.795. That is the (1 − h) factor of dΔ/dh = 4/(1 − h²) against d atan√h/dh. The h-level twist constant must beat it.
   - Per factor, 0.64–0.73 is below the Haar-weight directional value 1.035 of A13 (the value with no concentration at all). Even a correlation-free sum √3.25 instead of 3.5 (Minkowski) would need a per-factor constant ≤ 1.24.
   - Status: **conjectural no-go** (no lower bound on h-level twist constants is proved). U(1)-false (directional constants).
4. **Birkhoff-insertion twist transport (considered, not used; conjectural inputs).** The twist enters as a multiplication operator D_i = m_θ/m_θc at each slice. A diagonal is a Hilbert isometry, so inserting D_i moves rows by at most osc(log D_i) ≤ 2L|Δθ|_1, contracted by τ_i = tanh(Δ(subchain)/4) on the shorter side. That beats 4 L_D per slice only if τ_i < L_D/L = 0.79, i.e. Δ(subchain) < 4.3. The half-chains have Δ ≈ 6.2–6.9 (A10 E2 heuristic), so τ ≈ 0.92 and the route loses. It would also need the open subchain Δ's rigorously.

### C. Direction 2 (cheap uniform bound on sup h_e at S = 4): status
- **Lower bound (proved; U(1)-true).** sup h_e ≥ tanh(Δ(B)/4) for every admissible e. So the "large gap 0.66 vs 0.9149" is a gap between a **lower bound** on the certifiable level and the target, and it is the margin already used by c_t. At S = 2 the best certifiable level is 0.7101 (A12, numeric).
- **Gram-free closed form (proved; U(1)-true; not a bound by itself).** With e = F1/‖F1‖ (constant function pushed through F; Fe > 0 since F > 0 at S = 4):
  1 + h_e(x) = B(x,x)·⟨1, B1⟩/(B1)(x)².
  This uses only chain integrals. Any rigorous enclosure of sup_x of this ratio is a 7-slice integral over SU(2)^{28}. The pointwise route B(x,x) ≤ sup_y[B(x,y)/(B1)(x)]·(B1)(x) loses e^{Δ/2} (A11 item 2b). **Not viable as is.** The quality of this e against Perron was not measured.
- The A11 branch-and-bound at S = 4 (≈ 3e23 flop) and the A10 E Gram-free routes are unchanged. **No cheap uniform bound was found.**

### D. Consequence and next step
- The S = 4 route "Gram/ADMM slice certificates + transport" needs ≥ 2070 certificates (proved constants, any c_k ≥ 0.65) at 3–18 days each (conjectural). **It cannot close on any realistic hardware.** Transport work (A13–A15) is finished in the sense that the floors change N_A by ≤ 15%.
- What could still change the verdict (all conjectural):
  1. A certificate that is **uniform in ψ by construction**, so there are no slices. For example, a Gram certificate in which link 0 stays a free variable (cost ×(features of link 0) ≈ 55 in dimension). Or a symmetry that makes h_e independent of ψ to leading order.
  2. A **Δ-level ψ-transport**. Δ is a sup over x, so this would need a statement about the projective diameter of a family {B(x,·): x_0 ∈ arc}, not a pointwise one.
  3. Abandoning S = 4: a model with a cheaper tail. A10 D shows mixed S = 3/4 fails with current constants (ε_3 > 1). So this needs a new tail lemma for k_3 (non-positive) or a different truncation (for example a positivity-preserving heat-kernel truncation instead of the spin cut).
- **Suggested next mathematical step:** item 3. Look for a positivity-preserving truncation with ε < 1 at S = 3, so that the rule tail converges. For example, take k_S^+ = k_S + δ·(constant) to restore positivity, at the cost of an explicit ε shift. That would cut the Gram from 166,375 to 27,000 features (A10 D) and make one slice certificate an hours-scale job on the Mac. Even then N_A × (per-slice cost) must be re-sized with Lemma C16, not with the A15 E rule.

### Status table (Addendum 16)
| item | status | U(1) |
|---|---|---|
| A14 F / A15 E combined count (868–1224) | **withdrawn** (uses the margin c → c_t twice) | – |
| Lemma C16 (composition: ψ to level c at centres, then Δ-transport in twist) | proved | U(1)-true framework |
| N_A = 2070 / 3510 / 4235 / 6864 at c_k = 0.65 / 0.70 / 0.715 / 0.75 | rigorous arithmetic on proved constants; certificates open | U(1)-false (constants) |
| N_A nondecreasing in c_k | proved | – |
| N_A with all transport floors ≥ 2970 (0.70), ≥ 3575 (0.715) | numeric (hypothetical constants) | U(1)-false |
| joint product with h-level twist (proved L_tw = 11.55): ≥ 1.0e5 | rigorous arithmetic | U(1)-true |
| volume lower bound for any joint Lemma-P′-cell cover: ≥ 88,281 orbits (c_k = 0.70) | proved (elementary) + rigorous arithmetic | U(1)-true |
| break-even L_tw ≤ 2.30 (0.70), 2.24 (0.715), i.e. ≤ 0.66 per twisted factor | rigorous arithmetic | – |
| joint h-level route cannot reach break-even | conjectural | U(1)-false |
| sup h_e ≥ tanh(Δ(B)/4); "0.66" is a lower bound on any certifiable level | proved | U(1)-true |
| Gram-free identity 1 + h_{F1} = B(x,x)⟨1,B1⟩/(B1)(x)² | proved (not a bound) | U(1)-true |
| one S = 4 slice: 2.3–4.3 h per ADMM iteration, 3–18 days per slice; ≥ 17 years serial | estimate (conjectural) | – |
| Birkhoff-insertion twist transport loses (τ ≈ 0.92 > 0.79) | conjectural (heuristic Δ inputs) | U(1)-true |
| Δ(B_4^ex) ≤ 6.2274; twist-centre and slice certificates | **open** | – |


## ADDENDUM 17 (10 Dec, 18:45–19:10 PT): change the end kernel, not the cover. A cubic end kernel p (spin ≤ 3, chosen for relative-sup accuracy, not the spin cut k_3) has ε_p ≤ 0.1968 < 1 (arb). The A8/A10 tail machinery carries over verbatim (Lemma R). With p at the 8 end steps and k_4 inside, E_{p,4} ≤ 0.19073 (rigorous), so Δ(B) ≤ Δ(B_{p,4}^ex) + 0.77238. The model target is Δ(B_{p,4}^ex) ≤ 5.5276 (h ≤ 0.88137) on a 27,000-dim free-link Gram (was 166,375). Lemma C16 cover: 10,374 slices at c_k = 0.70 (proved constants). One slice costs about 230× fewer flops. Δ(B_4^ex) ≤ 6.2274 and the P2opp target are still open.

Branch tail-s4-2026-12-10, on a0f27138. Files: computations/p2opp_tail_s4_2026_12_10/a17/{explore_p.py, opt_p.py, opt_p_single.json, opt_E.py, opt_E.json, mk_consts.py, c34_{eps,L1,v}.json, bcm34_{eps,L1}.json, allp_check.py, c33_allp.json, bcm33_allp.json, p_A17.json, rig_p.py, rig_p_A17.json, c34_rig_A17.json, bcm34_rig_A17.json, cover_A17.py, cover_A17*.json, run17.sh, res17.log}.

Every job ran under ulimit -v 1 GiB, one thread, nice 19, python3 -P (venv2). The largest run (the arb certificates) took 6.7 CPU-s at 63 MiB; the combinatorics took 42 CPU-s at 12 MiB. Box MemAvailable was ≥ 11.8 GiB and load ≤ 1.5 throughout. No Gram, ADMM or model certificate was run.

### Summary
- **The end-step obstruction at S = 3 was an artefact of the spin cut.** ε_3 = 6.657 measures how badly k_3 = Σ_{s≤3}(s+1)w^{s(s+2)}χ_s fits k at the relative antipode, where k(π) = 0.00825 and k_3(π) < 0. Any real class function p of spin ≤ 3 (a cubic in x = cos θ) gives the same 30-dim per-link feature space. Choosing its 4 coefficients for relative accuracy instead of L²(Haar) accuracy changes everything:
  - **p = 0.999270 U_0 + 0.938252 U_1 + 0.388601 U_2 + 0.0703762 U_3** (k_3 has 1, 0.945458, 0.406837, 0.094433).
  - Rigorous (arb): **ε_p ≤ 0.19672**, **min p ≥ 0.0070641 > 0**, **L_p = sup|d log p/dθ| ≤ 3.3783**, and all four ĉ_s > 0. So p is positive pointwise and K_p is a positive semidefinite operator.
- **Lemma R (re-split; proved; U(1)-true framework).** Lemmas V, V2, V3, C and the block_comb_mixed bound hold with k_> replaced by g = k − p, for any real class function p with p(u⁻¹) = p(u). Their constants are the same radial quantities with g in place of k_>.
- **Rigorous end constants for p (arb):** vertex J/I ∈ [−0.027, 0.0255] (k_3: 0.103); end-2 J/I ∈ [−0.0191, 0.0193] (k_3: 0.0365); ε_L1 ≤ 0.058 (k_3: 0.254); γ2* ≤ 0.0063 (k_3: 0.45).
- **E_{p,4} ≤ 0.190732 (rigorous: arb constants, exact rationals for orders 1–3, float order 4 with a 1e-9 margin, convergent rule tail).** The rule polynomial alone gives 0.4433 < 1. So **ε < 1 holds in exactly the sense A10 D needs.** The Δ shift is 0.772384, and closure against 6.30 needs **Δ(B_{p,4}^ex) ≤ 5.52762, i.e. h ≤ 0.88137.**
- **Literal candidates from the brief fail (numeric):**
  - k_3 + δ·1 has best ε = 1.32 (δ = 0.0453), and its cancellation constants get worse (0.47–0.63), because a constant shift gives g a nonzero mean.
  - The all-cubic model (p on all 32 steps) gives E ≈ 0.90: 24 interior edges at about 0.016 each.
  - Interior steps must stay at k_4.
- **Cover (Lemma C16 with the new tail; rigorous arithmetic, certificates open):** N_A = 3,245 / 5,412 / **10,374** / 13,020 at c_k = 0.60 / 0.65 / **0.70** / 0.715, using the proved ψ constant L_p = 3.3783. With a hypothetical L_Q,p = 2.536 (A15 machinery redone for p; not done) it is 2,475 / 4,092 / 7,826 / 9,870. That is about 3× the S = 4 counts, because the tail allowance 0.772 shrinks the twist radius.
- **Cost (estimate, conjectural):**
  - A ψ > 0 slice is 4 Z2×Z2 blocks of about 6,750 (largest U(1) block at ψ = 0: 3,096). That is 0.68 GiB per complex128 block and about 3 GiB peak per ADMM. Each eigh is about 5e12 flop, 9–17 s on the Mac, so one iteration takes 35–70 s.
  - At 30–100 iterations per slice that is 0.3–1.9 h per slice, against 3–18 days at S = 4. The total for 10,374 slices is **0.35–2.3 years serial**, against ≥ 17 years at S = 4.
  - Interior S = 4 T-modes add 1–2 days per twist orbit, and there are 91 orbits.
  - **The route verdict improves by 1–2 orders of magnitude but is still not a single-Mac job.** The slices are independent, so it is embarrassingly parallel.

### A. Lemma R (re-split of the end kernel) — proved; U(1)-true framework (constants SU(2))
**Setting.** For each step σ let p_σ be k_4 (interior) or a real class function p with p(u⁻¹) = p(u) (end steps), and write k = p_σ + g_σ. Let B^{(p)} be the path integral of Addendum 4 with k → p_σ on every step and m exact. Let ε_σ = sup|g_σ|/k. The block constants (vertex, vertex2 by Cauchy–Schwarz, edge, end-2, ε_L1) are defined as in Addenda 4, 5, 7, 8 and 10 with k_> replaced by g_σ.

**Statement.** |B^{(p)}(x,y)/B(x,y) − 1| ≤ E, where E is the block_comb_mixed bound (Lemma V3 optimal covers for low orders, plus the Addendum-4 rule polynomial for the rest) evaluated at these constants.

*Proof.* Expand ∏(p_σ) = ∏(k − g_σ), so B^{(p)} − B = Σ_{A≠∅}(−1)^{|A|}T_A, with g on the A-steps. Each step of the proofs of Lemmas V, V2, V3 and C uses only:
1. k > 0 and m ≥ 0;
2. each g-factor is a function of the relative angle of its two endpoints, so it is a translate in each variable and the twist is absorbed exactly as before;
3. |g| ≤ ε k pointwise for orphans;
4. the radial reduction and the dual-certificate lemma (A5 Steps 1–3), which take an arbitrary continuous M(θ) = (γk ± g)sin²θ, (γk − |g|)sin²θ or (γk − g²/k)sin²θ;
5. Lemma K, which concerns only the exact kernels in the block.

No step uses that k_> has spin > S (no orthogonality or spectral property). The Cauchy–Schwarz step for vertex2 with one end step and one interior step gives √(γ2*_p · γ2*_4). ∎

**Model properties (proved).**
- (i) p has spin ≤ 3, so K_p maps into spin ≤ 3 on each link. The x-features of B^{(p)} = K_p m K_4 ⋯ K_4 m K_p are 30 per link, and the free-link Gram is 30³ = 27,000.
- (ii) K_p is real symmetric, so B^{(p)} = FFᵀ with F = K_p(mK_4)³m^{1/2}. The free-vector lemma (A10 C) applies.
- (iii) ε_p < 1 gives p ≥ (1 − ε_p)k > 0, so F > 0. Lemma P′ (A13) applies to link 0 with L_S = L_p ≤ 3.3783.
- (iv) The reduction lemma (§8.2) needs only gauge covariance, which class functions keep.
- (v) The T0 caveat is unchanged: the certificate must be for the exact path-integral model. Any computed compression with intermediate cutoffs needs its own tail, as for B_4^ex.

### B. Design and rigorous constants
**Design (float, numeric).**
- explore_p.py reproduces the k_3 constants with the b = 0 certificate: end-2+ 0.03605, vertex 0.1025, ε_L1 0.2533, γ2* 0.4451. These match A7, A8 and A10.
- opt_p.py minimises single targets. The four designs give (ε, end-2, vertex, ε_L1):
  - min ε: 0.0693, 0.0313, 0.0416, 0.0467;
  - min end-2: 2.04, 0.0161, 0.0290, 0.0644;
  - min vertex: 1.28, 0.0200, 0.0214, 0.0476;
  - min ε_L1: 0.674, 0.0252, 0.0268, 0.0306.
- With A8's rigorous S = 4 interior constants, the min-ε and min-ε_L1 designs give E = 0.308 and 0.280.
- opt_E.py minimises E directly (Nelder–Mead over the 4 coefficients, block_comb_mixed in the loop) and gives E = 0.190 at float constants. That design, rounded to 6 digits, is p_A17.json.

**Rigorous (rig_p.py; arb prec 110; 131,072 θ-cells; series to s = 30 plus tail ball; κ1 ≤ 1.66872 recomputed in-run; b = 0 certificates):**

| constant | κ | certified | float (b = 0) | Gaussian-centre lower bound (numeric) | k_3 value (A7/A8/A10) |
|---|---|---|---|---|---|
| ε_p = sup\|k − p\|/k | – | **≤ 0.19672** | 0.19317 | – | 6.657 |
| vertex J/I | 3κ1 | **[−0.027, 0.0255]** | 0.0250 | 0.0247 | 0.103 |
| end-2 J/I | 2.25κ1 | **[−0.0191, 0.0193]** | 0.01897 | 0.0177 | 0.0365 |
| ε_L1 | 3κ1 | **≤ 0.058** | 0.0550 | – | 0.254 |
| γ2* (∫(g²/k)Φ / ∫kΦ) | 3κ1 | **≤ 0.0063** | 0.00591 | – | 0.45 |
| min p | – | ≥ 0.0070641 | 0.0070642 | – | k_3 < 0 |
| L_p | – | ≤ 3.3783 | 3.3724 | – | (L_4 = 3.3909) |

- In arb the b = 0 certificate switches sharply: vertex+ fails at 0.026 and passes at 0.027, and float at 2,048–16,384 cells is about 5% optimistic.
- b-knots were not used. They could gain at most about 8% on end-2 (class bound 0.0177).

### C. E_{p,4} (block_comb_mixed.py, Se = 3 with p, Si = 4 with A8 rigorous constants; c34_rig_A17.json → bcm34_rig_A17.json)
| order | 1 | 2 | 3 | 4 (float ×(1+1e-9)) | > 4 (rule tail) | **E_{p,4}** |
|---|---|---|---|---|---|---|
| sum | 0.16208 | 0.024987 | 0.0022267 | 2.1014e-4 | 1.2272e-3 | **0.190732** |

- Rule polynomial alone: 0.4433 (A10 D with k_3: 397). Shift: 2 log((1+E)/(1−E)) = **0.772384**. Needed: **Δ(B_{p,4}^ex) ≤ 5.52762, h ≤ 0.88137.** E is two-sided, so also Δ(B_{p,4}^ex) ≤ Δ(B) + 0.7724.
- The first order is dominated by the 8 end-2 blocks (8 × 0.0193 = 0.154). The Gaussian-at-π class floor 0.0177 caps the gain from sharper end-2 certificates at about 8%.
- Comparison: mixed k_3/k_4 (A10 D) has E ≥ 0.6502 with a divergent rule tail. S = 4 (A8) has E = 0.01814 on a 166,375-dim Gram.
- Plausibility (numeric/conjectural): Δ(B) ≈ 3.2 sampled, so Δ(B_{p,4}^ex) ≲ 3.2 + 0.77 in the worst case. The certifiable slice level is ≥ tanh(Δ/4) (A16), i.e. ≈ 0.66–0.72, against the target 0.881.

### D. Cover re-sized with Lemma C16 (cover_A17.py; same geometry and rules as cover_joint_A16.py; rigorous arithmetic; certificates open)
ρ_Δ(c) = (6.30 − 4 artanh c − 0.772384)/(28 · 2.61) (Lemma T-dir, exact B). The ψ-transport is Lemma P′(iii) for the end kernel p with L_p ≤ 3.3783 (proved). c ranges below c_t = 0.88137.

| c_k | N_A (L_p = 3.3783, proved) | best c: orbits × slices | N_A (L_Q,p = 2.536, hypothetical) | S = 4, A16 (proved) |
|---|---|---|---|---|
| 0.60 | 3,245 | 0.7225: 55 × 59 | 2,475 | 1,332 |
| 0.65 | 5,412 | 0.7425: 66 × 82 | 4,092 | 2,070 |
| **0.70** | **10,374** | 0.77: 91 × 114 | 7,826 | 3,510 |
| 0.715 | 13,020 | 0.78: 105 × 124 | 9,870 | 4,235 |
| 0.75 | 24,327 | 0.8025: 153 × 159 | 18,360 | 6,864 |

Hypothetical smaller tails (cover_A17_hypTAIL*.json) give, at c_k = 0.70 (proved L_p): 8,346 (tail 0.6) and 6,600 (tail 0.4).

### E. Cost of one S_e = 3 slice and of the cover (estimate; conjectural)
- Gram: 27,000 free-link features.
  - At ψ = 0 the largest U(1) block is 3,096. This is exact enumeration, and the same code gives 15,735 for S = 4 (A8).
  - At ψ > 0 there are about 4 Z2×Z2 blocks of about 6,750 each: 0.68 GiB in complex128, about 3 GiB ADMM peak. That fits the Mac but not the box's 1 GiB rule.
- Flops (A8 scaling): eigh ≈ 5.1e12, which is 9–17 s at 0.3–0.6 TFLOP/s. Shifted Cholesky ≈ 8.5e11, 2–4 s. So 35–70 s per ADMM iteration (4 blocks). That is **≈ 230× cheaper than one S = 4 iteration** (2.3–4.3 h).
- Per slice:
  - 30–100 iterations (optimistic, A16): 0.3–1.9 h.
  - A fresh 1.25e4-iteration solve (A9, S = 2): 5–10 days.
- Cover at c_k = 0.70 (10,374 slices): **≈ 3,000–20,000 h ≈ 0.35–2.3 years serial (optimistic)**, against ≥ 17 years for S = 4.
- Interior: the k_4 chain still needs S = 4 T-modes or exact compression per twist centre, 1–2 days each (A8). With 91 orbits that is 3–6 months serial.
- **Verdict:** the certificate type changed at the model level (first rigorous tail at Gram size 27,000), and the cost improves by 1–2 orders of magnitude. The route is **still infeasible on one Mac** and becomes cluster-scale (parallel over slices and twist centres). Estimate.

### F. The two A16 D alternatives, briefly
1. **Certificate uniform in ψ (link 0 kept as a variable) — now more attractive; feasibility open.**
   - At S = 2, G(ψ) has trig degree 4 = 2S in ψ (A12, numeric). At S_e = 3 the degree is presumably 6 (conjectural).
   - A ψ-uniform certificate is then a PSD condition on a matrix trig polynomial. By the matrix Fejér–Riesz / Markov–Lukács parametrisation (exact in one variable; literature, U(1)-true), it becomes a Gram of size (3 + D/2 + 1) × 27,000 if the slice multipliers may vary with ψ at degree D.
   - D = 0 gives 108,000, about 64× one slice in flops. That would replace about 114 slices per centre and would also remove the ψ margin from Lemma C16: the centre level is then c_k itself, so ρ_Δ(0.70) = 0.0282, about 45 orbits.
   - Open question: whether a D = 0 (or small-D) multiplier exists with margin. S-fixed transport of a single-point dual (D = 0, not jointly optimised) reaches only 1e-4 to 3e-3 in ψ (A9), so joint optimisation is essential. Conjectural.
2. **Δ-level ψ-transport — reduces to Lemma P / P′ (no gain; argument).**
   - Rows of B satisfy d_H(B(x,·), B(x′,·)) ≤ 2L_p r when x, x′ differ by r in link 0.
   - But the slice certificates bound h_e for one G-invariant e, and Δ ≤ 4 artanh(sup_x h_e) needs sup over all x. Extending from slices to all x is exactly h-level ψ-transport, i.e. Lemma P′.
   - A row-metric (Δ-level) statement on a net does not help, because Δ is a sup over 4 independent points and the gauge reduction fixes link 0 for only one point at a time.
   - Conjectural no-gain; U(1)-true logic.

### G. Next mathematical step (suggested)
1. **Box pilot for the ψ-uniform certificate (F1) at S = 2.** On one Z2×Z2 block (about 690–2,744 dims × 3 for degree 4), test whether one jointly optimised multiplier (D = 0, then D = 2) certifies h ≤ c over a ψ-interval of length ≫ 3e-3. That decides whether the S_e = 3 route needs about 45 certificates of 108k or 10⁴ slices of 27k.
2. **Shrink the 0.772 tail.** First-order end terms of the form a(x) or b(y) drop out of Δ. A rigorous version needs the y-oscillation of the end-step error ratio, i.e. a Birkhoff contraction of the subchain (A10 E1), possibly bootstrapped from the model certificate itself. That would raise c_t and enlarge the twist radius.
3. **Redo Lemma D/Q (A14–A15) for p** to replace L_p = 3.3783 by an averaged constant. The hypothetical gain is 25% in N_A.

### Status table (Addendum 17)
| item | status | U(1) |
|---|---|---|
| Lemma R: V/V2/V3/C/block_comb_mixed with k_> → g = k − p, for any real symmetric class function p | proved | U(1)-true framework |
| p_A17 (spin ≤ 3): ε_p ≤ 0.19672, min p ≥ 0.0070641, L_p ≤ 3.3783, ĉ_s > 0 | rigorous (arb) | SU(2) |
| p_A17 vertex [−0.027, 0.0255], end-2 [−0.0191, 0.0193], ε_L1 ≤ 0.058, γ2* ≤ 0.0063 | rigorous (arb) | SU(2) |
| E_{p,4} ≤ 0.190732; Δ(B) ≤ Δ(B_{p,4}^ex) + 0.772384 (and the reverse) | rigorous (arb constants, exact rationals, float order 4 with margin) | method U(1)-true |
| rule polynomial converges (0.4433 < 1); ε < 1 at S_e = 3 | rigorous | U(1)-true method |
| Δ(B_{p,4}^ex) ≤ 5.52762 (h ≤ 0.88137) needed; 27,000-dim free-link Gram | **open** (target); Gram size proved | – |
| k_3 + δ·1: best ε = 1.32, cancellation 0.47–0.63 | numeric | SU(2) |
| all-cubic model E ≈ 0.90 | numeric (float constants) | U(1)-true method |
| N_A = 3,245 / 5,412 / 10,374 / 13,020 (c_k = 0.60 / 0.65 / 0.70 / 0.715), proved L_p | rigorous arithmetic; certificates open | U(1)-false constants |
| N_A with L_Q,p = 2.536: 2,475 / 4,092 / 7,826 / 9,870 | numeric (hypothetical constant) | – |
| slice cost 35–70 s per ADMM iteration (≈ 230× < S = 4); cover 0.35–2.3 years serial; T-modes 3–6 months | estimate (conjectural) | – |
| ψ-uniform Fejér–Riesz certificate: 108k Gram per centre, ~45 orbits | conjectural (feasibility open) | U(1)-true |
| Δ-level ψ-transport reduces to Lemma P′ | argument (conjectural no-gain) | U(1)-true |
| Δ(B_4^ex) ≤ 6.2274; Δ(B_{p,4}^ex) ≤ 5.5276; P2opp Δ ≤ 6.30 | **open** | – |


## ADDENDUM 18 (10 Dec, 19:01–20:10 PT): a ψ-uniform joint multiplier works at S = 2. One ψ-independent (D = 0) multiplier certifies h ≤ 0.9149 on all of ψ ∈ [0, 0.45] (rigorous*, float), against 1e-4 to 3e-3 for an S-fixed single-point dual. Independent recheck with extra allowances passes. [0, 0.60] and the full line fail at D = 0, and D = 2 on the full line is still negative. Lemma X (separable perturbations drop out of Δ) is proved, but the A17 shift 0.7724 is sharp given only E, so the tail is unchanged rigorously. Δ(B_{p,4}^ex) ≤ 5.5276 and Δ(B_4^ex) ≤ 6.2274 are still open.

Branch tail-s4-2026-12-10, on fd8541f6. Files: computations/p2opp_tail_s4_2026_12_10/a18/{build18.py, build18.json, sym18.py, sym18.json, common18.py, warm18.py, admm18.py, verify18.py, verify18b.py, leak18.py, leak18.json, scurve18.py, hilbert_check.py, cover_A18.py, cover_A18.json, j*_D*.json, verify_*.json, verify18b_*.json, run18.sh}; logs/ is gitignored and kept on the box. The data18/*.npz files (≈ 2.7 GB, built and solver data) and sym18.npz are not committed.

Every job ran under ulimit -v 1 GiB, one thread (OMP/OPENBLAS/MKL = 1), nice 19, python3 -P (venv2), one heavy job at a time. Box MemAvailable was ≥ 9.9 GiB and load ≤ 2.4 throughout. The largest peaks were jf2_D2 (928 MiB RSS, then an ArrayMemoryError under the cap), jf2b_D2 (835 MiB, 605 CPU-s), and build (759 MiB, 103 CPU-s).

**Tags.** rigorous* = float64 with Weyl allowances and no directed rounding. It is not arb-rigorous, so it is not a certificate for Lean or for the audit chain until it is redone with interval arithmetic.

### Summary
- **Setting (numeric setup, A12 data).** The S = 2 ex model has the centre twist and link 0 on the ψ-line q(ψ) = (sin ψ, 0, cos ψ, 0), with three free links (n = 2744).
  - There is an exact Z2×Z2 symmetry (g1 = conjugation by j on every free link; g2 = R(i,i) composed with the swap of free links 1 ↔ 3), with blocks 702 / 674 / 684 / 684.
  - G(ψ) is a real trig polynomial of degree 4. Reconstruction from 17 samples has error 2.3e-15, and the m = 5..8 coefficients vanish.
  - The mode tail is handled as −tail/n·I, with tail = 3.14e-5 (as in A9/A12).
- **Joint ψ-uniform multiplier (admm18.py search; verify18.py certificate).** We want L ∈ V_⊥, constant in ψ (D = 0), with P_V G_c(ψ) + L ≥ 0 for all ψ in a window, at c = 0.9149. Results:

| run | window | D | J (sample ψ) | iterations | sampled λ_min (best) | verify18 | status |
|---|---|---|---|---|---|---|---|
| j06_D0 | [0, 0.06] | 0 | – | – | > 0 | certified [0, 0.06] | rigorous* |
| j30_D0 | [0, 0.30] | 0 | – | – | > 0 | certified [0, 0.30]; recheck (verify18b) passes, 282 evaluations | rigorous* |
| **j45_D0** | **[0, 0.45]** | 0 | 11 | 70 | 4.11e-7 (at ψ = 0) | **certified [0, 0.45], 389 evaluations; recheck passes, 492 evaluations** | **rigorous*** |
| j60_D0 | [0, 0.60] | 0 | – | 85 | −1.44e-6 at ψ = 0 | fails at ψ = 0 | numeric (negative) |
| jfull_D0 | [0, π/2] | 0 | – | 30 | ≈ −5.4e-5 | not certified | numeric (negative) |
| jf2_D2 | [0, π/2] | 2 | 15 | 20 (then OOM in Pperp) | −1.0e-5 | fails at ψ = 0 (−9.4e-7) | numeric (negative) |
| jf2b_D2 (retry) | [0, π/2] | 2 | 11 | 70 (600 CPU-s, peak 835 MiB, fits 1 GiB) | −2.08e-6 (it 40); the it-70 iterate oscillates between −2.9e-6 and +8e-7 | not run (sampled negative) | numeric (negative; stalls) |

  - The certified window is 0.45. That is 150–4500× the S-fixed single-point transport of A9 (1e-4 to 3e-3), and 17× the S-fixed ψ-slice width 0.027 used in A17 D.
  - Joint optimisation is essential. The warm-start single-point dual stays positive only to ψ ≈ 0.025 (numeric).
  - The limit of D = 0 lies in (0.45, 0.60). The certified window has margin 4e-7 at ψ = 0, the window end where the window begins. Lengthening the window breaks positivity at the end, not in the middle.
- **Lemma X (proved; U(1)-true; pure kernel statement).** Δ is invariant under B → diag(a) B diag(b), and |Δ(B′) − Δ(B)| ≤ Ω(log B′/B), the mixed oscillation. Ω drops all additively separable parts. A Birkhoff averaging bound controls the one-sided oscillation of one end's perturbation.
  - **Sharpness (proved): given only sup|B′/B − 1| ≤ E, the bound 2 log((1+E)/(1−E)) cannot be improved.** So the A17 tail 0.772384 stands rigorously. Any gain needs structure: a one-sided oscillation version of the end-2 and vertex certificates, plus a bound on the subchain Δ.
  - Conjectural gain if the first-order end part (0.154 of E) contracts by t = tanh(Δ_sub/4): tail 0.72 (t = 0.918) to 0.56 (t = 0.66).
- **Extrapolated S_e = 3 counts (from S = 2; not checked at S_e = 3 or at level c_k).**
  - With ψ-uniform windows of length 0.45 at every twist centre, there are 4 windows per centre, so N = 220 certificates at c_k = 0.70 (144 at 0.65). Windows of 0.30 give 330. A full-line certificate would need 55.
  - A17 D needs 10,374 slices for the same twist geometry.
  - Each window certificate is a ψ-sampled joint problem: about 11 × the 27,000-dim slice Gram, but one run.

### A. The ψ-uniform certificate (verify18.py) — logic and its soundness (checked; rigorous* numerics)
**Claim.** Let F(ψ) = P_V G_c(ψ) + Σ_r f_r(ψ) L_r with L_r real, Z2×Z2-invariant, and (numerically) in V_⊥. Suppose that for every ψ in [ψ_lo, ψ_hi],

  λ_min F(ψ) > eig_err + rv + δ,

where rv ≥ sup_ψ ||P_V Σ f_r L_r||_op and δ bounds the parts dropped by the block representation. Then h_e(ψ, ·) ≤ c on the window, in the same sense as the A9/A12 slice certificates.

*Proof.*
- For each feature vector Φ with link 0 at q(ψ), ΦΦ* lies in the range of P_V = Π1⊗Π1⊗Π1, where Π1 is the real orthogonal projector onto the per-link product features. Hence Φ*MΦ = Φ*(P_V M)Φ for every M.
- Then Φ* G_c Φ = Φ* F(ψ) Φ − Φ* P_V(Σ f_r L_r) Φ ≥ (λ_min F(ψ) − rv)|Φ|².
- The rest is identical to A9 (dual-certificate lemma) and A12 (G_c ≥ 0 on features ⇒ h ≤ c). ∎

**Continuity in ψ.**
- F is a fixed matrix trig polynomial: F′(ψ) = Σ_{m=1..4} m(−sin mψ · P_V A_m + cos mψ · P_V C_m) + Σ_r f_r′ L_r.
- By Weyl, λ_min of the symmetric part is Λ-Lipschitz with Λ = Σ_m m(||P_V A_m||_op + ||P_V C_m||_op) + Σ_r sup|f_r′| · ||L_r||_op.
- For block-diagonal matrices ||·||_op = max over blocks, and the triangle inequality over m holds. Symmetrising is harmless, because λ_min of the quadratic form only sees the symmetric part.
- A point ψ_k with value λ_k certifies (ψ_k − r_k, ψ_k + r_k), where r_k = (λ_k − allowances)/Λ. The adaptive walk fails if a ball does not touch the covered set.
- **Logic checked: sound.**
- For D = 0, Λ = Λ_G = 0.0025739 and the multiplier term vanishes.

**Allowances checked in the recheck (verify18b.py, new).**
1. Λ is inflated by (1 + 1e-6), since the op norms are float eigvalsh with relative error ~1e-15.
2. eig_err is taken ×10 (10·n·eps·||B|| per block, i.e. ×100 n·eps).
3. **New: the Z2×Z2 off-block leakage of P_V(A_k)**, which the blocks drop. build18 reported only the relative value 1.16e-7, and verify18 did not include it.
   - leak18.py computes it in absolute terms: Σ_k (c·||O0_k||_F + ||O1_k||_F) = **δ = 5.0e-10**.
   - It is nonzero only for k = 2, 3, 4, 6, 7, 8, at 2e-12 to 2.5e-10.
   - This is float noise of the symmetry-adapted construction (the symmetry is exact), and it is 1/800 of the margin.
4. Degree-4 reconstruction: 1e-14 · Σ||PG_k|| ≈ 3e-17.
5. rv = 4.1e-18, i.e. L is in V_⊥ to float precision.
6. The step is 1.5r instead of 1.9r (larger overlaps).

**Recheck outcome.**
- verify18.py rerun on j45_D0 reproduces the original output bit for bit: 389 evaluations, Λ and all points identical, CERTIFIED [0, 0.45].
- verify18b.py certifies [0, 0.45] with 492 evaluations: min λ = 4.114e-7 at ψ = 0, min radius 1.6e-4. It also certifies j30_D0 on [0, 0.30].
- Sensitivity: the original walk (step 1.9r) tolerates almost no inflation of Λ. At Λ × 1.05 it stops at 0.341, because the overlap is only 5%. The recheck's denser walk is what makes the margin robust.

**What rigorous* does not cover.**
1. Directed rounding in eigvalsh.
2. The float construction of G (features and Gram, A12). The symmetry commutators are 5e-8 relative, which is the Gram-trick floor of the commutator test, not of G.
3. The mode-tail bound −tail/n·I (inherited from A9/A12, where it is stated).

An arb or Lean-grade version needs interval eigenvalue enclosures (for example an LDLᵀ of F(ψ_k) − τI in interval arithmetic) at 389–492 points per window. Feasible; not done.

### B. D = 2 on the full line (item 1)
- The first run (J = 15) died in Pperp/full with an ArrayMemoryError under the 1 GiB cap, at peak RSS 928 MiB. Its saved iterate (it 10) fails at ψ = 0 (−9.4e-7).
- The retry jf2b_D2 used J = 11 and a nearest-ψ warm start from jf2_D2. admm18.py gained a warm map for J mismatch; nothing else changed.
- It **fits under 1 GiB (peak 835 MiB)**. In 70 iterations (600 CPU-s) the sampled minimum improved from −9.4e-6 to −2.08e-6 (it 40), then stalled and oscillated.
  - At it 70, ψ ∈ [0.56, 1.12] is positive at the samples and the ends (ψ ≈ 0.22–0.34 and ψ = π/2) are negative.
- **Status: numeric, negative within budget.** It is not settled whether a degree-2 multiplier on the full line exists. The ADMM is at the ~1e-6 level, where convergence is slow.
- Memory note: J ≥ 15 at D = 2 does not fit the 1 GiB box rule with dense full-matrix P_V. It would need block-wise P_V (Π1 acting on the Q_b-images without forming 2744² matrices) or the Mac.

### C. Lemma X — separable perturbations and Δ (item 2; proved, U(1)-true)
Let B, B′ > 0 be kernels on X × Y and φ = log(B′/B). Write Δ(B) = sup log[B(x,y)B(x′,y′)/(B(x,y′)B(x′,y))], the projective (Hilbert) diameter, and define the mixed oscillation

  Ω(φ) = sup |φ(x,y) − φ(x,y′) − φ(x′,y) + φ(x′,y′)|.

- **(i)** Δ(D_a B D_b) = Δ(B) for positive a(x), b(y).
  *Proof:* the cross ratio cancels a and b exactly.
- **(ii)** |Δ(B′) − Δ(B)| ≤ Ω(φ), and Ω(φ) ≤ 2 min(sup_x osc_y φ(x,·), sup_y osc_x φ(·,y)) ≤ 2 osc φ. Also Ω(φ + a(x) + b(y)) = Ω(φ), and Ω is subadditive.
  *Proof:* the log cross ratio of B′ is that of B plus the mixed second difference of φ. Group that difference as [φ(x,y) − φ(x,y′)] − [φ(x′,y) − φ(x′,y′)], or by columns. ∎
- **(iii) Birkhoff averaging.** Suppose B(x,y) = ∫u(x,z)M(z,y)dz and B′(x,y) = ∫u′(x,z)M(z,y)dz, with u, u′, M > 0 (one end perturbed). Then

  osc_y φ(x,·) ≤ tanh(Δ(M)/4) · osc_z log(u′/u)(x,·).

  *Proof:* osc_y log(Tu′/Tu) is the Hilbert distance of Tu′ and Tu, where T has kernel M acting in z. The Birkhoff–Hopf theorem (Birkhoff 1957; Bushell 1973; literature) gives contraction by tanh(Δ(T)/4), and Δ(T) = Δ(M). ∎
- **(iv) Sharpness.** For every E ∈ (0,1) there are B, B′ with |B′/B − 1| ≤ E and Δ(B′) − Δ(B) = 2 log((1+E)/(1−E)).
  *Proof:* take B ≡ 1 on 2×2 and B′ = [[1+E, 1−E], [1−E, 1+E]]. ∎
- hilbert_check.py (numeric) confirms (i) to machine zero and (ii) on random 7×7 instances.
  - At E = 0.19073 the shift is 0.088 ≤ Ω = 0.661 ≤ 2 osc_y = 0.730 ≤ 0.772.
  - In the separable + coupled test (|E| ≤ 0.19, coupled part 0.062), Ω = 0.385 and the shift is 0, against the trivial 0.769.

**Effect on the A17 tail.**
- **Rigorous: none.** A17 has only the two-sided bound |B^{(p,4)}/B − 1| ≤ E_{p,4} = 0.190732 (Lemma R / block_comb_mixed). By (iv), 0.772384 = 2 log((1+E)/(1−E)) is the best Δ shift from that input.
- **What is missing** for a rigorous gain:
  - (a) A decomposition φ = φ_L + φ_R + φ_rest, by telescoping p into the x-end steps, then the y-end steps, then k_4 in the interior. Lemma R allows any assignment of p_σ, so the per-stage E's are computable with block_comb_mixed.
  - (b) A one-sided oscillation form of the end constants: sup_x osc_y φ_L, not sup|φ_L|. The end-2 and vertex constants are integrated (radial-reduction) certificates, while (iii) needs osc_z of a pointwise ratio. With ε_p alone, (iii) gives osc_z log(u′/u) ≤ 4 log((1+ε_p)/(1−ε_p)) ≈ 1.59 per end, which is worse than the trivial bound.
  - (c) A rigorous bound on Δ(M_sub) for the subchain left after removing one end block, to make t = tanh(Δ_sub/4) < 1. It could be bootstrapped from the model certificate itself.
  - Convexity alone (splitting E across stages) gains at most about 4E − f(E), i.e. ≤ 0.01. Not pursued.
- **Conjectural estimate.** If the first-order end part (0.154 of the 0.1907) contracts by t: E_eff = 0.1907 − (1−t)·0.154. That gives tail 0.720 at t = 0.918 (Δ_sub ≤ 6.3) and 0.557 at t = 0.66 (Δ_sub ≈ 3.2, sampled). Conjectural.

### D. Cover counts with ψ-uniform windows (cover_A18.py; rigorous arithmetic given the window length; windows at S_e = 3 open)
- Each twist centre carries ⌈(π/2)/ℓ⌉ ψ-uniform certificates at level c_k itself, with no ψ margin (Lemma C16 with c = c_k).
- ρ_Δ(c) = (6.30 − 4 artanh c − tail)/(28 · 2.61) on the A14 diamond lattice.
- **The window lengths ℓ are S = 2 results at c = 0.9149, extrapolated to S_e = 3 at c_k ≈ 0.70.** At the lower level the margins are smaller, so the S_e = 3 windows may be shorter. Extrapolated.

| tail | c_k | ρ_twist | orbits | N (full line) | **N (ℓ = 0.45)** | N (ℓ = 0.30) | N (ℓ = 0.06) | A17 D slices |
|---|---|---|---|---|---|---|---|---|
| 0.772384 (rigorous) | 0.65 | 0.033202 | 36 | 36 | **144** | 216 | 972 | 5,412 |
| 0.772384 (rigorous) | 0.70 | 0.028166 | 55 | 55 | **220** | 330 | 1,485 | 10,374 |
| 0.772384 (rigorous) | 0.715 | 0.026522 | 55 | 55 | **220** | 330 | 1,485 | 13,020 |
| 0.72 (conjectural, C) | 0.70 | 0.028883 | 45 | 45 | 180 | 270 | 1,215 | – |
| 0.56 (conjectural, C) | 0.70 | 0.031072 | 45 | 45 | 180 | 270 | 1,215 | – |

**Cost (estimate, conjectural).**
- An S_e = 3 window problem with J ≈ 11 samples is about 11 × (4 blocks × ~6,750) per ADMM iteration, i.e. 6.5–13 min per iteration on the Mac (A17 E scaling). At 70–300 iterations that is 8–65 h per window.
- 220 windows ≈ 1,800–14,000 h serial, against 3,000–20,000 h for 10,374 slices.
- So the count drops 47×, but the per-certificate cost rises about 11× (J samples) and the iteration count is uncertain. The net gain is roughly 1.5–4× in serial time (estimate).
- The real gain is fewer, larger, independent jobs. Memory per window is about 11 × 3 GiB in dense ADMM, which is above the Mac budget unless the Y/U states are stored per block on disk or J is reduced.

### E. Next mathematical step (suggested)
1. **One S_e = 3 window pilot** on a single Z2×Z2 block (on the Mac, under the memory rules) at c_k = 0.70, on [0, 0.1] first. This tests whether the S = 2 window length survives the lower level and the larger model, which is the critical extrapolation in D.
2. **arb version of verify18** (interval LDLᵀ at the walk points) for j45_D0, to upgrade the S = 2 window from rigorous* to rigorous.
3. **Lemma X route (b)/(c):** an oscillation version of the end-2 certificate. Bound sup_{y,y′}|J/I(μ_y) − J/I(μ_{y′})| by tanh(d_H(μ_y, μ_{y′})/4) times a pointwise ratio range that the radial certificate already controls. Then bootstrap Δ_sub from A16's sup h_e ≥ tanh(Δ/4) relation.
4. D = 2 full line: block-wise P_V to allow J ≥ 15, and more iterations. Low priority while windows of 0.45 at D = 0 suffice.

### Status table (Addendum 18)
| item | status | U(1) |
|---|---|---|
| S = 2 ex model, ψ-line, Z2×Z2 blocks 702/674/684/684, G(ψ) trig degree 4 (recon 2.3e-15) | numeric (float setup) | U(1)-false (SU(2) symmetry) |
| ψ-uniform certificate logic (P_V feature identity + Weyl–Lipschitz walk), verify18.py | proved (logic); sound on review | U(1)-true |
| j06/j30/j45 D = 0: h ≤ 0.9149 on [0, 0.06] / [0, 0.30] / **[0, 0.45]** | **rigorous*** (float, no directed rounding) | SU(2) |
| j45 recheck: verify18 bit-identical; verify18b (Λ+1e-6, eig_err×10, leakage δ = 5.0e-10, step 1.5r) certifies [0, 0.45] | rigorous* | SU(2) |
| D = 0 on [0, 0.60] (−1.44e-6 at ψ = 0) and on [0, π/2] (−5.4e-5) | numeric (negative) | – |
| D = 2 on [0, π/2]: J = 15 over memory; J = 11 fits (835 MiB), stalls at −2.1e-6 | numeric (negative within budget) | – |
| Lemma X (i)–(iii): diagonal invariance, mixed-oscillation bound, Birkhoff averaging | proved (iii: Birkhoff–Hopf, literature) | U(1)-true |
| Lemma X (iv): 2 log((1+E)/(1−E)) sharp given E alone ⇒ A17 tail 0.772384 unchanged | proved | U(1)-true |
| tail 0.72 / 0.56 via contraction of the end part | conjectural | – |
| N = 220 (c_k = 0.70) / 144 (0.65) ψ-uniform certificates with ℓ = 0.45 (vs 10,374 slices) | rigorous arithmetic; **ℓ extrapolated from S = 2** | U(1)-false constants |
| net serial gain ≈ 1.5–4×; per-window 8–65 h on Mac | estimate (conjectural) | – |
| Δ(B_{p,4}^ex) ≤ 5.5276; Δ(B_4^ex) ≤ 6.2274; P2opp Δ ≤ 6.30 | **open** | – |



## ADDENDUM 19 (10 Dec, 20:09–21:15 PT): the long ψ window survives at the tight S = 2 level. At c = 0.715, which is 0.005 above the S = 2 floor 0.71026, one D = 0 multiplier certifies h ≤ 0.715 on ψ ∈ [0, 0.75] (rigorous*). That is longer than the 0.45 reached at c = 0.9149, and it survives Λ × 1.05 and × 1.20. The S_e = 3 p-model is not runnable under the 1 GiB box cap (blocks 6,782 / 6,748 / 6,748 / 6,722). The ψ-uniform count at c_k = 0.70 becomes 165 (S = 2-measured window, level-shifted). Δ(B_{p,4}^ex) ≤ 5.5276 is still open.

Branch tail-s4-2026-12-10, on 3cefeab7. New files in computations/p2opp_tail_s4_2026_12_10/a18/: {p715.json, p80.json, a715_p0.json, w715_{10,45,75,105,full}.json, verify18b_w715_{10,45,75}.json, verify18b_stress.py, verify18b_stress_w715_75.json (Λ × 1.05), verify18b_stress120_w715_75.json (Λ × 1.20), verify18b_stress_j45_D0.json (Λ × 1.20 stress record for A18's j45), cover_A19.py, cover_A19.json}. Scripts (admm18.py, verify18b.py, common18.py) and the S = 2 data18 build are unchanged from A18. The npz files (data18/) are not committed.

Every job ran under ulimit -v 1 GiB, one thread, nice 19, python3 -P (venv2), one heavy job at a time. Peak RSS was 794 MiB (J = 11 ADMM) and ≤ 380 MiB for the verifiers. Box MemAvailable was ≥ 10.5 GiB and load ≤ 2.5. Total about 40 CPU-min. No numerics ran on the Mac.

### Which model, and why S = 2 here
- **The relevant S_e = 3 model is the A17 p-model B_{p,4}^ex**: p (spin ≤ 3) on the 8 end steps, k_4 inside, target h ≤ 0.88137 and cover level c_k ≈ 0.70. It is the only S_e = 3 model with a rigorous, convergent tail (E_{p,4} ≤ 0.1907).
  - The plain S = 3 ex model with the spin cut k_3 has ε_3 = 6.657 and a divergent rule tail (A10 D), so a certificate for it bounds nothing.
  - The p-model is not runnable on the box (section C). This addendum therefore runs the **largest feasible case: the A18 S = 2 ex model at the tightest feasible level**.
- **c = 0.70 is infeasible at S = 2.** The ψ = 0 slice has sup h (Perron e) = 0.71026 (A11, numeric), and by Lemma G no free vector does better than 0.7101 (A12). So no certificate exists at 0.70.
- **c = 0.715 is the tight analogue.** It is the A3 march level, 0.0047 above the floor, and it plays the role c_k = 0.70 plays at S_e = 3: a centre level close to the attainable sup h. A16: sup h_e ≥ tanh(Δ/4), so c_k = 0.70 at S_e = 3 is plausibly also near its floor (conjectural).

### A. Windows at c = 0.715 (admm18.py search; verify18b.py certificate; S = 2 ex, centre twist, link 0 = q(ψ))
- **S-fixed baseline.** Lowering the level breaks the A18 dual badly. The j45_D0 multiplier (c = 0.9149) has sampled λ_min ≈ −3.1e-4 at c = 0.80 and ≈ −7.5e-4 at c = 0.715 on [0, 0.45] (p80.json, p715.json; numeric). So fresh joint solves were needed.

| run | window | J | iterations (warm from) | best sampled λ_min | verify18b (Λ × (1+1e-6), eig_err × 10, leakage δ = 4.7e-10, step 1.5r) | status |
|---|---|---|---|---|---|---|
| a715_p0 | {0} | 1 | 180 (j45_D0 Y/U) | 4.53e-7 | – (warm start for the windows) | numeric |
| w715_10 | [0, 0.10] | 6 | 80 (a715_p0) | 5.71e-7 | **certified [0, 0.10]**, 81 evaluations, min radius 8.1e-4 | **rigorous*** |
| w715_45 | [0, 0.45] | 11 | 40 (w715_10) | 6.00e-7 | **certified [0, 0.45]**, 248 evaluations, min radius 8.5e-4 | **rigorous*** |
| **w715_75** | **[0, 0.75]** | 11 | 180 + 100 (w715_45) | 3.58e-7 (at ψ = 0) | **certified [0, 0.75]**, 284 evaluations, min radius 5.1e-4 | **rigorous*** |
| w715_105 | [0, 1.05] | 13 | 20 (w715_75) | −2.71e-6 (negative at ψ ≤ 0.22 and ψ ≥ 0.96; rising) | not run | numeric (negative within budget) |
| w715_full | [0, π/2] | 13 | 70 (w715_45) | −1.01e-5 (at ψ = 0; slowly rising) | not run | numeric (negative within budget) |

- **Λ at c = 0.715 is 7.04e-4, against 2.57e-3 at c = 0.9149.** The Perron weight c enters the ψ-coefficients, as in A9 (Λ_F 4.25× larger at 0.9149). The margins are about the same (≈ 4–6e-7), so a lower level gives **longer**, not shorter, ψ-uniform windows at S = 2.
  - At c = 0.9149 the D = 0 limit was in (0.45, 0.60). At c = 0.715 it is ≥ 0.75, and [0, 1.05] was still improving when stopped (numeric).
  - This reverses A18 D's caveat that windows may be shorter at lower levels. **Measured at S = 2.**
- **Binding pattern.** The ψ = 0 end of the window binds throughout, and the far end as the window grows. The middle stays at 1–2e-6. ψ = 0 is the U(1)-enhanced slice, where the multiplier has to do the most work.

### B. Recheck and stress of w715_75 (rigorous*; same logic as A18 A)
- verify18b.py rerun on w715_75 reproduces the stored record exactly: certified [0, 0.75], 284 evaluations, λ_min min 3.575e-7.
- **Stress** (verify18b_stress.py = verify18b with LAMF / STEP env):
  - Λ × 1.05: certified [0, 0.75] in 298 evaluations.
  - Λ × 1.20: certified [0, 0.75] in 341 evaluations.
  - Same outcome as the A18 j45 stress (591 evaluations at × 1.20; verify18b_stress_j45_D0.json).
- The allowances are δ = 4.73e-10 (Z2×Z2 leakage, c-weighted), rv = 1.6e-18, recon 7e-18, eig_err ≈ 1.7e-14 × 10. Their total is about 1/750 of the minimum margin.
- **The rigorous* caveats of A18 A carry over unchanged:** no directed rounding in eigvalsh; float construction of G; the inherited mode-tail term −tail/n·I.

### C. S_e = 3 feasibility under the 1 GiB box cap (dimensions exact; memory and cost estimates)
- **Dimensions (exact, character count).** Per link there are spins U_0..U_3: 1 + 4 + 9 + 16 = 30 features, so with three free links n = 27,000.
  - The Z2×Z2 isotypic dimensions are (1/4)(n ± tr g1 ± tr g2 ± tr g1g2). Here tr g1 = (tr R1)³ = 2³ = 8, tr g2 = tr(R2²) tr R2 = 30 · 2 = 60, and tr g1g2 = 60.
  - That gives **6,782 / 6,722 / 6,748 / 6,748**. The same formula at S = 2 reproduces the A18 blocks 702 / 674 / 684 / 684 exactly (tr = 8, 28, 28).
- **Memory per object (float64).**
  - One 6,782² block is 351 MiB, and one ADMM block step needs Y, U, W and the eigenvectors: ≥ 4 × 351 MiB = 1.4 GiB (eigh workspace extra).
  - The full n×n matrices used by the A18 P_V are 5.4 GiB each, and the symmetry bases Q_b (27,000 × 6,782) are 1.4 GiB each.
  - **ADMM in float64 does not fit 1 GiB, even for one block at one ψ sample with disk-backed states.** It fits the Mac (A17 E: about 3 GiB peak per slice; × J for a window).
- **A lean blockwise version is possible in principle, but not built.**
  - g1 and g2 act as signed permutations on the product basis (R1 and R2 are ±1-diagonal or permutation in the real rotor basis, as the S = 2 build shows), so Q_b can be stored sparsely, at ≤ 4 nonzeros per column.
  - P_V = Π1^{⊗3} (Π1 is 900 × 900 at S = 3) can then act on block entries without forming n×n matrices.
  - In float32 with disk-memmapped Y/U, one block step needs ≈ 3 × 176 MiB + C ≈ 0.7–0.8 GiB. That is borderline under 1 GiB, and the certificate itself would then be a float64 in-place LDLᵀ per block (351 MiB, fits).
  - **Cost estimate (conjectural):** single-thread eigh of 6,782 ≈ 3e12 flop ≈ 60–100 s, i.e. 4–7 min per sample-iteration and 45–75 min per J = 11 iteration. At 100–300 iterations per window that is **3–15 days per window on the box**.
- **The build is blocked independently.** The p-model features need the interior k_4 chain compressed exactly (S = 4 T-modes; A8 / A17 E: 1–2 days per twist centre on the Mac).
- **Verdict: S_e = 3 cannot run on the box under the 1 GiB rule (estimate on exact dimensions).** It is a Mac (or cluster) job.
- **Feasible proxies (not started).**
  - (a) A symmetric mixed cut with spin ≤ 3 on the middle free link only, (2, 3, 2): n = 5,880, blocks ≈ 1,470, 17 MiB each. ADMM at J ≈ 5–6 fits if P_V is blockwise. It needs new P_V code but no new model tail, since it is only a window-length proxy. Its features still come from the p-model interior.
  - (b) S = 2 at further levels between 0.715 and 0.9149, to map window length against level.

### D. ψ-uniform certificate counts with the measured window (cover_A19.py; rigorous arithmetic given ℓ; certificates at S_e = 3 open)
- Each twist centre carries ⌈(π/2)/ℓ⌉ ψ-uniform certificates at level c_k, with ρ_Δ(c) = (6.30 − 4 artanh c − 0.772384)/(28 · 2.61) on the A14 diamond lattice (as in cover_A18.py).
- **The window ℓ = 0.75 is measured at S = 2, c = 0.715.** Using it at S_e = 3, c_k = 0.70 assumes:
  - (i) the S_e = 3 p-model behaves like S = 2 at a comparably tight level;
  - (ii) windows away from ψ = 0 are at least as long. Only windows starting at ψ = 0 were certified; the full line and [0, 1.05] are still negative at both ends.
  - **Both are conjectural.**

| c_k | orbits | N (ℓ = 0.75, S = 2-measured) | N (ℓ = 0.45) | N (ℓ = 0.30) | one per centre | A17 D slices |
|---|---|---|---|---|---|---|
| 0.60 | 28 | 84 | 112 | 168 | 28 | 3,245 |
| 0.65 | 36 | **108** | 144 | 216 | 36 | 5,412 |
| **0.70** | 55 | **165** | 220 | 330 | 55 | 10,374 |
| 0.715 | 55 | 165 | 220 | 330 | 55 | 13,020 |
| 0.75 | 78 | 234 | 312 | 468 | 78 | 24,327 |

**Cost (estimate, conjectural).**
- Mac (A17 E scaling): one window with J = 11 at 35–70 s per sample-iteration is 6.5–13 min per iteration. At 100–300 iterations (S = 2 needed 280 from a warm start at the tight level) that is 11–65 h per window.
- 165 windows ≈ 1,800–10,700 h serial, against 3,000–20,000 h for the 10,374 slices of A17 (both are Mac estimates).
- Box (section C lean route): 3–15 days per window, so not viable for the cover.
- The gain is mainly fewer, independent, larger jobs, about 1.5–2× in serial time. Warm-starting each window from its neighbour (as here: 40–100 iterations) is what could make it larger.

### E. Next mathematical step (suggested)
1. **Windows not starting at ψ = 0.** Certify [0.75, 1.5708] (or [0.75, 1.3] plus [1.3, π/2]) at c = 0.715, S = 2. This decides whether ⌈(π/2)/0.75⌉ = 3 per centre is real or whether the π/2 end needs shorter windows. It is cheap on the box (about 10–30 CPU-min each).
2. **Proxy (2, 3, 2) with blockwise P_V** on the box, to test window length when one link carries spin 3.
3. **Mac plan for S_e = 3:**
   - build the p-model data once at the centre twist (interior compression 1–2 days);
   - then one window [0, 0.3] at c_k = 0.70, J ≈ 6, warm-started from a ψ = 0 solve;
   - this is the real test of section D's assumption (i).
4. **arb verify18** (interval LDLᵀ at the walk points) for w715_75 and j45_D0, to upgrade them from rigorous* to rigorous.

### Status table (Addendum 19)
| item | status | U(1) |
|---|---|---|
| relevant S_e = 3 model = A17 p-model (k_3 ex model has a divergent tail) | argument (from A10 D / A17, proved there) | U(1)-true |
| c = 0.70 infeasible at S = 2 (sup h ≥ 0.7101 on ψ = 0, Lemma G) | numeric (A11/A12) | U(1)-true method |
| j45_D0 (c = 0.9149) multiplier at c = 0.80 / 0.715: λ_min ≈ −3.1e-4 / −7.5e-4 | numeric | – |
| w715_10 / w715_45: h ≤ 0.715 on [0, 0.10] / [0, 0.45], D = 0 | **rigorous*** | SU(2) |
| **w715_75: h ≤ 0.715 on ψ ∈ [0, 0.75], D = 0 (λ_min ≥ 3.58e-7, Λ = 7.04e-4)** | **rigorous***; rerun identical; stress Λ × 1.05 and × 1.20 pass | SU(2) |
| [0, 1.05] (−2.7e-6, it 20) and [0, π/2] (−1.0e-5, it 70) at D = 0 | numeric (negative within budget) | – |
| Λ(0.715) = 7.04e-4 vs Λ(0.9149) = 2.57e-3: lower level, longer windows at S = 2 | numeric (rigorous* per run) | U(1)-true method |
| S_e = 3 Z2×Z2 blocks 6,782 / 6,722 / 6,748 / 6,748 (n = 27,000) | proved (character count; S = 2 cross-check exact) | U(1)-false (SU(2) symmetry) |
| S_e = 3 ADMM does not fit 1 GiB (≥ 1.4 GiB per block step, float64); lean float32 route borderline, 3–15 days per window | estimate | – |
| N = 165 (c_k = 0.70) / 108 (0.65) ψ-uniform certificates with ℓ = 0.75 | rigorous arithmetic; **ℓ measured at S = 2, c = 0.715 (level-shifted, conjectural for S_e = 3)** | U(1)-false constants |
| 165 windows ≈ 1,800–10,700 h serial on the Mac | estimate (conjectural) | – |
| Δ(B_{p,4}^ex) ≤ 5.5276; Δ(B_4^ex) ≤ 6.2274; P2opp Δ ≤ 6.30 | **open** | – |


## ADDENDUM 20 (10 Dec, 21:05–22:20 PT): windows away from ψ = 0 at S = 2, c = 0.715. [0.75, 1.20] is certified by one D = 0 multiplier (rigorous*; also passes Λ × 1.05). The π/2 end did not certify in this round: [0.75, π/2], [1.20, π/2], [1.40, π/2] and the single point π/2 all stayed negative in ADMM, and so did D = 2 on [1.20, π/2]. This is a solver/warm-start obstruction, not a level obstruction: Addendum 3 already holds a rigorous* dual witness at c = 0.715 up to ψ = π/2. Best certified tiling of [0, π/2]: 6 windows per centre (2 from A19/A20 plus 4 from A3), giving N = 330 at c_k = 0.70 and 216 at 0.65. 3 windows per centre is not established. Δ(B_{p,4}^ex) ≤ 5.5276 is still open.

Branch tail-s4-2026-12-10, on 46ae1643. New files in computations/p2opp_tail_s4_2026_12_10/a18/: {e715_75pi.json, e715_75_120.json, e715_120pi.json, e715_pi2.json, e715_120pi_D2.json, e715_140pi.json, verify18b_e715_75_120.json, verify18b_stress_e715_75_120.json (Λ × 1.05)}. Scripts are unchanged (admm18.py, verify18b.py, verify18b_stress.py). The npz files are not committed.

Every job ran under ulimit -v 1 GiB, one thread, nice 19, python3 -P (venv2), one heavy job at a time. Peak RSS was 771 MiB (D = 2, J = 9) and ≤ 735 MiB for D = 0 runs. Box MemAvailable was ≥ 7.5 GiB (other agents' load) and load ≤ 2.1. About 75 CPU-min in total. No numerics ran on the Mac.

### A. Runs (S = 2 ex model, centre twist, link 0 = q(ψ), c = 0.715; same data18 build as A18/A19)
| run | window | D | J | iterations (warm from) | best sampled λ_min | verify18b | status |
|---|---|---|---|---|---|---|---|
| e715_75pi | [0.75, π/2] | 0 | 11 | 40 (w715_full) | −4.6e-6 (ends ψ = 0.75 and π/2 bind; 0.98–1.3 positive) | – | numeric (negative) |
| **e715_75_120** | **[0.75, 1.20]** | 0 | 9 | 35 + 213 (e715_75pi; restart from own best) | **9.14e-8** (at ψ = 0.75) | **certified [0.75, 1.20], 309 evaluations, min radius 1.3e-4**; Λ × 1.05: certified, 325 evaluations | **rigorous*** |
| e715_120pi | [1.20, π/2] | 0 | 9 | 210 (e715_75pi) | −6.6e-7 (π/2 end binds; rising about 1e-8 per 10 iterations at the end) | – | numeric (negative) |
| e715_pi2 | {π/2} | 0 | 1 | 182 (e715_120pi) | −1.3e-7 at the warm start, −1.2e-6 after the restart transient | – | numeric (negative) |
| e715_120pi_D2 | [1.20, π/2] | 2 | 9 | 123 (e715_120pi) | −4.1e-7 at the warm start, −1.0e-6 to −1.3e-6 after | – | numeric (negative) |
| e715_140pi | [1.40, π/2] | 0 | 5 | 210 (e715_120pi) | −3.9e-7 at the warm start, −4.1e-7 to −5.8e-7 at it 210 | – | numeric (negative) |

**Solver behaviour (numeric).** Every warm restart in this round first dropped by about 1–2e-6 within 10 iterations. The restarted Y/U come from a different window or from nearest-ψ maps, so they are inconsistent with the new constraint set. Recovery near π/2 was only about 1e-8 to 1e-7 per 10 iterations. [0.75, 1.20] needed 213 iterations after its restart, and the π/2-end windows did not recover within 600–900 CPU-s each.

### B. Is c = 0.715 infeasible near ψ = π/2? No (rigorous*, A3 witness; no primal infeasibility witness)
- **What we have is a dual feasibility witness from Addendum 3**: the ex_c715 march, same P2OPP_MODEL = ex, s ≤ 2, centre twist, c = 0.715.
  - The dual solved at ψ = 1.4865 (λ_min 3.62e-7, certified) was transported with a constant multiplier. That is exactly a D = 0 ψ-uniform certificate, and it covered **[1.4705, 1.5709]** with λ_min ≥ 1.95e-7, the last point at ψ = 1.5705 (results/k3/ex_c715/psi_cover2_1.4865.json; rigorous* as recorded in A3).
  - So h ≤ 0.715 holds at and near ψ = π/2, and **the level is feasible there**.
  - The negative estimates of this round are dual estimates from an unconverged ADMM. They are not evidence of infeasibility. No primal witness (a PSD moment with the constraints and negative objective) was produced, and none is expected.
- The c = 0.72 check was not run, because the A3 witness already settles feasibility at 0.715.
- **Caveat on the A3 windows.** They use A3's representation: U(1)/complex blocks, psi_cover2 with Λ_F = 4.66e-4 per A9, and code-model duals transported into the ex model. They were checked with A3's allowances (eig_err, resid), **not** with the A18 verify18b allowances (Λ inflation, ×10 eig_err, 1.5r step). They cannot be rechecked now, because the dual npz files were deleted in A3.
  - The A18 Λ for the same model is 7.04e-4 (different norm bookkeeping: sum over the Z2×Z2-projected coefficients). The A3 records are rigorous* with that caveat.

### C. Tiling of [0, π/2] and ψ-uniform counts (cover_A19.py geometry; rigorous arithmetic given the windows; S_e = 3 windows open)
**Certified D = 0 windows at c = 0.715 (S = 2, centre twist):**
- [0, 0.75] (A19, w715_75): rigorous*, passes stress.
- [0.75, 1.20] (A20, e715_75_120): rigorous*, passes stress.
- The A3 S-fixed transports, each one constant multiplier, rigorous* (A3 caveat): [1.1083, 1.2498], [1.2498, 1.3670], [1.3670, 1.4705], [1.4705, 1.5709].
  - Shorter A3 windows cover [0, 1.108] too (22 in total), but those are superseded by the two long windows.
- **Best certified tiling: 6 windows per centre.** It is the uniform-length assumption of A19 that fails here, at the π/2 end.

| tiling (per twist centre) | status | N at c_k = 0.70 (55 orbits) | N at c_k = 0.65 (36 orbits) |
|---|---|---|---|
| **6 = [0, 0.75], [0.75, 1.20], 4 A3 end windows** | **certified at S = 2, c = 0.715 (rigorous*, mixed provenance)** | **330** | **216** |
| 4 = [0, 0.75], [0.75, 1.20], [1.20, 1.40], [1.40, π/2] | open (end windows not certified this round) | 220 | 144 |
| 3 = [0, 0.75], [0.75, 1.20], [1.20, π/2] | open (A19's assumption; not established) | 165 | 108 |
| A17 D slices | proved constants | 10,374 | 5,412 |

- **Level caveat (as in A19).** The windows are measured at S = 2, c = 0.715, which is 0.005 above the S = 2 floor. They stand in for S_e = 3 at c_k = 0.70 only by analogy. Using them for the S_e = 3 cover is **conjectural**, and so is assuming that each twist centre (not only the centre twist) has the same tiling.
- **Cost (estimate, conjectural, Mac).** 330 windows at 11–65 h each (A19 D scaling, J ≈ 5–11) ≈ 3,600–21,000 h serial. That is the same order as the A17 slices (3,000–20,000 h). **The ψ-uniform route therefore gains in job count (31×) but not clearly in serial time, unless the π/2 end can be closed with 1–2 windows.**

### D. Next mathematical step (suggested)
1. **Close the π/2 end properly.** Re-solve ψ = π/2 (J = 1) from scratch, not from a mismatched warm start, and with a longer budget (≥ 2,000 iterations, about 1 CPU-h). Then grow the window downward from π/2 using its own state, as the [0, 0.75] window was grown from ψ = 0. If this works, the tiling drops to 3–4 windows (N = 165–220 at c_k = 0.70).
   - An ADMM fix is also worth trying: re-initialise U from the fitted multiplier L (U = −S/ρ with S = F at each sample) instead of from nearest-ψ copies, to remove the restart transient.
2. **Symmetry at π/2.** At ψ = π/2, link 0 is the identity, so the stabiliser is larger (as at ψ = 0, the other U(1)-enhanced endpoint). A U(1)-adapted block solve at π/2 (as in A3) may be both faster and better conditioned. U(1)-true idea.
3. S_e = 3: the plan is unchanged from A19 E (Mac build, one window at c_k = 0.70).

### Status table (Addendum 20)
| item | status | U(1) |
|---|---|---|
| e715_75_120: h ≤ 0.715 on ψ ∈ [0.75, 1.20], D = 0 (λ_min ≥ 9.1e-8, Λ = 7.04e-4) | **rigorous***; Λ × 1.05 stress passes | SU(2) |
| [0.75, π/2], [1.20, π/2], [1.40, π/2], {π/2} at D = 0, and [1.20, π/2] at D = 2 | numeric (negative within 600–900 CPU-s; restart transient) | – |
| c = 0.715 feasible at ψ ∈ [1.4705, π/2] (A3 constant-multiplier transport, λ_min ≥ 1.95e-7) | rigorous* (A3 record; not rechecked, duals deleted) | U(1)-true method |
| π/2 obstruction is solver-side, not level-side | argument from the A3 witness (no primal infeasibility witness exists) | – |
| certified tiling: 6 D = 0 windows per centre on [0, π/2] at S = 2, c = 0.715 | rigorous* (mixed A19/A20/A3 provenance) | SU(2) |
| N = 330 (c_k = 0.70) / 216 (0.65) from the certified tiling; 220/144 or 165/108 if the end closes in 2 or 1 windows | rigorous arithmetic; windows S = 2, level-shifted (conjectural for S_e = 3) | U(1)-false constants |
| A19 "3 windows per centre" | **not established** (open) | – |
| Δ(B_{p,4}^ex) ≤ 5.5276; Δ(B_4^ex) ≤ 6.2274; P2opp Δ ≤ 6.30 | **open** | – |


## ADDENDUM 21 (10 Dec, 22:18–22:40 PT): the π/2 end is closed with 2 windows. The A3 duals survive in a read-only copy (/workspace/backchain_wt, A3 commit 5b6198c8). Converted to the A18 Z2×Z2 representation, all four A3 end windows recheck with verify18b. Two of the constant multipliers reach much further than A3 used: ψ_k = 1.2364 covers [1.0960, 1.3700], and ψ_k = 1.4865 covers [1.3280, π/2]. **Certified tiling of [0, π/2] at S = 2, c = 0.715: 4 D = 0 windows per centre** (rigorous*; every window passes the Λ × 1.05 stress). That gives N = 220 at c_k = 0.70 and 144 at 0.65, down from 330 / 216. Δ(B_{p,4}^ex) ≤ 5.5276 is still open.

Branch tail-s4-2026-12-10, on 5288a0ff. New files in computations/p2opp_tail_s4_2026_12_10/a18/: {conv21.py, reach21.py, reach21_a3_{14865,13638,12364,11142}_L1.0.json, verify18b_a3_{14865,13638,12364,11142}.json, verify18b_stress_a3_{14865,12364}.json}.
- The source duals are read only, from /workspace/backchain_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/{ex_c715/psi_admm_1.4865.npz, c68/psi_admm_{1.3638,1.2364,1.1142}.npz}. That worktree is untouched, and the push_wt copies were deleted in A3.
- The converted data18/a3_*.npz files are not committed.

Every job ran under ulimit -v 1 GiB, one thread, nice 19, python3 -P (venv2), one at a time. Peak RSS was 380 MiB. Box MemAvailable was ≥ 10.3 GiB and load ≤ 1.6. About 10 CPU-min in total. No ADMM was needed. Item 1 of the brief (a fresh solve at ψ = π/2) was superseded by item 2 and not run. No numerics ran on the Mac.

### A. Conversion (conv21.py; numeric conversion, the certificate is verify18b)
- The A3 duals are full 2744² complex64 (Y, U) in the original rotor basis. G(ψ) is real in this basis (A18 build), so Re of a certificate is again a certificate (average it with its complex conjugate).
- The Z2×Z2 twirl (the diagonal isotypic blocks) is again a certificate, by invariance of G and of P_V.
- The constant multiplier is L0 = P_⊥(S) with S = −ρ·sym(U), i.e. S-fixed transport exactly as in psi_cover2 / scurve18: F(ψ) = P_V G_c(ψ) + L0.
- λ_min at ψ_k after conversion:

| ψ_k | source | λ_min at ψ_k |
|---|---|---|
| 1.4865 | ex model, c = 0.715 | 3.67e-7 (A3: 3.62e-7) |
| 1.3638 | code-model c68 dual | 4.38e-7 (A3, at c = 0.715 ex: 3.86e-7) |
| 1.2364 | code-model c68 dual | 6.00e-7 |
| 1.1142 | code-model c68 dual | 6.42e-7 |

  The small gains come from the Re/twirl step.

### B. Rechecks of the A3 end windows (verify18b: Λ × (1 + 1e-6), eig_err × 10, Z2×Z2 leakage δ = 4.7e-10, step 1.5r; Λ = 7.04e-4)
| dual ψ_k | A3 window | verify18b | min λ_min | status |
|---|---|---|---|---|
| 1.1142 | [1.1083, 1.2498] | certified, 129 evaluations | 3.2e-7 | rigorous* |
| 1.2364 | [1.2498, 1.3670] | certified, 116 evaluations | – | rigorous* |
| 1.3638 | [1.3670, 1.4705] | certified, 156 evaluations | 1.7e-7 | rigorous* |
| 1.4865 | [1.4705, π/2] | certified, 159 evaluations | – | rigorous* |

The A20 6-window tiling is therefore now independently rechecked with the A18 allowances. This removes the A20 caveat on mixed provenance.

### C. Reach of each constant multiplier (reach21.py: a two-sided walk from ψ_k with the verify18b allowances; rigorous*)
| ψ_k | certified reach | length |
|---|---|---|
| 1.4865 | [1.3280, π/2] (upper end complete) | 0.243 |
| 1.3638 | [1.2049, 1.4720] | 0.267 |
| 1.2364 | [1.0960, 1.3700] | 0.274 |
| 1.1142 | [0.9866, 1.2544] | 0.268 |

- The walks stop where the next ball would not touch the covered set. A3 used only about half of each reach, because its march switched duals early.
- The 1.3638 multiplier misses [0.75, 1.20] ∪ … by 0.005 at the bottom (1.2049 vs 1.20). So the end needs 2 windows, not 1, with these duals.

### D. The 4-window tiling (final; all rigorous*, S = 2 ex model, centre twist, c = 0.715, D = 0)
| window | multiplier | verify18b | Λ × 1.05 stress |
|---|---|---|---|
| [0, 0.75] | w715_75 (A19, joint ADMM) | certified, 284 evaluations | passes (298; × 1.20: 341) |
| [0.75, 1.20] | e715_75_120 (A20, joint ADMM) | certified, 309 evaluations | passes (325) |
| **[1.10, 1.365]** | A3 dual ψ_k = 1.2364, S-fixed | **certified, 234 evaluations, min λ 2.2e-7, min radius 3.1e-4** | **passes (246)** |
| **[1.33, π/2]** | A3 dual ψ_k = 1.4865, S-fixed | **certified, 336 evaluations, min λ 1.27e-7, min radius 1.8e-4** | **passes (353)** |

The windows overlap (1.10 < 1.20, 1.33 < 1.365) and cover [0, π/2]. h is even about π/2 (A18 cover rule), so this covers the full ψ range at the centre twist.

**Counts (cover_A19.py geometry; rigorous arithmetic given the windows; certificates at S_e = 3 open).**

| tiling per centre | status | N at c_k = 0.70 (55 orbits) | N at c_k = 0.65 (36 orbits) |
|---|---|---|---|
| **4 (this addendum)** | **certified at S = 2, c = 0.715 (rigorous*, stressed)** | **220** | **144** |
| 6 (A20) | superseded; now fully rechecked | 330 | 216 |
| 3 | open (needs one window across [0.75, 1.33], length ≈ 0.58) | 165 | 108 |
| A17 D slices | proved constants | 10,374 | 5,412 |

- **Level caveat (unchanged from A19/A20).** These windows are S = 2 at c = 0.715. Their use for the S_e = 3 p-model at c_k = 0.70, and at twist centres other than the centre twist, is **conjectural**.
- **Cost (estimate, conjectural).** The S-fixed end windows need only a single-point ADMM solve each (19 iterations in A3 from a neighbouring warm start). Per centre that is 2 joint windows (J ≈ 9–11) plus 2 single-point solves. On the Mac at S_e = 3 this is about 2 × (11–65 h) + 2 × (1–4 h) ≈ 24–140 h per centre, and 220 certificates ≈ 1,300–7,700 h serial. That is 2–3× less than the A17 slices (3,000–20,000 h) and 55 independent per-centre jobs.

### E. Remarks
- **The π/2-end failures in A20 were solver-side, as A20 B argued.** A converged single-point dual from a consistent neighbour (A3's march) gives D = 0 windows of length 0.24–0.27 near π/2. The joint ADMM restarts of A20 were the problem: mismatched nearest-ψ warm states and the restart transient.
- **Pattern.** Single-point duals transported S-fixed reach about 0.27 at c = 0.715 near π/2. Joint optimisation reached 0.75 at ψ = 0 and 0.45 in [0.75, 1.20]. The joint advantage is largest near ψ = 0.

### F. Next mathematical step (suggested)
1. **3-window attempt.** Joint D = 0 ADMM on [0.75, 1.35] at J ≈ 11, warm-started from a consistent multi-point file built from e715_75_120 (ψ ≤ 1.20) and the converted a3_12364 state (ψ > 1.20). If it certifies, N drops to 165 / 108.
2. **Transfer test to other twist centres.** At one off-centre twist orbit, check whether the 4-window tiling (the same ψ breakpoints) still certifies at S = 2, c = 0.715. This needs that centre's G(ψ) data (a build18 rerun at offset twist, ≈ 760 MiB, about 2 CPU-min).
3. S_e = 3 on the Mac (A19 E): one window at c_k = 0.70.

### Status table (Addendum 21)
| item | status | U(1) |
|---|---|---|
| A3 duals recovered read-only from backchain_wt (commit 5b6198c8) and converted (Re + Z2×Z2 twirl + P_⊥) | numeric conversion; logic of Re/twirl proved | U(1)-true |
| A3 end windows [1.1083, 1.2498], [1.2498, 1.3670], [1.3670, 1.4705], [1.4705, π/2] rechecked with verify18b | **rigorous*** | SU(2) |
| reach: 1.4865 → [1.3280, π/2]; 1.3638 → [1.2049, 1.4720]; 1.2364 → [1.0960, 1.3700]; 1.1142 → [0.9866, 1.2544] | rigorous* (two-sided walk, verify18b allowances) | SU(2) |
| [1.10, 1.365] (ψ_k = 1.2364) and [1.33, π/2] (ψ_k = 1.4865): certified; Λ × 1.05 passes | **rigorous*** | SU(2) |
| **certified tiling of [0, π/2]: 4 D = 0 windows per centre at S = 2, c = 0.715** | **rigorous*** (all windows verify18b + stress) | SU(2) |
| N = 220 (c_k = 0.70) / 144 (0.65); 3-window tiling 165 / 108 open | rigorous arithmetic; windows S = 2, level-shifted (conjectural for S_e = 3) | U(1)-false constants |
| 220 certificates ≈ 1,300–7,700 h serial (Mac, S_e = 3) | estimate (conjectural) | – |
| Δ(B_{p,4}^ex) ≤ 5.5276; Δ(B_4^ex) ≤ 6.2274; P2opp Δ ≤ 6.30 | **open** | – |


## ADDENDUM 22 (10 Dec, 22:31–23:05 PT): 3 windows per centre. A convex combination of three existing constant multipliers certifies the bridge [0.81, 1.335], and the A19 multiplier reaches [0, 0.815]. So [0, π/2] at S = 2, c = 0.715 is tiled by **3 D = 0 windows per centre** (rigorous*; all pass Λ × 1.05). That gives N = 165 at c_k = 0.70 and 108 at 0.65. The off-centre transfer test follows in Addendum 23. Δ(B_{p,4}^ex) ≤ 5.5276 is still open.

Branch tail-s4-2026-12-10, on 908a0920. New files in computations/p2opp_tail_s4_2026_12_10/a18/: {combo22.py, warm22.py, combo22_{cb_75_134, cb_80_134, cb3_81_1335}.json, j22_75_134.json, reach21_w715_75_L1.0.json, verify18b_{cb3_81_1335, w715_75ext}.json, verify18b_stress_{cb3_81_1335, w715_75ext}.json}. data18/w715_75ext.npz is a symlink to w715_75.npz, used so the A19 verify record is not overwritten. The npz files are not committed.

Every job ran under ulimit -v 1 GiB, one thread, nice 19, python3 -P (venv2), one at a time. Peak RSS was 641 MiB (combo22). Box MemAvailable was ≥ 10.8 GiB and load ≤ 1.8. About 25 CPU-min. No numerics ran on the Mac.

### A. Combination lemma (proved; U(1)-true) and search (combo22.py; numeric)
- If L_1, …, L_K are constant multipliers in V_⊥, then so is every convex combination Σ t_k L_k. Also, λ_min(P_V G_c(ψ) + Σ t_k L_k) is concave in t (a minimum of linear functions), so the minimum over a ψ-grid is concave in t, and a grid search over the simplex is a sound search heuristic. The certificate is verify18b on the chosen combination.
- Results on a 24-point grid:

| window | multipliers | best t | grid min λ_min |
|---|---|---|---|
| [0.75, 1.34] | e715_75_120, a3_12364 | (0.92, 0.08) | −4.6e-7 |
| [0.80, 1.34] | e715_75_120, a3_12364 | (0.80, 0.20) | −3.5e-8 |
| **[0.81, 1.335]** | **e715_75_120, a3_11142, a3_12364** | **(0.70, 0.20, 0.10)** | **+1.21e-7** |

- Joint ADMM from a consistent warm start was tried first: warm22.py takes Y_j from the nearest source state and sets U_j = −(C_j + L_c)/ρ, so that the initial estimate equals the fitted combination. On [0.75, 1.34] (J = 11, 150 iterations) it still had the restart transient at the ψ = 0.75 end (−2.6e-7 → −3.6e-6, then recovering about 1e-7 per 10 iterations). The upper end improved to +1.1e-7. It was stopped, and the combination route replaced it. Status: numeric (negative within budget).

### B. Reach of the A19 multiplier (reach21.py; rigorous*)
w715_75 (the joint ADMM on [0, 0.75]) used as a constant multiplier reaches **[0, 0.8156]**, with the downward walk complete to 0.

### C. The 3-window tiling (S = 2 ex model, centre twist, c = 0.715, D = 0; verify18b: Λ × (1 + 1e-6), eig_err × 10, Z2×Z2 leakage δ = 4.7e-10, step 1.5r)
| window | multiplier | verify18b | min λ_min / min radius | Λ × 1.05 |
|---|---|---|---|---|
| **[0, 0.815]** | w715_75 (A19 joint ADMM) | certified, 445 evaluations | 9.4e-9 at the top end / 1.3e-5 | passes (467) |
| **[0.81, 1.335]** | 0.70·e715_75_120 + 0.20·a3_11142 + 0.10·a3_12364 | certified, 341 evaluations | 1.21e-7 / 1.7e-4 | passes (358) |
| **[1.33, π/2]** | a3_14865 (A3 dual at ψ = 1.4865, converted in A21) | certified, 336 evaluations (A21) | 1.27e-7 / 1.8e-4 | passes (353, A21) |

- The overlaps are 0.81 < 0.815 and 1.33 < 1.335, and h is even about π/2, so this covers ψ ∈ [0, π/2] at the centre twist.
- The [0, 0.815] window is thin at its top end (margin 9.4e-9, about 20× the total allowance 4.7e-10). It still passes the Λ × 1.05 stress.

**Counts (cover_A19.py geometry; rigorous arithmetic given the windows; certificates at S_e = 3 open).**

| tiling per centre | status | N at c_k = 0.70 (55 orbits) | N at c_k = 0.65 (36 orbits) |
|---|---|---|---|
| **3 (this addendum)** | **certified at S = 2, c = 0.715, centre twist (rigorous*, stressed)** | **165** | **108** |
| 4 (A21) | superseded | 220 | 144 |
| 6 (A20) | superseded | 330 | 216 |
| A17 D slices | proved constants | 10,374 | 5,412 |

- **Level and twist caveat.** These windows are S = 2 at c = 0.715 and at the centre twist only. Their use for the S_e = 3 p-model at c_k = 0.70, and at other twist centres, is **conjectural**; the latter is tested in A23.
- **Cost (estimate, conjectural, Mac, S_e = 3).** Per centre: 1 joint window (J ≈ 11), 2–3 single-point solves feeding the combination, and 1 single-point solve for the end. That is about 11–65 h + 3–4 × (1–4 h) ≈ 14–80 h per centre, and 55 centres ≈ 800–4,400 h serial. That is 4–5× less than the A17 slices (3,000–20,000 h).
- **Structural remark (numeric).** The tiling uses only constant multipliers obtained from single-point or short-window solves, combined convexly. So the S_e = 3 work per centre is dominated by a few single-point duals plus cheap λ_min sweeps. That is a cheaper certificate pipeline than joint long-window ADMM.

### Status table (Addendum 22)
| item | status | U(1) |
|---|---|---|
| convex combinations of V_⊥ multipliers are multipliers; grid-min concave in t | proved | U(1)-true |
| [0.81, 1.335] by 0.70·e715_75_120 + 0.20·a3_11142 + 0.10·a3_12364 | **rigorous***; Λ × 1.05 passes | SU(2) |
| w715_75 reaches [0, 0.8156]; [0, 0.815] certified | **rigorous***; Λ × 1.05 passes | SU(2) |
| **3-window tiling [0, 0.815], [0.81, 1.335], [1.33, π/2] at S = 2, c = 0.715, centre twist** | **rigorous*** | SU(2) |
| joint ADMM [0.75, 1.34] with consistent warm start (warm22) | numeric (negative within budget; ψ = 0.75 transient) | – |
| N = 165 (c_k = 0.70) / 108 (0.65) | rigorous arithmetic; windows S = 2, centre twist, level-shifted (conjectural for S_e = 3 and other centres) | U(1)-false constants |
| 55 centres ≈ 800–4,400 h serial (Mac, S_e = 3) | estimate (conjectural) | – |
| Δ(B_{p,4}^ex) ≤ 5.5276; Δ(B_4^ex) ≤ 6.2274; P2opp Δ ≤ 6.30 | **open** | – |


---

## Addendum 23 (2026-12-10): off-centre twist test of the A22 tiling (S = 2, c = 0.715) [U(1)]

**Twist chosen.** Diagonal lattice centre (a, b) = (0.112664, 0.112664) = 4ρ (ρ = 0.028166, the A14 diamond lattice at c_k = 0.70). This is about 44% of the way from the centre twist (π/2, π/2) to the box corner (0.255). We chose the diagonal so that the t0/t1 order does not matter.

**Data rebuild.** The ex model asserts centre-twist only, so we bypassed it:
- texb22.py regenerates the T_ex blocks at (π/2+a, π/2+b). Output is texb_SP4.bin, 911 MB in data22tw/; it is not committed.
  - rel_dlam = 0.00920; λ0_t = 2.630827, λ0_ex = 2.655033.
  - Error against dense: 2.8e-14.
  - Cost: 44 CPU-s, 573 MiB.
- build22.py rebuilds the free-link Gram G_c(ψ) at the twist by patching KM.ex_block. Peak 740 MiB.

**Main structural finding.** Off-centre, G_c(ψ) is **complex Hermitian and not Z2×Z2-invariant**:
- build22 on the real 4-block layout: imag_rel_max = 0.0348 and offblock_max = 0.00715. The block-diagonal real part is therefore not a valid surrogate.
- probe23 on the full complex 2744 matrices: imag_rel = 0.099 at ψ = 0, rising to 0.148 at ψ = π/2.
- So the A18–A22 real 702/674/684/684 block pipeline (ADMM, verify18b) **does not apply** off-centre. The block files in data22tw/ are diagnostics only.

**S-fixed transport probe (probe23.py).** We computed λ_min(P_V G_tw(ψ) + L) on full complex 2744×2744 matrices, using the centre-twist multipliers L unchanged:

| ψ | imag_rel | λ_min(P_V G), no L | w715_75 | cb3_81_1335 | a3_14865 |
|---|---|---|---|---|---|
| 0.0 | 0.099 | −3.11e-5 | −3.65e-6 | −3.21e-5 | −6.74e-5 |
| 0.4 | 0.108 | −3.38e-5 | **+1.13e-6** | −1.68e-5 | −5.72e-5 |
| 0.8 | 0.127 | −3.68e-5 | −7.22e-6 | −3.29e-6 | −4.03e-5 |
| 1.0 | 0.136 | −3.72e-5 | −2.20e-5 | −1.37e-6 | −2.94e-5 |
| 1.2 | 0.143 | −3.66e-5 | −4.09e-5 | −6.14e-6 | −1.87e-5 |
| 1.4 | 0.147 | −3.56e-5 | −6.21e-5 | −1.86e-5 | −1.84e-5 |
| π/2 | 0.148 | −3.51e-5 | −8.13e-5 | −3.43e-5 | −3.26e-5 |

What the probe shows:
- On its own window, each centre multiplier is negative at the twist at every sampled point except w715_75 at ψ = 0.4, which is +1.1e-6.
  - w715_75 on [0, 0.815]: −3.6e-6 at ψ = 0.
  - cb3 on [0.81, 1.335]: −3.3e-6 to −6.1e-6.
  - a3_14865 on [1.33, π/2]: −1.8e-5 to −3.3e-5.
- Each multiplier still improves λ_min over the no-L value near its own window, but not enough to clear zero.
- The **A22 four-window breakpoints do NOT certify at this twist with transported (S-fixed) multipliers.** This matches the A14 code-model offset result (−8.5e-5 at offset 0.02).

**Feasibility of a proper off-centre re-solve.** A re-solve needs a complex Hermitian full-2744 pipeline with no block splitting:
- One complex128 matrix takes 115 MiB.
- One ADMM iterate with J = 1 needs about 0.7–0.9 GiB. That is borderline under the 1 GiB cap.
- Multi-window solves plus the verify walk do not fit without streaming or out-of-core eigensolves. They were not attempted this round.

**Counts.** No change:
- N = 165 at c_k = 0.70 and 108 at c_k = 0.65 (orbits × 3 windows), **still valid only at the centre twist**.
- Transfer to off-centre twist orbits remains **conjectural**. The cheapest transfer route (re-using the same multipliers) is refuted at 4ρ.

| Item | Status | Tag |
|---|---|---|
| 3-window tiling at centre twist (A22) | rigorous* (float), verify18b plus Λ×1.05 | U(1)-centre |
| Off-centre data rebuild at (4ρ, 4ρ) | done (texb22, build22) | U(1)-twist |
| Z2×Z2 / reality at off-centre twist | **broken** (imag 3.5–15%, offblock 0.7%) | U(1)-twist |
| S-fixed transport of centre multipliers | **fails** (λ_min < 0 at 6 of 7 sampled ψ) | U(1)-twist, no-go (numerical) |
| Off-centre re-solve (complex full-matrix) | open; borderline at 1 GiB | U(1)-twist, open |
| Counts 165 / 108 | centre twist only; transfer conjectural | U(1) |

**Resources.** Peak RSS 781 MiB (probe23, 160 CPU-s); box MemAvailable 11.1–11.7 GiB; one job at a time with nice 19 and OMP_NUM_THREADS = 1.

**Next mathematical step.** Write a complex-Hermitian, ψ-local solver that handles one window at a time: a single-ψ dual first, then a window. The memory plan is to keep only P_V-compressed blocks (m_modes = 130 for the V-part) and to stream the V⊥ part. An alternative, possibly better, is to prove a **twist-perturbation lemma**: a bound on ‖G_tw − G_centre‖ against the centre margin, which would decide whether shrinking the twist cell, rather than re-solving, closes the transfer.


---

## Addendum 24 (2026-12-10, 23:17–23:50 PT): twist-perturbation lemma, symmetry analysis and an off-centre single-ψ re-solve (S = 2, c = 0.715, ex model) [U(1)]

Setup. Diagonal twists (π/2+a, π/2+a) with a ∈ {0, ρ, 2ρ, 4ρ, −4ρ}, ρ = 0.028166. The new T_ex data at ρ, 2ρ and −4ρ comes from texb24.sh → texb22.py and is stored in data24/, not committed. Each run has error ≤ 2.7e-14 against dense and peak RSS 520 MiB. Scripts: pert24.py (Part S symmetry tests in low-rank Gram form; Part N full complex 2744 norms) and ascent24.py (single-ψ re-solve). Outputs: pert24_a24.json and ascent24_r4_pi2.json. All eigenvalue computations are float with no directed rounding. Numbers below are **numeric** unless marked otherwise.

### 1. Twist-perturbation lemma

**Lemma T (Weyl transport) — proved.** Let G_a(ψ) be the free-link Gram at twist offset a. Let L be any Hermitian matrix, in particular an element of V⊥. For Hermitian A and E, Weyl's inequality gives λ_min(A + E) ≥ λ_min(A) − ‖E‖_op. Taking A = P_V G_0(ψ) + L and E = P_V(G_a − G_0)(ψ) gives

  λ_min(P_V G_a(ψ) + L) ≥ λ_min(P_V G_0(ψ) + L) − ‖P_V(G_a − G_0)(ψ)‖_op .

Only Hermiticity is used, so the statement holds for the complex off-centre G_a. It combines with the verify18b walk if the walk's margin is reduced by sup_ψ ‖E(ψ)‖. **U(1)-true** (pure linear algebra; no gauge-group input).

**Lipschitz bound in a — numeric, not proved.** The measurements give ‖P_V(G_a − G_0)‖_op = α(ψ)|a| + β(ψ)a² + …:
- The imaginary part is exactly linear: at ψ = π/2, ‖Im E‖ = 2.33e-5 at ρ, 4.66e-5 at 2ρ, 9.31e-5 at 4ρ.
- The real part is exactly quadratic: 8.6e-7, 3.43e-6, 1.37e-5.
- Over the sampled ψ, sup α ≈ 8.3e-4 per radian and sup β ≈ 1.1e-3.

A rigorous uniform bound would need sup over the twist of ‖∂_a T_ex‖, pushed through B = K^{1/2}T^7K^{1/2} (‖B_a − B_0‖ ≤ 7‖T‖^6 ‖T_a − T_0‖) and through the mode evaluation at link 0. That is not done. Status: **conjectural** as a rigorous bound; **numeric** as an estimate. A third-order remainder is not excluded, but the r1/r2/r4 data fit α|a| + βa² to about 1%.

**Measured norms against the actual λ_min change.** The table uses the certified centre multiplier for each ψ's window. The certified grid minima are 3.6e-7 (w715_75), 1.2e-7 (cb3_81_1335) and 1.3e-7 (a3_14865).

| ψ | L | λ_min at centre | ‖E‖_op at ρ / 2ρ / 4ρ | actual Δλ_min at ρ / 2ρ / 4ρ | Weyl / actual at ρ |
|---|---|---|---|---|---|
| 0 | w715_75 | 3.58e-7 | 6.50e-6 / 1.39e-5 / 3.60e-5 | −1.6e-10 / −1.7e-8 / −4.00e-6 | 4e4 |
| 0.8 | w715_75 | 2.06e-7 | 1.97e-5 / 4.06e-5 / 8.60e-5 | −4.4e-8 / −1.86e-6 / −7.42e-6 | 450 |
| 1.2 | cb3_81_1335 | 8.22e-7 | 2.33e-5 / 4.79e-5 / 1.01e-4 | −3.3e-8 / −1.44e-7 / −6.96e-6 | 700 |
| π/2 | a3_14865 | 2.00e-7 | 2.40e-5 / 4.94e-5 / 1.05e-4 | −5.34e-6 / −1.47e-5 / −3.28e-5 | 4.5 |

- **The Weyl bound is far too coarse.** Even at a = ρ, ‖E‖ is 20–100 times the centre margin.
- The true change is much smaller than ‖E‖ wherever the bottom of the spectrum is non-degenerate. At ψ = 0 it is 4e4 times smaller.
- Lemma P below explains this.

**Cell size and orbit count.**
- **(a) Via Lemma T plus the numeric α.** This needs a ≤ m/α with m ≈ 1.2e-7 (the minimum certified grid margin), so a* ≈ 1.4e-4 rad ≈ ρ/195. For a 2-parameter twist cell, the count grows by about 195² ≈ 3.8e4. That gives about 2.1e6 orbits and N ≈ 6.3e6 at c_k = 0.70 (3 windows), or about 4.1e6 at 0.65. That count is not practical, and the bound is not even rigorous until α is.
- **(b) Empirically, with the same multipliers (numeric, 4 ψ samples only).** At a = ρ, direct transport survives at ψ = 0, 0.8 and 1.2: the λ_min left are 3.6e-7, 1.6e-7 and 7.9e-7. It fails at π/2, where the λ_min left is −5.1e-6. The failure is linear in a there, at slope ≈ 1.9e-4 per rad. With the a3_14865 margin of 1.3e-7, that gives a* ≈ 6.7e-4 ≈ ρ/42, so cells grow about 1.8e3-fold and N ≈ 2.9e5 at c_k = 0.70.
- The binding constraint is the π/2 end. Away from it, the sampled points tolerate a ≈ ρ. This is not a certificate: intermediate ψ were not walked.

### 2. Symmetry: what fails off-centre, and what survives

These tests run on G = X diag(c, −1, …) X^* − τI at 5 values of ψ (0, 0.4, 0.8, 1.2, π/2). They use relative Frobenius distances; the Gram floor is about 4e-8.
- **Centre (a = 0).** The A18 group g1 = R(j,−j)^{⊗3}, g2 = R(i,i)^{⊗3}∘swap(1↔3) and complex conjugation in the rotor basis (conj) all commute with G_0. Defects are ≤ 4e-8.
- **Off-centre (a = ±ρ, ±2ρ, ±4ρ).** g1, g2 and conj each **fail**. Defect = 2 × the imaginary fraction, linear in a: 0.0126 / 0.0251 / 0.0499 at ψ = 0, and 0.0346 / 0.0691 / 0.137 at ψ = π/2.
  - **Survivor at every ψ:** the antiunitary K = g1∘conj, with defect ≤ 8e-8.
  - At ψ = 0 two more survive: g1g2 (unitary) and g2∘conj. At ψ > 0 they fail.
- **Exact mirror relations (numeric at the Gram floor, defect ≤ 4e-8):** G_{−a} = conj(G_a) = g1 G_a g1^{-1}.
  - Spectra of G_{±a} agree to 2e-16.
  - λ0(T_ex) is even in a: 912.400 at 0, 913.493 at ρ, 916.777 at 2ρ, 930.014 at ±4ρ (quadratic).
- **Why the symmetry fails.** conj and g1 each act on the twist as t ↦ π − t, mirroring the twist orbit through the centre. t = π/2 is their common fixed point, so at the centre each is a symmetry on its own. Off-centre each maps G_a to G_{−a}, and only the composite K fixes the twist. Status: **numeric** (identity verified at the Gram floor). It is **conjectural** as an exact identity until it is derived from the conjugation action on the twist plaquette. **U(1)-false** as a statement about the SU(2) quaternion actions R(j,−j) and R(i,i); a U(1) analogue would use the corresponding charge-conjugation action and was not tested.
- **Consequence R (real form) — proved, conditional on [K, G_a] = 0.**
  - K is antiunitary and K² = g1 ḡ1 = g1² = 1 (g1 is a real involution). So G_a is real symmetric in the K-real basis U = [Q_+, iQ_−], where Q_± are real orthonormal bases of the g1 = ±1 eigenspaces.
  - P_V commutes with K (Π1 is real and g1-invariant; this is the A18 leak check).
  - λ_min(P_V G_a + L) is concave in L and K-invariant, so V⊥ multipliers can be K-symmetrised at no loss.
  - Effect on a re-solve: it is a **real** 2744 problem (60 MiB per matrix instead of 115). At generic ψ there is no block splitting (Z2×Z2 shrinks to one antiunitary Z2); at ψ = 0 there are two blocks (g1g2).
- **No unitary or gauge transport.**
  - At fixed ψ the spectra of G_a and G_0 differ: at ψ = 0 the top eigenvalue goes from 0.21359 to 0.21453 at 4ρ, and the Perron λ0 differs. So no unitary U with U G_0 U^* = G_a exists, and in particular no gauge change u^{⊗3} that preserves P_V. Status: numeric, decisive.
  - A ψ-reparametrisation is not excluded by this test and was not checked.
- **Lemma P (parity / first order) — proved, given the mirror relations.**
  - Re G_a is even and Im G_a is odd in a. So G_a = G_0 + i a A1 + a² B2 + O(a³), with A1 real antisymmetric and B2 real symmetric. This matches the measured linear imaginary part and quadratic real part.
  - Let L be real (all A18–A22 multipliers are) and let λ be a simple eigenvalue of F_0 = P_V G_0 + L, with real eigenvector v. Then dλ/da = v^T(i P_V A1)v = 0, so the shift is O(a²).
  - Now let λ have multiplicity k with real eigenbasis V. The first-order shifts are the eigenvalues of the Hermitian, purely imaginary matrix i a V^T P_V A1 V. They come in ± pairs, so λ_min drops **linearly**.
  - This explains the table. At ψ = π/2, G_0 has exact doubled eigenvalues (e.g. −0.0555097 twice; link 0 is the identity there), so the drop is linear. Elsewhere the drop is superlinear (level crossings, with ratios 108 and 232 per doubling at ψ = 0).
  - **U(1)-true** as linear algebra. Its input (the mirror relations) is SU(2)-specific.

### 3. Off-centre single-ψ re-solve (a = 4ρ, ψ = π/2) — numeric, inconclusive

ascent24.py runs a smoothed projected spectral ascent over L ∈ V⊥ on the full complex 2744 matrices, starting from a3_14865. Each step uses the bottom 24 eigenpairs, softmin weights, a P_⊥ projection and a backtracking line search.
- Over 30 iterations λ_min rose from −3.26e-5 to **−1.25e-5** (final full eigvalsh). The ascent stalled with step size about 3e-8.
- The 24th eigenvalue stayed at about −9.5e-6 throughout, so there are at least 24 eigenvalues below −9.5e-6: a wide negative cluster. A first-order method is the wrong tool for that.
- Cost: 645 CPU-s, peak 657 MiB (within the 1 GiB cap).
- **No fresh multiplier found. Feasibility is undecided.** It is not refuted: no dual witness was computed.
- Centre reference: at π/2, the centre single-ψ ADMM itself sat at −1.3e-7 (A20, e715_pi2), while A3/A21 hold positive margins of about 2e-7. So the π/2 end is tight even at the centre.

### Counts

No change: N = 165 at c_k = 0.70 and 108 at 0.65, **centre twist only**. Transfer to off-centre orbits remains **conjectural**. The two ways of making it work by brute force give N ≈ 2.9e5 (empirical, same multipliers) and ≈ 6.3e6 (Weyl plus numeric α) at c_k = 0.70.

| Item | Status | Tag |
|---|---|---|
| Lemma T (Weyl transport for Hermitian G_a) | proved | U(1)-true |
| Uniform Lipschitz bound ‖P_V(G_a − G_0)‖ ≤ α\|a\| + βa², α ≈ 8.3e-4, β ≈ 1.1e-3 | numeric (rigorous bound conjectural) | U(1) |
| Weyl route at a = ρ | fails (‖E‖ is 20–100 × margin); cell ρ/195 needed | U(1) |
| Direct transport, same multipliers, a = ρ | numeric pass at ψ = 0, 0.8, 1.2; fail at π/2 (−5.1e-6) | U(1) |
| Mirror relations G_{−a} = conj G_a = g1 G_a g1 | numeric (Gram floor); exactness conjectural | U(1)-false (SU(2) actions) |
| Lost: g1, g2, conj separately; kept: K = g1∘conj (plus g1g2 and g2∘conj at ψ = 0) | numeric | U(1)-false |
| Real form of G_a in the K-real basis (real 2744 re-solve) | proved given [K, G_a] = 0 | U(1)-true (linear algebra) |
| No unitary or gauge equivalence G_a ~ G_0 at fixed ψ | numeric, decisive (spectra differ) | U(1) |
| Lemma P (first-order shift 0 for simple, ± split for degenerate eigenvalues) | proved given the mirror relations | U(1)-true |
| Single-ψ re-solve at (4ρ, π/2) | numeric, inconclusive (−1.25e-5 after 30 ascent steps) | U(1) |
| Counts 165 / 108 | centre twist only | U(1) |

**Resources.** One heavy job at a time, all with 1 GiB ulimit, nice 19, OMP_NUM_THREADS = 1:
- texb24: 3 × about 48 s, peak 521 MiB.
- pert24 Part S: 136 CPU-s, 398 MiB.
- pert24 Part N: 224 CPU-s, 735 MiB. A first attempt at Part N ran out of memory at 739 MiB and was re-run with lean real/imaginary assembly.
- ascent24: 645 CPU-s, 657 MiB.

Box MemAvailable stayed at 10.0–11.9 GiB and load at 0.6–2.8.

**Next mathematical step.** Work at the π/2 end, which is the binding constraint, and use Lemma P:
1. Re-solve the off-centre windows in the **K-real** basis (real 2744, 60 MiB matrices), using a proper second-order method (ADMM with J = 1, or a spectral bundle) rather than plain ascent. Start at a = ρ, where the deficit is only 5.3e-6.
2. Alternatively, choose the centre multiplier near π/2 to **split the degenerate pairs** of P_V G_0(π/2) + L. That makes the bottom eigenvalue simple, so the first-order term vanishes by Lemma P and transport becomes O(a²). That would turn a* from about ρ/42 into about √(m/β) ≈ 1e-2 ≈ ρ/3. This is crude: it ignores the second-order A1²/gap term; at ψ = 0 the observed quadratic coefficient is about 2e-7/ρ².
3. Prove the mirror relations exactly from the conjugation action on the twist plaquette.


### Addendum 24, item 3 continued (optional extra, 23:50–00:01 PT): single-ψ re-solve at (ρ, ρ), ψ = π/2 — numeric, positive

ascent24.py ran with a = ρ = 0.028166 (data24/r1), ψ = π/2 and start a3_14865:
- λ_min went from −5.14e-6 to **+2.01e-6** (final full eigvalsh) in 30 steps.
- That is about 10× the centre a3_14865 margin at π/2 (2.0e-7).
- The bottom 24 eigenvalues lie in [1.98e-6, 2.36e-6].
- Cost: 610 CPU-s, peak 662 MiB.

So **a fresh off-centre multiplier exists at the single point (ρ, ρ, π/2)**. This is a numeric primal witness only: it is a single point with no window or verify walk, and the L is not saved as a certificate. The failure of direct transport there (Lemma P: linear splitting of a degenerate pair) is therefore a multiplier-choice issue, not an obstruction, at a = ρ. At a = 4ρ the same method stalled at −1.25e-5. That case stays undecided.

| Item | Status | Tag |
|---|---|---|
| Single-ψ re-solve at (ρ, π/2) | numeric, feasible (+2.0e-6) | U(1) |
| Single-ψ re-solve at (4ρ, π/2) | numeric, inconclusive (−1.25e-5) | U(1) |

Next step, revised: run re-solves per window at a = ρ in the K-real basis (ADMM with J = 1, then windows, then verify), starting with the a3 window [1.33, π/2]. A ρ-lattice of twist centres, each with its own 3 windows, would keep N at the orbits × 3 scale. In that case N stays at 165 and 108, provided every orbit centre re-solves.


---

## Addendum 25 (2026-12-11, 00:02–02:00 PT): the mirror symmetry proved on the whole twist plane; first rigorous* certified off-centre slice, [0, π/2] at (π/2+ρ, π/2+ρ), S = 2, c = 0.715 [U(1)-false]

Setup: ex model, ρ = 0.028166, twist (t0, t1) = (π/2 + a1, π/2 + a2). Scripts are in computations/p2opp_tail_s4_2026_12_10/a18/. Large data (data24/, data25/) is not committed. All walks are float (no directed rounding), hence rigorous* where stated.

### 1. Mirror symmetry K = g1 ∘ conj

**Theorem M (proved, modulo two exact finite identities that were checked numerically; U(1)-false: SU(2)-specific).** For every twist (t0, t1) ∈ ℝ²:
  (a) conj T_ex(t0, t1) = T_ex(π − t0, π − t1);
  (b) g1 T_ex(t0, t1) g1⁻¹ = T_ex(−t0, −t1) = T_ex(π − t0, π − t1) = conj T_ex(t0, t1);
  (c) hence K = g1 ∘ conj commutes with T_ex(t0, t1), with the free-link Gram G(ψ) = c X0 X0* − Σ_{k≥1} X_k X_k* − (τ/n) I, and with P_V;
  (d) in particular G_{−a1,−a2} = conj G_{a1,a2} = g1 G_{a1,a2} g1⁻¹.

Proof.
- *Ingredients.* In the rotor basis the matrices Y^t_{ab} (S = 2, t ≤ 4) and the coefficients c_t = (t+1) w^{t(t+2)} are real. The intermediate truncation Π is real. K_h = w^{diagK/2} is real and diagonal. The base plaquette operators are P_e = Σ_t c_t Σ_{ab} Y_{ab} ⊗ Yᵀ_{ab}, which are real. The only complex factor of M_ex = sym(P f01 Π f12 Π f23 Π f_tw P) is the twisted pair f_tw, which carries the phase ph = e^{i t1 (2b−t)} e^{i t0 (2a−t)}.
- *(a).* conj(ph(t0, t1)) = e^{−i t1(2b−t)} e^{−i t0(2a−t)}. Since e^{iπ(2b−t)} e^{iπ(2a−t)} = e^{iπ(2a+2b−2t)} = 1, this equals ph(π−t0, π−t1). All other factors are real, and sym(conj M) = conj(sym M). This gives (a). It also shows that the twist identification (t0, t1) ~ (t0+π, t1+π) holds in this sector.
- *(b).* Let g1 be z ↦ j z j⁻¹ on every link. It acts on the rotor basis by the signed permutation R1, with R1 Y^t_{ab} R1ᵀ = ε Y^t_{t−a,t−b}, ε = ±1. A base plaquette depends on z_i z_j⁻¹ through a class function (a character series), and z_i z_j⁻¹ ↦ j z_i z_j⁻¹ j⁻¹. Hence every base P_e, every Π and K_h commute with g1. The twist element h = diag(e^{it0}, e^{it1}) lies in the torus, and j inverts the torus, j h j⁻¹ = h⁻¹. So g1 f_tw(t0, t1) g1⁻¹ = f_tw(−t0, −t1), which is the complex conjugate of f_tw(t0, t1) because the Y are real. The angles (−t0, −t1) and (π−t0, π−t1) give the same operator by the identity in (a).
- *(c).* From (a) and (b), K T K⁻¹ = g1 conj(T) g1⁻¹ = g1 T(π−t) g1⁻¹ = T(−(π−t)) = T(t − π) = T(t). So K commutes with T. All spectral projectors of T are K-invariant, including the Perron projector and the cut-off |s| ≥ cut·s0. The link-0 evaluation is at q(ψ) = sin ψ + j cos ψ, which j fixes, and Φ(q(ψ)) is real. Therefore the Gram matrix G, a function of the spectral data and Φ, satisfies K G K⁻¹ = G. P_V = Π1^{⊗3} is real, and Π1 is g1-invariant because g1 permutes the Y with signs, so K commutes with P_V. (d) follows from (a), (b) and the real evaluation. ∎

Numerical checks of the two finite identities and of the theorem. All distances are relative Frobenius, and the Gram floor is ≈ 4e-8.
- Y^t_{ab} real: max imaginary part 0. Φ(q(ψ)) real: 0.
- R1 Y R1ᵀ − εY_flipped: 1.3e-15. [Π1, g1]: 1.1e-15 (Π1 has rank 55).
- Block level, off-diagonal: ‖T_ex(ρ, 3ρ) − conj T_ex(−ρ, −3ρ)‖_max = 1.1e-16, while the imaginary part of T_ex(ρ, 3ρ) reaches 2.4e-2.
- G level, off-diagonal (ρ, 3ρ) at ψ = 0, 0.8, π/2: the K-defect is 0, 0, 4.3e-8, while the separate defects are g1 0.043–0.072, conj 0.043–0.072, g2 0.035–0.065, g1g2 0.025–0.031 and g2∘conj 0.025–0.031 (sym25.json). The mirror relations odm vs conj(od) and odm vs g1(od) are ≤ 3.7e-8.
- K-real reduction at (ρ, ρ): the K-odd leakage of P_V G is 4.4e-18 Frobenius (relative 1.3e-15). The asymmetry of the real form is 1.1e-19. Fourier coefficients for m = 5..8 are ≤ 5.7e-18. The off-grid reconstruction error is 1.4e-15 relative.

**Off-diagonal answer.** K survives for every (a1, a2), including off-diagonal ones, so the "real 2744" reduction is available on the whole twist plane. Z2×Z2 and the separate g1 / conj / g2 do not survive. The identification (t0, t1) ~ (t0+π, t1+π) is an extra symmetry of the twist plane.

### 2. The K-real certified slice at (ρ, ρ)

In the K-real basis U = Q diag(1_{n+}, i 1_{n−}) with n+ = 1376, every K-commuting Hermitian matrix becomes real symmetric 2744×2744 (60 MiB per matrix). build25.py builds the nine degree-4 Fourier coefficient matrices C_k. verify25.py is the strict analogue of verify18b:
- Λ = Σ m(‖A_m‖ + ‖C_m‖) × (1+1e-6) × LAMF.
- eig_err × 10.
- rv = 1.001 ‖P_V(U L' U*)‖_F. For the multipliers used, rv ≤ 2.3e-18.
- δ_K = 18 max_j(K-odd Frobenius leakage) + n·asym = 3.8e-16.
- recon = max(1e-14 Σ‖C_k‖, n·offgrid) = 4.8e-16.
- Walk: step 1.5 r, contiguous cover required, exact window endpoints, stop at r ≤ RMIN = 1e-6 for reach probes.

**Reuse of centre multipliers at (ρ, ρ) (reach probes, rigorous* intervals).**
- w715_75, from ψ = 0 upward: certified on [0, 0.80947]. It stops at r ≈ 1e-10, a Zeno crawl at its boundary. n_eval = 525, λ_min,min = 5.7e-13.
- cb3_81_1335 from ψ = 1.0: downward to 0.811709, with 298 evaluations. Upward it reaches 1.320814 (log logs/v25cb3_up.out; the walk was stopped by hand at r ≈ 2e-15, so this endpoint is a probe number, not a stored JSON).
- So the centre multipliers transport at a = ρ over [0, 0.8095] and [0.8117, 1.3208]. This is consistent with A24 (deficit only at π/2). There is a gap [0.8095, 0.8117] and the end [1.3208, π/2] is uncovered.

**Gap closure.** The convex-combination lemma (min over ψ of λ_min is concave in t) was scanned over t ∈ {0, …, 1} on 23 ψ values (combo25_gap_r1.json). t = 0.985 gives Lgap = 0.985 w715_75 + 0.015 cb3_81_1335, grid minimum +1.35e-7 at ψ = 0 and +2.2e-7 at 0.8135. No new solve was needed.

**End window.** solve25.py (K-real smoothed projected spectral ascent, multi-ψ, from a3_14865) maximised min_ψ λ_min over ψ ∈ {1.315, 1.37, 1.425, 1.48, 1.53, π/2}. After 40 iterations the worst grid value is +2.164e-6 (per ψ: 2.17e-6, 2.34e-6, 2.41e-6, 2.40e-6, 2.32e-6, 2.16e-6), at 1055 CPU-s and 541 MiB (solve25_end_r1.json). This is a numeric search; its certification is the walk below.

**Certified tiling (verify25_W*_r1_L*.json; all up_complete = True).**

| Window | Multiplier | Interval | Λ (×1.0) | evals, min λ_min, min r | Λ ×1.05: evals, min λ_min, min r |
|---|---|---|---|---|---|
| W1 | Lgap = 0.985 w715_75 + 0.015 cb3_81_1335 | [0, 0.8135] | 7.1141e-4 | 361, 1.352e-7, 1.90e-4 | 379, 1.352e-7, 1.81e-4 |
| W2 | cb3_81_1335 (centre, unchanged) | [0.8125, 1.3175] | 7.1141e-4 | 351, 2.70e-8, 3.79e-5 | 368, 2.70e-8, 3.61e-5 |
| W3 | Lend_r1 (K-real solve) | [1.317, π/2] | 7.1141e-4 | 52, 2.179e-6, 3.06e-3 | 55, 2.163e-6, 2.90e-3 |

- At Λ × 1.05, Λ = 7.4698e-4. Overlaps are [0.8125, 0.8135] and [1.317, 1.3175].
- Totals: 764 evaluations at base Λ and 802 at Λ × 1.05.
- Allowances common to all three windows: rv ≤ 2.3e-18, δ_K = 3.8e-16, recon = 4.8e-16.
- Peak RSS 741 MiB (≤ 1 GiB cap). CPU per window: 78–555 s.

**Statement.** At S = 2, c = 0.715 and twist (π/2+ρ, π/2+ρ), the constant-multiplier (D = 0) certificate covers the whole slice ψ ∈ [0, π/2] with 3 windows, with the K-real verifier at base Λ and at Λ × 1.05. Status: **rigorous\*** (float, no directed rounding; K-odd and reconstruction parts carried as allowances although they vanish exactly by Theorem M). **U(1)-false** (SU(2) quaternionic structure). It is not a rigorous (arb) result.

Still, this is one twist centre. W2 reuses the centre multiplier unchanged and W1 is a 1.5% blend of two centre multipliers; only W3 is a genuinely new multiplier. The margins of W2 (2.7e-8) are thinner than at the centre (1.2e-7), which hints at the cell size to expect.

### 3. Counts and open items

| Item | Status | Tag |
|---|---|---|
| Theorem M: K = g1∘conj commutes with T_ex, G(ψ), P_V for every (t0, t1); G_{−a} = conj G_a = g1 G_a g1⁻¹ | proved (finite identities checked to 1e-15) | U(1)-false |
| Off-diagonal (ρ, 3ρ) mirror and K checks | numeric (≤ 1.1e-16 block, ≤ 4.3e-8 Gram floor) | U(1)-false |
| K-real reduction (real 2744, leakage 4.4e-18) | proved + numeric check | U(1)-false |
| 3-window [0, π/2] certificate at (ρ, ρ), base Λ and Λ×1.05 | rigorous* (float) | U(1)-false |
| End-window K-real primal solve, worst +2.16e-6 | numeric | U(1)-false |
| Centre multipliers reused at (ρ, ρ) | rigorous* on [0, 0.8095] and [0.8117, 1.3208] | U(1)-false |
| Counts N = 165 (c_k = 0.70), 108 (0.65) | centre twist only; a ρ-slice now certified | U(1) |
| Other slices (ρ, 3ρ), (2ρ, 2ρ), (4ρ, 4ρ); cell covering of the 2D twist torus | open | conjectural |
| S_e = 3 transfer; Δ(B_4^ex) ≤ 6.2274, Δ(B_{p,4}^ex) ≤ 5.5276, P2opp Δ ≤ 6.30 | open | conjectural |

**Resources.** One heavy job at a time, ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1. Peak RSS 741 MiB (verify25), build25 598 MiB, solve25 541 MiB. MemAvailable ≥ 9.9 GiB, load ≤ 2.8.

**Next step.** Move the same K-real pipeline to (2ρ, 2ρ) and (ρ, 3ρ), starting with the end window near π/2 (where Lemma P says degenerate pairs split linearly). Record how the W2 margin shrinks with a, to find the twist-cell size that lets one multiplier set serve a whole cell. The orbit count then depends on that cell size, not on the centre-twist 165.


## Addendum 26 (2026-12-11, 02:07–02:45 PT): twist transport at (2ρ, 2ρ), (ρ, 3ρ), (3ρ, ρ), (4ρ, 4ρ); Weyl twist-sensitivity, W2 headroom lift, and a conditional twist-ball certificate for W3, S = 2, c = 0.715 [U(1)-false]

Setting is A25 throughout: ρ = 0.028166, twist (π/2 + a1, π/2 + a2), K-real basis (n+ = 1376, real symmetric 2744), A25 window multipliers W1 = Lgap_t0.985, W2 = cb3_81_1335, W3 = Lend_r1. Scripts in computations/p2opp_tail_s4_2026_12_10/a18: chain26a–e.sh, check26.py, diff26.py, mirror26.py, verify26.py (verify25 + extra allowance); solve25.py and verify25.py unchanged. Raw .bin data in data26/ is not committed.

### 1. K-real data at the new twists

- build25.py at (2ρ, 2ρ) [kr2], (ρ, 3ρ) [kod], (3ρ, ρ) [kdo; new texb22 run] and (−4ρ, −4ρ) [km4]. All four have K-odd leakage ≤ 4.5e-18 Frobenius (relative 1.3e-15), asymmetry ≤ 1.1e-19 and off-grid reconstruction ≤ 1.2e-19 absolute (build25_kr2/kod/kdo/km4.json).
- **(4ρ, 4ρ) via Theorem M.** G_{−a} = g1 G_a g1 = conj G_a gives, in the K-real basis, G'_{−a} = D G'_a D with D = diag(1_{n+}, −1_{n−}). The same conjugation maps multipliers: L'_{−a} = D L'_a D (mirror26.py). So the km4 data with off-diagonal blocks sign-flipped is exactly G'_{(4ρ,4ρ)}. This is **proved** (exact transfer), and every (4ρ, 4ρ) number below uses it.

### 2. Do W1/W2/W3 transport as-is? Coarse grid (check26_r1.json; numeric λ_min)

λ_min(G' + W_i) at the points that bind each window (full grid ψ ∈ {0, 0.4, 0.8, 0.813, 1.05, 1.317, 1.45, π/2} in the json):

| twist | W1 @0 | W1 @0.4 | W1 @0.813 | W2 @0.813 | W2 @1.05 | W2 @1.317 | W3 @1.317 | W3 @1.45 | W3 @π/2 |
|---|---|---|---|---|---|---|---|---|---|
| (ρ, ρ) | +1.35e-7 | +1.94e-6 | +2.26e-7 | +4.40e-8 | +1.10e-6 | +1.12e-7 | +2.18e-6 | +2.41e-6 | +2.16e-6 |
| (2ρ, 2ρ) | +1.23e-7 | +1.93e-6 | −1.74e-6 | −5.79e-7 | +1.03e-6 | −3.40e-6 | −1.33e-6 | +3.51e-7 | −7.08e-6 |
| (ρ, 3ρ) | +7.51e-8 | +1.93e-6 | −2.01e-6 | −5.88e-7 | +1.02e-6 | −3.45e-6 | −1.33e-6 | +3.62e-7 | −7.12e-6 |
| (3ρ, ρ) | +7.51e-8 | +1.93e-6 | −2.01e-6 | −5.88e-7 | +1.02e-6 | −3.45e-6 | −1.33e-6 | +3.62e-7 | −7.12e-6 |
| (4ρ, 4ρ) | −3.39e-6 | +1.34e-6 | −7.29e-6 | −3.01e-6 | −1.83e-6 | −1.26e-5 | −1.14e-5 | −1.50e-5 | −2.55e-5 |

- **None of the three windows transports unchanged** to 2ρ-scale offsets. Each fails at its window edges (0.813, 1.317, π/2), while the window interiors (ψ = 0.4, 1.05, 1.45) keep most of their margin. At (4ρ, 4ρ) every edge fails and W2 fails inside too.
- **Margin decay rates** (numeric) per window, worst edge, from (ρ, ρ) to (2ρ, 2ρ) (|Δa| = √2 ρ = 0.0398) and to (4ρ, 4ρ) (0.1195):
  - W1 @0.813: 4.9e-5 /rad and 6.3e-5 /rad.
  - W2 @1.317: 8.8e-5 /rad and 1.06e-4 /rad.
  - W3 @π/2: 2.32e-4 /rad and 2.32e-4 /rad.
  - The decay is linear in |Δa| to within 10–25%.
- **Off-diagonal ≈ diagonal at equal a1 + a2** (numeric observation). At the same a1 + a2 = 4ρ, (ρ, 3ρ) and (2ρ, 2ρ) differ by ≤ 5.2e-8 at the W2 and W3 edges and by ≤ 2.7e-7 at W1 @0.813.
- **Swap a1 ↔ a2** (numeric observation, not proved). (ρ, 3ρ) and (3ρ, ρ) have λ_min equal to ≤ 5e-10 with multipliers, and to 1e-18 for G' alone. Yet their K-real matrices differ: diff26 gives sup_ψ‖ΔG'‖ ≤ 2.72e-5. So a1 ↔ a2 acts as a hidden orthogonal symmetry that is not diagonal in the A18 basis. It is a candidate extra Z2 on the twist plane. Proving it is open.

### 3. Primal K-real ascents (solve25.py; numeric searches)

| run | twist, ψ set | start → final worst λ_min | iters, CPU, RSS |
|---|---|---|---|
| m4_pi2 | (−4ρ, −4ρ) ≅ (4ρ, 4ρ) by Theorem M; ψ = π/2; start D·Lend_r1·D | −2.554e-5 → **−1.031e-5** | 20, 129 s, 539 MiB |
| end_r2 | (2ρ, 2ρ); ψ ∈ {1.317, 1.45, π/2}; start Lend_r1 | −7.08e-6 → −2.73e-6 (per ψ: −5.99e-7, +1.25e-6, −2.73e-6) | 10, 150 s, 540 MiB |
| W2up_r1 | (ρ, ρ); ψ ∈ {0.8125, 0.93, 1.05, 1.17, 1.26, 1.3175}; start cb3_81_1335 | +2.70e-8 → **+2.04e-6** (per ψ: 2.04, 2.45, 2.59, 2.57, 2.35, 2.09 e-6) | 8, 222 s, 541 MiB |

- **(4ρ, 4ρ), ψ = π/2: still inconclusive (numeric).** The K-real run improves on A24's complex-basis plateau (−1.245e-5 after 30 iterations) to −1.031e-5 after 20 iterations and was still rising at the cut-off (+0.6e-7 to +5.4e-7 per iteration over the last three). No feasibility claim. A strict verify25 probe at π/2 stops at the first point (n_eval = 2, verify25_m4_pi2.json), as it must with a negative λ.
- **(2ρ, 2ρ) end window: not yet feasible on the grid** after 10 iterations (−2.73e-6, still rising). verify25_W3_r2.json stops at ψ = 1.317 (λ = −5.99e-7).
- **W2 headroom (positive answer, numeric).** Eight K-real iterations lift W2's grid minimum on [0.8125, 1.3175] at (ρ, ρ) from +2.70e-8 to +2.04e-6, about a 75× gain and on par with W3 (2.16e-6). It has not been verify-walked yet (est. ~300 evaluations, ~7 min). That is the first item of the next session.

### 4. Twist-sensitivity and Weyl twist-ball radius

**Uniform-in-ψ twist differences (rigorous*, float).** Since |w_k(ψ)| ≤ 1, sup_ψ‖G'_X(ψ) − G'_Y(ψ)‖_op ≤ Σ_k ‖C_k^X − C_k^Y‖_op. Grid values are numeric. Sources: check26_r1.json and diff26_r1.json.

| pair | Δa | Σ_k‖ΔC_k‖ (sup bound) | grid max ‖ΔG'‖ | secant L = bound / abs(Δa) |
|---|---|---|---|---|
| (2ρ,2ρ) − (ρ,ρ) | (ρ, ρ), 0.0398 | 3.47e-5 | 2.54e-5 | 8.72e-4 /rad (diagonal) |
| (ρ,3ρ) − (ρ,ρ) | (0, 2ρ), 0.0563 | 3.89e-5 | 2.57e-5 | 6.90e-4 /rad (∂_{a2}) |
| (3ρ,ρ) − (ρ,ρ) | (2ρ, 0), 0.0563 | 3.89e-5 | 2.57e-5 | 6.90e-4 /rad (∂_{a1}) |
| (4ρ,4ρ) − (ρ,ρ) | (3ρ, 3ρ), 0.1195 | 1.122e-4 | 8.06e-5 | 9.39e-4 /rad (diagonal, long) |
| (ρ,3ρ) − (2ρ,2ρ) | (−ρ, ρ), 0.0398 | 1.39e-5 | 8.3e-6 | 3.48e-4 /rad (anti-diagonal) |
| (3ρ,ρ) − (ρ,3ρ) | (2ρ, −2ρ), 0.0797 | 2.72e-5 | 1.61e-5 | 3.42e-4 /rad (anti-diagonal) |

- The grid ‖ΔG'(ψ)‖ grows monotonically from ψ = 0 to π/2. The sensitivity is about 2.5× weaker along the anti-diagonal (a1 − a2) than along a1 + a2, consistent with §2.
- **L_t.** Take the working value L_t ≈ 9.4e-4 /rad, the largest secant, with ∂_{a1} ≈ ∂_{a2} ≈ 6.9e-4.
  - This is numeric. Secants are lower bounds on sup‖∇_a G'‖, not upper bounds.
  - A rigorous degree bound is **not** available as asked. The twist enters M_ex as a trigonometric polynomial of degree T = min(S + S', 2S') = 6 in each of t0 and t1 (phases e^{i t0 (2a − t)} e^{i t1 (2b − t)}, t ≤ 6, mgap.py).
  - Bernstein's inequality therefore bounds ‖∂_t M_ex‖ ≤ 6 sup_t ‖M_ex‖. But G = P_V (c P_0 − rest) P_V is built from the K^{1/2}-dressed T_ex and the mode tensor with the twist-dependent λ0 and cut. That makes G a non-polynomial (spectral) function of (t0, t1).
  - A rigorous L_t needs either an arb Lipschitz bound through the eigen-projector (Davis–Kahan with a gap) or a twist grid fine enough to use Taylor remainders. **Open.**
- **Weyl twist-ball radius r_t = m / L_t and covering count.**
  - Fundamental domain of the twist torus: 4π² / 2 (the (t0, t1) ~ (t0 + π, t1 + π) identification, since all phases have even total degree) / 2 (K mirror a → −a, Theorem M) = π² ≈ 9.87 rad². The numerically observed swap a1 ↔ a2 would halve it again; it is not used.
  - Squares inscribed in balls of radius r have area 2r², so N ≈ π² / (2 r_t²).

| margin m | r_t = m / 9.4e-4 | N (Weyl) |
|---|---|---|
| 2.70e-8 (A25 W2, certified) | 2.9e-5 rad | 6.0e9 |
| 1.35e-7 (A25 W1, certified) | 1.4e-4 rad | 2.4e8 |
| 5e-7 (W3 ball, §5) | 5.3e-4 rad | 1.8e7 |
| 2.04e-6 (W2up, numeric) | 2.2e-3 rad | 1.0e6 |

- **Weyl is the bottleneck.** The observed λ_min decay (§2: ≤ 2.3e-4 /rad) is 4–19× smaller than L_t, because ΔG' is concentrated away from the bottom eigenvectors.
- With the observed decay rate and m = 2e-6, the effective radius is ≈ 8.7e-3 rad and N ≈ 6.5e4 (numeric heuristic). Exploiting the anti-diagonal softness (3.5e-4 vs 9.4e-4) with elongated cells gives a further ≈ 2.7× fewer cells.
- **Conclusion.** Single constant multipliers per cell, certified by Weyl, cannot cover the torus at practical cost (≥ 10^6 cells). The covering route needs (i) margins lifted to ~1e-5 or (ii) a first-order (eigenvector-restricted) twist perturbation bound replacing Weyl.

### 5. New certificate: conditional twist ball around (ρ, ρ) for W3 (verify26_W3ball_r1.json)

verify26.py is verify25.py with an extra allowance EXTRA added to allow. Run: W3 = Lend_r1 at (ρ, ρ), window [1.317, π/2], EXTRA = 5e-7, base Λ = 7.1141e-4. Result: up_complete = True, 66 evaluations, min λ_min 2.179e-6, min radius 2.36e-3, CPU 102 s, RSS 741 MiB.

**Statement (Weyl).** At S = 2, c = 0.715: for every twist b = (π/2 + b1, π/2 + b2), on or off the diagonal, with sup_{ψ ∈ [1.317, π/2]} ‖P_V (G_b(ψ) − G_{(ρ,ρ)}(ψ)) P_V‖_op ≤ 5e-7, the constant multiplier Lend_r1 certifies λ_min > 0 (D = 0) on ψ ∈ [1.317, π/2].
- Here G_b is the K-real form, which exists for every b by Theorem M.
- Status: **rigorous\*** (float) as a conditional statement. **U(1)-false.**
- With the numeric L_t ≈ 9.4e-4 /rad, the hypothesis holds on a ball of radius ≈ 5.3e-4 rad around (ρ, ρ); this radius is numeric.
- None of the computed twists lies in the ball: the smallest difference bound is 1.39e-5. So no new full slice is certified this session.

### 6. Counts and open items

| Item | Status | Tag |
|---|---|---|
| (4ρ, 4ρ) data = D·G'(−4ρ, −4ρ)·D; multiplier transfer L' → D L' D | proved (Theorem M) | U(1)-false |
| Uniform twist-difference bounds Σ‖ΔC_k‖ (table §4) | rigorous* (float) | U(1)-false |
| W1/W2/W3 fail unchanged at (2ρ, 2ρ), (ρ, 3ρ), (3ρ, ρ), (4ρ, 4ρ) (edges) | numeric | U(1)-false |
| Equal-(a1 + a2) near-degeneracy; a1 ↔ a2 hidden symmetry | numeric observation; proof open | U(1)-false |
| (4ρ, 4ρ) ψ = π/2 K-real ascent −1.031e-5, still rising | numeric, inconclusive | U(1)-false |
| (2ρ, 2ρ) end window ascent −2.73e-6, still rising | numeric | U(1)-false |
| W2 headroom at (ρ, ρ): +2.04e-6 grid minimum (LW2up_r1) | numeric; verify walk pending | U(1)-false |
| L_t ≈ 9.4e-4 /rad (secant); rigorous L_t via spectral-projector bound | numeric / open | conjectural |
| Conditional W3 twist ball (EXTRA = 5e-7) | rigorous* (float), conditional | U(1)-false |
| Weyl covering count 1e6–6e9; effective ~6.5e4 | numeric estimate | conjectural |
| S_e = 3 transfer; Δ(B_4^ex) ≤ 6.2274, Δ(B_{p,4}^ex) ≤ 5.5276, P2opp Δ ≤ 6.30 | open | conjectural |

**Resources.** One heavy job at a time, ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1, python −P (venv2).
- Peak RSS: verify26 / verify25 759 MiB, build25 612 MiB, solve25 554 MiB, texb22 553 MiB, check26 511 MiB, diff26 282 MiB.
- MemAvailable ≥ 8.4 GiB (min sample 8646 MiB), load ≤ 3.7. Wall time 02:07–02:42 PT.

**Next step.**
1. verify25 walk of LW2up_r1 on [0.8125, 1.3175]. That would lift the W2 window margin at (ρ, ρ) from 2.7e-8 to ~2e-6; W1 (1.35e-7) would then bind, so W1 needs the same treatment.
2. Continue the end-window ascents at (2ρ, 2ρ) and (4ρ, 4ρ) for ~30 more iterations each.
3. Replace Weyl in the twist direction by a gap-based first-order bound, λ_min(b) ≥ λ_min(a) + min_v⟨v, ΔG' v⟩ − ‖ΔG'‖² / gap.
4. Prove the a1 ↔ a2 symmetry.



## Addendum 27 (2026-12-11, 02:45–03:20 PT): the a1 ↔ a2 swap symmetry proved (fundamental domain π²/2), the high-symmetry corners t = (0, 0), (π/2, 0), (π, 0), and lifted W2 certified at (ρ, ρ), S = 2, c = 0.715 [U(1)-false]

Setting is A25/A26: ρ = 0.028166, twist t = (π/2 + a1, π/2 + a2), K-real basis (n+ = 1376, real symmetric 2744). Scripts in computations/p2opp_tail_s4_2026_12_10/a18: chain27a/b/d.sh, sym27.py, swap27.py, probe27.py (new); verify25.py, check26.py, solve25.py, build25.py, texb22.py unchanged. Raw .bin/.npy data in data27/ is not committed.

### 1. The swap symmetry S12 (proved; numerically confirmed to machine precision) [U(1)-false]

**Search (sym27_psi1.100.json, numeric).** 388 candidates S = perm ∘ A^{⊗3} ∘ [conj] (A ∈ {I, inv, c_i, c_j, c_k, inv∘c_x}, perm ∈ S_3 on the three free links, ψ' ∈ {ψ, π−ψ, −ψ, π+ψ}) were tested by ‖S M_(ρ,3ρ)(ψ) S⁻¹v − M_(3ρ,ρ)(ψ')v‖ / ‖M v‖ on random probes, M = U G' U^*. Four candidates hit 6.8e-15 to 7.5e-15; the next best is 2.36e-2, the plain (ρ,3ρ) vs (3ρ,ρ) difference. The four are one operator and its products with K = g1∘conj and with the ψ ↦ π − ψ map. The linear, ψ-preserving representative is:

**S12 = A^{⊗3}, A: f ↦ f∘σ, σ(g) = k g⁻¹ k⁻¹** (inversion composed with conjugation by the quaternion unit k), on every link, with **no link permutation**.

**Theorem S (swap).** For all (t0, t1) and all ψ: S12 G(ψ; t0, t1) S12⁻¹ = G(ψ; t1, t0), [S12, P_V] = 0 and [S12, K] = 0. Hence in the K-real basis S' = U^* S12 U is real orthogonal and G'(ψ; t1, t0) = S' G'(ψ; t0, t1) S'^T. Multipliers transfer as L' ↦ S' L' S'^T with identical λ_min. Status: **proved**, U(1)-false.

Proof.
1. σ is an anti-automorphism of SU(2) (σ(gh) = σ(h)σ(g)) and an involution. It preserves Haar measure and maps each spin-j isotypic block to itself, so f ↦ f∘σ is unitary on L²(SU(2)) and commutes with every spin truncation (s ≤ S and the intermediate cut S'). In the A18 coefficient basis A is a real signed permutation (entries ±1, A² = I).
2. Charge swap. On matrix coefficients, D^{t/2}_{ab}∘σ = ε_{ab} D^{t/2}_{ba} with ε_{ab} = ±1. Inversion gives D_{ab}(g⁻¹) = conj D_{ba}(g) = ±D_{t−b,t−a}(g), and conjugation by k (k ⊥ the U(1) axis) reverses both charges again. So the multiplication operators satisfy A Y^t_{ab} A⁻¹ = ε_{ab} Y^t_{ba}, and also A (Y^t_{ab})^T A⁻¹ = ε_{ab} (Y^t_{ba})^T, because A is real orthogonal.
3. Plaquettes. The twisted plaquette on links (3, 0) is Σ_t c_t Σ_{a,b} ph_{t0,t1}(a, b) Y_{ab} ⊗ Y_{ab}^T, with ph_{t0,t1}(a, b) = e^{i t1(2b − t)} e^{i t0(2a − t)}. Conjugating with A ⊗ A and using ε² = 1 gives Σ ph_{t0,t1}(a, b) Y_{ba} ⊗ Y_{ba}^T. Relabelling a ↔ b turns this into Σ ph_{t0,t1}(b, a) Y_{ab} ⊗ Y_{ab}^T, and ph_{t0,t1}(b, a) = ph_{t1,t0}(a, b). So it becomes the twisted plaquette at (t1, t0). The untwisted plaquettes (ph = 1) are invariant. Every factor of M_ex (pair(), any S') is conjugated termwise, so A^{⊗4} M_ex(t0, t1) A^{⊗4 −1} = M_ex(t1, t0) exactly, independent of the plaquette order.
4. Kernel. The dressing w^{diagK/2} depends only on spins, so it commutes with A^{⊗4}. The kernel at (t1, t0) is therefore unitarily conjugate to the kernel at (t0, t1). The spectra are equal, so λ0, the cut and τ agree, and the mode projectors map to each other. The signed sums (c on the Perron mode, −1 on the rest) are invariant within degenerate eigenspaces.
5. Pinned link. q(ψ) = sin ψ + j cos ψ, and σ(q(ψ)) = sin ψ − (k j k⁻¹) cos ψ = q(ψ). So σ fixes the ψ-line pointwise, and contracting link S0 with φ(q(ψ)) commutes with A on that link. This gives S12 G(ψ; t0, t1) S12⁻¹ = G(ψ; t1, t0) on the three free links.
6. Commutators. [S12, P_V] = 0 because Pi1 (two-link) satisfies (A ⊗ A) Pi1 (A ⊗ A)^T = Pi1. [S12, K] = 0 because inversion commutes with inner automorphisms, c_k c_j = c_i = c_j c_k, and f ↦ f∘σ is real. ∎

**Checks (swap27.json, float).**

| check | value |
|---|---|
| A fit / unitarity / A² = I | 8.7e-15 / 4.4e-15 / 4.4e-15; entries {−1, +1} |
| σ fixes the ψ-line | 0.0 (exact) |
| A Y^t_{ab} A⁻¹ − ε Y^t_{ba} (t ≤ 4), ε ∈ {±1} | 2.6e-15 |
| [A, R1] (⇒ [S, K]); (A⊗A) Pi1 (A⊗A)^T − Pi1; [S, P_V] | 1.5e-15; 3.1e-15; 2.0e-30 |
| S has no (g1 = +1) ↔ (g1 = −1) block; S' orthogonal | 6.1e-16; 9.1e-15 |
| max_k max abs(S' C_k(ρ,3ρ) S'^T − C_k(3ρ,ρ)), k = 0..8 | **7.1e-19** (relative Frobenius ≤ 9.8e-14) |
| unswapped ‖C_k(ρ,3ρ) − C_k(3ρ,ρ)‖_F | up to 1.13e-4 |
| S' diagonal content: Σ diag² / n, trace | 0.034, 216 |

- Uniform in ψ: sup_ψ ‖S' G'_(ρ,3ρ)(ψ) S'^T − G'_(3ρ,ρ)(ψ)‖_op ≤ n · Σ_k max abs ≤ 2744 · 1.92e-18 = 5.3e-15 (rigorous*, float). This is at the Gram/round-off floor and about 10^10 below the 2.7e-5 A26 difference.
- S' is far from diagonal in the A18 basis (3.4% diagonal weight). That is why A26 saw identical spectra but different matrices.

**Fundamental domain (proved, elementary).** In a-coordinates the symmetry group is generated by the 2π-periods, (t0, t1) ~ (t0 + π, t1 + π) (even total degree), the mirror a ↦ −a (Theorem M) and the swap (a1, a2) ↦ (a2, a1) (Theorem S).
- Use s = a1 + a2, d = a1 − a2. The translation lattice {(mπ, nπ): m + n even} becomes (2πZ)², and the point group becomes the two independent reflections s ↦ −s and d ↦ −d. The anti-swap (a1, a2) ↦ (−a2, −a1) is their product.
- So the orbifold is a reflection square: **F = {0 ≤ a1 + a2 ≤ π, 0 ≤ a1 − a2 ≤ π}**, i.e. π ≤ t0 + t1 ≤ 2π and 0 ≤ t0 − t1 ≤ π. Its area is π² / 2 = 4.93 rad² (was π² in A26).
- The four corners are t = (π/2, π/2) (the A18–A26 centre), (0, 0) ≅ (π, π) (untwisted), (π, 0) ≅ (0, π), and (π/2, 3π/2) ≅ (3π/2, π/2).
- **t = (π/2, 0) is not a corner.** It is the centre of F, at (s, d) = (π/2, π/2) after reflection. It is the point farthest from all four corners.
- Covering counts in A26 §4 halve: for example 1.0e6 → 5.0e5 at m = 2.04e-6 (Weyl), and ≈ 3.3e4 effective (numeric heuristic).

### 2. High-symmetry twists t = (0, 0), (π/2, 0), (π, 0) at c = 0.715 [U(1)-false]

**Build.** build25 (c = 0.715) at TA = TB = −π/2 [kc00], TA = 0, TB = −π/2 [kch0] and TA = π/2, TB = −π/2 [kcp0]. K-odd leakage is 7.9e-18 / 8.8e-18 / 1.3e-17 Frobenius (relative 1.3e-15). The Perron eigenvalue λ0 is 5214 / 571 / 11.9 (913 at (ρ, ρ)); mode counts are 144 / 149 / 158 (132 at (ρ, ρ)).

**Transport of the A25 windows (check26_c27_r1.json, check26_c27_r2.json; numeric λ_min).**

| twist | G' alone (every ψ) | W1 @0 | W1 @0.8 | W2 @0.8 | W2 @1.317 | W3 @1.317 | W3 @π/2 | Σ_k‖ΔC_k‖ vs (ρ,ρ) |
|---|---|---|---|---|---|---|---|---|
| (ρ, ρ) (A26) | −3.0e-5 … −3.3e-5 | +1.35e-7 | – | +4.4e-8 | +1.1e-7 | +2.2e-6 | +2.2e-6 | 0 |
| (0, 0) | −1.195e-4 | −9.94e-5 | −8.70e-5 | −8.43e-5 | −1.03e-4 | −1.24e-4 | −1.38e-4 | 2.02e-3 |
| (π/2, 0) | −1.210e-4 | −1.01e-4 | −1.00e-4 | −8.92e-5 | −1.03e-4 | −1.27e-4 | −1.35e-4 | 2.07e-3 |
| (π, 0) | −1.108e-4 | −9.52e-5 | −8.37e-5 | −6.98e-5 | −5.87e-5 | −5.57e-5 | −5.45e-5 | 1.54e-3 |

- The window multipliers fail by 5e-5 to 1.4e-4, which is 25 to 1000 times their margins.
- Unweighted G' is 3.5 to 4 times more negative at the corners than near the centre. The twist differences are about 1e-3 in operator norm, about 40 times the A26 2ρ-scale.
- **The spectrum is ψ-independent at all three twists (numeric observation).** λ_min(G'(ψ)) agrees to ≤ 1e-18 across ψ ∈ {0, 0.8, 1.317, π/2}. At (0, 0) the bottom 8 eigenvalues are ψ-independent (probe27_kc00.json: −1.1947, −1.1286, −1.1271, −0.8340 (×3), −0.7904 (×2) e-4), while the bottom eigenvectors rotate (overlap with ψ = 0 down to 0.26 at π/2).
- All three twists have t1 ≡ 0 (mod π). A conjectural explanation: the ψ-line q(ψ) = j e^{−jψ} is a coset of the j-U(1), and at t1 ≡ 0 the twisted plaquette has a global one-parameter symmetry that moves along it. If that is proved, each such twist needs only one ψ-slice. Open.

**K-real primal ascents at ψ = π/2 from Lend_r1 (solve25_c00_pi2.json, solve25_ch0_pi2.json; numeric searches).**

| twist | start → final worst λ_min | iters | last-3 trend | CPU, RSS |
|---|---|---|---|---|
| (0, 0) | −1.382e-4 → **−8.66e-5** | 25 | +0.6e-7 … +2e-7 per iter (plateau) | 155 s, 539 MiB |
| (π/2, 0) | −1.354e-4 → **−7.06e-5** | 25 | +6e-7 … +8e-7 per iter (slowly rising) | 150 s, 540 MiB |

- **c = 0.715 is not reached at either far twist (numeric, not an infeasibility proof).** Final gaps are 7e-5 to 9e-5, about 7 to 8 times the (4ρ, 4ρ) gap (−1.03e-5) and 35 to 40 times the best certified margins. On this evidence the hardest twists are the far side of F (the untwisted corner and the centre of F), not the A18 centre. The ψ-independence of the spectrum there means the obstruction is a single-slice one.
- **c-monotonicity (proved).** G(ψ; c) = c P_V x0 x0^* P_V − Σ_{k≥1} P_V x_k x_k^* P_V − (τ/n) P_V, so ∂G/∂c = P_V x0 x0^* P_V ⪰ 0 has rank 1. Feasibility is therefore monotone **increasing** in c: if c = 0.715 is infeasible at a twist, so are 0.70 and 0.65, and probing them is pointless. In addition, for any fixed L, raising c moves at most one eigenvalue: λ_min(G(c) + L) ≤ λ_2(G(0.715) + L) for all c (Weyl interlacing). At (0, 0), ψ = π/2 with Lend_r1, λ_2 = −1.343e-4 (probe27_kc00.json). The meaningful landscape probe is **larger** c (A8's 0.9149 margin) with a re-solved L. Not run this session; it is the first item of the next one.
- **Dual.** No dual (infeasibility) certificate was attempted. Separating "no constant multiplier works" from "the ascent is too slow" at the corners needs an ADMM/dual run at a single ψ, which is allowed by the ψ-independence.

### 3. Lifted W2 certified at (ρ, ρ) (verify25_W2up_r1_L1.0.json) [U(1)-false]

Strict verify25 of LW2up_r1 on [0.8125, 1.3175], base Λ = 7.1141e-4: up_complete = True, 99 evaluations, **λ_min ≥ +2.0415e-6**, min radius 2.87e-3; rv = 2.0e-18, δ_K = 3.8e-16, recon = 4.8e-16; CPU 155 s, RSS 741 MiB. Status: **rigorous\* (float)**, U(1)-false.
- The W2 window margin at (π/2 + ρ, π/2 + ρ) rises from 2.70e-8 (A25) to 2.04e-6, a 76× gain. W1 (1.35e-7) is now the binding window of the slice.
- Λ × 1.05 and the twist-ball variant (EXTRA = 5e-7) were not run this session. Margin and radius make both near-certain: the radius at EXTRA = 5e-7 shrinks by about 25%.

### 4. (2ρ, 2ρ) end window, continued (solve25_end_r3.json; numeric)

Fifteen more K-real iterations from Lend_r2 on ψ ∈ {1.317, 1.45, π/2}: worst λ_min −2.734e-6 → **−1.824e-6**. Per ψ: −5.70e-7, +1.31e-6, −1.82e-6. CPU 216 s, RSS 540 MiB. Still rising, at +2.4e-8 to +2.9e-8 per iteration over the last three, with the step size collapsed to ~1e-7. At this rate it would need ≳ 60 more iterations, so **(2ρ, 2ρ) does not cross > 0 this session** (numeric). Lend_r3.bin is in data26/kr2 (not committed). Recommended: re-centre with a fresh ψ grid (add 1.38, 1.52) or warm-start from W2up-style combinations rather than continuing this ascent.

### 5. Counts and open items

| Item | Status | Tag |
|---|---|---|
| Swap S12 = (f ↦ f∘σ)^{⊗3}, σ(g) = k g⁻¹ k⁻¹: S12 G(t0, t1) S12⁻¹ = G(t1, t0), [S12, P_V] = [S12, K] = 0 | **proved**; numeric defect 7.1e-19 abs (sup_ψ op ≤ 5.3e-15) | U(1)-false |
| Fundamental domain of the twist torus: square 0 ≤ a1 ± a2 ≤ π (s, d), area π²/2; corners (π/2,π/2), (0,0), (π,0), (π/2,3π/2); (π/2,0) is the centre | proved (elementary) | U(1)-false |
| Corners (0,0), (π/2,0), (π,0): A25 windows fail by 5e-5 to 1.4e-4; G' 4× more negative than near the centre | numeric | U(1)-false |
| ψ-independent spectrum at t1 ≡ 0 (mod π) | numeric observation; proof open | U(1)-false |
| ψ = π/2 ascents: (0,0) → −8.66e-5 (plateau), (π/2,0) → −7.06e-5 (rising) | numeric, not feasible at c = 0.715 | U(1)-false |
| Feasibility monotone increasing in c (rank-1 PSD ∂G/∂c) | proved | U(1)-false |
| Lifted W2 (LW2up_r1) on [0.8125, 1.3175] at (ρ,ρ), λ_min ≥ 2.04e-6, base Λ | rigorous* (float) | U(1)-false |
| (2ρ,2ρ) end window ascent −2.73e-6 → −1.82e-6 (15 more iters), still negative | numeric | U(1)-false |
| Global c*(t) landscape; corner dual certificates; larger-c probe | open | conjectural |
| S_e = 3 transfer; Δ(B_4^ex) ≤ 6.2274, Δ(B_{p,4}^ex) ≤ 5.5276, P2opp Δ ≤ 6.30 | open | conjectural |

**Resources.** One heavy job at a time, ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1, python −P (venv2).
- Peak RSS: verify25 759 MiB, build25 634 MiB, solve25 553 MiB (r2end 553 MiB), texb22 565 MiB, check26 519 MiB, swap27 449 MiB, probe27 337 MiB, sym27 322 MiB.
- MemAvailable ≥ 10.1 GiB (min sample 10378 MiB), load ≤ 3.2. Wall time 02:45 to 03:20 PT.

**Next step.**
1. At the corner (0,0) or the centre of F (π/2, 0): run a larger-c probe (c = 0.80, 0.9149) and a single-ψ dual/ADMM (allowed by the ψ-independence) to locate c*(t) at the far side of F.
2. Lift W1 at (ρ, ρ), now the binding window (1.35e-7), the same way W2 was lifted. Run W2up at Λ × 1.05 and with EXTRA = 5e-7.
3. Prove the t1 ≡ 0 ψ-independence.
4. Replace Weyl in the twist direction by a first-order gap bound. The twist landscape spans ~1e-4 in λ_min across F, so the cover must be adaptive.

## Addendum 28 (2026-12-11, 03:15–03:42 PT): the c-direction corrected (∂G/∂c is not PSD; the correct rank-1 family), far-twist c-probes at (0, 0), (π/2, 0), (π/2, 3π/2), first dual attempt, and the t1 ≡ 0 (mod π) ψ-transport U(ψ) = (f ↦ f(e^{jψ} g))^{⊗3}, S = 2 [U(1)-false]

Setting is A25–A27 (K-real basis, n = 2744, n+ = 1376, ex model, c0 = 0.715). Scripts in computations/p2opp_tail_s4_2026_12_10/a18: chain28a–e.sh, probe28.py, probe28b.py, sym28.py (new); build25.py, texb22.py, probe27.py unchanged. Raw .bin data in data28/ (and B28_*.bin in data27/k*, data28/kcq) is not committed. chain28b's probe28 calls failed on kern.ex_block's centre-twist assertion; probe28/probe28b now patch ex_block from the texb data (as build25 does), and chain28c/e re-ran them.

### 0. What c the downstream needs (audit lines 739, 796, 928, 1012)

c is the Perron-mode bound h of the certificate. Closing P2opp Δ ≤ 6.30 needs Δ(B_4^ex) ≤ 6.22743, i.e. **h ≤ 0.91491**. So any c ≤ 0.91491 is useful at the centre. Twist transport (A9 §B, proved) has zero radius at c = 0.91491, so twist centres need c ≲ 0.70–0.715. The question at a far twist is therefore whether c*(t) ≤ 0.91491 at all, where c*(t) is the smallest c for which an S = 2 multiplier exists.

### 1. Correction to A27: ∂G/∂c = P_V(x0 x0^*) is not PSD and not rank 1 (numeric, machine-exact structure) [U(1)-false]

A27 §2 wrote ∂G/∂c = P_V x0 x0^* P_V ⪰ 0 (rank 1). P_V is the superoperator Pi1^{⊗3} on operator space, not a sandwich. The true derivative A' = U^* P_V(x0 x0^*) U is **full rank and indefinite** (probe28_*.json, ψ = π/2):

| twist | ‖x0‖² = Tr A' | A' eigenvalues (min … max) | rank (1e-10 rel) |
|---|---|---|---|
| (0, 0) | 0.43665 | −6.087e-4 … +5.870e-3 | 2744 |
| (π/2, 0) | 0.47144 | −5.568e-4 … +5.463e-3 | 2744 |
| (π/2, 3π/2) | 0.53338 | −1.152e-3 … +1.110e-2 | 2744 |

- With L fixed, λ_min(G'(c) + L) **falls** with c. At (0, 0) with the A27 ascent end Lc00_pi2 it goes from −8.656e-5 (0.715) to −1.330e-4 (0.80), −1.992e-4 (0.9149), −8.39e-4 (2.0) and −6.09 (1e4), slope ≈ λ_min(A'). (π/2, 0) and (π/2, 3π/2) behave the same way. So the A27 interlacing remark (λ_min(G(c)+L) ≤ λ_2(G(0.715)+L)) is **withdrawn** as stated.
- Checks: P_V(I) = I (max abs defect 8.9e-16, trace 2744.000) and P_V is self-adjoint for the Frobenius pairing (defect 7.6e-21). K-odd leakage of A' is 3.0e-17.

**Lemma C (monotonicity in c, proved; replaces the A27 argument).** Let B = x0 x0^* and B⊥ = B − P_V(B), so P_V(B⊥) = 0. For any L in V⊥ and any s ≥ 0, L + s B⊥ is again in V⊥, and
G(c0 + s) + (L + s B⊥) = G(c0) + L + s B.
B ⪰ 0 has rank 1, so λ_min is nondecreasing in s. Hence f(c) := sup_{L ∈ V⊥} λ_min(G(c) + L) is **nondecreasing** in c, and it is also concave (a sup of jointly concave functions of an affine argument). The A27 conclusion "infeasible at 0.715 ⇒ infeasible below" stands; only its proof changes. In the K-real basis B is exactly rank 1 (eigenvalues ‖x0‖² and |·| ≤ 3.7e-16; K-odd part 3–4e-16), so x0 is K-invariant up to a phase. Dually, Tr(Y P_V(B)) = x0^* Y x0 ≥ 0 for every PSD Y in V.

### 2. The correct rank-1 c-scan at the far twists (probe28b_*.json; numeric, single ψ = π/2) [U(1)-false]

Primal lower bounds λ_min(G'(c0) + L + (c − c0) B), i.e. the multiplier L + (c − c0) B⊥ at c:

| twist (L) | c = 0.715 | 1.0 | 2.0 | 1e4 | 1e6 | λ_2(G'+L), λ_3 |
|---|---|---|---|---|---|---|
| (0, 0) (Lc00_pi2) | −8.65610e-5 | −8.65610e-5 | −8.65610e-5 | −8.65610e-5 | −8.65610e-5 | −8.6436e-5, −8.5674e-5 |
| (π/2, 0) (Lch0_pi2) | −7.0642e-5 | −7.0392e-5 | −7.0391e-5 | −7.0391e-5 | −7.0391e-5 | −6.8839e-5, −6.8270e-5 |
| (π/2, 3π/2) (Lend_r1) | −1.60536e-4 | −1.60534e-4 | −1.60534e-4 | −1.60534e-4 | −1.60534e-4 | −1.5513e-4, −1.4589e-4 |

- **The obstruction lies in x0^⊥.** At (0, 0) the bottom eigenvector of G' + L has essentially no overlap with x0: λ_min moves by < 1e-14 between c = 0.715 and c = 1e6. At (π/2, 0) raising c gains 2.5e-7 and then saturates. For each of these L, rank-1 interlacing gives λ_min ≤ λ_2(G' + L) < 0 for **every** c (rigorous* float for the stated L). So no amount of c rescues these multipliers.
- **c → ∞ (numeric evidence, not proved).** f(∞) = inf over PSD Y in V with Tr Y = 1 and Y x0 = 0 of Tr(Y G'). At (0, 0) the A27 ascent had reached a plateau with a flat bottom cluster (32 eigenvalues of G' + L within 1.0e-6 of −8.656e-5), and that cluster is orthogonal to x0. This is strong numeric evidence that **c*(0, 0) = ∞ for S = 2, D = 0**: no c works, in particular none ≤ 0.91491. The same holds for (π/2, 0), where the A27 ascent was still rising slowly (+6e-7 per iteration) when stopped. Status: **conjectural** (numeric). It needs a dual witness Y ⪰ 0, Y ∈ V, Y x0 = 0, Tr(Y G') < 0.
- **c* brackets.** No rigorous bracket was obtained. Primal: not feasible for any tested c ∈ [0.715, 1e6] with the available multipliers (numeric). Dual: see §3. The honest bracket is c*(0, 0), c*(π/2, 0) ∈ (?, ∞], with numeric evidence for = ∞. c*(π/2, 3π/2) is open: only the transported centre multiplier was tried, and no ascent was run.

### 3. Dual witnesses: first attempt, no certificate (probe28_*.json) [U(1)-false]

Construction (valid because P_V(I) = I and P_V is self-adjoint): Y_f = P_V(Ȳ) + δ I, with δ = −λ_min(P_V(Ȳ))₊. Then Y_f is PSD, lies in V, and for every L in V⊥ we have λ_min(G'(c) + L) ≤ Tr(Y_f G'(c)) / Tr Y_f = b0 + (c − c0) b1. Ȳ was taken as the softmin-weighted bottom eigenvectors of G' + L_ascent (T ∈ {0, 1e-6, 3e-6, 1e-5}), followed by 6 alternating rounds Y ← P_V(PSD part of Y). The best rows were:

| twist | λ_min(P_V(Ȳ)) (T = 1e-6) | best b0 (after alternation) | Tr G' |
|---|---|---|---|
| (0, 0) | −4.1e-3 (max +0.113) | **+4.22e-5** (δ = 1.5e-4) | +0.1435 |
| (π/2, 0) | −1.8e-2 | **+5.25e-5** (δ = 2.4e-4) | +0.1720 |
| (π/2, 3π/2) | – | **+3.38e-5** | +0.0952 |

- b0 > 0 in every case, so **no infeasibility certificate yet**. Two things defeat this witness. First, P_V of the near-optimal primal subgradient is far from PSD. Second, Tr G' > 0, so the δ I repair always pushes the bound up. Even the PSD point in V that the alternating rounds approach has Tr(Y G') ≈ +4e-5. The residual P_V⊥(Y_f) is 1.5e-16 in Frobenius norm, so the construction itself is exact.
- What is needed is a genuine dual SDP solve (min Tr(Y G') over PSD Y in V with Tr Y = 1, plus Y x0 = 0 for the c = ∞ question), e.g. ADMM on Y with the P_V projection, at a single ψ. By §4 a single ψ suffices at t1 ≡ 0 (mod π).

### 4. The t1 ≡ 0 (mod π) ψ-transport (sym28.json) [U(1)-false]

**Search.** For each twist, sym28 tested all 343 operators U = u1 ⊗ u2 ⊗ u3 on the three free links, with u ∈ {I, L_h^{±1}, R_h^{±1}, C_h^{±1}}, h = e^{jψ}. It used the relative probe defect ‖U G(ψ) U^* v − G(0) v‖ / ‖G(0) v‖ at ψ = 0.8.

| twist | best U | defect | next best | identity (no U) |
|---|---|---|---|---|
| (0, 0) | (f ↦ f(h g))^{⊗3}, and also (f ↦ f(g h))^{⊗3} | 1.0e-14, 1.0e-14 | 0.52 | 0.544 |
| (π/2, 0) | (f ↦ f(h g))^{⊗3} only | 7.2e-15 | 0.52 | 0.523 |
| (ρ, ρ) control (t1 ≢ 0) | none | – | 0.43 (identity is best) | 0.431 |

- **Uniform in ψ (numeric, machine zero).** For U(ψ) = (f ↦ f(e^{jψ} g))^{⊗3} the relative probe defect on 4 random vectors is ≤ 1.35e-14 at (0, 0) and ≤ 8.4e-15 at (π/2, 0) for ψ ∈ {0.3, 0.8, 1.317, π/2, 2.5, 4.0}. In the (ρ, ρ) control the same U fails, with defect 0.17–1.07.
- **Structure (numeric to 1e-15).** u is unitary (4.7e-15) and real in the A18 link basis. The group law U(a)U(b) = U(a + b) holds to 2.3e-15. [Ad u, Pi1] = 2.4e-15 on each link, hence [U, P_V] = 0 and U V⊥ U^* = V⊥. R1 ū R1⁻¹ = u to 1.8e-15, hence [U, K] = 0 and U' = U_K^* U U_K is real orthogonal in the K-real basis.

**Theorem J (ψ-transport at t1 ≡ 0 mod π).** Let t1 ≡ 0 (mod π). Then U(ψ) G(ψ; t0, t1) U(ψ)^* = G(0; t0, t1) for all ψ, with U(ψ) = (f ↦ f(e^{jψ} g))^{⊗3} on the three free links. Status: **proved (argument below) and numerically confirmed to 1e-14**, U(1)-false.
Proof.
1. q(ψ) = sin ψ + j cos ψ = j e^{−jψ} = e^{−jψ} j. So the pinned link runs along a left coset of the j-U(1): q(ψ) = h⁻¹ q(0), with h = e^{jψ}.
2. A gauge transformation by h at the vertex shared by the pinned link and the three free links multiplies all four link variables on that side by h. It maps the pinned value h⁻¹ q(0) back to q(0) and acts on each free link by f ↦ f(h g).
3. Every untwisted plaquette, the spin truncations (Peter–Weyl blocks are translation-invariant), the dressing w^{diagK/2} and the Perron/mode construction are gauge-covariant.
4. The twisted plaquette (3, 0) carries the insertion e^{i t1 X} at that vertex, where X is the twist U(1) generator. For t1 ≡ 0 (mod π) this insertion is ±1, which is central, so it commutes with h. The t0 insertion sits at the other vertex, which the transformation does not touch.
5. Hence the whole kernel, and with it G, is conjugated by U(ψ).
6. P_V commutes with U because each Ad u commutes with Pi1. For t1 ≢ 0 the insertion does not commute with e^{jψ}, which matches the failed control.
7. At (0, 0) the t0 insertion is central too, so the gauge transformation at the second vertex also works (f ↦ f(g h)), which explains the second solution there. ∎
Caveat: steps 2–4 are argued at the level of the model's definition (texb22/build25) and not re-derived line by line in code; the 1e-14 identity at two twists, plus the clean failure of the control, is the check.

**Consequences.**
- At t1 ≡ 0 (mod π) the spectrum of G'(ψ) is ψ-independent. This proves the A27 observation. The optimal value f(c) of the D = 0 problem at any single ψ equals the optimal value for the ψ-dependent family L(ψ) = U'(ψ)^T L U'(ψ), with L ∈ V⊥ for every ψ.
- So one single-ψ primal certificate L at ψ0 certifies **every** ψ through the transported (ψ-dependent) multiplier L(ψ). In general that multiplier is not constant. Its entries are trigonometric polynomials in ψ of degree ≤ 12 (frequency ≤ 2 per spin-1 link, three links, applied on both sides), so this matches a D ≤ 24 family, not D = 0.
- Conversely, one single-ψ dual (infeasibility) witness rules out **all** multiplier families at that twist, whatever their ψ-dependence.

### 5. The fourth corner t = (π/2, 3π/2) (s = π, d = π) (build25_kcq.json, probe27_kcq.json, probe28(b)_cq.json) [U(1)-false]

- **Build (TA = 0, TB = π).** λ0 = 912.40, 134 modes (centre (ρ, ρ): 913, 132). K-odd leakage 4.4e-18 (rel 1.3e-15). Off-grid reconstruction is at the float floor. Peak RSS: texb 587 MiB, build 563 MiB.
- **G' alone is ψ-dependent**, as expected since t1 = 3π/2 ≢ 0 (mod π): λ_min = −3.144e-5 (ψ = 0), −3.230e-5 (0.8), −3.015e-5 (π/2). That is close to the centre's −3.0e-5 … −3.3e-5 and about 4 times less negative than the corners (0, 0) and (π/2, 0) (−1.2e-4).
- The centre multiplier Lend_r1 does not transport. G' + Lend_r1 has λ_min −1.38e-4 / −1.46e-4 / −1.61e-4 at ψ = 0 / 0.8 / π/2, so the ψ = π/2 point needs its own ascent.
- The rank-1 c-scan is flat (§2): −1.60536e-4 → −1.60534e-4 up to c = 1e6. The dual attempt gave b0 = +3.4e-5 (no witness).
- **Verdict.** (π/2, 3π/2) looks like the centre at the level of G' alone, so it is a plausible "easy" corner. No c* bracket yet (numeric; no ascent was run).

### 6. Counts and open items

| Item | Status | Tag |
|---|---|---|
| ∂G/∂c = P_V(x0x0^*) is full rank and indefinite (λ_min −6.1e-4 at (0,0)); the A27 "rank-1 PSD" claim and the interlacing remark are withdrawn | numeric (exact structure) | U(1)-false |
| Lemma C: f(c) is nondecreasing and concave in c, via L ↦ L + (c−c0)(B − P_V B); x0 K-invariant, B rank 1 | proved | U(1)-false |
| P_V(I) = I, P_V self-adjoint (8.9e-16, 7.6e-21) | numeric (structural) | U(1)-false |
| Rank-1 c-scan at (0,0), (π/2,0), (π/2,3π/2): flat to ≤ 2.5e-7 up to c = 1e6; λ_min ≤ λ_2(G'+L) < 0 for all c, for the given L | rigorous* (float) for these L; numeric overall | U(1)-false |
| c*(0,0) = c*(π/2,0) = ∞ for S = 2 (no c ≤ 0.91491 works) | conjectural (numeric evidence) | U(1)-false |
| Dual witness Y_f = P_V(Ȳ) + δI: b0 = +4.2e-5 / +5.3e-5 / +3.4e-5, no certificate | numeric (negative result) | U(1)-false |
| Theorem J: U(ψ) = (f ↦ f(e^{jψ}g))^{⊗3} transports G(ψ) → G(0) at t1 ≡ 0 (mod π); [U,P_V] = [U,K] = 0; defect ≤ 1.35e-14; control fails | proved (gauge argument) + numeric | U(1)-false |
| Fourth corner (π/2,3π/2): λ0 912.4, G' λ_min −3.0…−3.2e-5 (ψ-dependent), centre L fails (−1.6e-4) | numeric | U(1)-false |
| Dual SDP (ADMM on Y ∈ V ⪰ 0, plus Y x0 = 0) at (0,0), ψ = π/2; ascent at (π/2,3π/2) | open | conjectural |
| S_e = 3 transfer; Δ(B_4^ex) ≤ 6.2274, Δ(B_{p,4}^ex) ≤ 5.5276, P2opp Δ ≤ 6.30 | open | conjectural |

**Resources.** One heavy job at a time, ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1, python −P (venv2). Peak RSS: probe28 785 MiB, probe28b 603 MiB, texb22 587 MiB, build25 563 MiB, sym28 412 MiB (a first sym28 full-matrix check hit the 1 GiB cap and was replaced by probe checks). MemAvailable ≥ 10.6 GiB (min sample 10608 MiB), load ≤ 2.5. Wall time 03:15 to 03:42 PT.

**Next step.**
1. Run an ADMM dual on Y at (0, 0), ψ = π/2 (single ψ suffices by Theorem J): min Tr(Y G') over PSD Y in V with Tr Y = 1, with and without Y x0 = 0. A negative value with Y x0 = 0 proves that S = 2 cannot reach any c at the untwisted corner, which would force S_e = 3 (or a twist-adapted P_V) for the far side of F.
2. Run a K-real ascent at (π/2, 3π/2) from L = 0 or from a combination.
3. Use Theorem J to reduce the t1 ≡ 0 edges of F to single-ψ problems.



## Addendum 29 (2026-12-11, 03:38–04:05 PT): first dual SDP (ADMM) at the untwisted corner (0, 0), ψ = π/2, and a primal ascent at the fourth corner (π/2, 3π/2), S = 2, c0 = 0.715 [U(1)-false]

Setting is A25–A28 (K-real basis, n = 2744, ex model, c0 = 0.715). New script: computations/p2opp_tail_s4_2026_12_10/a18/admm29.py (commands in run29.sh). solve25.py is unchanged. Raw .bin data (Y29_*.bin, L0.bin, Lcq_pi2.bin) stays uncommitted in data27/kc00 and data28/kcq. JSON: admm29_c00_M1_rhof0.05.json, admm29_c00b_M1_rhof0.005.json, solve25_cq_pi2.json. The rhof = 0.05 JSON was rebuilt from its run log because the second run wrote to the same file name.

### 1. The ADMM dual at (0, 0), ψ = π/2 (one ψ is enough by Theorem J)

**Problem.** min Tr(Y Gpen) over PSD Y with Tr Y = 1 and P_V(Y) = Y, where Gpen = G'(c0) + M B, B = x0 x0^* (K-real, rank 1, ‖x0‖² = 0.43665) and M = 1.

**Splitting.**
- Y lives in the affine set {P_V Y = Y, Tr Y = 1}. Its projection is exact: Π(X) = P_V(X) + (1 − Tr P_V X)/n · I.
- Z lives in the PSD cone (eigh, negative eigenvalues clipped).
- Scaled-form ADMM: Y ← Π(Z − U − Gpen/ρ), Z ← Π_PSD(Y + U), U ← U + Y − Z, with residual balancing every 6 iterations.

**Warm start** from the A27 primal ascent multiplier Lc00_pi2 (complementary slackness):
- Z0 = softmin(T = 1e-6) over the bottom 64 eigenvectors of Gpen + L, where λ_min(Gpen + L) = −8.6561e-5 (the same value as at M = 0, as expected from A28 §2).
- ρ U0 = −(Gpen + L − λ_min I).

**Certificate (the A28 §3 construction applied to the ADMM iterate Y, which lies in V by construction).** Set δ = max(0, −λ_min(Y))(1 + 1e-9) + 1e-12 and Yf = (Y + δI)/Tr. Then for every L in V⊥ and every c ≥ c0:
λ_min(G'(c) + L) ≤ b0 + (c − c0) bB, with b0 = Tr(Yf G'(c0)) and bB = x0^* Yf x0 ≥ 0 (Lemma C).

Cost: one P_V in the K-real basis (≈ 6 s) plus one eigh (≈ 3 s) per iteration, single thread.

| run | ρ0 (final) | iterations | wall | best b0 | bB | λ_min(Y) before repair | Tr(Y G') before repair | primal residual ‖Y − Z‖_F |
|---|---|---|---|---|---|---|---|---|
| rhof = 0.05 | 0.1022 (0.1022) | 55 | 531 s | **+1.7896e-5** | 4.206e-5 | −7.40e-5 | +1.34e-5 (objZ) | 7.1e-4 |
| rhof = 0.005 | 0.0102 (0.0204) | 37 | 407 s | +3.2558e-5 | 8.516e-5 | −2.39e-4 | +1.96e-5 | 7.0e-3 |

Final re-check of the best witness (rhof = 0.05), rigorous* (float): Yf is exactly symmetric, λ_min(Yf) = +8.9e-13 ≥ 0, Tr Yf = 1.0, ‖Yf − P_V Yf‖_F = 7.7e-17.

- **No infeasibility certificate.** b0 > 0 in both runs, so there is **no rigorous lower bound on c*(0, 0)**. In particular c*(0, 0) > 0.91491 is **not** established. Goal 2, the same dual at (π/2, 0), was gated on success here and was **not run**.
- **What is rigorous* (float), U(1)-false.** For every L in V⊥ at (0, 0), ψ = π/2:
  - λ_min(G'(0.715) + L) ≤ +1.790e-5;
  - more generally λ_min(G'(c) + L) ≤ 1.790e-5 + 4.21e-5 (c − 0.715) for c ≥ 0.715.
  Together with the A27/A28 primal value (rigorous* for that L) this gives the bracket
  **−8.656e-5 ≤ f(0.715) ≤ +1.790e-5** at (0, 0), ψ = π/2.
- **Convergence (numeric).** In the rhof = 0.05 run the dual objective falls steadily but slowly: objZ goes 2.92e-5 (it 1) → 2.16e-5 (25) → 1.59e-5 (43) → 1.34e-5 (55), and the certified b0 goes 4.84e-5 (it 4) → 2.63e-5 (24) → 1.79e-5 (55). It is still dropping by about 2e-7 per iteration, and the primal residual is 7e-4. Smaller ρ converges worse: rhof = 0.005 reached b0 = 3.26e-5 at it 37 with λ_min(Y) about 3× more negative. The δI repair costs δ·Tr G' / (1 + nδ) ≈ 7.4e-5 × 0.1435 / 1.20 ≈ 8.8e-6 of the 1.79e-5, so even the unrepaired Tr(Y G') is still +1.3e-5 to +1.6e-5. The bound is limited by dual suboptimality, not only by the repair.
- **Effect on the A28 conjecture.** c*(0, 0) = ∞ (A28 §2) stays **conjectural**. The duality gap is still about 1.0e-4 wide. This run cannot tell whether the A27 ascent plateau at −8.66e-5 is the true optimum (a dual Y with Tr(Y G') < 0 would then exist) or a stall of the smoothed ascent (then f(0.715) could be ≥ 0 and (0, 0) feasible). Settling this needs a much longer dual solve, for example a few hundred ADMM iterations warm-started from Y29_c00_M1.bin with U saved, or a dual restricted to a low-rank face. That is out of the A29 time budget.
- **Value of M = 1.** In the best witness, b0 is ≈ 0.43 bB, so a negative b0 of the same size would give c* ≥ c0 + 2.3. Within this budget the penalty did not change the sign question.

### 2. Primal ascent at the fourth corner t = (π/2, 3π/2), ψ = π/2 (solve25_cq_pi2.json; numeric) [U(1)-false]

The ascent started from L = 0, since λ_min(G') = −3.015e-5 is 5× closer than the transported centre multiplier Lend_r1 at −1.61e-4 (A28 §5). It ran 25 K-real iterations, single ψ = π/2, c = 0.715.

| it | 1 | 5 | 10 | 15 | 20 | 25 |
|---|---|---|---|---|---|---|
| λ_min(G' + L) | −2.791e-5 | −1.780e-5 | −1.669e-5 | −1.616e-5 | −1.578e-5 | **−1.5707e-5** |

- The step size η decayed to 1.3e-7 and the gain over the last 5 iterations is 7e-8. This is a plateau at about −1.57e-5, still negative, so this corner is **not shown feasible** at c = 0.715.
- It is about 5.5× closer to 0 than the (0, 0) plateau (−8.66e-5) and about 4.5× closer than (π/2, 0) (−7.06e-5). (π/2, 3π/2) therefore stays the "easy" corner, but the D = 0 single-ψ ascent stalls there as well. (The centre (ρ, ρ) is certified only with the A22/A25 windows, and those use a different, ψ-window multiplier.)
- t1 = 3π/2 ≢ 0 (mod π), so Theorem J does not apply. A feasible single-ψ L would still need ψ-windows here.

### 3. Counts and open items

| Item | Status | Tag |
|---|---|---|
| ADMM dual at (0, 0), ψ = π/2, M = 1: best witness b0 = +1.790e-5, bB = 4.206e-5; f(0.715) ≤ +1.790e-5 for all L ∈ V⊥ | rigorous* (float) (upper bound only) | U(1)-false |
| Bracket −8.656e-5 ≤ f(0.715) ≤ +1.790e-5 at (0, 0) | rigorous* (float) | U(1)-false |
| Rigorous lower bound on c*(0, 0) (e.g. > 0.91491) | **not obtained** (b0 > 0) | conjectural |
| c*(0, 0) = c*(π/2, 0) = ∞ for S = 2 | conjectural (A28 numeric evidence; dual still inconclusive) | U(1)-false |
| ADMM dual at (π/2, 0) | not run (gated on (0, 0) success) | open |
| (π/2, 3π/2) ascent from L = 0: −3.015e-5 → −1.5707e-5 (25 it, plateau) | numeric | U(1)-false |
| S_e = 3 transfer; Δ(B_4^ex) ≤ 6.2274, Δ(B_{p,4}^ex) ≤ 5.5276, P2opp Δ ≤ 6.30 | open | conjectural |

**Resources.** One heavy job at a time, ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1, python −P (venv2). Peak RSS: admm29 669 MiB (both runs), solve25 553 MiB. MemAvailable ≥ 11.2 GiB in every sample, load ≤ 2.1. Wall time 03:38 to 04:05 PT.

**Next step.**
1. Run a long warm-started dual at (0, 0): save U and resume from Y29_c00_M1.bin, run several hundred iterations, and possibly add an accelerated or low-rank-face variant. Stop when b0 changes sign or the primal and dual values meet.
2. Run a matching longer primal ascent with smaller T, to tell a stall from the true optimum.
3. At (π/2, 3π/2), try a ψ-window/D = 2 multiplier, or a larger primal step budget.


## Addendum 30 (2026-12-11, 04:03–04:30 PT): a primal-dual ADMM with M = 0 brackets f(0.715) to about 1e-5 at (0, 0) and at (π/2, 3π/2); the A27–A29 ascent plateaus were not optima, S = 2, c0 = 0.715 [U(1)-false]

Setting is A25–A29 (K-real basis, n = 2744, ex model, c0 = 0.715, ψ = π/2). New scripts: computations/p2opp_tail_s4_2026_12_10/a18/admm30.py and sanity30.py (commands in run30.sh). JSON: admm30_c00_M0.json, admm30_cq_M0.json, sanity30.json. Raw witnesses (Y30_*.bin, L30_*.bin) stay uncommitted in data27/kc00 and data28/kcq.

### 1. What changed from A29

- **M = 0.** A29 used Gpen = G' + 1.0·B with ‖B‖_op = 0.437, while ‖G'‖_F = 5.88e-3 at (0, 0) and 2.95e-3 at (π/2, 3π/2). The penalty swamped the objective and forced ρ = 0.102. A30 drops it (M = 0).
- **Over-relaxation.** α = 1.7: Y ← Π_aff(Z − U − G'/ρ), Ŷ = αY + (1 − α)Z, Z ← Π_PSD(Ŷ + U), U ← U + Ŷ − Z.
- **Starting ρ and balancing.** ρ0 = 0.3‖G'‖_F = 1.76e-3 at (0, 0), and ρ0 = 2.8e-2 at (π/2, 3π/2), set by hand from the (0, 0) trajectory. Boyd residual balancing (μ = 10, τ = 2) runs every 5 iterations, with U rescaled so that ρU is unchanged.
- **Primal certificate from the same run.** After every Z-step, U = W − Π_PSD(W) ⪯ 0. The multiplier L_k = −(I − P_V)(G' + ρU_k) lies in V⊥ by construction, and G' + L_k = P_V(G' + ρU_k) − ρU_k. For every feasible Y (Y ⪰ 0, Tr Y = 1, Y ∈ V) and every L ∈ V⊥, Tr(YL) = 0. Weak duality therefore gives
  **λ_min(G' + L_k) ≤ f(0.715) ≤ Tr(Y_f G') = b0**, with Y_f = (Y + δI)/Tr as in A29 (**proved**; the evaluation is rigorous* (float)).
- **Sign-convention check (sanity30.json, numeric, toy).** On a toy problem (n = 12, dim V = 21, I ∈ V, ‖G‖ ~ 1e-3):
  - weak duality holds at iterations 1, 10, 100 and 3000;
  - ‖P_V L_k‖ ≤ 4e-18 and λ_max(U) ≤ 4e-15 (that is, U ⪯ 0);
  - the duality gap falls 1.55e-3 → 1.7e-9, so the sign of L_k is the correct one.

### 2. Untwisted corner t = (0, 0), ψ = π/2 (admm30_c00_M0.json) [U(1)-false]

Warm start: U0 from Lc00_pi2 (λ_min(G' + L) = −8.656e-5), Z0 from Y29_c00_M1. The run did 62 iterations in 650 s.

| it | 1 | 10 | 20 | 30 | 40 | 50 | 60 |
|---|---|---|---|---|---|---|---|
| primal λ_min(G' + L_k) | −8.72e-5 | −7.22e-5 | −3.02e-5 | **−5.07e-6** | −5.27e-6 | −7.21e-6 | −6.16e-6 |
| dual b0 = Tr(Y_f G') | +2.82e-5 | +5.12e-5 | +4.25e-5 | +2.20e-5 | +1.39e-5 | +1.13e-5 | **+8.73e-6** |
| b_B = x0* Y_f x0 | 6.9e-5 | 1.5e-4 | 1.2e-4 | 5.1e-5 | 2.9e-5 | 2.3e-5 | 1.59e-5 |
| ρ | 1.8e-3 | 3.5e-3 | 1.4e-2 | 5.6e-2 | 0.113 | 0.113 | 0.113 |

The best witnesses were re-checked from disk (rigorous* (float)):
- **Primal (it 30):** L_k with ‖P_V(L_k)‖_F = 1.24e-18 and exact symmetry; full eigvalsh gives λ_min(G' + L_k) = **−5.0724e-6**.
- **Dual (it 60):** Y_f with ‖(I − P_V)Y_f‖_F = 4.9e-17, λ_min(Y_f) = +9.7e-13, Tr Y_f = 1; this gives b0 = **+8.7313e-6**.

**Bracket (rigorous* (float), U(1)-false):** **−5.072e-6 ≤ f(0.715) ≤ +8.731e-6** at (0, 0).

- This is 7.5× narrower than A29's [−8.656e-5, +1.790e-5].
- By Theorem J (A28), U(ψ) maps both witnesses to every ψ. The same bracket therefore holds for all ψ along t1 ≡ 0 (mod π).
- The sign of f(0.715) is **not yet determined**.
- **Correction to A27–A29:** the ascent plateau at −8.66e-5 was not the optimum. The true value is within 5.1e-6 of 0 from below. The A28 conjecture "c*(0, 0) = ∞, with (0, 0) clearly infeasible" is withdrawn. (0, 0) is now near-critical at c = 0.715.
- No rigorous* lower bound on c* was obtained, because b0 > 0. The M > 0 second pass was not run, since it was gated on b0 < 0.

### 3. Fourth corner t = (π/2, 3π/2), ψ = π/2 (admm30_cq_M0.json) [U(1)-false]

Warm start: U0 from Lcq_pi2 (λ_min = −1.5707e-5, the A29 plateau), Z0 from the soft-min of the bottom eigenvectors. The run did 50 iterations in 522 s.

| it | 1 | 10 | 20 | 30 | 40 | 50 |
|---|---|---|---|---|---|---|
| primal λ_min(G' + L_k) | −3.04e-5 | −4.15e-6 | −4.96e-6 | −4.14e-6 | −3.31e-6 | **−2.651e-6** |
| dual b0 | +3.05e-5 | +1.79e-5 | +1.05e-5 | +8.41e-6 | +9.11e-6 | **+6.458e-6** |

The final re-checks are rigorous* (float):
- **Primal:** ‖P_V(L_k)‖_F = 5.1e-19 and λ_min(G' + L_k) = **−2.6515e-6**.
- **Dual:** ‖(I − P_V)Y_f‖_F = 7.1e-17, λ_min(Y_f) = +9.8e-13, b0 = **+6.4580e-6** (b_B = 1.36e-5).

**Bracket (rigorous* (float), U(1)-false):** **−2.651e-6 ≤ f(0.715) ≤ +6.458e-6** at (π/2, 3π/2).

- Both ends were still moving when the run stopped, so the sign is not yet determined.
- The A29 plateau (−1.571e-5) is beaten by 5.9×.
- t1 = 3π/2 ≢ 0 (mod π), so this bracket is for the single ψ = π/2 only.

### 4. Counts and open items

| Item | Status | Tag |
|---|---|---|
| Weak-duality pair from one ADMM run, L_k = −(I − P_V)(G' + ρU_k) | proved (sign checked on a toy, sanity30) | U(1)-false |
| (0, 0): −5.072e-6 ≤ f(0.715) ≤ +8.731e-6, all ψ via Theorem J | rigorous* (float) | U(1)-false |
| (π/2, 3π/2), ψ = π/2: −2.651e-6 ≤ f(0.715) ≤ +6.458e-6 | rigorous* (float) | U(1)-false |
| A28 conjecture c*(0, 0) = ∞ / (0, 0) clearly infeasible | **withdrawn** (the plateau was not the optimum) | — |
| Sign of f(0.715) at (0, 0) and at (π/2, 3π/2); rigorous* c* bound or feasibility certificate | open (neither stop test fired) | conjectural |
| (π/2, 0) ADMM; S_e = 3 transfer; Δ(B_4^ex) ≤ 6.2274, Δ(B_{p,4}^ex) ≤ 5.5276, P2opp Δ ≤ 6.30 | open | conjectural |

**Resources.**
- One heavy job at a time, with ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1 and python −P (venv2).
- Peak RSS was 711 MiB in-process (VmRSS sampled 728 MiB) for each run. This is slightly above the 700 MiB target and below the 1 GiB cap.
- MemAvailable was ≥ 10.17 GiB in every sample, and load was ≤ 2.7.
- Each iteration took about 10 s (one full eigh plus two P_V passes).

**Next step.**
1. Resume both runs from the saved (Z, U) state, about 150–300 more iterations, until a stop test fires (b0 < −1e-6 or λ_min > +1e-6).
2. At iteration 30–60 the (0, 0) primal oscillated, which suggests ρ = 0.113 was too large. Cap ρ, or take the primal certificate from a ρ-averaged U.
3. Run the same ADMM at (π/2, 0).



## Addendum 31 (2026-12-11): warm-started, ρ-capped primal-dual ADMM — **(0, 0) is feasible at S = 2, c = 0.715 for every ψ** (rigorous* (float)); (π/2, 3π/2) bracket narrowed to [−4.281e-7, +5.294e-6] [U(1)-false]

Setting as in A30 (K-real basis, n = 2744, ex model, c0 = 0.715, M = 0, α = 1.7). New script: computations/p2opp_tail_s4_2026_12_10/a18/admm31.py (commands in run31.sh). JSON: admm31_cq_M0.json, admm31_c00_M0.json. Raw witnesses Y31_*.bin, L31_*.bin and checkpoints Z31_*.bin, U31_*.bin (+ ck31_*.json) stay uncommitted in data27/kc00 and data28/kcq.

### 1. What changed relative to admm30.py
- **Full warm start** from the A30 witnesses: Z0 = Π_psd(Y30)/Tr, U0 = −(G' + L30 − λ0 I)/ρ with λ0 = λ_min(G' + L30). This keeps the A30 convention U = W − Π_psd(W) ≤ 0 (the −λ0 I shift makes −ρU0 ⪰ 0). Sign check: the it = 0 primal multiplier L_0 = −(I − P_V)(G' + ρU0) reproduces L30 exactly. λ_min(G' + L_0) agreed with the warm λ_min to 8e-19 at (0, 0) and to 9e-20 at (π/2, 3π/2).
- **ρ clamped to [5e-4, 0.04]** after each Boyd balancing step, with U rescaled so ρU is unchanged. Both runs sat at the 0.04 cap from it 10 on. In A30, (0, 0) drifted to 0.113.
- **(Z, U, ρ) checkpoints** are written at every check and at exit (Z31_/U31_<TAG>.bin, ck31_<TAG>.json). RESUME=1 restarts from them.
- **Early stop** (checked every 5 iterations) on primal_lmin > +1e-6 or dual_b0 < −1e-6. Neither fired in the budget, but see §3.

### 2. Fourth corner t = (π/2, 3π/2), ψ = π/2 (admm31_cq_M0.json) [U(1)-false]
52 iterations in 611 s (ρ0 = 0.028).

| it | 0 | 1 | 10 | 20 | 30 | 40 | 50 |
|---|---|---|---|---|---|---|---|
| primal λ_min(G' + L_k) | −2.651e-6 | −1.47e-6 | −1.36e-6 | −1.54e-6 | −1.17e-6 | −6.94e-7 | **−4.281e-7** |
| dual b0 | — | +6.38e-6 | +9.46e-6 | +6.64e-6 | +5.97e-6 | +5.49e-6 | **+5.294e-6** |

Re-checked from disk (rigorous* (float)):
- **Primal (it 50):** ‖P_V(L)‖_F = 4.6e-19, exactly symmetric; full eigvalsh gives λ_min(G' + L) = −4.2811e-7.
- **Dual (it 50):** ‖(I − P_V)Y_f‖_F = 9.7e-17, λ_min(Y_f) = +9.9e-13, Tr Y_f = 1, b0 = +5.2941e-6 (b_B = 1.04e-5).

**Bracket (rigorous* (float), U(1)-false):** **−4.281e-7 ≤ f(0.715) ≤ +5.294e-6** at (π/2, 3π/2), for ψ = π/2 only. This is 1.6× narrower than A30's [−2.651e-6, +6.458e-6]. The primal end improved monotonically from it 15 on, by about 1.3e-7 per 5 iterations. The sign is **not yet determined**, but the trend points to f > 0 (conjectural).

### 3. Untwisted corner t = (0, 0), ψ = π/2 (admm31_c00_M0.json) [U(1)-false]
50 iterations in 655 s (ρ0 = 0.028).

| it | 0 | 1 | **5** | 10 | 20 | 30 | 35 | 50 |
|---|---|---|---|---|---|---|---|---|
| primal λ_min(G' + L_k) | −5.072e-6 | −1.85e-6 | **+1.204e-7** | −1.21e-6 | −2.02e-6 | −2.09e-6 | −2.00e-6 | (best kept: it 5) |
| dual b0 | — | +8.77e-6 | +2.09e-5 | +1.41e-5 | +9.85e-6 | +9.35e-6 | +8.74e-6 | **+8.084e-6** |

At it 5 (ρ = 0.028, just before the first ρ increase) the primal multiplier was already **positive**. This is below the +1e-6 early-stop threshold, so the run went on, and later iterates (ρ = 0.04) dropped back to about −2e-6. The best primal witness L31_c00_M0.bin (it 5) was re-checked from disk with full eigvalsh:
- ‖P_V(L)‖_F = **1.22e-18** (< 1e-15), max |L − Lᵀ| = 0. So L ∈ V⊥ to roundoff.
- **λ_min(G' + L) = +1.2035e-7 > 0.** The estimated float eigenvalue error is about n·u·‖G' + L‖ ≲ 1e-11, and the P_V leak contributes ≤ 1.2e-18. So the margin is about 10⁴× the roundoff.
- Dual (it 50): ‖(I − P_V)Y_f‖_F = 7.3e-17, λ_min(Y_f) = +9.6e-13, b0 = +8.0841e-6 (b_B = 1.61e-5).

**Bracket (rigorous* (float), U(1)-false):** **+1.204e-7 ≤ f(0.715) ≤ +8.084e-6** at (0, 0).

**Verdict:** f(0.715) > 0 at (0, 0). So **S = 2, c = 0.715 is feasible at t = (0, 0)** (rigorous* (float); an arb/interval re-check of λ_min(G' + L) and of L ∈ V⊥ is needed to upgrade it to rigorous (arb)). By Theorem J (A28), U(ψ) transports L ↦ U(ψ) L U(ψ)* within V⊥ and G'(π/2) ↦ G'(ψ) along t1 ≡ 0 (mod π). The same certificate therefore gives feasibility at (0, 0) **for every ψ ∈ [0, π/2]**. This settles the A30 open item "sign of f(0.715) at (0, 0)" in favour of feasibility, consistent with the withdrawal of the c*(0, 0) = ∞ / "clearly infeasible" conjecture. No c* lower bound applies, since b0 > 0.

Observation: the positive primal appeared at small ρ (0.028) and was lost once ρ rose to the 0.04 cap. That suggests a lower cap (e.g. 0.02–0.03) for (π/2, 3π/2) and (π/2, 0) (numeric).

### 4. Counts and open items

| Item | Status | Tag |
|---|---|---|
| admm31 warm start reproduces L30 (λ_min agreement ≤ 1e-18) | checked | numeric |
| (0, 0): +1.204e-7 ≤ f(0.715) ≤ +8.084e-6 ⇒ S = 2, c = 0.715 feasible at (0, 0), all ψ (Thm J) | **rigorous* (float)** | U(1)-false |
| (π/2, 3π/2), ψ = π/2: −4.281e-7 ≤ f(0.715) ≤ +5.294e-6 | rigorous* (float) | U(1)-false |
| Sign at (π/2, 3π/2) (trend says > 0) | open | conjectural |
| (π/2, 0) ADMM (gated on time; not run, since the budget was spent on the two runs above) | open | — |
| arb upgrade of the (0, 0) certificate; S_e = 3 transfer; Δ(B_4^ex) ≤ 6.2274, Δ(B_{p,4}^ex) ≤ 5.5276, P2opp Δ ≤ 6.30 | open | conjectural |

**Resources.**
- One heavy job at a time, with ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1 and python −P (venv2).
- Peak RSS was 711 MiB in-process (VmRSS sampled 728 MiB) for each run.
- MemAvailable was ≥ 10.2 GiB in every sample, and load was ≤ 2.5.
- Total compute was 21 min wall.

**Next step.**
1. Resume (π/2, 3π/2) from ck31_cq with RHOMAX ≈ 0.028. About 20–60 more iterations should push the primal past 0.
2. Run admm31 at (π/2, 0) (ψ-independent by Thm J).
3. Do an arb interval re-check of the (0, 0) L31 certificate (λ_min(G' + L) > 0 and the P_V leak bound).

## Addendum 32 (2026-12-11): ρ ≤ 0.025 resume — **(π/2, 3π/2) is feasible at S = 2, c = 0.715 for ψ = π/2** (rigorous* (float)); (π/2, 0) bracket [−1.147e-6, +1.590e-5] (all ψ by Thm J), sign open; (π, 0) not run [U(1)-false]

Setting as in A30/A31 (K-real basis, n = 2744, ex model, c0 = 0.715, M = 0, α = 1.7, EVERY = 5). New script: computations/p2opp_tail_s4_2026_12_10/a18/admm32.py (commands in run32.sh). It is admm31.py verbatim except for three changes: (i) RESUME_V selects the checkpoint generation to resume from (here 31); (ii) on resume, ρ is clamped to [RHOMIN, RHOMAX] immediately, with U rescaled so ρU (hence the multiplier) is unchanged — admm31 only clamped at the next it ≡ 0 (mod 5); (iii) outputs and checkpoints are renamed *32*. JSON: admm32_cq_M0.json, admm32_ch0_M0.json, ck32_cq.json, ck32_ch0.json. Raw witnesses Y32_*.bin, L32_*.bin and checkpoints Z32_*.bin, U32_*.bin stay uncommitted in data28/kcq and data27/kch0.

### 1. Fourth corner t = (π/2, 3π/2), ψ = π/2 (admm32_cq_M0.json) [U(1)-false]
Resumed from ck31_cq (it 52, ρ = 0.04), clamped to ρ = 0.025 (RHOMAX = 0.025), budget 470 s: 36 iterations (it 52 → 88), 494 s wall. The resumed it-52 iterate gives primal λ_min = −3.697e-7 (A31's best saved witness, it 50, was −4.281e-7).

| it | 55 | 60 | 65 | 70 | 75 | 80 | **85** |
|---|---|---|---|---|---|---|---|
| primal λ_min(G' + L_k) | −2.551e-7 | −5.586e-8 | +1.442e-7 | +2.678e-7 | +3.768e-7 | +5.028e-7 | **+6.087e-7** |
| dual b0 | +5.485e-6 | +5.835e-6 | +6.190e-6 | +5.488e-6 | +5.620e-6 | +5.660e-6 | **+4.966e-6** |

The primal crossed zero between it 60 and it 65 and then rose monotonically by about 1.1e-7 per 5 iterations. It stayed below the +1e-6 early-stop threshold, so the run ended on its time budget.

Re-checked from disk (rigorous* (float)):
- **Primal (L32_cq_M0.bin, it 85):** ‖P_V(L)‖_F = **4.52e-19** (< 1e-15), max |L − Lᵀ| = 0. Full eigvalsh gives **λ_min(G' + L) = +6.0872e-7 > 0**. The float eigenvalue error is about n·u·‖G' + L‖ ≲ 1e-11, so the margin is about 5·10⁴× the roundoff.
- **Dual (Y32_cq_M0.bin, it 85):** ‖(I − P_V)Y_f‖_F = 1.19e-16, λ_min(Y_f) = +9.9e-13, Tr Y_f = 1, b0 = +4.9665e-6 (b_B = 9.94e-6).

**Bracket (rigorous* (float), U(1)-false):** **+6.087e-7 ≤ f(0.715) ≤ +4.966e-6** at (π/2, 3π/2), ψ = π/2.

**Verdict:** f(0.715) > 0, so **S = 2, c = 0.715 is feasible at t = (π/2, 3π/2), ψ = π/2** (rigorous* (float); an arb upgrade is still needed for rigorous (arb)). Theorem J does **not** apply here (t1 = 3π/2 ≢ 0 mod π), so this certificate covers ψ = π/2 only. This settles the A31 open item "sign at (π/2, 3π/2)" at ψ = π/2, as the A31 trend predicted. The lower ρ cap (0.025 vs 0.04) was decisive, consistent with the A31 (0, 0) observation.

### 2. Square centre t = (π/2, 0), ψ = π/2 (admm32_ch0_M0.json) [U(1)-false]
Fresh run (no A31 checkpoint existed). Warm start from the A27 ascent multiplier data27/kch0/Lch0_pi2.bin (λ_min(G' + L) = −7.0642e-5, the A27 plateau), with Z0 the Boltzmann-weighted bottom-64 eigenprojector, ρ0 = 0.02 and RHOMAX = 0.028. Budget 660 s: 54 iterations in 676 s wall (ρ at the 0.028 cap from it 10 on).

| it | 0 | 1 | 5 | 10 | 15 | 20 | 25 | **30** | 35 | 40 | 45 | **50** |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| primal λ_min | −7.064e-5 | −2.386e-4 | −5.823e-5 | −2.862e-5 | −1.053e-5 | −3.533e-6 | −1.252e-6 | **−1.147e-6** | −1.811e-6 | −2.306e-6 | −2.335e-6 | −2.004e-6 |
| dual b0 | — | +6.218e-5 | +6.208e-5 | +5.634e-5 | +4.448e-5 | +3.221e-5 | +2.910e-5 | +2.403e-5 | +2.103e-5 | +3.953e-5 | +2.036e-5 | **+1.590e-5** |

Re-checked from disk (rigorous* (float)):
- **Primal (it 30):** ‖P_V(L)‖_F = 1.34e-18, exactly symmetric; full eigvalsh gives λ_min(G' + L) = −1.1474e-6.
- **Dual (it 50):** ‖(I − P_V)Y_f‖_F = 1.19e-16, λ_min(Y_f) = +9.4e-13, Tr Y_f = 1, b0 = +1.5896e-5 (b_B = 3.04e-5).

**Bracket (rigorous* (float), U(1)-false):** **−1.147e-6 ≤ f(0.715) ≤ +1.590e-5** at (π/2, 0). By Theorem J (t1 = 0), this holds **for every ψ**. The primal end is 62× better than the A27 plateau (−7.064e-5), so the A27 "clearly negative" reading was a first-order artefact here too. After it 30, though, the primal wobbled back to about −2e-6 at the 0.028 cap, the same pattern (0, 0) showed in A31 at 0.04. The **sign is open**. The trend toward the (0, 0) and (π/2, 3π/2) behaviour suggests f > 0 (conjectural).

### 3. Corner t = (π, 0) [not run]
data27/kcp0 holds the K-real C0..C8/S* build (A27) but no B28_cp0.bin (needed by admm31/32 for b_B) and no warm multiplier. The build plus a ≥ 10 min ADMM would not fit the A32 time budget, so this was **not run**.

### 4. Counts and open items

| Item | Status | Tag |
|---|---|---|
| (π/2, 3π/2), ψ = π/2: +6.087e-7 ≤ f(0.715) ≤ +4.966e-6 ⇒ S = 2, c = 0.715 feasible there | **rigorous* (float)** | U(1)-false |
| (0, 0): feasible for all ψ (A31, unchanged) | rigorous* (float) | U(1)-false |
| (π/2, 0), all ψ (Thm J): −1.147e-6 ≤ f(0.715) ≤ +1.590e-5 | rigorous* (float) | U(1)-false |
| Sign at (π/2, 0) (trend says > 0) | open | conjectural |
| (π/2, 3π/2) at ψ ≠ π/2 (Thm J does not apply) | open | — |
| (π, 0) ADMM (needs B28_cp0 + warm L) | open | — |
| arb upgrade of the (0, 0) and (π/2, 3π/2) certificates; S_e = 3 transfer; Δ(B_4^ex) ≤ 6.2274, Δ(B_{p,4}^ex) ≤ 5.5276, P2opp Δ ≤ 6.30 | open | conjectural |

**Resources.**
- One heavy job at a time, with ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1 and python −P (venv2).
- Peak RSS was 711.4 MiB (cq) and 711.5 MiB (ch0) in-process. The sampled VmRSS peaks were 654 MiB and 711.5 MiB.
- MemAvailable was ≥ 10.46 GiB in every sample, and load was ≤ 2.9.
- Total compute was 20 min wall.

**Next step.**
1. Resume (π/2, 0) from ck32_ch0 with RHOMAX ≈ 0.015–0.02 (the (π/2, 3π/2) recipe).
2. Build B28_cp0 and run (π, 0).
3. Run (π/2, 3π/2) at a second ψ (e.g. ψ = 0).
4. Do an arb interval re-check of the L31_c00 and L32_cq certificates.


## Addendum 33 (2026-12-11): (π/2, 0) and (π, 0) closed: S = 2, c = 0.715 feasible at both, for all ψ (Theorem J) [U(1)-false]

Code: computations/p2opp_tail_s4_2026_12_10/a18/admm33.py (= admm32 + RESUME_V default 32 and *33* output names, optional B: if B28_<TAG>.bin is absent and M = 0 the solver runs without B and b_B is reported as None, and Lwarm = 'zero' for a cold start from L = 0). The iteration, certificates and from-disk re-checks are A32 verbatim. Commands are in run33.sh, results in admm33_ch0_M0.json / admm33_cp0_M0.json, and checkpoints in ck33_*.json (the binaries are not committed). Setting: S = 2, c0 = 0.715, M = 0, α = 1.7, K-real basis, n = 2744, run at ψ = π/2.

### 1. Square centre t = (π/2, 0) (admm33_ch0_M0.json) [U(1)-false]
Resumed from ck32_ch0 (it 54, ρ = 0.028), with ρ clamped immediately to 0.015 (U rescaled so ρU is unchanged; the initial primal λ_min was −1.599e-6) and RHOMAX = 0.015. It stopped on the primal_lmin > +1e-6 criterion at it 75 (21 iterations, 267 s wall).

| it | 55 | 60 | 65 | 70 | **75** |
|---|---|---|---|---|---|
| primal λ_min | −1.489e-6 | −6.425e-7 | +2.012e-7 | +8.244e-7 | **+1.241e-6** |
| dual b0 | +1.437e-5 | +1.443e-5 | **+1.301e-5** | +1.459e-5 | +1.975e-5 |

Re-checked from disk (rigorous* (float)):
- **Primal (it 75):** ‖P_V(L)‖_F = 1.34e-18, L exactly symmetric (max |L − Lᵀ| = 0). Full eigvalsh gives **λ_min(G' + L) = +1.2413e-6**, about 10^5× above float noise (≲ 1e-11).
- **Dual (it 65):** ‖(I − P_V)Y_f‖_F = 9.8e-17, λ_min(Y_f) = +9.4e-13, Tr Y_f = 1, b0 = +1.3009e-5 (b_B = 2.64e-5).

**Bracket (rigorous* (float), U(1)-false):** **+1.241e-6 ≤ f(0.715) ≤ +1.301e-5** at (π/2, 0).

**Verdict:** f(0.715) > 0, so **S = 2, c = 0.715 is feasible at t = (π/2, 0) for every ψ ∈ [0, π/2]** (by Theorem J, since t1 = 0). This is rigorous* (float); an arb re-check is needed to upgrade it to rigorous (arb). The lower ρ cap fixed the A32 wobble at 0.028, as the (0, 0) and (π/2, 3π/2) behaviour predicted. The A32 conjectural "f > 0" is now confirmed at float level.

### 2. Corner t = (π, 0) (admm33_cp0_M0.json) [U(1)-false]
There is no B28_cp0.bin, so the run used no B (b_B = None; B enters only that diagnostic when M = 0). It was a cold start from L = 0 (λ_min(G') = −1.1077e-4, Z0 the Boltzmann-weighted bottom-64 eigenprojector of G'), with ρ0 = 0.015 and RHOMAX = 0.020. It stopped on primal_lmin > +1e-6 at it 50 (541 s wall).

| it | 0 | 1 | 5 | 10 | 15 | 20 | 25 | 30 | 35 | 40 | 45 | **50** |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| primal λ_min | −1.108e-4 | −2.802e-4 | −1.275e-4 | −8.286e-5 | −4.700e-5 | −1.231e-5 | −6.430e-7 | +8.140e-7 | +6.848e-7 | +5.186e-7 | +5.871e-7 | **+1.323e-6** |
| dual b0 | — | +1.155e-4 | +1.152e-4 | +1.215e-4 | +8.728e-5 | +6.247e-5 | +5.125e-5 | +4.757e-5 | +3.960e-5 | +4.186e-5 | +4.111e-5 | **+2.688e-5** |

Re-checked from disk (rigorous* (float)):
- **Primal (it 50):** ‖P_V(L)‖_F = 1.27e-18, L exactly symmetric. Full eigvalsh gives **λ_min(G' + L) = +1.3231e-6**.
- **Dual (it 50):** ‖(I − P_V)Y_f‖_F = 9.0e-17, λ_min(Y_f) = +9.0e-13, Tr Y_f = 1, b0 = +2.6880e-5.

**Bracket (rigorous* (float), U(1)-false):** **+1.323e-6 ≤ f(0.715) ≤ +2.688e-5** at (π, 0).

**Verdict:** f(0.715) > 0, so **S = 2, c = 0.715 is feasible at t = (π, 0) for every ψ ∈ [0, π/2]** (Theorem J, t1 = 0). This is rigorous* (float). The primal was already positive from it 30 on (+8.14e-7), so the sign does not hinge on the final iterate.

### 3. Counts and open items

| Item | Status | Tag |
|---|---|---|
| (π/2, 0), all ψ: +1.241e-6 ≤ f(0.715) ≤ +1.301e-5 ⇒ feasible | **rigorous* (float)** | U(1)-false |
| (π, 0), all ψ: +1.323e-6 ≤ f(0.715) ≤ +2.688e-5 ⇒ feasible | **rigorous* (float)** | U(1)-false |
| (0, 0), all ψ (A31): +1.204e-7 ≤ f(0.715) | rigorous* (float) | U(1)-false |
| (π/2, 3π/2), ψ = π/2 (A32): +6.087e-7 ≤ f(0.715) | rigorous* (float) | U(1)-false |
| All four tested corners/centres of the 2D twist fundamental domain are feasible at S = 2, c = 0.715 | rigorous* (float) at the tested points | U(1)-false |
| Feasibility on the whole twist domain (between the tested points; (π/2, 3π/2) at ψ ≠ π/2) | open; needs a covering/Lipschitz argument | conjectural |
| arb upgrade of L31_c00, L32_cq, L33_ch0, L33_cp0; S_e = 3 transfer; Δ(B_4^ex) ≤ 6.2274, Δ(B_{p,4}^ex) ≤ 5.5276, P2opp Δ ≤ 6.30 | open | conjectural |

**Resources.**
- One heavy job at a time, with ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1 and python −P (venv2).
- Peak RSS was 711.0 MiB (ch0) and 711.1 MiB (cp0) in-process. The sampled VmRSS peaks were 654 MiB and 711 MiB.
- MemAvailable was ≥ 9.95 GiB (10184 MiB) in every sample, and load was ≤ 2.92.
- Total compute was 13.5 min wall (05:17–05:31 PST).

**Next step.**
1. Do an arb interval re-check of the four L certificates: the λ_min margins are 1.2e-7 to 1.3e-6, so a ‖G' + L‖ rounding bound plus a Weyl perturbation should suffice.
2. Run (π/2, 3π/2) at ψ = 0.
3. Add a Lipschitz-in-t covering argument with a grid of intermediate twists, so the corner certificates extend to the whole fundamental domain.

## Addendum 34 (2026-12-11): t1 = 0 edge structure (P_V fixed, witnesses do not interpolate), c = 0.90 headroom at (0, 0), and (π/2, 3π/2) feasible at ψ = 0 [U(1)-false]

Code is in computations/p2opp_tail_s4_2026_12_10/a18. The new scripts are struct34.py and admm34.py. admm34.py is admm33 with three changes:
- BFULL=1 adds the **full** dG'/dc matrix B = B28_<TAG>.bin, so Gpen = G'(c0) + M·B = G'(c0 + M) exactly. This works because G' is affine in c: in build25 the weight is w0 = c on the Perron mode and −1 elsewhere. With BFULL set, Gpen itself is the certified target.
- An STOP_P threshold.
- Outputs are named *34*.

Commands are in chain34a.sh (the (π/4, 0) build), chain34b.sh and chain34c.sh. Results are in struct34.json, admm34_c00_M0.185.json, admm34_cq_M0.json, ck34_*.json and build25_kq40.json. Binaries (data34/, *34*.bin) are not committed.

Setting: S = 2, K-real basis, n = 2744, n+ = 1376, ex model, c0 = 0.715, α = 1.7.

### 1. Structure along the ψ-independent edge t1 = 0 (struct34.json)

**(a) P_V is the same operator at every twist (proved, by construction; U(1)-true as a statement about the code path).**
- In K-real coordinates, P_V acts as X ↦ U*·PVfull(U X U*)·U, with U = Q·diag(1_{n+}, i·1_{n−}).
- Q and Pi1 come from the single twist-independent data18/basis.npz, and n+ = 1376 in all five builds (kc00, kch0, kcp0, kcq, and the new kq40).
- Hence V(t) = V for all t, and V^⊥ projection is never needed when moving multipliers between twists.
- Numerically, ‖P_V L‖_F is 1.22e-18 (L31_c00), 1.34e-18 (L33_ch0), 1.27e-18 (L33_cp0) and 1.25e-18 (cosine interpolant).

**(b) The corner witnesses are far apart (numeric).**

| pair | ‖ΔL‖_F | ‖ΔL‖_op |
|---|---|---|
| L31_c00 − L33_ch0 | 4.092e-3 | 1.704e-3 |
| L33_ch0 − L33_cp0 | 1.348e-2 | 8.014e-3 |
| L31_c00 − L33_cp0 | 1.321e-2 | 7.916e-3 |

For scale, ‖L‖_F is 1.24e-2, 1.29e-2 and 7.06e-3. The data moves much less: ‖G'(0,0) − G'(π/2,0)‖_op = 8.18e-4, ‖G'(π,0) − G'(π/2,0)‖_op = 9.44e-4, ‖G'(π/4,0) − G'(0,0)‖_op = 4.23e-4 and ‖G'(π/4,0) − G'(π/2,0)‖_op = 4.54e-4. So the multipliers differ by 2–10× more than the matrices they correct.

**(c) Cross table λ_min(G'(t_a) + L_b) at ψ = π/2 (ψ-independent by Thm J); LAPACK evr; rigorous* (float) on the diagonal, numeric off it.**

| t_a \ L_b | L = 0 | L31_c00 | L33_ch0 | L33_cp0 |
|---|---|---|---|---|
| (0, 0) | −1.195e-4 | **+1.204e-7** | −1.289e-4 | −1.927e-4 |
| (π/2, 0) | −1.210e-4 | −9.400e-5 | **+1.241e-6** | −1.653e-4 |
| (π, 0) | −1.108e-4 | −9.491e-5 | −7.472e-5 | **+1.323e-6** |

Each witness is useless away from its own twist. It is no better than, and is often worse than, L = 0.

**(d) Midpoint t = (π/4, 0) (new kq40 build: K-leak rel 1.35e-15, off-grid recon rel 1.1e-15; numeric).**

| L | L = 0 | L31_c00 | L33_ch0 | L33_cp0 | linear ½(L31_c00 + L33_ch0) | cosine L_cos(π/4) |
|---|---|---|---|---|---|---|
| λ_min(G'(π/4,0) + L) | −1.198e-4 | −6.194e-5 | −7.505e-5 | −1.868e-4 | **−1.249e-5** | −3.795e-4 |

The cosine interpolant is L_cos(t0) = A + B·cos t0 + C·cos 2t0, fitted through t0 = 0, π/2 and π. At t0 = π/4 this gives L_cos = (L0 + Lπ + 2·Lπ/2)/4 + (L0 − Lπ)/(2√2).

- The **actual interpolation residual** is −1.25e-5 for the best (linear) choice. That is about 10× (L33_ch0, 1.24e-6) to 100× (L31_c00, 1.2e-7) larger than the margins being interpolated.
- The cosine fit makes it 30× worse, because it extrapolates the large cp0 difference.

**Naive constant-L Weyl radius** is r_a = m_a / Lip. The secant lower bounds on Lip are ‖ΔG'‖_op/|Δt0|: 5.39e-4/rad from (0,0), 5.79e-4/rad from (π/2,0) and 6.01e-4/rad from (π,0). This gives:
- r ≈ 2.2e-4 rad at (0, 0)
- r ≈ 2.1e-3 rad at (π/2, 0) and at (π, 0)

These are upper bounds on r, because the true Lipschitz constant is at least the secant value. Covering t0 ∈ [0, π] on the edge t1 = 0 would therefore need **≳ 7.5e2 cells** at the ~1.3e-6 margins (≳ 7e3 at the (0,0) margin), each with its own ≈ 5–9 min ADMM solve. That is ~10² h per edge: **not viable**.

**Implication (conjectural route; U(1)-false).** Independent per-point ADMM optima are non-unique and land far apart in the feasible set, so pointwise witnesses cannot be stitched. The edge needs a **jointly solved smooth family**:
- Take L(t0) = Σ_k f_k(t0)·L_k in V^⊥, with low-degree trig f_k. P_V is t-independent by (a), so the family stays in V^⊥ automatically.
- Impose it as one SDP over a t0-grid, as the ψ-families D = 2/4 did (fbasis).
- Then cover with the D-family Lipschitz/Weyl argument, whose constant is the t0-derivative of G'(t0) + L(t0) rather than of G' alone.

### 2. c = 0.90 headroom at (0, 0) (admm34_c00_M0.185.json; BFULL=1, M = 0.185, exact G'(0.90))
Run settings: warm start L31_c00, ρ0 = 0.02, RHOMAX = 0.025, no primal early stop, 36 iterations, 437 s wall.

- λ_min(G'(0.90) + L31_c00) = **+1.423e-7**, against +1.2035e-7 at c = 0.715. The A31 witness is already feasible at c = 0.90, but raising c by 0.185 moves λ_min by only +2.2e-8.

| it | 1 | 10 | 20 | 30 | 35 |
|---|---|---|---|---|---|
| primal λ_min(G'(0.90) + L_k) | −9.47e-5 | **+9.912e-7** | +1.589e-7 | +3.670e-7 | +5.775e-7 |

**Re-checked from disk (rigorous* (float), U(1)-false):**
- Primal witness: ‖P_V L‖_F = 1.57e-18, exact symmetry, full eigvalsh λ_min = **+9.912e-7**.
- Dual witness Yf: λ_min = 9.6e-13, Tr = 1, ‖(I − P_V)Yf‖_F = 1.05e-16, Tr(Yf G'(0.90)) = **+1.0503e-5**.
- Result: **+9.912e-7 ≤ f(0.90) ≤ +1.050e-5 at (0, 0), all ψ (Thm J).**

Caveat: the in-loop dual_b0 values printed by admm34 under BFULL use Tr G'(0.715) in the δ-shift term, which is a diagnostic bug. They are slightly biased, so only the from-disk Tr(Yf G'(0.90)) above is certified. M = 0 runs are unaffected.

**Verdict.** At c = 0.715 the bracket was [+1.204e-7, +8.084e-6]. Raising c to 0.90 (inside the Clay budget 0.91491) moves the certified upper bound only to 1.05e-5, at most 1.3×. There is **no 10–100× boost**.
- f(c) is concave in c (max over L of a jointly concave function), and it is capped near 1e-5.
- The near-null space of G' + L is almost orthogonal to the Perron direction: Tr(Yf B) = 1.51e-5, against the Perron weight ‖x0‖² = 0.437.
- So increasing c does not buy covering margin. The bottleneck is the x0^⊥ modes, as conjectured.
- The larger primal lower bound (9.9e-7 vs 1.2e-7) comes mostly from extra ADMM iterations, not from c.

### 3. (π/2, 3π/2) at ψ = 0 (admm34_cq_M0.json; M = 0, c = 0.715)
- Warm-start check (struct34): λ_min(G'_cq(ψ=0) + L32_cq) = −4.369e-5, worse than L = 0 (−3.144e-5). At ψ = π/2, L32_cq reproduces +6.087e-7, consistent with A32. The A32 witness does not transfer in ψ at this twist either.
- So the run was a **cold start** (L = 0, ρ0 = 0.015, RHOMAX = 0.020), 40 iterations, 524 s wall.

| it | 1 | 10 | 15 | 20 | **25** | 30 | 35 | 40 |
|---|---|---|---|---|---|---|---|---|
| primal λ_min | −2.311e-4 | −4.209e-5 | −2.090e-5 | +9.496e-7 | **+9.745e-7** | +6.962e-7 | +6.094e-7 | +5.620e-7 |
| dual b0 | +3.927e-5 | +4.034e-5 | +2.763e-5 | +1.830e-5 | +1.464e-5 | +1.345e-5 | +1.292e-5 | **+1.283e-5** |

**Re-checked from disk (rigorous* (float), U(1)-false):**
- Primal witness: ‖P_V L34_cq‖_F = 6.17e-19, exact symmetry, full eigvalsh λ_min = **+9.745e-7**.
- Dual witness Yf: λ_min = 8.8e-13, Tr = 1, ‖(I − P_V)Yf‖_F = 6.2e-17.
- Result: **+9.745e-7 ≤ f(0.715) ≤ +1.283e-5 at (π/2, 3π/2), ψ = 0 ⇒ S = 2, c = 0.715 feasible there.**

Together with A32 (ψ = π/2), the off-Thm-J point (π/2, 3π/2) is feasible at both ψ endpoints. The ψ-interval in between is open, and per (1d) it will need a ψ-family rather than per-point witnesses.

### Status

| claim | status | U(1) |
|---|---|---|
| P_V (hence V, V^⊥) identical at every twist in the K-real pipeline | proved (by construction: twist-independent Q, Pi1, n+) | U(1)-true |
| Corner witnesses do not transfer: off-diagonal λ_min(G'(t_a) + L_b) ≤ −7.5e-5; at (π/4, 0) best interpolant −1.25e-5, cosine −3.8e-4 | numeric | U(1)-false |
| Naive constant-L Weyl covering of the t1 = 0 edge needs ≳ 7.5e2 cells | numeric (secant Lipschitz, so a lower bound on the cell count) | U(1)-false |
| (0, 0), all ψ: +9.912e-7 ≤ f(0.90) ≤ +1.050e-5 | rigorous* (float) | U(1)-false |
| f(0.90)/f(0.715) upper ≤ 1.3×; no c-headroom boost | rigorous* (float) at (0,0) | U(1)-false |
| (π/2, 3π/2), ψ = 0: +9.745e-7 ≤ f(0.715) ≤ +1.283e-5 ⇒ feasible | rigorous* (float) | U(1)-false |
| Whole-domain feasibility via jointly-solved smooth L(t0) / L(ψ) families | open | conjectural |
| arb upgrade of the A31–A34 witnesses | open | conjectural |

**Resources.**
- One heavy job at a time, with ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1 and python −P (venv2).
- In-process peak RSS was 711.4 MiB (c = 0.90 run) and 711.1 MiB (cq run). Sampled VmRSS peaks were 519 MiB (texb), 628 MiB (build), 608 MiB (struct34), 728 MiB and 728 MiB.
- MemAvailable was ≥ 10115 MiB (9.88 GiB) in every sample, and load was ≤ 3.32.
- The texb_SP4.bin intermediate (870 MiB) for (π/4, 0) was deleted after the build because the disk was 98% full.
- Total compute was 05:39–06:00 PST (~21 min wall).

**Next step.**
1. Run a joint multi-twist SDP for L(t0) = L_0 + Σ_{m≤2} (a_m cos m·t0 + b_m sin m·t0) on the t1 = 0 edge, with grid t0 ∈ {0, π/4, π/2, 3π/4, π} and one shared ADMM over the stacked blocks. Then cover the edge with the family Weyl bound.
2. Do the same with a D = 2 ψ-family at (π/2, 3π/2).
3. Do an arb re-check of the A31–A34 witnesses.

## Addendum 35 (2026-12-11): joint multi-twist ADMM on the t1 = 0 edge at t0 ∈ {0, π/4, π/2, π}: p = 1 and p = 2 brackets, sign still open [U(1)-false]

Code is in computations/p2opp_tail_s4_2026_12_10/a18. The new files are joint35core.py (store-agnostic joint ADMM), joint35.py (driver), sanity35.py/.json (20×20 toys), chain35.sh, chain35b.sh and mon35.sh. Results are in joint35_p1.json, joint35_p2a_lsinit.json and joint35_p2w.json, with logs joint35_*.log and mon35*.log. Scratch (G'_j, Z_j, U_j, witnesses) lived in /tmp/ym35 on the separate root disk. No new twist datasets were built; only the four existing t1 = 0 builds were used (kc00, kq40, kch0, kcp0). No binaries are committed.

Setting: S = 2, c0 = 0.715, ψ = π/2 (ψ-independent on t1 = 0 by Thm J), K-real n = 2744, α = 1.7, ρ ∈ [5e-4, 0.025].

### 0. Problem and certificates
Family: L(t0) = Σ_{m<p} L_m cos(m t0), with L_m ∈ V^⊥. By A34(1a), P_V is twist-independent, so L(t0) ∈ V^⊥ for every t0 ∈ [0, π].

- **Primal:** f_p = max_{L_m ∈ V^⊥} min_j λ_min(G'_j + L(t_j)).
- **Dual:** min Σ_j Tr(Y_j G'_j) over Y_j ⪰ 0 with Σ_j Tr Y_j = 1 and (I − P_V)(Σ_j cos(m t_j) Y_j) = 0 for every m < p.
- **Weak duality (proved):** for L_m ∈ V^⊥ and feasible Y, min_j λ_min(G'_j + L(t_j)) ≤ Σ_j Tr(Y_j(G'_j + L(t_j))) = Σ_j Tr(Y_j G'_j), because Σ_j cos(m t_j) Y_j ∈ V. Since I ∈ V, a common δI shift keeps the dual feasible.

**ADMM.** Split Y = Z, with Z_j ⪰ 0 and scaled multipliers U_j.
- The Y-step is the affine projection: R_m = Σ_j Φ_jm W_j and X = (ΦᵀΦ)⁻¹(I − P_V)R. This takes **p calls to P_V per iteration**, not 4p.
- The update is Y_j = W_j − Σ_m Φ_jm X_m − τI, with τ = (Σ Tr W_j − 1)/(4n).
- Primal multipliers come from least squares: L = −(ΦᵀΦ)⁻¹Φᵀ[(I − P_V)(G'_j + ρU_j)]_j. For p = J = 1 this is exactly the A30 formula (sanity35: max difference 0.0). Any L_m ∈ V^⊥ gives a valid lower bound.

### 1. Sanity on toys (sanity35.json; proved-by-test of the code path, numeric)
- Setup: 20×20 matrices, V = span(I + 59 random symmetric), J = 4 twists, p = 1, 2, 3, 400 iterations.
- Weak duality primal ≤ dual held at every check (max primal − dual = −2.0e-3, −4.0e-3, −2.6e-3, all ≤ 1e-15).
- Yf residual ‖(I − P_V)Σ_j Φ_jm Yf_j‖_F ≤ 2.4e-15, and ‖P_V L_m‖_F ≤ 2e-15.
- The optimum improves monotonically in p (−1.037, −0.583, −0.563).

### 2. p = 1: one constant L_0 for all four twists (joint35_p1.json; 13 it, 455 s)
- Initialization was the least-squares fit (mean) of the per-twist witnesses. The midpoint used ½(L31_c00 + L33_ch0), the A34 best. Initial λ_min(G'_j + L_fit) = (−5.90e-5, −4.78e-5, −4.01e-5, −4.44e-5).

| it | 1 | 4 | 8 | **12** |
|---|---|---|---|---|
| primal min_j λ_min | −1.407e-4 | −5.820e-5 | −4.216e-5 | **−3.145e-5** |
| dual b0 | +7.303e-5 | +7.303e-5 | +7.208e-5 | **+7.109e-5** |

**Re-checked from disk (rigorous* (float), U(1)-false):**
- ‖P_V L_0‖_F = 1.60e-18, with exact symmetry.
- Full eigvalsh per twist: (0: −3.145e-5, π/4: −2.907e-5, π/2: −2.877e-5, π: −3.101e-5).
- Yf: λ_min = 2.7e-13, Tr = 1, ‖(I − P_V)ΣYf_j‖_F = 5.6e-17.
- ‖L_0‖_op = 6.409e-3 and ‖L_0‖_F = 9.84e-3.

**⇒ −3.145e-5 ≤ f_{p=1}(0.715; {0, π/4, π/2, π}) ≤ +7.109e-5.** The sign is OPEN: neither a feasibility theorem nor a no-go yet. The primal was still climbing by about +1e-5 per 4 iterations when the time cap hit.

### 3. p = 2: L(t0) = L_0 + L_1 cos t0
**(a) Least-squares warm start from the witnesses stalls (joint35_p2a_lsinit.json; 12 it, 559 s; numeric diagnosis).**
- The cos-fit extrapolates badly at t0 = 0: initial λ_min = −6.16e-4.
- After the first steps, Z_j collapsed to 0 (rd = 0.0 at it 8). With Z = 0, the U-increment αY satisfies the affine constraint, so the extracted L is frozen. This is an ADMM stall, not a property of f_2.
- Best certified bracket is still valid: −1.292e-4 ≤ f_2 ≤ +7.134e-5 (rigorous* float; ‖P_V L_m‖_F ≤ 1.2e-17, Yf λ_min = 9.2e-14).

**(b) Warm start from the p = 1 state (Z_j, U_j, ρ = 0.025) (joint35_p2w.json; 9 it, 388 s).**

| it | 0 (p=1 state, p=2 LS extraction) | 1 | 4 | **8** |
|---|---|---|---|---|
| primal min_j λ_min | −2.705e-5 | −2.439e-5 | −1.615e-5 | **−1.026e-5** |
| dual b0 | — | +7.114e-5 | +6.792e-5 | **+6.062e-5** |

**Re-checked from disk (rigorous* (float), U(1)-false):**
- ‖P_V L_0‖_F = 9.6e-19 and ‖P_V L_1‖_F = 2.7e-19, with exact symmetry.
- Full eigvalsh per twist: (0: −8.264e-6, π/4: −5.679e-6, π/2: −8.415e-6, π: −1.026e-5).
- Yf: λ_min = 3.5e-13, Tr = 1, Q-residuals 5.2e-17 and 2.4e-17.
- **‖L_0‖_op = 6.401e-3 and ‖L_1‖_op = 8.762e-5** (‖L_1‖_F = 5.39e-4).

**⇒ −1.026e-5 ≤ f_{p=2}(0.715; {0, π/4, π/2, π}) ≤ +6.062e-5.** The sign is OPEN. The primal gained about +1.5e-6 per iteration with no plateau. A naive extrapolation would cross 0 after about 7 more iterations; that is conjectural, not observed.

p = 3 was not run because of the wall-clock budget.

### 4. What this says about the edge covering (numeric / conjectural)
- **The joint solve is what A34 asked for.** Every twist is now within 1.03e-5 of 0 under ONE smooth family. A34's best pointwise stitching left the midpoint at −1.25e-5 and the off-diagonal entries at ≤ −7.5e-5. Both p = 1 and p = 2 balance the four twists to within a factor of 1.8 of each other.
- **The family is nearly constant.** ‖L_1‖_op = 8.8e-5 is about 7× smaller than the secant Lipschitz constant of G' along the edge (≥ 6.0e-4/rad, A34). The derivative bound is ‖L'(t0)‖_op = ‖L_1 sin t0‖_op ≤ 8.8e-5, so the family adds only about 15% to the Weyl Lipschitz constant: Lip ≲ Lip_G' + 8.8e-5.
- **Implied covering count (conditional on reaching a positive margin m).** Constant-family Weyl covering of [0, π] needs about π·Lip/(2m) cells:
  - about 1.1e3 cells at m = 1e-6 (secant Lip, so a lower estimate);
  - about 1.1e2 cells at m = 1e-5.
- **Each cell is now only an eigvalsh of G'(t) + L(t), not an ADMM solve.** The joint family removes the per-cell SDP. The remaining cost is building G'(t) at each cell, which is GB-scale per twist and not viable on this disk. The covering therefore needs an analytic bound on ‖∂_t G'‖ (or the trig structure of G' in t0) instead of more builds.
- No covering count is claimed yet, because no family is certified positive.

### Status

| claim | status | U(1) |
|---|---|---|
| Joint-ADMM weak duality min_j λ_min(G'_j + L(t_j)) ≤ f_p ≤ Σ_j Tr(Y_j G'_j) for L_m ∈ V^⊥ and feasible Y | proved (+ toy test to ≤ 1e-15) | U(1)-true |
| p = 1, {0, π/4, π/2, π}: −3.145e-5 ≤ f_1 ≤ +7.109e-5 | rigorous* (float) | U(1)-false |
| p = 2, same twists: −1.026e-5 ≤ f_2 ≤ +6.062e-5 (best); LS-init run stalled at Z = 0 | rigorous* (float) | U(1)-false |
| ‖L_0‖_op = 6.40e-3, ‖L_1‖_op = 8.76e-5 ⇒ the family adds ≲ 15% to the edge Lipschitz constant | rigorous* (float) | U(1)-false |
| Sign of f_1 and f_2 (feasible family vs no-go) | open; f_2 primal still rising ~1.5e-6/it | conjectural |
| Edge covering by Weyl from a certified family | open; needs m > 0 plus an analytic ∂_t G' bound | conjectural |

**Resources.**
- One heavy job at a time, with ulimit −v 1 GiB, nice 19, OMP_NUM_THREADS = 1 and python −P (venv2).
- In-process peak RSS was 543.7 MiB (p = 1), 544.0 MiB (p = 2 LS) and 542.9 MiB (p = 2 warm). The sampled VmRSS peak was 544 MiB.
- MemAvailable was ≥ 10169 MiB (9.93 GiB) in every sample, and load was ≤ 2.64.
- /workspace free disk stayed at 3.0 GB, because the 2.9 GB of scratch went to /tmp on the separate root disk.
- Compute ran 06:08–06:35 PST (~27 min wall).

**Next step.**
1. Resume p = 2 from /tmp/ym35/p2 (the Z_j, U_j and ρ = 0.025 state is kept) for about 10–15 iterations, aiming for min_j λ_min > 0. Alternatively lower ρ to about 0.015, which is the A33 sweet spot.
2. If that stalls, try p = 3 warm-started from p = 2.
3. Derive an analytic bound on ‖∂_{t0} G'(t0)‖_op from the build25 trig structure, so the edge can be covered with eigvalsh-only cells and no new dataset builds.

## Addendum 36 (2026-12-11): p = 2 resume on the t1 = 0 edge (sign still open; (π/4, 0) now has a positive witness) and the trig-2 residual of G'(t0, 0) [U(1)-false]

Code is in computations/p2opp_tail_s4_2026_12_10/a18. The new files are joint36.py (a resume driver over joint35core.Joint, which is unchanged), trig36.py (trig-2 diagnostic), chain36.sh and mon36.sh. Results are in joint36_p2.json and trig36.json. The logs joint36_p2.log, trig36.log and mon36.log are .gitignore'd and not committed. Scratch stayed in /tmp/ym35, which is on the separate root disk. The A35 best p = 2 witness was copied to /tmp/ym35/a35best before the resume. No binaries are committed and no new twist builds were made.

Setting (unchanged from A35): S = 2, c0 = 0.715, t1 = 0, t0 ∈ {0, π/4, π/2, π} (builds kc00, kq40, kch0, kcp0), ψ = π/2 (ψ-independent on t1 = 0 by Thm J), K-real n = 2744, α = 1.7. Limits: ulimit -v 1 GiB, OMP_NUM_THREADS=1, nice 19, python3 -P, one job at a time.

### 1. p = 2 (L(t0) = L_0 + L_1 cos t0), resumed in place from the A35 p2w state (joint36_p2.json; 12 it, 647 s ADMM + recheck)
The run resumed from (Z_j, U_j) in /tmp/ym35/p2 with ρ = 0.025 (cap 0.025, which the balancer never moved). The LS primal at the start of the resume was (−7.85e-6, −4.35e-6, −7.01e-6, −9.32e-6).

| it | 1 | 4 | 8 | **12** |
|---|---|---|---|---|
| primal min_j λ_min | −8.847e-6 | −9.280e-6 | −7.020e-6 | **−6.047e-6** |
| λ_min at t0 = 0 | −7.753e-6 | −6.318e-6 | −5.459e-6 | −5.351e-6 |
| λ_min at t0 = π/4 | −3.086e-6 | −8.343e-7 | −2.297e-7 | **+1.399e-7** |
| λ_min at t0 = π/2 | −5.982e-6 | −4.232e-6 | −2.887e-6 | −2.186e-6 |
| λ_min at t0 = π | −8.847e-6 | −9.280e-6 | −7.020e-6 | −6.047e-6 |
| dual b0 | 5.745e-5 | 5.139e-5 | 4.901e-5 | **4.748e-5** |

**From-disk recheck of the best witnesses (it 12; rigorous* (float), U(1)-false):**
- ‖P_V L_0‖_F = 9.77e-19 and ‖P_V L_1‖_F = 2.87e-19. Both L_m are exactly symmetric (max |L − Lᵀ| = 0).
- ‖L_0‖_op = 6.381e-3 and ‖L_1‖_op = 1.623e-4. ‖L_1‖_op was 8.76e-5 in A35.
- Full eigvalsh gives λ_min(G'_j + L(t_j)) = (−5.3509e-6, **+1.3992e-7**, −2.1859e-6, −6.0465e-6) at t0 = (0, π/4, π/2, π).
- Dual witness: Yf_j ⪰ 0 (min λ_min = 4.3e-13), Tr = 1, and ‖(I − P_V)Σ_j Φ_jm Yf_j‖_F = (7.1e-17, 2.8e-17).

**Joint bracket (rigorous* (float), U(1)-false): −6.047e-6 ≤ f_2 ≤ +4.748e-5.** A35 had [−1.026e-5, +6.062e-5]. Over 12 iterations the lower end moved +4.2e-6 and the upper end moved −1.31e-5. **The sign is still open.** The binding twists are t0 = π and t0 = 0. The lower end gains about 3.5e-7/it and the rate is slowing, so crossing zero would take at least about 17 more iterations (numeric extrapolation). Goal 3 (p = 3) was skipped because p = 2 did not cross zero.

**By-product (rigorous* (float), U(1)-false):** at the single twist (π/4, 0), the matrix L(π/4) = L_0 + L_1/√2 lies in V^⊥, since P_V is twist-independent (A34). Its full eigvalsh gives λ_min = +1.399e-7, which is about 10⁴ times float noise. This is **the first feasibility witness at the edge midpoint (π/4, 0)**, valid for all ψ by Thm J. A34's best value there was −1.25e-5.

### 2. Trig-2 residual of G'(t0, 0) at t0 = π/4 (trig36.json; 10 s, numeric, U(1)-false)
G_trig2(t0) = A_0 + A_1 cos t0 + A_2 cos 2t0 is the exact interpolant through t0 ∈ {0, π/2, π}:
- A_1 = (G'_0 − G'_π)/2
- A_0 = ((G'_0 + G'_π)/2 + G'_{π/2})/2
- A_2 = ((G'_0 + G'_π)/2 − G'_{π/2})/2

| quantity | op norm | Frobenius |
|---|---|---|
| A_0 | 1.057e-3 | n/a |
| A_1 | 4.688e-4 | 4.142e-3 |
| A_2 | 3.391e-4 | 2.091e-3 |
| R = G'(π/4, 0) − G_trig2(π/4) | **1.109e-4** (spectrum in [−1.076e-4, +1.109e-4]) | 6.260e-4 |

For comparison, λ_min(G'(π/4, 0)) = −1.198e-4.

- **Residual of G' + L:** with the A36 p = 2 witness, the residual of G'(t0) + L(t0) at π/4 has op norm 1.109e-4 and Frobenius norm 6.260e-4. It differs from R by 1.4e-18 (Frobenius), because L(t0) has cos-degree ≤ 1 and the three-node interpolant reproduces it exactly. The L family therefore cannot absorb the residual. (This is proved by construction. The value is numeric.)
- **Reading:** the cosine modes of G'(t0, 0) decay slowly. ‖A_2‖_op/‖A_1‖_op = 0.72. The trig-2 interpolation error at the midpoint (1.1e-4) is about **10²–10³ times larger** than every margin we have certified (1e-7 to 1e-6), and it is as large as the unregularized λ_min(G'(π/4)) itself. Interpolating G' from three nodes cannot cover the edge. A covering argument needs one of two things: an analytic Lipschitz bound on ‖∂_{t0} G'‖_op, giving cell width about margin/Lip, or many more twist nodes.

### 3. Resources
- Peak RSS: 543 MiB (getrusage) for the joint36 job and 571 MiB for trig36 with the L check; the largest sampled value was 557 MiB.
- CPU: 489 s; total wall time 698 s.
- MemAvailable stayed at 11.4–12.1 GiB, except for two samples (06:42 PST at 5.45 GiB and 06:46 PST at 3.77 GiB). Those dips came from another process on the box: this job's RSS was below 0.45 GiB at both samples.
- Free disk: /workspace 3.0 GB, /tmp 120 GB.

**Next step.**
1. Derive the analytic bound on ‖∂_{t0} G'(t0, 0)‖_op from the build25 trig structure. The slow decay of A_1 and A_2 makes this necessary for any edge covering.
2. Continue p = 2, or run p = 3 warm-started from /tmp/ym35/p2. Either needs about 20 or more iterations to settle the sign of f_2. Consider extra nodes (t0 = 3π/4) once the joint margin is positive.


## Addendum 37 (2026-12-11): p = 3 joint family on the t1 = 0 edge (sign still open, min λ_min = −1.65e-7) and the exact analytic t0-derivative of G'(t0, 0) [U(1)-false]

Code is in computations/p2opp_tail_s4_2026_12_10/a18. The new files are:
- joint37.py: a copy of joint36.py that writes joint37_p<P>.json. It drives joint35core.Joint, which is unchanged.
- texd37.py: texb22.py with the twisted pair phase replaced by its exact t0-derivative.
- deriv37.py: the exact ∂_{t0}G' and its checks.
- fourier37.py: where the cosine decay comes from.
- lip37.py: the L'(t0) data.
- chain37.sh, chain37b.sh, chain37c.sh, chain37d.sh and mon37.sh: drivers.

Results are in joint37_p3.json, deriv37.json, fourier37.json and lip37.json. The logs (*.log, *.out, logs/) are .gitignore'd and not committed. All scratch is in /tmp/ym35: the p3 state, the it-12 backup a37best/, the texb builds td37/tp37/tm37/tq37, and Hd37/Hm37.npy. No binaries are committed. No new G' twist builds were made; there were only three cheap texb builds of about 40 s each.

Limits: ulimit -v 1 GiB, OMP_NUM_THREADS=1, nice 19, python3 -P, one heavy job at a time. Setting: S = 2, c0 = 0.715, t1 = 0, t0 ∈ {0, π/4, π/2, π}, ψ = π/2 (ψ-independent on t1 = 0 by Thm J), K-real n = 2744.

### 1. Joint p = 3: L(t0) = L_0 + L_1 cos t0 + L_2 cos 2t0 (joint37_p3.json; 13 it, 754 s ADMM, 845 s total)
The A36 p = 2 stall had t0 = 0 and t0 = π lagging while π/4 led, which is a cos 2t0 curvature mode. p = 3 was warm-started from the A36 p = 2 state in /tmp/ym35/p2. The (Z_j, U_j) were copied, L_2 was taken from the LS extraction (L_2 = 0 in spirit), and ρ = 0.025 with cap 0.025.

The LS primal at the start was already (−3.86e-6, −7.2e-8, −2.10e-6, −4.91e-6). Its minimum, −4.91e-6, compares with −6.05e-6 for p = 2.

| it | 1 | 4 | 8 | **12** |
|---|---|---|---|---|
| λ_min at t0 = 0 | −3.378e-7 | +1.115e-6 | +6.361e-7 | +2.698e-7 |
| λ_min at t0 = π/4 | −1.418e-6 | −5.822e-7 | −4.621e-7 | **−1.651e-7** |
| λ_min at t0 = π/2 | −3.122e-6 | +1.474e-6 | +2.075e-6 | +2.309e-6 |
| λ_min at t0 = π | +1.283e-6 | +2.819e-6 | +4.816e-6 | +5.228e-6 |
| dual b0 | 6.557e-5 | 5.639e-5 | **4.543e-5** | 4.800e-5 |

The cos 2t0 mode fixed the ends at once: t0 = 0 and t0 = π went positive by it 4. The binding twist moved to the midpoint π/4.

**From-disk recheck of the best witnesses (it 12; rigorous* (float), U(1)-false):**
- ‖P_V L_m‖_F = (1.04e-18, 3.16e-19, 3.45e-19) and max |L_m − L_mᵀ| = 0 for every m.
- ‖L_0‖_op = 6.368e-3, ‖L_1‖_op = 2.661e-4 and ‖L_2‖_op = 7.678e-5.
- Full eigvalsh gives λ_min(G'_j + L(t_j)) = (+2.6980e-7, **−1.6506e-7**, +2.3094e-6, +5.2284e-6).
- Dual: Yf_j ⪰ 0 (min λ_min = 4.7e-13), Tr = 1, and ‖(I − P_V)Σ_j Φ_jm Yf_j‖_F ≤ 1.4e-16.

**Joint bracket (rigorous* (float), U(1)-false): −1.651e-7 ≤ f_3 ≤ +4.543e-5.** The A36 p = 2 bracket was [−6.047e-6, +4.748e-5]. The lower end is 37 times closer to zero. **The sign is still open.** Three of the four twists are positive. The lower end was still rising by about 7e-8/it at it 12, so about 3 more iterations might cross zero (numeric extrapolation). The run hit its time budget, not a plateau.

**L'(t0) = −L_1 sin t0 − 2 L_2 sin 2t0 (lip37.json):**
- The bound max_{t0} ‖L'(t0)‖_op ≤ ‖L_1‖ + 2‖L_2‖ = 4.197e-4 is proved.
- The sampled maximum over 9 points in [0, π] is 3.355e-4, at t0 = 3π/8 (numeric).

### 2. Exact t0-derivative of G'(t0, 0) (deriv37.json, fourier37.json)
**Structure (proved by construction, from mgap.py, texb22.py, kern.py and build25.py; U(1)-false):**
- The twist enters only through the twisted pair factor's phase e^{i t0 (2a − t)}, with t ≤ T = 6.
- So T_ex(t0) = Σ_{|q|≤6} e^{iq t0} T_q **exactly**: a degree-6 trigonometric polynomial, block-diagonal over charge blocks b.
- With the 7-fold static kernel, G'(t0) = kreal(P_V Re H, P_V Im H), where H = Φ D M D Φ* − (τ/n) I.
- Here M(t0) = (c+1) P_0 − |T|^7/λ_0^7, with modes |λ/λ_0|^7 < cut = 1e-7 dropped.
- P_0 = x_0 x_0* is the Perron projector of block (0,0), and λ_0 = ‖T‖ (checked: λ_0 = ‖T‖ at π/4, no negative eigenvalues).
- Φ is the contraction with φ(q) at link S0 = 0, D = diag(kh), and τ = (cut + 1e-8) NORM2. **All three are t0-independent.**
- This representation reproduces the stored G'(π/4, 0) to max abs error 5.1e-19 (|G'| ≤ 1.5e-4).

**Exact derivative formula (proved; it holds wherever λ_0 is simple and no mode crosses the cut):**
- ∂_{t0}G' = kreal(P_V Re ∂H, P_V Im ∂H), with ∂H = Φ D ∂M D Φ*.
- ∂M = (c+1)(R_0 Ṫ P_0 + P_0 Ṫ R_0) + 7(∂λ_0/λ_0)|T|^7/λ_0^7 − V(F ∘ V*ṪV)V*/λ_0^7, where Ṫ = ∂_{t0}T_ex.
- **Hellmann–Feynman:** ∂λ_0 = x_0* Ṫ x_0.
- **Reduced resolvent:** R_0 = Σ_{k≠0} x_k x_k*/(λ_0 − λ_k), on block (0,0) only, because Ṫ is block-diagonal. Then ∂x_0 = R_0 Ṫ x_0, and ‖∂P_0‖_op = ‖R_0 Ṫ x_0‖ ≤ ‖Ṫ_00‖/(λ_0 − λ_1).
- **Daleckii–Krein:** F_jk is the divided difference of |x|^7.
- On the Perron line the λ term and the DK term cancel, so the eigenvalue c of M is fixed.
- The inner-product and projection factors (Φ, D, P_V, Q) carry no t0-dependence.
- Where a mode crosses the cut, G' jumps by at most cut·‖ΦD‖²_op = 1.4e-6 (proved bound). This jump is absorbed in τ only up to the tail estimate.

**Verification at (π/4, 0) (numeric, U(1)-false):**
- Ṫ was built exactly by texd37.py, using the analytic phase derivative i(2a − t)e^{i t0(2a−t)}. Its central-difference check (h = 1e-4) has relative error 2.5e-9.
- ∂λ_0: Hellmann–Feynman gives −0.64607130209 and finite difference gives −0.64607130107.
- ∂P_0: the finite-difference error is 1.75e-10 against |∂P_0| ≤ 7.3e-2.
- The ∂M finite-difference error is ≤ 5e-20 on three test blocks of size 296.
- **The exact derivative ‖∂_{t0}G'(π/4, 0)‖_op = 5.700e-4**, with spectrum [−5.04e-4, +5.70e-4] and Frobenius norm 2.73e-3. For comparison, the secant from 0 to π/2 has op norm 5.21e-4 and differs from ∂G'(π/4) by 6.1e-5 in op norm. The A34 secant estimate, about 6.0e-4/rad, is confirmed.

**Analytic Lipschitz bound (proved form):** ‖ΦD‖²_op = |φ|²·max kh² = 14, so

L_t_bound = 14 · sup_{t0} [ (c+1)‖Ṫ_00‖_op/(λ_0 − λ_1) + 7‖Ṫ_00‖_op/λ_0 + 7 max_b ‖Ṫ_b‖_F/λ_0 ].

The last term uses the Frobenius DK bound, since |x|^7 is not operator-Lipschitz with constant 7 in op norm. The supremum over t0 needs three quantities:
- sup ‖Ṫ‖: Bernstein gives ‖Ṫ(t0)‖ ≤ 6 sup_s ‖T(s)‖ for the degree-6 polynomial (proved).
- min λ_0: the node values (numeric) are 3.396, 3.129, 2.476 and 1.425 at t0 = 0, π/4, π/2, π.
- min gap: the node values are 1.770, 1.635, 1.305 and 0.806 at the same t0.

At π/4 the three terms are 0.738, 1.445 and 1.564. Their sum times 14 gives 52.5, and even 14‖∂M‖_op = 4.31. **Either way the norm bound is 10⁴–10⁵ times larger than the true 5.7e-4,** because the P_V compression (and the K-real projection) annihilates almost all of ∂H. A norm bound that ignores P_V is useless for covering. The edge needs one of two things:
- (a) a P_V-aware bound, through ‖P_V Φ D R_0‖-type quantities;
- (b) exact ∂G' and a bound on the second derivative, since ∂G' at any t0 costs one 40 s texd build plus a 2 min deriv37 run, with no G' rebuild.

Cell-width estimate (numeric): Lip(G' + L) ≲ 5.7e-4 + 3.4e-4 ≈ 9e-4 per rad, against joint margins of about 1e-6. That gives cells of about 1e-3 rad, so roughly 3e3 cells on [0, π].

**Why the cosine modes decay at 0.72 (fourier37.json, numeric):** the 3-node interpolant ratio ‖A_2‖/‖A_1‖ is 0.39 for T_ex itself (op norm over all blocks; 0.49 in Frobenius norm) and only 0.033 for λ_0(t0), but it is **0.712 for P_0 = x_0 x_0*** and 0.711 for |T|^7/λ_0^7. The latter is dominated by P_0, since (λ_1/λ_0)^7 ≈ 6e-3. So the slow decay comes from the rotation of the Perron vector x_0(t0) (‖A_1(P_0)‖_op = 0.40). The nonlinear spectral projection turns the degree-6 polynomial T_ex(t0) into a function with slowly decaying harmonics; neither T_ex itself nor 1/λ_0 causes it.

### 3. Resources
- Peak RSS: 543 MiB for joint37 (getrusage), 733 MiB for deriv37, 716 MiB for fourier37, about 576 MiB for each texb or texd build, and 290 MiB for lip37.
- MemAvailable stayed at ≥ 10.5 GiB.
- Free disk: /workspace 3.0 GB; /tmp 115 GB after the texb scratch.
- deriv37 failed three times on the 1 GiB address-space cap. The fixes were a scatter-add assembly, H spilled to /tmp, a subset eigh for the Perron FD, and the rebuilt π/4 texb (the A34 data34/tq40 texb file is gone). The final run was started directly with run18.sh.

**Next step.**
1. Resume p = 3 in place from /tmp/ym35/p3 for about 4–6 more iterations. The lower end of −1.65e-7 is still rising, so this would give the first joint edge witness.
2. Bound ∂G' through P_V (the P_V-aware form of the formula above), or bound ∂²G' using the exact ∂G', so that the [0, π] edge can be covered with eigvalsh-only cells.



## Addendum 38 (2026-12-11): first joint p = 3 edge witness on t1 = 0 (all four twists positive, min λ_min = +2.81e-8) and the anatomy of the 10⁴× P_V suppression of ∂_{t0}G' [U(1)-false]

Code is in computations/p2opp_tail_s4_2026_12_10/a18. The new files are:
- joint38.py: a copy of joint37.py that writes joint38_p<P>.json (joint35core.Joint unchanged).
- deriv38.py: the P0 / T7 split of ∂H, the link-sector weights of P_V, and the P_V-aware constant κ_P(t0).
- chain38.sh, chain38b.sh and mon38.sh: drivers and the resource monitor.

Results are in joint38_p3.json and deriv38.json. Logs (*.log, logs/) are .gitignore'd and not committed. Scratch is in /tmp/ym35: the p3 state, the A37 final witnesses in a37final/, and GP38/G1P38.npy. No binaries are committed and no new G' or texb builds were made.

Limits: ulimit -v 1 GiB, OMP_NUM_THREADS=1, nice 19, python3 -P (venv2). Setting: S = 2, c0 = 0.715, t1 = 0, t0 ∈ {0, π/4, π/2, π}, ψ = π/2 (ψ-independent on t1 = 0 by Thm J), K-real n = 2744.

**Deviation from one-heavy-job-at-a-time.** The chain38b.sh wait loop did not catch joint38.py, so deriv38.py started at 07:38:07 PT while joint38.py was still in its final iteration and recheck (it ended about 07:40). The two jobs overlapped for about 2–3 minutes. MemAvailable stayed ≥ 9.0 GiB, and each job stayed under its own 1 GiB cap.

### 1. Joint p = 3 resumed in place: L(t0) = L_0 + L_1 cos t0 + L_2 cos 2t0 (joint38_p3.json; 6 it, 604 s ADMM, 697 s total)
The run resumed from the A37 (Z_j, U_j) state in /tmp/ym35/p3 with ρ = 0.025 (cap 0.025) and a check every 2 iterations. The best witness was saved at every check.

| it | resume (LS) | **1** | 2 | 4 | 6 |
|---|---|---|---|---|---|
| λ_min at t0 = 0 | +2.002e-7 | **+1.125e-7** | +1.703e-8 | −1.595e-7 | −2.980e-7 |
| λ_min at t0 = π/4 | −7.65e-8 | **+2.812e-8** | +1.147e-7 | +2.319e-7 | +2.896e-7 |
| λ_min at t0 = π/2 | +2.274e-6 | **+2.224e-6** | +2.185e-6 | +2.156e-6 | +2.132e-6 |
| λ_min at t0 = π | +5.232e-6 | **+5.212e-6** | +5.136e-6 | +4.980e-6 | +4.931e-6 |
| dual b0 | | 4.740e-5 | 4.701e-5 | 4.596e-5 | **4.432e-5** |

After it 1 the ADMM traded margin between t0 = 0 and t0 = π/4 (a see-saw: π/4 rose by +2.6e-7 while 0 fell by −4.1e-7). The minimum therefore peaked at it 1. **The +5e-7 target was not reached.**

**From-disk recheck of the best witnesses (it 1; rigorous* (float), U(1)-false):**
- ‖P_V L_m‖_F = (1.04e-18, 3.21e-19, 3.53e-19) and max |L_m − L_mᵀ| = 0 for every m.
- ‖L_0‖_op = 6.366e-3, ‖L_1‖_op = 2.854e-4 and ‖L_2‖_op = 9.025e-5.
- Full eigvalsh gives **λ_min(G'_j + L(t_j)) = (+1.1254e-7, +2.8119e-8, +2.2245e-6, +5.2115e-6)** at t0 = (0, π/4, π/2, π).
- The smallest value, +2.81e-8, is about 2.8e3 times the float noise of ≲ 1e-11.
- Dual: Yf_j ⪰ 0 (min λ_min = 4.8e-13), Tr = 1, and ‖(I − P_V)Σ_j Φ_jm Yf_j‖_F ≤ 1.4e-16.

**Joint bracket (rigorous* (float), U(1)-false): +2.812e-8 ≤ f_3 ≤ +4.432e-5.** This is the first single smooth multiplier family L(t0) in V^⊥ that is positive at all four edge twists at once. The A37 bracket was [−1.651e-7, +4.543e-5].

**L'(t0) = −L_1 sin t0 − 2 L_2 sin 2t0:** max_{t0} ‖L'(t0)‖_op ≤ ‖L_1‖ + 2‖L_2‖ = **4.659e-4** (proved).

A covering caveat (numeric): a margin of 2.8e-8 against Lip(G' + L) ≈ 1e-3/rad gives cells of about 3e-5 rad. So this witness certifies the four nodes, not the edge.

### 2. The 10⁴× P_V cancellation in ∂_{t0}G'(π/4, 0) (deriv38.json; numeric unless tagged)
**Setup (proved by construction):**
- P_V = Π1 ⊗ Π1 ⊗ Π1, acting on the three link pairs (i_k, j_k) of an n × n matrix, with n = 14³.
- Π1 is an orthogonal projector on End(R^14) with Π1² = Π1 = Π1ᵀ. Its rank is 55 of 196, and it contains the identity.
- So P_V has rank 55³ = 166375 of 2744², a fraction of 2.21%. A generic matrix keeps √0.0221 = 15% of its Frobenius norm under P_V.

**(a) Split ∂M = ∂M_P0 + ∂M_T7.**
- The Perron part is ∂M_P0 = (c+1)∂P_0 = (c+1)(x v_0* + v_0 x*), with x = R_0 Ṫ v_0 and x ⟂ v_0 (|⟨v_0, x⟩| = 6e-16).
- So ∂H_P0 = (c+1)(a b* + b a*) is **exactly rank 2**, with a = ΦD x and b = ΦD v_0 (‖a‖ = 0.163, ‖b‖ = 0.666, ‖x‖ = ‖∂x_0‖ = 0.430).
- The rest is ∂H_T7 = ∂H − ∂H_P0 = −ΦD ∂(|T|^7/λ_0^7) DΦ*.

| matrix | ‖·‖_op before P_V | ‖P_V ·‖_op (after kreal) | op suppression | F suppression | VVV share of ‖·‖_F² |
|---|---|---|---|---|---|
| ∂H_P0 | 0.2041 | 4.460e-3 | 46× | 14× | 0.53% |
| ∂H_T7 | 0.1451 | 3.959e-3 | 37× | 12× | 0.74% |
| ∂H (sum) | 0.0606 | **5.700e-4** | 106× | 29× | 0.12% |
| H_P0 = (c+1) b b* | 0.7618 | 9.919e-3 | 77× | 20× | 0.26% |
| H_T7 | 0.5158 | 8.592e-3 | 60× | 16× | |

- After P_V the two parts are almost exactly opposite: cos∠(P_V∂H_P0, P_V∂H_T7) = **−0.99951** in Frobenius inner product.
- **Answer to (a): both happen.** Each part is crushed individually by about 40× in op norm, and the two survivors then cancel each other by another 14.8× ((4.460e-3 + 3.959e-3)/5.700e-4). The recombined op norm, 5.70045e-4, reproduces A37 exactly.
- **G' itself has the same structure.** P_V H_P0 and P_V H_T7 have op norms near 1e-2 and cos = −0.99965, and they sum to op norm 1.33e-3. The suppression is not special to the derivative. G' is a small residual of a P_V-compressed Perron-versus-|T|^7 near-cancellation.
- **Why they cancel (proved identity):** |T|^7/λ_0^7 = P_0 + R with R = Σ_{k≥1}(λ_k/λ_0)^7 P_k. Hence M = c P_0 − R and ∂M = c ∂P_0 − ∂R. The surviving 5.7e-4 is the P_V-image of c ∂P_0 − ∂R. Splitting into P_0 and T7 adds and subtracts the same (c+1)∂P_0 inside each part.

**Exact factorization of the A37 slack.** The A37 bound 14‖∂M‖_op = 4.31 overshoots the true value by 7.56e3 = 12.3 × 41.6 × 14.8:
- 12.3×: the ΦD sandwich. The bound |φ|²·max kh² = 14 versus the actual ‖∂H_P0‖ + ‖∂H_T7‖ = 0.349, because kh decays over most of the support.
- 41.6×: P_V acting on each part separately (0.349 → 8.42e-3).
- 14.8×: the P0 / T7 cancellation that survives P_V (8.42e-3 → 5.70e-4).

**(b) How P_V acts on ΦD (link-sector weights, an orthogonal decomposition whose shares sum to 1).**
- ∂H puts **74.7% of its ‖·‖_F² in the all-perp sector ppp**, 11.9% in ppV, and only **0.12% in VVV**. That is 18× below the 2.21% of a generic matrix.
- For ∂H_P0 and ∂H_T7 separately the VVV share is 0.53% and 0.74%, so the cancellation takes place mostly inside VVV.
- The weights are spread smoothly over the mixed sectors (pVV 1.0%, VpV 1.1%, VVp 0.5%, pVp 5.6%, Vpp 5.1%). No single link carries the suppression.
- The rank-1 vectors a and b (and ΦD's range in general) are mostly orthogonal to range(Π1) on every link.
- The P_V-aware constant κ_P(t0) = ‖y ↦ P_V(ΦD y b*)‖_{2→F} (y on block (0,0), b = ΦD v_0(t0)) was found by power iteration, with the Rayleigh quotient converged to 1e-9 relative:

| t0 | 0 | π/4 | π/2 | π |
|---|---|---|---|---|
| κ_P | 0.02953 | 0.02948 | 0.02925 | 0.02478 |
| unprojected max|vals|·‖b‖ | 0.661 | 0.666 | 0.687 | 0.793 |
| λ_0 | 3.396 | 3.129 | 2.476 | 1.425 |
| gap λ_0 − λ_1 | 1.770 | 1.635 | 1.305 | 0.806 |

So P_V shrinks the Perron sandwich by 22–32×, and κ_P is almost twist-independent.

**(c) P_V-aware bound.**
- **Proved inequality:** ‖P_V ∂H_P0‖_op ≤ ‖P_V ∂H_P0‖_F ≤ 2(c+1) κ_P ‖∂x_0‖ ≤ 2(c+1) κ_P ‖Ṫ_00‖_op/(λ_0 − λ_1). kreal is a Q-rotation followed by a block restriction, so it is nonexpansive in op and F norm.
- **At π/4 (κ_P numeric):** the bound is 0.0435 with the exact ‖∂x_0‖ and 0.0938 via the gap (‖Ṫ_00‖_op = 1.517). The true value is 4.46e-3, and the A37 analogue (c+1)·14·‖Ṫ_00‖/gap is 22.3. That makes the bound 238× sharper than A37 but still 21× above the truth.
- **Triangle floor:** any bound that treats the P0 and T7 parts separately is at least ‖P_V∂H_P0‖ + ‖P_V∂H_T7‖ = 8.42e-3, which is 14.8× above the true 5.70e-4. **A useful analytic L_t must keep c∂P_0 − ∂R together.**
- **Across [0, π]:** κ_P/gap rises from 0.0167 (t0 = 0) to 0.0307 (t0 = π). ‖Ṫ_00‖ is known only at π/4 (no texd builds at the other nodes this round), so the full-edge P0-part bound would need Bernstein (‖Ṫ‖ ≤ 6 sup‖T‖).
- **So no P_V-aware analytic L_t for the full ∂G' is proved yet.** The best available rigorous* route remains the exact ∂G' at nodes plus a bound on ∂²G'.

### 3. Resources
- Peak RSS: 543 MiB for joint38 (getrusage) and 653–659 MiB for deriv38.
- MemAvailable stayed ≥ 9.0 GiB (minimum in mon38.log) and was 11.7–12.5 GiB at the end.
- Free disk: /workspace 2.7 GB; /tmp 115 GB.
- Wall time: 697 s for joint38 and 275 s for deriv38.

**Next step.**
1. Break the 0 / π/4 see-saw. Options are a larger family, p = 4 (+ L_3 cos 3t0), or a max-min step weighted toward the binding twist. The aim is to lift the joint minimum from 2.8e-8 to ≳ 1e-6.
2. Bound P_V ΦD(c∂P_0 − ∂R)DΦ* jointly, for example with a κ-type constant for the combined reduced-resolvent / Daleckii–Krein operator. Alternatively bound ∂²G' through the exact ∂G' formula, so the edge can be covered with eigvalsh-only cells.


## Addendum 39 (2026-12-11): joint t1 = 0 edge margin lifted 76× to min λ_min = +2.13e-6 (p = 3) / +2.24e-6 (p = 4) by a primal worst-twist ascent; M = c P_0 − R split of ∂_{t0}G'; proved chord-interpolation Weyl bound with numeric ‖∂²_{t0}G'(π/4, 0)‖_op = 5.897e-4 ⇒ ~27–38 edge cells instead of ~750 [U(1)-false]

Code is in computations/p2opp_tail_s4_2026_12_10/a18. The new files are:
- joint39.py: a primal max-min ascent with a trust region in the degenerate bottom subspace (replaces the ADMM for this round). RECHECK_ONLY=1 re-checks a saved witness from disk.
- deriv39.py: the c P_0 / R split through P_V, ‖R‖ and ‖∂R‖, and G'_full at π/4 + {0, ±1e-4, ±2e-4} for second differences.
- chain39a.sh and chain39b.sh: strictly serial drivers. Every job ran through run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python3 -P (venv2), with peak RSS and MemAvailable logged.

Results are in joint39_p3.json, joint39_p4.json (re-check-only rerun), joint39_p4_loop.json (trials parsed from the first p = 4 log), deriv39.json and grid39.json. Logs are not committed. Scratch is in /tmp/ym35: a39p3/ and a39p4/ (Lbest*.bin), tp39/ and tm39/ (texb at π/4 ± 2e-4, 0), and Gf39_*.npy, GcP39.npy, dG39.npy. No binaries are committed.

Setting: S = 2, c0 = 0.715, t1 = 0, t0 ∈ {0, π/4, π/2, π}, ψ = π/2 (ψ-independent on t1 = 0 by Thm J), K-real n = 2744.

**Serial execution.** No jobs overlapped this round (the A38 overlap is fixed). The jobs ran one after another: joint39 p3 (07:50:59–07:57:38 PT), joint39 p4 (–08:00:54), texb39p (08:00:56–08:01:52), texb39m (–08:02:48), deriv39 (–08:08:03), then the p4 re-check (–08:09:31).

### 0. Disk
- /workspace: 3.0 GB free of 125 GB (98% used). /tmp: 111 GB free.
- The largest /workspace users are push_wt 37G (almost all of it computations/), ymmc 29G, backchain_wt 7.0G, ym_seedgap 6.3G and openai_existence 5.3G. Nothing outside /tmp was deleted.
- Free space on /workspace rose from 2.7 GB to 3.0 GB since A38, so nothing there is growing.
- All A39 scratch (≈ 0.9 GB) is in /tmp/ym35. The A39 direction scratch B*.bin was deleted after the runs.

### 1. Joint edge margin

**Why A38 see-sawed (diagnosis from joint38_p3.json).**
- ρ was pinned at its cap of 0.025 while rp/rd = 31.5, 30.7, 28.7, 26.8. The balance rule asks for 2ρ whenever rp > 10 rd, so the ADMM was held far from balance.
- With α = 1.7 over-relaxation and an unconverged dual (min λ(Y_j) ≈ −1.2e-4 before the δ-shift), the least-squares primal extraction L = −(ΦᵀΦ)⁻¹Φᵀ[(I − P_V)(G_j + ρU_j)] shifted mass between t0 = 0 and π/4 at every check.
- This was an **ADMM artefact, not p = 3 being near its optimum.** The duality gap was [2.8e-8, 4.43e-5], and the primal ascent below gained 76× in four accepted steps.

**Method (joint39.py).** Validity of any witness does not depend on the method: any L_m ∈ V^⊥ gives a valid lower bound.
1. At the current L, take the bottom K = 10 eigenpairs (ev_j, V_j) of S_j = G_j + L(t_j).
2. Form 8 directions B_{i,a} = (I − P_V)(v_a v_aᵀ)/‖·‖_F (twist i, a < 2) and their compressions C_{j,d} = V_jᵀ B_d V_j.
3. Maximise the concave model min_j λ_min(diag ev_j + Σ_{d,m} β_{d,m} Φ_{jm} C_{j,d}) over ‖β‖_2 ≤ r by projected soft-min super-gradient ascent.
4. Take the exact step L_m += Σ_d β_{d,m} B_d. Accept it if the exact min_j λ_min rises (then r ← 2r); otherwise r ← r/4.

The model handles degenerate bottom clusters exactly, which is first-order degenerate perturbation theory. The predicted values matched the exact ones to 1–16%.

**1a. p = 3, warm start from the A38 best witness (/tmp/ym35/p3/Lbest*), 330 s budget.**

| trial | r | model | exact min | t0 = 0 | π/4 | π/2 | π | |
|---|---|---|---|---|---|---|---|---|
| start (A38) | | | 2.812e-8 | 1.125e-7 | 2.812e-8 | 2.224e-6 | 5.212e-6 | |
| 1 | 2e-6 | 1.543e-6 | 1.489e-6 | 1.489e-6 | 1.502e-6 | 3.066e-6 | 5.275e-6 | acc |
| 2 | 4e-6 | 1.719e-6 | 1.450e-6 | | | | | rej |
| 3 | 1e-6 | 1.614e-6 | 1.592e-6 | | | | | acc |
| 4 | 2e-6 | 1.777e-6 | 1.697e-6 | | | | | acc |
| 5 | 4e-6 | 2.051e-6 | 1.986e-6 | | | | | acc |
| 6 | 8e-6 | 2.156e-6 | **2.128e-6** | 2.169e-6 | 2.128e-6 | 3.282e-6 | 3.908e-6 | acc |

**Re-check from disk (rigorous* (float), U(1)-false):**
- Full eigvalsh gives λ_min(G_j + L(t_j)) = **+2.1686e-6, +2.1275e-6, +3.2818e-6, +3.9075e-6**, so **min = +2.1275e-6**. That is 76× the A38 value and above the +1e-6 target.
- ‖P_V L_m‖_F = 1.17e-18, 3.3e-19, 3.5e-19. The L_m are exactly symmetric.
- ‖L_0‖_op = 6.366e-3, ‖L_1‖_op = 2.854e-4, ‖L_2‖_op = 9.023e-5. These barely moved from A38: the step norms were ~1e-6.
- Proved trig bounds: max‖L'‖_op ≤ ‖L_1‖ + 2‖L_2‖ = **4.658e-4** and max‖L''‖_op ≤ ‖L_1‖ + 4‖L_2‖ = **6.463e-4**.
- **Dual, re-verified from disk (rigorous* (float)):** the A38 certificate Yf = (Ybest + δI)/Tr with δ = 1.203e-4 has min λ(Yf_j) = 4.83e-13 ≥ 0 and V^⊥ leakage ‖(I − P_V)Σ_j Φ_{jm} Yf_j‖_F = 1.4e-16, 6.9e-17 and 4.7e-17. This gives **f_3 ≤ 4.432e-5**.
- **Hence f_3 ∈ [+2.128e-6, +4.432e-5]** (rigorous* (float)). The dual was not improved this round, since the primal method gives no dual.
- **The ascent had not plateaued.** Each accepted step gained 1–5e-7 when the budget ran out.
- Twist-specific note: after the last step the binding pair is t0 = 0 and π/4 together (2.17e-6 / 2.13e-6). The margin at π was spent from 5.2e-6 down to 3.9e-6.

**1b. p = 4 (L_3 cos 3t0 added, L_3 = 0 start, warm start from the 1a witness), 200 s budget.**
- Three trials, all accepted: 2.190e-6, 2.234e-6, **2.241e-6**.
- The loop finished, but the first run's disk re-check hit the 1 GiB cap: L and Lb were both resident when it allocated inside kreal. It was rerun as a re-check only (RECHECK_ONLY=1, one L_m resident at a time, peak 491 MiB).
- **Re-check from disk (rigorous* (float), U(1)-false):**
  - λ_min = **+2.2726e-6, +2.2412e-6, +3.3858e-6, +5.3745e-6**, so **min = +2.2412e-6**.
  - ‖P_V L_m‖_F ≤ 1.27e-18, and the L_m are symmetric.
  - ‖L_m‖_op = 6.366e-3, 2.854e-4, 9.020e-5 and **‖L_3‖_op = 9.73e-7** (‖L_3‖_F = 1.63e-6).
  - Proved bounds: max‖L'‖_op ≤ ‖L_1‖ + 2‖L_2‖ + 3‖L_3‖ = **4.687e-4** and max‖L''‖_op ≤ ‖L_1‖ + 4‖L_2‖ + 9‖L_3‖ = **6.549e-4**.
- **Reading:** the +1.1e-7 over p = 3 cannot be credited to the cos 3t0 mode. ‖L_3‖ is about 1e-6, and the p = 3 ascent was still climbing at a similar rate, so the gain is mostly three more ascent steps.
- On 4 twists, p = 4 decouples: Φ is 4×4 and invertible, so L(t_j) can be set independently and f_4 = min_j f_single(t_j). The cost of using that freedom shows up in ‖L_3‖, and so far it is negligible.
- **No p = 4 dual was computed.** A p = 4 dual needs each Y_j ∈ V separately.

### 2. Derivative structure and second derivative at (π/4, 0)

**2a. M = c P_0 − R split (proved identity from A38; numbers are numeric).**
- With ∂H_{cP0} = c(ab* + ba*) and ∂H_R = ∂H_{cP0} − ∂H, P_V∂H_{cP0} − P_V∂H_R = ∂G' holds to 2.9e-19 (op norm, linearity check). The recombined ‖∂G'‖_op is 5.70045e-4, as in A37/A38.

| | unprojected ‖·‖_op | ‖P_V ·‖_op | ‖P_V ·‖_F | suppression (op) |
|---|---|---|---|---|
| ∂H_{cP0} = c ΦD ∂P_0 DΦ* | 0.0851 | **1.859e-3** | 8.06e-3 | 46× |
| ∂H_R = ΦD ∂R DΦ* | 0.0293 | **1.359e-3** | 5.41e-3 | 22× |
| ∂H = difference | 0.0606 | 5.700e-4 | | 106× |

- cos_F(P_V∂H_{cP0}, P_V∂H_R) = **+0.9953**. They enter with opposite signs, so this is still cancellation.
- Triangle floor: ‖P_V∂H_{cP0}‖ + ‖P_V∂H_R‖ = 3.22e-3, which is **5.65×** above ‖∂G'‖ (A38's P0/T7 floor was 8.42e-3, i.e. 14.8×).
- **Answer:** removing the artificial (c+1)∂P_0 self-cancellation buys 2.6×. A genuine 5.65× cancellation between c∂P_0 and ∂R remains after P_V. Neither part is negligible: after P_V they are 1.86e-3 and 1.36e-3.
- **Size of R and ∂R** (all charge blocks, t0 = π/4):
  - ‖R‖_op = 0.1409 = 0.7559⁷. It is attained in block (1, −1), not in the Perron block, where (λ_1/λ_0)⁷ = 0.477⁷ = 5.6e-3.
  - ‖∂R‖_op = **0.0667** (max over blocks; 3.07e-3 in the Perron block).
  - For comparison, ‖c ∂P_0‖_op = 0.3076 (‖∂P_0‖ = ‖∂x_0‖ = 0.4302) and ‖∂(|T|⁷/λ_0⁷)‖_op = 0.430.
  - So c∂P_0 is 4.6× larger than ∂R before P_V, but only 1.37× larger after it: P_V crushes the Perron part harder.
- **P_V-aware bound on the parts:**
  - ‖P_V∂H_{cP0}‖_op ≤ 2cκ_P‖∂x_0‖ = **0.0181** (proved inequality, κ_P = 0.02948 numeric), or 0.0391 via the gap. The truth is 1.86e-3, so this is 9.8× loose.
  - ‖P_V∂H_R‖_op ≤ ‖ΦD‖²‖∂R‖_op = 14 × 0.0667 = **0.933**. This is the A37-type crude bound with the same op-norm premise for P_V. The truth is 1.36e-3, so this is 686× loose.
  - The total, 0.951, is 4.5× sharper than the A37 bound of 4.31 but still 1.7e3× above ‖∂G'‖. **The R part now dominates the slack.** It needs a κ_R-type P_V-aware constant for the non-Perron Daleckii–Krein part, block by block, with (1, −1) the worst block.

**2b. Chord-interpolation Weyl bound (proved).**
- Statement: let A ∈ C²([a, b]; Herm) with A(a) ⪰ mI and A(b) ⪰ mI. Then for every t ∈ [a, b], λ_min(A(t)) ≥ m − ((b − a)²/8)·sup_{[a,b]}‖A''‖_op.
- Proof: write t = (1 − θ)a + θb. The linear interpolation error is E(t) = A(t) − (1 − θ)A(a) − θA(b) = −∫_a^b k(t, s)A''(s) ds, with the Peano kernel k ≥ 0 and ∫k = θ(1 − θ)(b − a)²/2. Hence ‖E(t)‖_op ≤ ½θ(1 − θ)(b − a)² sup‖A''‖ ≤ ((b − a)²/8) sup‖A''‖. Since (1 − θ)A(a) + θA(b) ⪰ mI, Weyl's inequality gives the claim. ∎
- So for cells of width h with A(t_k) ⪰ mI at every grid point, λ_min ≥ 0 on the edge as soon as h ≤ h_2 = √(8m/L_2) with L_2 ≥ sup‖G''‖ + sup‖L''‖. Taking h ≤ √(4m/L_2) keeps λ_min ≥ m/2.

**‖∂²_{t0}G'(π/4, 0)‖_op (numeric).**
- Method: G'_full(t0) = kreal(P_V ΦD M_full DΦ*), with M_full = cP_0 − R. No 1e-7 mode cut and no τ shift are applied, because the cut family is not C². It was evaluated at π/4 + {0, ±1e-4 (A37 tp37/tm37), ±2e-4 (new texb39p/m)}.
- Results:
  - Central second difference: ‖D²_δ‖_op = **5.8970379e-4** at δ = 1e-4 and 5.8970210e-4 at δ = 2e-4. ‖D²_{1e-4} − D²_{2e-4}‖_op = 1.7e-9 (3e-6 relative). Richardson gives 5.89704e-4. ‖D²‖_F = 2.37e-3.
  - First-difference check: ‖(G'(+δ) − G'(−δ))/2δ − ∂G'_exact‖_op = 1.07e-12, which confirms the pipeline against the A37 analytic formula.
  - Smooth versus certified family at π/4: ‖G'_full − G1.bin‖_op = 1.15e-8, the effect of the cut and τ. That is 0.5% of the margin.
- **‖G''‖_op = 5.90e-4 is comparable to the proved ‖L''‖_op ≤ 6.46e-4 (p = 3).** Both terms matter.

**Grid counts (numeric: ‖G''‖ and ‖G'‖ at π/4 stand in for the sup over [0, π]; grid39.json):**

| family | m | L_2 = ‖G''‖ + ‖L''‖ bound | h_2 = √(8m/L_2) | **N_2 = ⌈π/h_2⌉** | N_2 (keep m/2) | L_1 = ‖G'‖ + ‖L'‖ bound | **N_1 = ⌈πL_1/(2m)⌉** |
|---|---|---|---|---|---|---|---|
| p = 3 | 2.128e-6 | 1.236e-3 | 0.1173 | **27** | 38 | 1.036e-3 | **765** |
| p = 4 | 2.241e-6 | 1.245e-3 | 0.1200 | **27** | 38 | 1.039e-3 | **729** |

- The second-order route needs 28× fewer cells, and the gap widens as m grows (N_2 ∝ m^{−1/2}, N_1 ∝ m^{−1}).
- **Caveats (honest):**
  1. The joint family is certified only at the 4 nodes. λ_min(G'(t) + L(t)) at the ~27–38 intermediate grid points is unknown and must be computed: one texb build plus G' plus eigvalsh each, about 2.5 min per point.
  2. sup_{[0,π]}‖G''‖ is replaced by its value at π/4. A rigorous* edge needs ‖G''‖ at every cell, or an analytic bound.
  3. The certified (cut + τ) family must be related to the smooth one, numerically 1.15e-8 at π/4.

### 3. Resources (run18.sh logs, VmRSS sampled every 2 s)

| job | wall | peak RSS | min MemAvailable |
|---|---|---|---|
| joint39 p3 (+ dual re-check) | 396 s | 848 MiB | 10.3 GiB |
| joint39 p4 loop (re-check hit the 1 GiB cap) | 196 s | 830 MiB | 11.9 GiB |
| joint39 p4 re-check only | 41 s | 491 MiB | 11.4 GiB |
| texb39p / texb39m | 56 / 56 s | 586 MiB | 12.6 GiB |
| deriv39 | 314 s | 776 MiB | 11.3 GiB |

### Next step
1. **Cover the whole edge (ψ-free by Thm J):** evaluate λ_min(G'(t_k) + L(t_k)) and ‖G''(t_k)‖ (with ±δ builds) on a 38-point grid t_k = kπ/38. This takes about 1.5–2 h, strictly serially. If the joint family dips anywhere, add those nodes to the joint ascent. All four nodes already have ≥ 2.1e-6 of slack.
2. Keep the primal ascent going for 2–3 more budgets. It was still gaining about 1e-7 per step, and m enters N_2 as m^{−1/2}.
3. Find a κ_R-type P_V-aware constant for ∂R. The worst block is (1, −1) with ‖R‖ = 0.756⁷. This would make the ∂G' (and then ∂²G') bound analytic instead of pointwise.

## Addendum 40 (2026-12-11): the A39 joint p = 3 witness fails out of sample on the uniform 9-node t1 = 0 grid (min λ_min = −1.67e-5 at t0 = 3π/4); 9-node primal ascent recovers part of it but stays negative: −1.00e-5 (p = 3) / −5.91e-6 (p = 4); node second differences show ‖G''‖ rising to 2.63e-3 near t0 = π (4.5× the π/4 value); P_V-aware κ_R = 0.128 cuts the ∂R bound 40× to 0.0232 [U(1)-false]

Code is in computations/p2opp_tail_s4_2026_12_10/a18. The new files are:
- mkG40.py: certified G'(kπ/8, 0) = sym(Gp(ψ = π/2)) from a build25 K-real build (cut + τ), written to /tmp/ym35/grid8.
- eval40.py: full eigvalsh of a cos-family witness at all 9 nodes, plus node first/second differences of G'.
- joint40.py: joint39.py primal worst-twist ascent on the 9-node grid, with the disk re-check at the end.
- deriv40.py: P_V-aware constants κ_B for ∂R, block by block and global, by power iteration.
- chain40a.sh, chain40b.sh, chain40c.sh: strictly serial drivers. Every job ran through run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python3 -P (venv2), with peak RSS and MemAvailable logged.

Results are in build25_g8k{1,3,5,6,7}.json, eval40_a39p3.json, joint40_p3.json, joint40_p4.json and deriv40.json. Logs (logs/*40*, chain40{a,b,c}.out) are not committed. Scratch is in /tmp/ym35: grid8/ (G{1,3,5,6,7}.bin and build dirs), a40p3/ and a40p4/ (Lbest*.bin, B*.bin), and dR40_*.npy. No binaries are committed.

Setting: S = 2, c0 = 0.715, t1 = 0, t0 ∈ {kπ/8 : k = 0..8}, ψ = π/2 (ψ-independent on t1 = 0 by Thm J), K-real n = 2744.

**Serial execution.** The jobs ran strictly one after another with no overlap: chain40a builds (08:15:45–08:31:29 PT), eval40_a39p3 (08:31:30–08:32:26), joint40 p = 3 (08:32:26–08:42:46), joint40 p = 4 (08:44:44–09:00:46), deriv40 (09:00:46–09:02:48). All exit codes were 0.

### 0. Disk
- /workspace: 3.0 GB free of 125 GB (98% used), unchanged since A39. /tmp: 98 GB free. /tmp/ym35 holds 25 GB of scratch.
- Nothing outside /tmp was deleted.

### 1. New certified nodes k = 1, 3, 5, 6, 7 (build25_g8k*.json)

| k | t0 | λ_0 | m_modes | K leakage (fro, max) | asym max | offgrid recon rel |
|---|---|---|---|---|---|---|
| 1 | π/8 | 4512.12 | 145 | 7.98e-18 | 1.29e-19 | 8.1e-16 |
| 3 | 3π/8 | 1460.22 | 145 | 8.35e-18 | 1.22e-19 | 6.4e-16 |
| 5 | 5π/8 | 185.07 | 152 | 9.47e-18 | 1.15e-19 | 1.4e-15 |
| 6 | 3π/4 | 55.30 | 163 | 1.06e-17 | 1.46e-19 | 9.8e-16 |
| 7 | 7π/8 | 19.08 | 170 | 1.23e-17 | 2.13e-19 | 1.5e-15 |

- The builds have the same quality as the existing A35 nodes k = 0, 2, 4, 8 (rigorous* (float), U(1)-false).
- λ_min(G'(t_k, 0)) alone (no witness) is −1.195e-4, −1.196e-4, −1.198e-4, −1.203e-4, −1.210e-4, −1.220e-4, −1.229e-4, −1.203e-4, −1.108e-4 for k = 0..8 (numeric).

### 2. Out-of-sample test of the A39 p = 3 witness (eval40_a39p3.json)

Full eigvalsh of G'_k + L_A39(t_k), k = 0..8 (rigorous* (float), U(1)-false):

| k | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| t0 | 0 | π/8 | π/4 | 3π/8 | π/2 | 5π/8 | 3π/4 | 7π/8 | π |
| λ_min | +2.169e-6 | +1.840e-6 | +2.128e-6 | **−1.180e-7** | +3.282e-6 | **−6.649e-6** | **−1.666e-5** | **−1.047e-5** | +3.908e-6 |

- The four in-sample nodes k = 0, 2, 4, 8 reproduce A39 (+2.169e-6, +2.128e-6, +3.282e-6, +3.908e-6).
- **Out of sample the witness fails at 4 of the 5 new nodes.** The worst is t0 = 3π/4 with **−1.6655e-5**, which is 7.8× the A39 in-sample margin.
- **Consequence:** A39's claim "all four t1 = 0 twists positive" remains correct as a statement about those 4 nodes. It does **not** extend to the edge. No joint family is yet known to be positive at all 9 nodes.
- The dip is on the right half of the edge, where G' varies fastest (see §4).

### 3. 9-node primal worst-twist ascent (joint40)

**3a. p = 3, warm start from the A39 p = 3 witness, 600 s budget, R0 = 8e-6.**

| trial | r | model | exact min | k = 6 (3π/4) | |
|---|---|---|---|---|---|
| start (A39 p3) | | | −1.6655e-5 | −1.6655e-5 | |
| 1 | 8e-6 | −1.200e-5 | −1.202e-5 | −1.202e-5 | acc |
| 2 | 1.6e-5 | −1.089e-5 | −1.127e-5 | −1.127e-5 | acc |
| 3 | 3.2e-5 | −9.659e-6 | **−1.002e-5** | −1.002e-5 | acc |
| 4 | 6.4e-5 | −8.750e-6 | −2.308e-5 | | rej |

**Disk re-check in joint40_p3.json (full eigvalsh at all 9 nodes; rigorous* (float), U(1)-false):**
- λ_min = +1.697e-6, +1.040e-6, +1.474e-6, −7.078e-7, −8.084e-7, −3.563e-6, **−1.002e-5**, −5.661e-6, −6.829e-6.
- **min = −1.0015e-5** at t0 = 3π/4. Only 3 of 9 nodes are positive.
- ‖P_V L_m‖_F = 1.33e-18, 3.39e-19, 3.55e-19. The L_m are exactly symmetric.
- ‖L_m‖_op = 6.3661e-3, 2.8538e-4, 9.0201e-5. Proved trig bounds: max‖L'‖_op ≤ **4.658e-4** and max‖L''‖_op ≤ **6.462e-4**.

**3b. p = 4, warm start from the A40 p = 3 best (L_3 = 0), 900 s budget.**
- 10 trials, 7 accepted. The exact min went −1.0015e-5 → −9.008e-6 → −8.614e-6 → −8.055e-6 → −7.739e-6 → −6.780e-6 → −6.548e-6 → **−5.908e-6**. Steps with r = 3.2e-5 were rejected three times, so the ascent cycled r between 8e-6, 1.6e-5 and 3.2e-5.

**Disk re-check in joint40_p4.json (rigorous* (float), U(1)-false):**
- λ_min = +1.000e-6, +1.904e-6, +1.468e-6, +8.061e-7, −1.722e-8, −2.578e-6, **−5.908e-6**, −2.999e-6, +1.444e-7.
- **min = −5.9076e-6** at t0 = 3π/4. 5 of 9 nodes are positive.
- ‖P_V L_m‖_F ≤ 1.73e-18. The L_m are exactly symmetric.
- ‖L_m‖_op = 6.3661e-3, 2.8536e-4, 9.0207e-5, **‖L_3‖_op = 5.922e-6**. Proved trig bounds: max‖L'‖_op ≤ **4.835e-4** and max‖L''‖_op ≤ **6.995e-4**.

**Reading (conjectural in part):**
- The worst node stayed at t0 = 3π/4 throughout, and each step bought only about 0.5–1e-6 there.
- The p = 4 gain over p = 3 is 4.1e-6, and ‖L_3‖ grew to 5.9e-6. Unlike A39's 4-node case, cos 3t0 is now doing real work, because 9 nodes constrain the cos family more strongly.
- **No bracket is claimed for the 9-node optimum.** Both runs were still improving when their budgets ran out, and no dual was computed for the 9-node problem.

### 4. Edge profile of ‖G''‖ and the implied chord grid N_2

**Node second differences (eval40_a39p3.json, numeric):** ‖G'_{k+1} − 2G'_k + G'_{k−1}‖_op / h², h = π/8. This is the hat-kernel average of G'' on [t_{k−1}, t_{k+1}], not a sup. Cut + τ jitter is ~7e-8.

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| ‖D²_k G'‖ | 5.803e-4 | 5.765e-4 | 5.726e-4 | 5.821e-4 | 6.813e-4 | 1.231e-3 | **2.629e-3** |

- Node first differences ‖G'_{k+1} − G'_k‖/h: 5.403e-4, 5.572e-4, 5.771e-4, 6.014e-4, 6.290e-4, 6.446e-4, 7.580e-4, **1.336e-3**.
- For k ≤ 4 the profile agrees with the A39 point value ‖G''(π/4, 0)‖ = 5.897e-4. Near t0 = π it is **4.46× larger** (2.629e-3), so A39's use of the π/4 value as a stand-in for sup_{[0,π]}‖G''‖ was not conservative.
- These are certified (cut + τ) G', not the smooth G'_full of A39 §2b. The two differ by 1.15e-8 at π/4.

**N_2 (proved chord bound from A39 §2b; numeric inputs):**
- **With the new 9-node minimum m < 0 (−1.0015e-5 for p = 3, −5.9076e-6 for p = 4), h_2 = √(8m/L_2) is undefined and no chord covering certifies the edge.** N_2 is not determined until a family with m > 0 at all 9 nodes exists.
- For scale only: if the A39 4-node margin m = 2.128e-6 (p = 3) / 2.241e-6 (p = 4) held at all 9 nodes, using max_k‖D²_k G'‖ = 2.629e-3 as ‖G''‖ would give:
  - p = 3: L_2 = 3.276e-3, h_2 = 0.0721, **N_2 = 44** (62 to keep m/2).
  - p = 4: L_2 = 3.284e-3, h_2 = 0.0739, **N_2 = 43** (61 to keep m/2).
  - A39 quoted 27 (38) using ‖G''‖ at π/4.
- The 9-node spacing h = π/8 = 0.393 is itself ~5× coarser than that h_2.

### 5. P_V-aware constant for ∂R at (π/4, 0) (deriv40.json)

- Setup: Ψ_B(Y) = P_V(Σ_{b∈B} X_b Y_b X_b*), with κ_B = ‖Ψ_B‖_{F→F}. Then ‖P_V∂H_{R,B}‖_op ≤ κ_B‖∂R_B‖_F (proved inequality, U(1)-false).
- κ_B is estimated by power iteration on Ψ_BΨ_B* (numeric). The Rayleigh quotients increase, so each iterate is a **lower** estimate of κ_B. The resulting "bounds" are therefore numeric, not certified upper bounds.

| B | κ_B | iters | rel. last step |
|---|---|---|---|
| (1, −1) | 0.03836 | 12 | 2.3e-3 |
| (−1, 1) | 0.03830 | 12 | 3.4e-3 |
| (1, −1) + (−1, 1) | 0.05284 | 6 | 3.1e-2 |
| all blocks | **0.12773** | 8 | 6.5e-3 |

- For comparison, the unprojected constant for (1, −1) is 0.4727, so P_V gains ~12× on that block.

**Truth (numeric):**
- ‖P_V∂H_R‖_op = 1.359e-3, as in A39.
- The (1, −1) + (−1, 1) part alone is only 2.641e-4. The remaining blocks give 1.307e-3.
- So although ‖R‖ and ‖∂R‖ are dominated by the (±1, ∓1) blocks (‖∂R‖_op = 0.0667 there, ≤ 3.07e-3 elsewhere), **after P_V the rest of the blocks dominate ∂R**. Block-local sharpening of (1, −1) alone does not help.

**Bounds (numeric):**
- ‖∂R‖_F (all blocks) = 0.1819. The global bound is κ_all‖∂R‖_F = **0.02323**, versus the A39 crude bound 0.9332: **40.2× sharper**, and 17.1× above the truth 1.359e-3.
- The split bound κ_pm‖∂R_pm‖_F + 14‖∂R_rest‖_op = 0.00678 + 0.9332 = 0.940 is worse, because the rest is still crude.
- Total: cP_0 part 0.01814 + R part 0.02323 = **0.04137**, versus A39's 0.9514 (23.0× sharper). It is still **72.6×** above ‖∂G'‖_op = 5.700e-4, because of the c∂P_0 − ∂R cancellation after P_V (A39: 5.65×).

### 6. Resources (run18.sh logs, VmRSS sampled every 2 s)

| job | wall | peak RSS | min MemAvailable |
|---|---|---|---|
| texb40 k = 1, 3, 5, 6, 7 | 54–64 s each | 573 MiB | 11.0 GiB |
| build40 k = 1, 3, 5, 6, 7 | 110–150 s each | 614 MiB | 10.3 GiB |
| mkG40 (5 runs, 2–4 s each) | 2–4 s | 189 MiB (k = 3) | 11.6 GiB |
| eval40_a39p3 | 56 s | 233 MiB | 12.2 GiB |
| joint40 p = 3 | 620 s | 658 MiB | 11.2 GiB |
| joint40 p = 4 | 962 s | 714 MiB | 8.7 GiB (one sample at 08:47:22; otherwise ≥ 10.9 GiB) |
| deriv40 | 122 s | 684 MiB | 10.0 GiB |

- Peak RSS over the round was 714 MiB, under the 1 GiB cap.

### Next step
1. **Make the 9 nodes non-negative first.** Continue the 9-node p = 4 ascent (warm start from /tmp/ym35/a40p4), and try p = 5. The worst node is t0 = 3π/4. Only after min_k λ_min > 0 does a chord grid N_2 make sense.
2. Use an edge-wide ‖G''‖ profile, with the near-π value 2.63e-3, and ideally per-cell values, instead of the π/4 value.
3. Compute a 9-node dual to bracket the 9-node optimum.
4. For ∂R, the global κ_all = 0.128 is the useful constant. Turn the power-iteration estimate into a certified upper bound, e.g. with a residual or norm estimate.

## Addendum 41 (2026-12-11): Decoupled Piecewise-Linear Chord Theorem (proved); all 9 nodes t0 = kπ/8 of the t1 = 0 edge certified positive with independent witnesses (min m_k = +2.467e-6 at 3π/4, rigorous* float); adaptive chord mesh N_adapt = 23 cells / 24 nodes (33 / 34 to keep m/2) with the interior ‖G''‖ stand-in [abstract theorem U(1)-true; application U(1)-false]

Code is in computations/p2opp_tail_s4_2026_12_10/a18. The new files are:
- node41.py: single-node primal trust-region ascent, one node k per run. It is the joint39/joint40 bottom-eigenspace step for one node, with a reusable pool of up to 24 directions (2 new per round: a cluster-weighted lift Qp(V diag(ev_{K−1} − ev) V^T) and Qp(v_0 v_0^T)) and K = 48 bottom eigenpairs. The warm start is the A40 p = 4 family evaluated at the node, L_k^0 = Σ_{m<4} cos(m t_k) L_m^{A40} from /tmp/ym35/a40p4. It ends with a re-check from disk.
- mesh41.py: adaptive chord-mesh count (§3).
- chain41.sh: strictly serial driver for k = 0..8 and then mesh41. Before each job it waits until pgrep shows no other heavy job. Every job ran through run18.sh: ulimit -v 1 GiB, OMP/OPENBLAS threads 1, nice 19, python3 -P (venv2), with peak RSS and MemAvailable logged.

Results are in node41_k{0..8}.json and mesh41.json. Logs (logs/node41_k*.{out,res}, logs/mesh41.*, logs/chain41.out) are not committed. Scratch: the witnesses are /tmp/ym35/node41/k{0..8}/L.bin; the pool files B*.bin were deleted at the end of each run. Nothing binary is committed.

Setting: S = 2, c0 = 0.715, t1 = 0, t0 ∈ {kπ/8 : k = 0..8}, ψ = π/2 (ψ-independent on t1 = 0 by Thm J), K-real n = 2744. G'_k are the certified (cut + τ) matrices: k = 0, 2, 4, 8 are /tmp/ym35/G{0,1,2,3}.bin and k = 1, 3, 5, 6, 7 are /tmp/ym35/grid8/G{k}.bin.

### 1. Decoupled Piecewise-Linear Chord Theorem (proved; abstract statement U(1)-true)

**Theorem (1D).** Let G' : [a, b] → Sym_n(ℝ) (or Herm_n) be C², and let V^⊥ ⊂ Sym_n be a fixed linear subspace that does not depend on t. (For our application, twist-independence of V^⊥ is proved in A34.) Let L_a, L_b ∈ V^⊥ be arbitrary. No bound on ‖L_b − L_a‖ is needed. Suppose G'(a) + L_a ⪰ m_a I and G'(b) + L_b ⪰ m_b I. For t = (1 − θ)a + θb, θ ∈ [0, 1], put L(t) = (1 − θ)L_a + θL_b. Then L(t) ∈ V^⊥ for every t, and

  λ_min(G'(t) + L(t)) ≥ (1 − θ)m_a + θm_b − ½θ(1 − θ)(b − a)² · sup_{s∈[a,b]} ‖G''(s)‖_op ≥ min(m_a, m_b) − ((b − a)²/8) · sup_{s∈[a,b]} ‖G''(s)‖_op.

*Proof.*
1. V^⊥ is a linear subspace, so the convex combination L(t) lies in V^⊥.
2. Exact identity: G'(t) + L(t) = (1 − θ)(G'(a) + L_a) + θ(G'(b) + L_b) + R(t), with R(t) := G'(t) − (1 − θ)G'(a) − θG'(b). L cancels identically in R.
3. λ_min is concave and superadditive (Weyl): λ_min(X + Y) ≥ λ_min(X) + λ_min(Y), and λ_min(cX) = cλ_min(X) for c ≥ 0. So λ_min(G'(t) + L(t)) ≥ (1 − θ)m_a + θm_b − ‖R(t)‖_op.
4. Peano kernel for linear interpolation: R(t) = −∫_a^b K(t, s) G''(s) ds, with K(t, s) = (s − a)(b − t)/(b − a) for s ≤ t and K(t, s) = (t − a)(b − s)/(b − a) for s ≥ t. K ≥ 0 and ∫_a^b K(t, s) ds = (t − a)(b − t)/2 = ½θ(1 − θ)(b − a)².
5. The triangle inequality for the (Bochner) integral gives ‖R(t)‖_op ≤ ½θ(1 − θ)(b − a)² · sup‖G''‖_op.
6. (1 − θ)m_a + θm_b ≥ min(m_a, m_b) and θ(1 − θ) ≤ ¼ give the second inequality. ∎

Nothing in the proof uses the gauge group, so the abstract statement is U(1)-true. The application below (S = 2, c0 = 0.715, SU(2)-specific V and G') is U(1)-false.

Consequences:
- The node witnesses on a mesh are **completely decoupled**. Each node needs only its own L_k ∈ V^⊥ with λ_min(G'_k + L_k) ≥ m_k. The piecewise-linear interpolant of the L_k is a valid V^⊥-valued family, continuous on the edge.
- The only cost is the chord remainder of G' itself. A39's chord bound (h²/8)·sup‖(G' + L)''‖ also needed L'' (and A38/A39 needed ‖L'‖); for a piecewise-linear L, L'' = 0 on every cell, and its kinks never enter because L cancels in R.
- This removes the need for a joint smooth cos-family, which is exactly what failed out of sample in A40.

**Simplex generalization (proved).** Let Δ = conv(p_1, p_2, p_3) be a triangle in the (t0, t1) torus (lifted to ℝ², inside one chart). Let G' be C² on Δ with sup_Δ ‖D²G'‖ ≤ M₂. Here ‖D²G'(x)‖ := sup_{|u|=1} ‖∂_u²G'(x)‖_op; bounding the bilinear form by its diagonal is enough, since the remainder only involves ∂_u² along segments. Let L_i ∈ V^⊥ with G'(p_i) + L_i ⪰ m_i I. For p = Σλ_i p_i, put L(p) = Σλ_i L_i ∈ V^⊥. Then:
- G'(p) + L(p) = Σλ_i(G'(p_i) + L_i) + R(p), with R(p) = G'(p) − Σλ_i G'(p_i).
- Taylor expansion along the segments [p, p_i]: G'(p_i) = G'(p) + DG'(p)(p_i − p) + ∫_0^1 (1 − s) ∂²_{p_i−p} G'(p + s(p_i − p)) ds. Since Σλ_i(p_i − p) = 0, the first-order terms cancel, so ‖R(p)‖_op ≤ (M₂/2) Σλ_i |p_i − p|².
- For any c, Σλ_i|p_i − p|² = Σλ_i|p_i − c|² − |p − c|². Taking c to be the centre of the smallest enclosing ball of Δ (radius r_Δ) gives Σλ_i|p_i − p|² ≤ r_Δ².
- Hence **λ_min(G'(p) + L(p)) ≥ min_i m_i − (r_Δ²/2) M₂**, and r_Δ ≤ R_Δ (the circumradius).
- **Correction to the brief.** The form (diam(Δ)²/8)·M₂ is valid only when r_Δ = diam/2, i.e. for right or obtuse triangles. For acute triangles it is false: for an equilateral triangle with G' = |x|²·I and p the centroid, the remainder is exactly R_Δ² = diam²/3 > diam²/4 = (diam²/8)·2. The correct general constant is (r_Δ²/2) ≤ (R_Δ²/2). The 1D theorem is the case r = (b − a)/2.

### 2. Nine independent node certificates (node41_k*.json; rigorous* (float), all ψ ∈ [0, π/2] by Thm J; U(1)-false)

Each node was run separately: 150 s budget for k ∈ {0, 1, 2, 3, 4, 8} and 240 s for k ∈ {5, 6, 7}, strictly serial. Every λ_min below is the **full** LAPACK eigvalsh (all 2744 eigenvalues) of G'_k + L_k, recomputed from the witness on disk.

| k | t0 | init λ_min (A40 p = 4 at t_k) | **m_k = λ_min(G'_k + L_k)** | λ_2 | accepted / trials | wall | ‖P_V L_k‖_F | ‖L_k‖_op |
|---|---|---|---|---|---|---|---|---|
| 0 | 0 | +9.999e-7 | **+2.8117e-6** | 2.831e-6 | 7 / 12 | 147 s | 1.56e-18 | 6.315e-3 |
| 1 | π/8 | +1.9041e-6 | **+2.8217e-6** | 2.861e-6 | 7 / 13 | 150 s | 1.59e-18 | 6.321e-3 |
| 2 | π/4 | +1.4682e-6 | **+2.9306e-6** | 2.982e-6 | 7 / 11 | 152 s | 1.63e-18 | 6.335e-3 |
| 3 | 3π/8 | +8.061e-7 | **+3.2055e-6** | 3.216e-6 | 8 / 12 | 153 s | 1.74e-18 | 6.356e-3 |
| 4 | π/2 | −1.722e-8 | **+3.6339e-6** | 3.675e-6 | 9 / 13 | 154 s | 1.84e-18 | 6.377e-3 |
| 5 | 5π/8 | −2.5782e-6 | **+3.4886e-6** | 3.597e-6 | 13 / 21 | 236 s | 1.90e-18 | 6.392e-3 |
| 6 | 3π/4 | −5.9076e-6 | **+2.4672e-6** | 2.520e-6 | 13 / 19 | 232 s | 1.89e-18 | 6.399e-3 |
| 7 | 7π/8 | −2.9986e-6 | **+3.6991e-6** | 3.720e-6 | 13 / 20 | 233 s | 1.76e-18 | 6.402e-3 |
| 8 | π | +1.444e-7 | **+5.7311e-6** | 5.733e-6 | 9 / 15 | 148 s | 1.72e-18 | 6.403e-3 |

- **All 9 nodes are strictly positive. min_k m_k = +2.4672e-6 at k = 6 (3π/4)**, the A40 worst node, up from −5.9076e-6 under the A40 joint p = 4 family. For comparison, A39's 4-node joint margin was +2.128e-6.
- Witness checks:
  - L_sym = 0 exactly and G'_k is exactly symmetric for every k.
  - ‖P_V L_k‖_F ≤ 1.90e-18 for every k: V^⊥ holds to roundoff, the same "rigorous* (float)" standard as A38–A40.
  - The ‖L_k‖_op values (6.32–6.40e-3) are what a float-error budget would need. With ‖G'_k‖ + ‖L_k‖ = O(1e-2), LAPACK backward error is ~n·u·‖S‖ ~ 1e-15, which is negligible against m_k ~ 1e-6.
- Every node was still climbing when its budget ran out (r was doubling on accepts), so these m_k are not the single-node optima.
- Earlier attempts at node 6, which were not committed:
  - A rank-1-only direction set (Q = 2 bottom eigvectors, K = 16) moved λ_min only from −5.91e-6 to −5.19e-6 in 75 s, because the bottom spectrum is a tight cluster (λ_1..λ_5 within 3e-7).
  - With the cluster-weighted lift direction, it reached −1.12e-6 in 90 s. That direction is what node41.py uses.
- By the theorem in §1, these 9 certificates combine into one V^⊥-valued piecewise-linear family on [0, π] × {0}. The 9 nodes alone do **not** certify the edge, however: E_k > m at every interval (§3).

### 3. Adaptive chord-mesh count for [0, π] × {0} (mesh41.json; the count is numeric because the ‖G''‖ inputs are; the chord theorem is proved)

Notation: h = π/8, I_k = [kh, (k+1)h], E_k = (h²/8)·M_k with M_k the local ‖G''‖ stand-in, and m̲_k = min(m_k, m_{k+1}). Then n_k = max(1, ⌈√(E_k/m̲_k)⌉), and n_k^{(m/2)} = ⌈√(2E_k/m̲_k)⌉ keeps margin ≥ m̲_k/2.

‖G''‖ profile D2_k = ‖G'_{k+1} − 2G'_k + G'_{k−1}‖_op/h² for k = 1..7 (A40, numeric hat-kernel averages): 5.803e-4, 5.765e-4, 5.726e-4, 5.821e-4, 6.813e-4, 1.231e-3, 2.629e-3.

**Endpoints k = 0 and 8.**
- Even-reflection estimates 2‖G'_1 − G'_0‖/h² = 2.752e-3 and 2‖G'_7 − G'_8‖/h² = 6.805e-3 were computed.
- They are **discarded**. If G'(·, 0) were even about t0 = 0, then ‖G'_1 − G'_0‖/h would be ≈ (h/2)·5.8e-4 = 1.14e-4. The measured value is 5.40e-4, so evenness is not supported, and the reflection formula is dominated by the 2‖∂G'‖/h term.
- The primary profile therefore uses interior stand-ins only: I_0 → D2_1, I_k → max(D2_k, D2_{k+1}) for k = 1..6, I_7 → D2_7.

| interval | M_k | E_k | m̲_k | E_k ≤ m̲_k? | n_k | n_k^{(m/2)} |
|---|---|---|---|---|---|---|
| I_0 [0, π/8] | 5.803e-4 | 1.119e-5 | 2.812e-6 | no | 2 | 3 |
| I_1 | 5.803e-4 | 1.119e-5 | 2.822e-6 | no | 2 | 3 |
| I_2 | 5.765e-4 | 1.111e-5 | 2.931e-6 | no | 2 | 3 |
| I_3 | 5.821e-4 | 1.122e-5 | 3.205e-6 | no | 2 | 3 |
| I_4 | 6.813e-4 | 1.313e-5 | 3.489e-6 | no | 2 | 3 |
| I_5 | 1.231e-3 | 2.372e-5 | 2.467e-6 | no | 4 | 5 |
| I_6 | 2.629e-3 | 5.069e-5 | 2.467e-6 | no | 5 | 7 |
| I_7 [7π/8, π] | 2.629e-3 | 5.069e-5 | 3.699e-6 | no | 4 | 6 |

- **N_adapt = 23 cells = 24 nodes** (33 cells / 34 nodes to keep m/2). 9 of those nodes are already certified, so **15 new nodes** are needed (25 for m/2).
- Other profiles:
  - Uniform interior max M = 2.629e-3 on every interval: 37 cells / 38 nodes (51 / 52).
  - With the discarded reflection endpoints: local 28 / 29 (40 / 41), global 57 / 58 (80 / 81).
- Comparison with earlier counts:
  - A39's uniform 27–38 used ‖G''(π/4)‖ and was not conservative.
  - A40's uniform 44–62 assumed a hypothetical 9-node margin of 2.1e-6 with sup = 2.629e-3. Under the same uniform M, the actual A41 margins give 37–51.
- **Caveats:**
  1. N_adapt still uses pointwise finite-difference ‖G''‖ stand-ins (hat-kernel averages over [t_{k−1}, t_{k+1}]). It is not a certified sup_{I_k}‖G''‖, and the steep rise toward π (×4.5 from π/2 to 3π/4) means a sup over I_6 and I_7 may exceed the node values.
  2. Every new sub-node must get its own independent witness (node41.py) with margin ≥ m̲_k. The count assumes this is achievable, which is plausible since every node reached 2.5–5.7e-6 in ≤ 240 s while still climbing, but it is not shown.

### 4. Resources (run18.sh logs, VmRSS sampled every 2 s)

| job | wall | peak RSS | min MemAvailable |
|---|---|---|---|
| node41 k = 0..4, 8 | 147–154 s each | 673 MiB (ru_maxrss 657 MiB) | 9.9 GiB (k = 2), otherwise ≥ 10.4 GiB |
| node41 k = 5, 6, 7 | 232–236 s each | 673 MiB | ≥ 10.3 GiB |
| mesh41 (2 runs; the first failed on a Python string typo and was rerun) | 6 s | 207 MiB | 11.6 GiB |
| 2 uncommitted node-6 smoke runs (direction-set selection) | 75 s, 90 s | 672 MiB | 12.1 GiB |

- Strictly serial with zero job overlap: each job was gated on pgrep.
- Disk: /workspace 3.0 GB free, /tmp 97 GB free.

### Next step
1. **Build the 15 sub-nodes of the primary adaptive mesh.** I_0–I_4 need their midpoints, I_5 needs quarters, I_6 fifths and I_7 quarters. Build each with build25/mkG40 (≈ 3–4 min each) and certify each with node41.py.
2. **Replace the D2 stand-ins with a certified sup_{I_k}‖G''‖**, starting with I_5–I_7 where ‖G''‖ rises steeply. Candidate routes:
   - the analytic cP_0 − R derivative route from A38–A40, with κ_all = 0.128 certified;
   - the a-posteriori bound sup_{I}‖G''‖ ≤ max of node values + (h/2)·sup‖G'''‖ from third differences.
3. **Start the t1 ≠ 0 interior using the barycentric simplex theorem** (constant r_Δ²/2), with per-vertex independent witnesses.


## Addendum 42 (2026-12-11): h = π/16 refinement of the t1 = 0 edge on [0, 5π/8]: 5 new midpoints G'(jπ/16, 0) built and certified (m_j = 2.892/2.933/3.159/3.475/3.773e-6, rigorous* float); neighbour-average warm starts land within 1.1% of the neighbour average, while the Weyl/chord prediction allows a drop of 1.14e-5; the h = π/16 ‖G''‖ profile is flat at 5.82–6.12e-4; with the binding nodes 0 and π/8 topped up, all 10 sub-intervals have positive chord surplus (min +4.26e-8), so λ_min ≥ 0 on [0, 5π/8] × {0}, conditional on sup_{I_j}‖G''‖ ≤ M_j (numeric stand-in) [application U(1)-false]

Scope: S = 2, c0 = 0.715, t1 = 0, ψ = π/2 (all ψ ∈ [0, π/2] by Thm J), K-real basis n = 2744. Every result below is **U(1)-false**. Scripts are in `computations/p2opp_tail_s4_2026_12_10/a18/`: `chain42a.sh`, `chain42b.sh`, `chain42c.sh`, `node42.py`, `mesh42.py`. JSON outputs: `build25_g16j{1,3,5,7,9}.json`, `node42_j{0,1,2,3,5,7,9}.json`, `mesh42.json`. Binaries live only in `/tmp/ym35/grid16` and `/tmp/ym35/node42` and are not committed.

### 1. Building the 5 midpoints (`chain42a.sh`, NUMERIC setup, float)

- Built G'(jπ/16, 0) for j ∈ {1, 3, 5, 7, 9}, i.e. t0 ∈ {π/16, 3π/16, 5π/16, 7π/16, 9π/16}.
- The pipeline is identical to A40's `chain40a.sh`: texb22 (T_ex blocks), then build25 (K-real, c = 0.715, cut = 1e-7 + τ = 3.1431e-5), then mkG40 (G = sym G'(ψ = π/2)).
- Build diagnostics (`build25_g16j*.json`):
  - K-leak (relative) ≤ 1.35e-15.
  - Asymmetry ≤ 1.7e-19.
  - Off-grid reconstruction (relative) ≤ 1.5e-15.
  - λ0 = 5028.6 / 3770.0 / 2139.1 / 938.3 / 331.1.
- **Caveat for the sup‖G''‖ step:** the number of retained modes is not constant along the edge. It is 144 at π/16, 145 at 3π/16, 5π/16, 7π/16 and at π/8 (A40), and 152 at 9π/16. The cut + τ truncation changes the mode count as t0 moves. Any certified sup_{I}‖G''‖ must therefore control what happens at those mode-entry points (either the entering mode's contribution is continuous at the cut, or the bound has to absorb a kink). The finite differences below do not see such a kink: the profile is smooth.

### 2. Certifying the midpoints independently (`node42.py`, rigorous* (float), all ψ ∈ [0, π/2] by Thm J)

**Method.**
- Warm start: L_j^0 = ½(L^{A41}_{(j−1)/2} + L^{A41}_{(j+1)/2}). This lies in V_⊥ because V_⊥ is linear.
- Then the A41 single-node primal trust-region ascent: K = 48, Q = 2, NPOOL = 24, budget 150 s, strictly serial.
- Each witness is re-checked from disk with full `eigvalsh` (2744 eigenvalues), ‖P_V L‖_F, symmetry and ‖L‖_op.
- **Proved prediction** (concavity of λ_min plus Weyl): λ_min(G'_j + L_j^0) ≥ ½(m_{j−1} + m_{j+1}) − δ_j, where δ_j = ‖G'_j − ½(G'_{j−1} + G'_{j+1})‖_op = h² D2_j / 2.

| j | t0 | ½(m_{j−1}+m_{j+1}) (A41) | δ_j | predicted lower bound | **warm-start λ_min** | **final m_j** (recheck) | accepted | ‖P_V L‖_F | ‖L‖_op |
|---|---|---|---|---|---|---|---|---|---|
| 1 | π/16 | 2.8167e-6 | 1.1396e-5 | −8.579e-6 | **2.8236e-6** | **2.8916e-6** | 7 | 1.58e-18 | 6.318e-3 |
| 3 | 3π/16 | 2.8761e-6 | 1.1345e-5 | −8.469e-6 | **2.8788e-6** | **2.9329e-6** | 7 | 1.64e-18 | 6.328e-3 |
| 5 | 5π/16 | 3.0681e-6 | 1.1257e-5 | −8.189e-6 | **3.0775e-6** | **3.1585e-6** | 7 | 1.70e-18 | 6.345e-3 |
| 7 | 7π/16 | 3.4197e-6 | 1.1228e-5 | −7.808e-6 | **3.4082e-6** | **3.4753e-6** | 7 | 1.78e-18 | 6.366e-3 |
| 9 | 9π/16 | 3.5613e-6 | 1.1796e-5 | −8.235e-6 | **3.5231e-6** | **3.7734e-6** | 8 | 1.93e-18 | 6.384e-3 |

All rechecks give L_sym = G_sym = 0 exactly and n_eigs = 2744.

**Finding (numeric observation; the prediction itself is proved).**
- The chord prediction holds at all 5 midpoints, but it is extremely pessimistic.
- The averaged witness loses essentially nothing at the midpoint. The warm-start λ_min equals the neighbour average to within +0.25% / +0.09% / +0.31% / −0.34% / −1.07%.
- The Weyl defect δ_j ≈ 1.13e-5 allows a drop of about 4× the margin itself.
- So G'' acts almost entirely outside the bottom spectral cluster of G' + L. The chord remainder that matters is the compression of G'' onto the low-lying eigenspace (plus a gap-controlled correction), not ‖G''‖_op. This is the main lever for the next addendum (see Next step).
- Two midpoints finish just below the requested +3e-6 (j = 1: 2.892e-6; j = 3: 2.933e-6). They still exceed the local chord errors E ≈ 2.85e-6 (sec. 3).

**2b. Top-up of the two binding even nodes** (`chain42c.sh`, rigorous* (float)).
- With the A41 margins alone, intervals I_0–I_2 failed by −3.73e-8 / −2.73e-8 / −2.24e-8 (table below), because m(0) = 2.8117e-6 and m(π/8) = 2.8217e-6 sit just under E ≈ 2.849e-6.
- Each of these two nodes was rerun with `node42.py`, warm-started from its own A41 witness, for 150 s.
- j = 0 (t0 = 0): 2.8117e-6 → **2.8925e-6** (8 accepted; ‖P_V L‖_F = 1.62e-18; ‖L‖_op = 6.315e-3).
- j = 2 (t0 = π/8): 2.8217e-6 → **2.9031e-6** (9 accepted; 1.60e-18; 6.321e-3).
- Same full re-check from disk. The witnesses are in `/tmp/ym35/node42/j0` and `/tmp/ym35/node42/j2`; A41's `/tmp/ym35/node41/k*` is unchanged.

**Certified node margins on the 11-node grid** (rigorous* float, all ψ by Thm J). The minimum is +2.8916e-6 at j = 1.

| j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| m_j (×1e-6) | 2.8925 | 2.8916 | 2.9031 | 2.9329 | 2.9306 | 3.1585 | 3.2055 | 3.4753 | 3.6339 | 3.7734 | 3.4886 |
| source | A42 top-up | A42 | A42 top-up | A42 | A41 k2 | A42 | A41 k3 | A42 | A41 k4 | A42 | A41 k5 |

### 3. The h = π/16 ‖G''‖ profile and the 10-interval chord surplus (`mesh42.py`)

**Profile (numeric).** D2_j = ‖G'_{j+1} − 2G'_j + G'_{j−1}‖_op / (π/16)² at the interior nodes j = 1..9:

| j | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| D2_j (×1e-4) | 5.9118 | 5.9016 | 5.8853 | 5.8637 | 5.8399 | 5.8211 | 5.8248 | 5.8918 | 6.1192 |

- The profile is flat (5.82–6.12e-4) and slightly above the A40 h = π/8 values at the same even nodes (5.80 / 5.77 / 5.73 / 5.82e-4 at π/8, π/4, 3π/8, π/2).
- The h = π/8 value at 5π/8 (6.81e-4) shows the rise toward 3π/4 starting. That value is used in the conservative profile for I_9.

**Chord surplus.**
- E_j = ((π/16)²/8) M_j, the remainder of the proved Decoupled PL Chord Theorem (A41).
- Primary profile: M_j = max(D2_j, D2_{j+1}), with D2_0 → D2_1 and D2_10 → D2_9.
- Surplus_j = min(m_j, m_{j+1}) − E_j.

| I_j | M_j | E_j | min(m_j, m_{j+1}) | **surplus** (A42 margins) | surplus (A41 even margins only) |
|---|---|---|---|---|---|
| I_0 [0, π/16] | 5.9118e-4 | 2.8490e-6 | 2.8916e-6 | **+4.262e-8** | −3.728e-8 |
| I_1 | 5.9118e-4 | 2.8490e-6 | 2.8916e-6 | **+4.262e-8** | −2.731e-8 |
| I_2 | 5.9016e-4 | 2.8441e-6 | 2.9031e-6 | **+5.902e-8** | −2.243e-8 |
| I_3 | 5.8853e-4 | 2.8362e-6 | 2.9306e-6 | **+9.442e-8** | +9.442e-8 |
| I_4 | 5.8637e-4 | 2.8258e-6 | 2.9306e-6 | **+1.048e-7** | +1.048e-7 |
| I_5 | 5.8399e-4 | 2.8143e-6 | 3.1585e-6 | **+3.442e-7** | +3.442e-7 |
| I_6 | 5.8248e-4 | 2.8070e-6 | 3.2055e-6 | **+3.984e-7** | +3.984e-7 |
| I_7 | 5.8918e-4 | 2.8393e-6 | 3.4753e-6 | **+6.360e-7** | +6.360e-7 |
| I_8 | 6.1192e-4 | 2.9489e-6 | 3.6339e-6 | **+6.850e-7** | +6.850e-7 |
| I_9 [9π/16, 5π/8] | 6.1192e-4 | 2.9489e-6 | 3.4886e-6 | **+5.396e-7** | +5.396e-7 |

- **Primary profile: all 10 intervals have positive surplus (min +4.26e-8 at I_0 and I_1).** By the Decoupled PL Chord Theorem with L(t) piecewise linear between the 11 independent node witnesses, this gives λ_min(G'(t0, 0) + L(t0)) ≥ 0 on all of [0, 5π/8] × {0}, for all ψ ∈ [0, π/2] by Thm J. The ≥ m/2 version does not hold: surplus/E is only 1.5% at I_0.
- **Conservative profile** (also max with the A40 h = π/8 node values at the even endpoints, which only changes I_9 to M = 6.813e-4): all 10 positive, min +4.26e-8, with I_9 at +2.05e-7.
- **Global max** M = 6.1192e-4 on every interval: fails on I_0–I_4 (min −5.74e-8). The surplus is therefore sensitive to how sup‖G''‖ is localised.

**Tags.**
- Node margins m_j: **rigorous* (float)**.
- Chord-theorem logic: **proved** (A41).
- The positive surplus, and hence λ_min ≥ 0 on [0, 5π/8] × {0}: **conditional on sup_{I_j}‖G''‖ ≤ M_j**, where M_j is a numeric finite-difference (hat-kernel-average) stand-in, not a certified sup. With a margin of only +4.3e-8 (1.5% of E), a certified sup has to stay within 1.5% of the D2 values on I_0 and I_1. That is unlikely from a crude analytic bound. The realistic paths are the eigenspace-compressed chord bound below, or more ascent at the nodes.

### 4. Resources and hygiene

- Strictly serial with zero overlap. Each job was gated by `pgrep` inside `chain42a`/`chain42b`/`chain42c`, and `chain42b`/`chain42c` waited for the previous chain to exit.
- Every job ran under run18.sh: `ulimit -v 1048576`, 1 thread, `nice 19`, `python -P`, venv2. VmRSS was sampled every 2 s.

| job | wall | peak RSS | min MemAvailable |
|---|---|---|---|
| texb22 j = 1..9 (5 runs) | 56–63 s | 573 MiB | 9.8 GiB |
| build25 j = 1..9 (5 runs) | 128–142 s | 621 MiB | 9.6 GiB |
| mkG40 j = 1..9 | 2 s | (too short for the 2 s sampler) | 10.6 GiB |
| node42 j = 1, 3, 5, 7, 9 | 145–154 s | 657 MiB | 9.9 GiB |
| node42 top-up j = 0, 2 | 149–152 s | 657 MiB | 10.9 GiB |
| mesh42 (2 runs: before and after the top-up; the first run's JSON was superseded) | 16–18 s | 375 MiB | 10.7 GiB |

- The minimum MemAvailable is a 20 s sample (9.6 GiB, during build42_j1).
- Disk: /workspace 3.0 GB free. /tmp 85 GB free (grid16 adds about 7.5 GB, including the T_ex blocks).
- Nothing binary was committed.

### Next step

1. **Eigenspace-compressed chord bound (the main lever from sec. 2).**
   - Split G''(t) into the part acting on the bottom cluster of G'_a + L_a and the rest, then bound the λ_min chord defect by (h²/8) sup‖P_low G'' P_low‖ plus a correction controlled by ‖P_high G'' P_low‖² / gap.
   - The warm-start data say the true defect is under about 1% of the Weyl defect, so this could cut E by ~10–100× and turn the +4e-8 surplus into a robust one. It would also make the certified-sup requirement far easier to meet.
2. **Certified sup_{I_j}‖G''‖ on [0, 5π/8]:**
   - an a-posteriori third-difference bound, or the analytic cP_0 − R route (κ_all = 0.128);
   - handle the cut + τ mode-count changes (144/145/152).
3. **Extend the h = π/16 grid to [5π/8, π],** where A41's π/8 profile rises 4.5×, so finer sub-nodes (π/32 near 3π/4–π) will be needed. Then start the t1 ≠ 0 interior with the barycentric simplex theorem.


## Addendum 43 (2026-12-11): Schur-Complement Decoupled Chord Theorem (proved). On the already-built grids it shrinks the chord remainder 2.0–6.2× versus Weyl. All 10 h = π/16 intervals on [0, 5π/8] pass with surplus ≥ +2.28e-6 (up from +4.26e-8, a 54× gain). On the plain 9-node h = π/8 grid, the 4 intervals covering [0, π/2] already pass (min +2.55e-7), while the 4 on [π/2, π] fail. The model refinement count on [5π/8, π] is 2 sub-intervals per π/8 cell (3 new midpoints, versus 10 under Weyl). The smooth uncut family G'_smooth differs from the certified cut family by 1.149–1.159e-8 in op norm at the mode-count jumps (j = 1, 3, 9) [abstract theorem U(1)-true; application U(1)-false]

Scope: S = 2, c0 = 0.715, t1 = 0, ψ = π/2 (all ψ ∈ [0, π/2] by Thm J), K-real basis n = 2744.
- Scripts in `computations/p2opp_tail_s4_2026_12_10/a18/`: `prep43.py`, `schur43.py`, `smooth43.py`, `chain43.sh`.
- JSON outputs: `prep43.json`, `schur43_g8.json`, `schur43_g16.json`, `schur43_g8_fine.json`, `smooth43.json`.
- Binaries (node matrices A, D2 matrices) live only in `/tmp/ym35/a43` (1.7 GB) and are not committed.
- No new G' builds and no new ascents: everything reuses the A40–A42 matrices and the certified A41/A42 witnesses.

### 1. Schur-Complement Decoupled Chord Theorem (**proved**; abstract statement U(1)-true)

**Setting.**
- G'(t) is a C² real-symmetric family on [a, b].
- V_⊥ is a fixed linear subspace of symmetric matrices.
- P is ANY fixed orthogonal projector, and Q = I − P.
- L_a, L_b ∈ V_⊥ and numbers m < Λ satisfy the two endpoint LMIs:
  - G'(a) + L_a ⪰ mP + ΛQ,
  - G'(b) + L_b ⪰ mP + ΛQ.
- These are checked at the endpoints alone, via λ_min(G'(x) + L_x − mP − ΛQ) ≥ 0 for x = a, b.
- Put t = (1−θ)a + θb, L(t) = (1−θ)L_a + θL_b ∈ V_⊥, and Δ(θ) = G'(t) − (1−θ)G'(a) − θG'(b).
- For X, Y ∈ {P, Q}, let E_XY = ((b−a)²/8) sup_{s∈[a,b]} ‖X G''(s) Y‖_op.

**Claim.** If Λ − m > E_QQ, then for every t ∈ [a, b]:

  λ_min(G'(t) + L(t)) ≥ m − E_PP − E_PQ² / (Λ − m − E_QQ).

**Proof.**
1. *Exact splitting.* G'(t) + L(t) = A_0(θ) + Δ(θ), where A_0(θ) = (1−θ)(G'(a) + L_a) + θ(G'(b) + L_b). The L-terms are linear in θ, so they cancel from Δ (as in A41).
2. *Convex combination.* A_0(θ) is a convex combination of the two endpoint matrices, so A_0(θ) ⪰ mP + ΛQ. Hence λ_min(G'(t) + L(t)) ≥ λ_min(mP + ΛQ + Δ(θ)).
3. *Peano kernel.* The linear-interpolation remainder is Δ(θ) = −∫_a^b K_t(s) G''(s) ds, with K_t ≥ 0 and ∫K_t = ½(t−a)(b−t) = ½θ(1−θ)(b−a)² ≤ (b−a)²/8. Because P and Q are fixed, ‖X Δ(θ) Y‖ ≤ ∫K_t ‖X G''(s) Y‖ ds ≤ E_XY for X, Y ∈ {P, Q}.
4. *Block quadratic form.* Write x = Px + Qx with α = ‖Px‖ and β = ‖Qx‖. Then for any μ:
   xᵀ(mP + ΛQ + Δ − μI)x ≥ (m − μ − E_PP)α² − 2E_PQ αβ + (Λ − μ − E_QQ)β².
   This is ≥ 0 for all α, β whenever both diagonal entries are ≥ 0 and (m − μ − E_PP)(Λ − μ − E_QQ) ≥ E_PQ².
5. *Choice of μ.* Take μ = m − E_PP − E_PQ²/(Λ − m − E_QQ).
   - μ ≤ m, so Λ − μ − E_QQ ≥ Λ − m − E_QQ > 0.
   - m − μ − E_PP = E_PQ²/(Λ − m − E_QQ) ≥ 0.
   - Hence (m − μ − E_PP)(Λ − μ − E_QQ) = [E_PQ²/(Λ − m − E_QQ)]·(Λ − μ − E_QQ) ≥ E_PQ². The sign is correct: the second factor is ≥ the denominator.
6. So mP + ΛQ + Δ ⪰ μI, which gives the claim. ∎

**Remarks.**
- With P = I (Q = 0) the theorem reduces to A41 (E_PP = E_Weyl).
- The gain comes from G'' acting mostly on Q, i.e. away from the bottom cluster, where the endpoint margin Λ is much larger than m. A42's warm-start observation predicted exactly this.

**Simplex version (proved, same proof).** On a triangle Δ = conv(p_1, p_2, p_3) with barycentric L and fixed P:
- E_XY = (r_Δ²/2) sup_{s∈Δ, |u|=1} ‖X D²G'(s)[u, u] Y‖_op, where r_Δ is the smallest-enclosing-ball radius (A41).
- The three vertex LMIs G'(p_i) + L_i ⪰ mP + ΛQ then give the same bound.

**Exact endpoint Λ (proved, linear algebra).** Write A − mI = [[B, C], [Cᵀ, D]] in a P ⊕ Q basis, with B ≻ 0. Then:
- A ⪰ mP + ΛQ ⟺ A − mI ⪰ (Λ − m)Q ⟺ Λ − m ≤ λ_min(D − CᵀB⁻¹C).
- So the largest admissible Λ costs one Cholesky solve plus one extreme eigenvalue.

### 2. Test on the already-built grids (`schur43.py`; application U(1)-false)

**Method.**
1. Node matrices A_x = G'_x + L_x come from `prep43.py`:
   - nodes 0 and π/8 use the A42 top-ups (2.8925e-6 / 2.9031e-6);
   - the other π/8 nodes use the A41 witnesses;
   - the odd π/16 nodes use the A42 witnesses.
   - Full-eigvalsh re-checks reproduce every certified m to all printed digits.
2. Per interval, take the full eigh of A_mid = ½(A_a + A_b) and set P = span{eigenvectors with eigenvalue < Lc}, for Lc ∈ {5e-5, 2e-4, 1e-3, 5e-3, 2e-2}. At Lc = 2e-2 the rank is 2744 = n, so that cutoff is vacuous and skipped.
3. For m = f·min(m_a, m_b), with f ∈ {0.5, 0.8, 0.9, 0.95, 0.98}:
   - compute the exact Schur Λ_x(m) at both endpoints;
   - set Λ = m + (1 − 1e-3)·min_x(Λ_x − m);
   - re-verify λ_min(A_x − mP − ΛQ) ≥ 0 by full eigvalsh in the original basis. The verification passed for every candidate (all values between +1.2e-9 and +3.5e-6).
4. ‖X D2 Y‖ for X, Y ∈ {P, Q} uses the finite-difference D2 matrices of `prep43.py` (h-grid, endpoint stand-ins), with the same local convention as A41/A42 (endpoint 0 → node 1, last → previous node).
   - D2 at h = π/8: 5.80 / 5.77 / 5.73 / 5.82 / 6.81 / 12.31 / 26.29 (×1e-4).
   - D2 at h = π/16: 5.91–6.12e-4. Both reproduce A40/A42.

**2a. Eight π/8 intervals on the whole [0, π] × {0} edge** (best candidate per interval).

| k | I | min(m_a,m_b) | rank P (Lc) | m | Λ | E_Weyl | E_PP | E_PQ²/(Λ−m−E_QQ) | E_QQ | **E_Schur** | **E_Weyl/E_Schur** | **Schur surplus m − E_Schur** | Weyl surplus |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | [0, π/8] | 2.8925e-6 | 2216 (5e-5) | 2.8346e-6 | 3.533e-5 | 1.1187e-5 | 2.2439e-6 | 3.353e-7 | 1.0637e-5 | 2.5792e-6 | 4.34 | **+2.554e-7 ✓** | −8.29e-6 |
| 1 | [π/8, π/4] | 2.9031e-6 | 2205 (5e-5) | 2.8450e-6 | 4.026e-5 | 1.1187e-5 | 1.8947e-6 | 2.603e-7 | 1.0665e-5 | 2.1550e-6 | 5.19 | **+6.900e-7 ✓** | −8.28e-6 |
| 2 | [π/4, 3π/8] | 2.9306e-6 | 2168 (5e-5) | 2.8720e-6 | 4.043e-5 | 1.1114e-5 | 1.8804e-6 | 2.529e-7 | 1.0622e-5 | 2.1333e-6 | 5.21 | **+7.387e-7 ✓** | −8.18e-6 |
| 3 | [3π/8, π/2] | 3.2055e-6 | 2111 (5e-5) | 3.1414e-6 | 3.810e-5 | 1.1222e-5 | 2.5642e-6 | 3.004e-7 | 1.0724e-5 | 2.8646e-6 | 3.92 | **+2.768e-7 ✓** | −8.02e-6 |
| 4 | [π/2, 5π/8] | 3.4886e-6 | 2030 (5e-5) | 3.3141e-6 | 3.156e-5 | 1.3133e-5 | 4.7075e-6 | 9.044e-7 | 1.2619e-5 | 5.6119e-6 | 2.34 | −2.298e-6 ✗ | −9.64e-6 |
| 5 | [5π/8, 3π/4] | 2.4672e-6 | 1871 (5e-5) | 1.9737e-6 | 3.437e-5 | 2.3723e-5 | 6.0939e-6 | 5.680e-6 | 2.3150e-5 | 1.1773e-5 | 2.01 | −9.800e-6 ✗ | −2.13e-5 |
| 6 | [3π/4, 7π/8] | 2.4672e-6 | 2405 (2e-4) | 1.2336e-6 | 1.194e-4 | 5.0688e-5 | 1.3631e-5 | 2.720e-6 | 4.9746e-5 | 1.6352e-5 | 3.10 | −1.512e-5 ✗ | −4.82e-5 |
| 7 | [7π/8, π] | 3.6991e-6 | 2283 (2e-4) | 2.9592e-6 | 9.787e-5 | 5.0688e-5 | 6.2491e-6 | 2.090e-6 | 4.9456e-5 | 8.3391e-6 | 6.08 | −5.380e-6 ✗ | −4.70e-5 |

- **Answer to "do some kπ/8 intervals already pass on just the 9 nodes?": YES, the 4 intervals covering [0, π/2] × {0} pass.** The minimum Schur surplus is +2.55e-7 (k = 0). Weyl fails all 8, by −8.0e-6 to −4.8e-5.
- Rank and cutoff: on intervals 0–5 the best cutoff is Lc = 5e-5 (rank P ≈ 1870–2220 of 2744). Larger cutoffs (2e-4, 1e-3, 5e-3) lose because ‖P D2 P‖ grows faster than the PQ term shrinks. At Lc = 5e-3 (rank 2743), E_Schur ≈ E_PP ≈ E_Weyl.
- Note: "bottom cluster" here means most of the spectrum. The certified G' + L has about 2100 eigenvalues below 5e-5, while its top eigenvalue is 6.45–6.65e-3. The part G'' leaves alone is the low block P, not a handful of modes.
- **Fine scan** (`schur43_g8_fine.json`; Lc ∈ {1.5e-5, 2e-5, 3e-5, 7e-5, 1e-4}, f ∈ {0.3, 0.5, 0.7, 0.9, 0.98}, intervals 4–7): no pass. The best surpluses are −2.63e-6 / −8.21e-6 / −1.51e-5 / −7.79e-6, so the failures are robust to the cutoff choice.
- **Tags.**
  - Endpoint LMIs: **rigorous* (float)** (full-eigvalsh verified).
  - Theorem: **proved**.
  - Passing surplus: **conditional on sup_I‖X G'' Y‖ ≤ the finite-difference stand-ins (numeric)**.

**2b. Ten π/16 intervals on [0, 5π/8]** (every best candidate is at Lc = 5e-5, f = 0.98).

| j | I | rank P | m | Λ | E_Weyl | E_PP | E_PQ²/(Λ−m−E_QQ) | E_QQ | E_Schur | **E_Weyl/E_Schur** | **Schur surplus** | A42 Weyl surplus |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | [0, π/16] | 2216 | 2.8338e-6 | 4.789e-5 | 2.8490e-6 | 5.410e-7 | 1.10e-8 | 2.710e-6 | 5.521e-7 | 5.16 | **+2.282e-6** | +4.26e-8 |
| 1 | [π/16, π/8] | 2217 | 2.8338e-6 | 4.837e-5 | 2.8490e-6 | 5.159e-7 | 1.07e-8 | 2.712e-6 | 5.266e-7 | 5.41 | **+2.307e-6** | +4.26e-8 |
| 2 | [π/8, 3π/16] | 2212 | 2.8450e-6 | 4.741e-5 | 2.8441e-6 | 4.672e-7 | 1.07e-8 | 2.711e-6 | 4.779e-7 | 5.95 | **+2.367e-6** | +5.90e-8 |
| 3 | [3π/16, π/4] | 2199 | 2.8720e-6 | 4.681e-5 | 2.8362e-6 | 4.445e-7 | 1.06e-8 | 2.707e-6 | 4.552e-7 | 6.23 | **+2.417e-6** | +9.44e-8 |
| 4 | [π/4, 5π/16] | 2182 | 2.8720e-6 | 4.678e-5 | 2.8258e-6 | 4.430e-7 | 1.05e-8 | 2.700e-6 | 4.535e-7 | 6.23 | **+2.419e-6** | +1.05e-7 |
| 5 | [5π/16, 3π/8] | 2157 | 3.0953e-6 | 4.686e-5 | 2.8143e-6 | 4.528e-7 | 1.06e-8 | 2.690e-6 | 4.634e-7 | 6.07 | **+2.632e-6** | +3.44e-7 |
| 6 | [3π/8, 7π/16] | 2129 | 3.1414e-6 | 4.636e-5 | 2.8070e-6 | 4.905e-7 | 1.09e-8 | 2.682e-6 | 5.014e-7 | 5.60 | **+2.640e-6** | +3.98e-7 |
| 7 | [7π/16, π/2] | 2097 | 3.4058e-6 | 4.602e-5 | 2.8393e-6 | 5.967e-7 | 1.15e-8 | 2.715e-6 | 6.082e-7 | 4.67 | **+2.798e-6** | +6.36e-7 |
| 8 | [π/2, 9π/16] | 2061 | 3.5613e-6 | 4.107e-5 | 2.9489e-6 | 8.050e-7 | 1.47e-8 | 2.823e-6 | 8.197e-7 | 3.60 | **+2.742e-6** | +6.85e-7 |
| 9 | [9π/16, 5π/8] | 2005 | 3.4188e-6 | 4.382e-5 | 2.9489e-6 | 6.485e-7 | 1.33e-8 | 2.828e-6 | 6.619e-7 | 4.46 | **+2.757e-6** | +5.40e-7 |

- **All 10 pass, min surplus +2.282e-6 (I_0), up from A42's +4.26e-8 (53.5×).**
- The surplus is now 79–80% of m on every interval, so the m/2 version passes everywhere too.
- The PQ term is negligible (≈ 1e-8). Λ − m − E_QQ ≈ 4.1–4.5e-5 is large compared with E_PQ ≈ 6.6–7.1e-7.
- E_Schur is therefore essentially E_PP = (h²/8)‖P D2 P‖ with ‖P D2 P‖ ≈ 1.15–2.1e-4, versus ‖D2‖ ≈ 5.9e-4.
- **Robustness:** the condition on the certified sup is far more forgiving than in A42. A certified sup_I‖P G'' P‖ may exceed its stand-in by about 5× (E_PP can grow from ~5.4e-7 to ~2.8e-6) before I_0 fails, versus 1.5% slack in A42.
- **Tags.** Endpoint LMIs: rigorous* (float). Theorem: proved. Surplus: conditional on numeric stand-ins (U(1)-false).

**2c. Refinement count on [5π/8, π]** (*conjectural model*).
- Model: n_k = least n such that m − E_PP/n² − (E_PQ/n²)²/(Λ − m − E_QQ/n²) > 0, assuming sub-node witnesses keep the interval's (m, Λ, P). The E_XY all scale as h².
- Results:
  - k = 5 [5π/8, 3π/4]: **n = 2** (Weyl model 4).
  - k = 6 [3π/4, 7π/8]: **n = 2** (Weyl 5).
  - k = 7 [7π/8, π]: **n = 2** (Weyl 4).
  - k = 4 [π/2, 5π/8] would need n = 2 as well, but is already covered by the π/16 intervals 8 and 9.
- **New nodes needed: 3 midpoints, {11π/16, 13π/16, 15π/16},** versus A41's 13 cells / 10 new nodes under Weyl.
- The plain-node test in 2a already passes [0, π/2] without the π/16 nodes. With them, [0, 5π/8] has a robust margin.

### 3. Smooth-vs-cut check at the mode-count jumps (`smooth43.py`; **numeric** (float), U(1)-false)

- G'_smooth = kreal(P_V Φ D (cP_0 − R) D Φ*), with no 1e-7 mode cut and no τ shift (A39 sec. 2b), built from the already-built `/tmp/ym35/grid16/t<j>` T-blocks.
- It is compared with the certified cut family `/tmp/ym35/grid16/G<j>.bin`.

| j | t0 | kept modes (cut) | ‖G'_smooth − G'_cut‖_op | ‖·‖_F | max non-Perron \|λ\|/λ0 | λ_min(G'_smooth + L_j) | λ_min(G'_cut + L_j) |
|---|---|---|---|---|---|---|---|
| 1 | π/16 | 144 | **1.1490e-8** | 5.977e-7 | 0.7572 | 2.9030e-6 | 2.8916e-6 |
| 3 | 3π/16 | 145 | **1.1511e-8** | 5.982e-7 | 0.7565 | 2.9443e-6 | 2.9329e-6 |
| 9 | 9π/16 | 152 | **1.1588e-8** | 5.954e-7 | 0.7471 | 3.7849e-6 | 3.7734e-6 |

- A39 at π/4 gave 1.1509e-8. So across 144 → 145 → 152 kept modes the smooth-vs-cut gap is constant at 1.15–1.16e-8 (spread 0.85%), with no jump.
- With the certified witnesses, λ_min of the smooth family is *higher* by +1.145e-8 at all three points.
- Consequence (numeric, with the theorem proved): running the chord theorem on the C^∞ family G'_smooth, which is what the Peano step actually needs, costs at most about 1.2e-8 of node margin by Weyl. That is ≈ 0.5% of the π/16 surplus (+2.28e-6), so the C² requirement is met at negligible cost.
- Caveat: this is checked at 4 points (π/16, 3π/16, π/4, 9π/16), not as a sup.

### 4. Resources and hygiene

- Strictly serial with zero overlap.
  - `prep43` ran alone after `pgrep` confirmed no venv2 job.
  - `chain43.sh` gates each job on `pgrep -f venv2/bin/python3`.
  - The fine scan ran after the chain exited.
- All jobs used run18.sh: `ulimit -v 1048576`, 1 thread, nice 19, python -P, venv2. VmRSS was sampled every 2 s.

| job | wall | peak RSS | min MemAvailable |
|---|---|---|---|
| prep43 | 78 s | 203 MiB | 11.4 GiB |
| schur43 g8 | 413 s | 606 MiB | 9.8 GiB |
| schur43 g16 | 560 s | 604 MiB | 10.2 GiB |
| smooth43 (j = 1, 3, 9) | 138 s | 579 MiB | 11.4 GiB |
| schur43 g8 fine (I_4–I_7) | 222 s | 557 MiB | 11.0 GiB |

- Disk: /workspace 3.0 GB free; /tmp 83 GB free (`/tmp/ym35/a43` = 1.7 GB).
- Nothing binary was committed.

### Next step

1. **Build and certify the 3 midpoints 11π/16, 13π/16, 15π/16.** Same pipeline as A42; warm start from the neighbour average. Then re-run `schur43.py` on the 6 π/16 intervals of [5π/8, π]. If they pass, the whole t1 = 0 edge [0, π] × {0} is covered, conditional only on the D2 stand-ins.
2. **Certify sup_I‖P G'' P‖, ‖P G'' Q‖, ‖Q G'' Q‖ on the smooth family.** This needs a third-difference / a-posteriori bound on G'_smooth. There is now about 5× slack in E_PP on [0, 5π/8].
3. **Start the t1 ≠ 0 interior** with the simplex Schur version (r_Δ²/2), reusing the π/16 edge nodes as triangle vertices.

## Addendum 44 (2026-12-11): the 3 remaining midpoints 11π/16, 13π/16, 15π/16 are built and certified (m_j = 3.091/3.327/5.080e-6, rigorous* float). The h = π/16 ‖G''‖ profile is now complete for j = 1..15. All 6 Schur chord intervals I_10..I_15 on [5π/8, π] pass (min surplus +8.68e-7 at I_12), so **all 16 π/16 intervals covering [0, π] × {0} (all ψ ∈ [0, π/2] by Thm J) pass**, conditional only on the numeric D2 stand-ins [Schur theorem U(1)-true; application U(1)-false]

Scripts: `chain44a.sh` (texb22 → build25 → mkG40, as in A42), `chain44b.sh` + `node44.py` (a copy of node42.py: scratch `/tmp/ym35/node44`, node table extended to k = 0..8), `prep44.py`, `schur44.py` (a copy of schur43.py restricted to I_10..I_15, reading `prep44.json`). JSON: `build25_g16j{11,13,15}.json`, `node44_j{11,13,15}.json`, `prep44.json`, `schur44_g16.json`. Scratch matrices are in /tmp/ym35/{grid16,node44,a44}; none are committed.

### 1. Builds G'(jπ/16, 0), j = 11, 13, 15 (S = 2, c0 = 0.715, t1 = 0; U(1)-false; numeric diagnostics)

| j | t0 | kept modes | K-leak max (Fro) | K-leak rel | off-grid recon rel | asym max |
|---|---|---|---|---|---|---|
| 11 | 11π/16 | 154 | 9.97e-18 | 1.33e-15 | 1.94e-15 | 1.17e-19 |
| 13 | 13π/16 | 159 | 1.14e-17 | 1.32e-15 | 1.45e-15 | 1.22e-19 |
| 15 | 15π/16 | 172 | 1.31e-17 | 1.31e-15 | 1.29e-15 | 2.34e-19 |

The kept-mode count keeps climbing toward π: 152 (9π/16) → 154 → 159 → 172. That makes the A43 smooth-vs-cut check at the new jumps a to-do (see Next step).

### 2. Independent midpoint certificates (`node44.py`, 210 s budget, K = 48; **rigorous* (float)**, all ψ ∈ [0, π/2] by Thm J; U(1)-false)

Each warm start is the average of the A41 neighbour witnesses. Every value was re-checked from disk with full eigvalsh (n = 2744).

| j | neighbours (m_a, m_b) | warm-start λ_min | accepted steps | **m_j = λ_min(G'_j + L_j)** | ‖P_V L_j‖_F | ‖L_j‖_op | sym |
|---|---|---|---|---|---|---|---|
| 11 | k5, k6 (3.489, 2.467e-6) | 2.057e-6 | 11 | **+3.0906e-6** | 1.89e-18 | 6.395e-3 | 0 |
| 13 | k6, k7 (2.467, 3.699e-6) | 1.776e-6 | 12 | **+3.3268e-6** | 1.79e-18 | 6.401e-3 | 0 |
| 15 | k7, k8 (3.699, 5.731e-6) | 3.175e-6 | 11 | **+5.0796e-6** | 1.73e-18 | 6.403e-3 | 0 |

- On [5π/8, π] the warm starts fall 0.9–1.3e-6 below the neighbour average, against ≤ 1.1% on [0, 5π/8] (A42). That fits the larger G'' here.
- The ascent recovers all of it.
- Every m_j ends above the binding neighbour k6 = 2.467e-6.

### 3. Complete h = π/16 ‖D²G'‖_op profile (central second difference; **numeric** stand-in; U(1)-false)

| j | 1–9 (A43) | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|
| ‖D2_j‖_op | 5.82–6.12e-4 | 6.733e-4 | 8.247e-4 | 1.1715e-3 | 1.8633e-3 | 2.8398e-3 | 3.2858e-3 |

‖G''‖ grows 5.6× from 5π/8 to 15π/16. This matches the π/8 profile (A40: 2.63e-3 at 7π/8).

### 4. Schur-complement chord verification on I_10..I_15 (`schur44.py`; theorem **proved**; endpoint LMIs G' + L ⪰ mP + ΛQ re-verified by full eigvalsh in the original basis, **rigorous* (float)**; surplus conditional on the numeric D2 stand-ins; U(1)-false)

The best cutoff is L_c = 5e-5 for every interval. No top-up was needed (k = 6 was left at 2.467e-6).

| I | [a, b] | m_a, m_b (e-6) | rank P | m | Λ | E_PP | E_PQ | E_QQ | E_Schur | E_Weyl | shrink | **surplus** | LMI verify min λ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 10 | [10,11]π/16 | 3.489, 3.091 | 1931 | 3.029e-6 | 4.289e-5 | 1.169e-6 | 1.280e-6 | 3.847e-6 | 1.215e-6 | 3.974e-6 | 3.27 | **+1.814e-6** | +2.31e-8 |
| 11 | [11,12]π/16 | 3.091, 2.467 | 1825 | 2.418e-6 | 4.274e-5 | 1.351e-6 | 1.699e-6 | 5.506e-6 | 1.434e-6 | 5.646e-6 | 3.94 | **+9.840e-7** | +2.16e-8 |
| 12 | [12,13]π/16 | 2.467, 3.327 | 1705 | 2.418e-6 | 3.749e-5 | 1.370e-6 | 2.176e-6 | 8.822e-6 | 1.550e-6 | 8.979e-6 | 5.79 | **+8.675e-7** | +2.09e-10 |
| 13 | [13,14]π/16 | 3.327, 3.699 | 1571 | 3.260e-6 | 3.330e-5 | 1.262e-6 | 2.326e-6 | 1.351e-5 | 1.589e-6 | 1.369e-5 | 8.61 | **+1.671e-6** | +3.83e-10 |
| 14 | [14,15]π/16 | 3.699, 5.080 | 1444 | 3.514e-6 | 3.185e-5 | 1.070e-6 | 2.093e-6 | 1.568e-5 | 1.416e-6 | 1.583e-5 | 11.18 | **+2.098e-6** | +7.02e-10 |
| 15 | [15,16]π/16 | 5.080, 5.731 | 1323 | 4.826e-6 | 3.552e-5 | 9.94e-7 | 2.196e-6 | 1.566e-5 | 1.315e-6 | 1.583e-5 | 12.04 | **+3.511e-6** | +8.47e-10 |

- **All 6 pass.** Weyl alone fails every one of them (surplus −8.8e-7 to −1.21e-5).
- The Schur shrink grows with ‖G''‖, from 3.3× to 12.0×. Almost all of the large G'' sits in the Q block, where it is absorbed by Λ − m ≈ 3–4e-5.
- Model counts n_Schur = 1 on all six (n_Weyl = 2, 2, 2, 3, 3, 2).
- The LMI verify margins on I_12..I_15 are small but positive (2e-10..8e-10). They come from the (1 − 1e-3) Λ backoff, so they sit at float level (rigorous* float, not arb).

### 5. Status of the whole t1 = 0 edge [0, π] × {0} (all ψ ∈ [0, π/2] by Thm J; U(1)-false)

- **17 nodes jπ/16, j = 0..16:** all certified positive, min m = 2.467e-6 at 3π/4 (**rigorous* (float)**: A41/A42/A44 witnesses, full eigvalsh, ‖P_V L‖_F ≤ 1.93e-18).
- **32 endpoint LMIs** (2 per interval): all re-verified ≥ 0 in the original basis (**rigorous* (float)**).
- **Schur-Complement Decoupled Chord Theorem:** **proved** (A43).
- **Interval surpluses:** all 16 are positive.
  - I_0..I_9 (A43): +2.28..+2.80e-6.
  - I_10..I_15 (A44): +8.68e-7..+3.51e-6.
  - Overall min **+8.68e-7 at I_12 = [3π/4, 13π/16]**.
- **The surpluses are CONDITIONAL on the numeric stand-in** sup_{s∈I}‖X G''(s) Y‖ ≤ max over the interval's endpoint D2 (h = π/16).
- Hence λ_min(G'(t0, 0) + L(t0)) > 0 for all t0 ∈ [0, π] holds conditionally: **conjectural** as a sup statement, and **rigorous* (float)** at all 17 nodes and 32 LMIs.

### 6. Resources and hygiene

- Strictly serial. Each job is gated by `pgrep -f venv2/bin/python3`.
- One wait-gate bug: the gating bash's own command line contained the pattern, so it waited on itself. It was killed, and prep44/schur44 were then run by hand with no job running. This caused no overlap.
- All jobs used run18.sh: `ulimit -v 1048576`, 1 thread, nice 19, python -P, venv2.

| job | peak RSS | min MemAvailable |
|---|---|---|
| texb44 ×3 | 520–573 MiB | 10.6 GiB |
| build44 ×3 | 566–608 MiB | ≥ 11.2 GiB |
| node44 ×3 | 657 MiB | ≥ 11.2 GiB |
| prep44 | 203 MiB | 11.7 GiB |
| schur44 g16 (6 intervals) | 596 MiB | 11.2 GiB |

- Disk: /workspace 3.0 GB free; /tmp 76 GB free (/tmp/ym35/a44 = 518 MB).
- Nothing binary was committed.

### Next step

1. **Replace the D2 stand-ins with a certified sup bound** for P G'' P, P G'' Q and Q G'' Q on each I_j, using a third-difference / a-posteriori bound on G'_smooth. The tightest case is I_12, which has 1.56× slack in E_Schur.
2. **Run the smooth-vs-cut check at the new mode jumps** (j = 11, 13, 15; 154 → 172 modes).
3. **Start the t1 ≠ 0 interior** with the simplex Schur version (r_Δ²/2), using the 17 edge nodes as triangle vertices.


## Addendum 45 (2026-12-11, 11:38–12:10 PT): exact t0-structure of the t1 = 0 edge; G'_smooth ⪰ G'_cut + 1.005e-8 at all 17 nodes, so the 32 endpoint LMIs hold for the exact model operator; the certified sup bound on G'' is NOT reached (obstruction quantified) [U(1)-false unless noted]

**Status in one line.** The [0, π] × {0} edge is still **conditional** on sup_{I_j} ‖X G'' Y‖ stand-ins. Addendum 45 removes one genuine logical gap: the chord theorem needs a C² family, and the endpoint LMIs are now proved for one. It also shows why the planned analytic sup bound does not close at h = π/16.

### 1. Exact analytic t0-structure (proved, by construction of the model) [U(1)-false]
- **(1a) T_ex is a degree-6 trigonometric polynomial (proved).** mgap.py / texb22.py build T_ex(t0, t1) = K^{1/2} sym(P f01 Π f12 Π f23 Π f_tw P) K^{1/2}. K, f01, f12 and f23 do not depend on the twist, and f_tw enters **linearly**: Ptw(t0, t1) = Σ_{t ≤ T} c_t Σ_{a,b ≤ t} e^{i t1 (2b − t)} e^{i t0 (2a − t)} Y_ab ⊗ Y_ab^T with T = min(S + SP, 2 SP) = 6. So T_ex(t0, 0) = Σ_{q = −6}^{6} A_q e^{i q t0}, where A_{−q} = A_q^* because T_ex is Hermitian after sym. Consequences: T^{(k)}(t0) = Σ (iq)^k A_q e^{iq t0} exactly, and ‖T^{(k)}(t)‖ ≤ Σ_q |q|^k ‖A_q‖ uniformly in t (proved; the constants would be rigorous* (float) once the 13 A_q blocks are built — not built in this round).
- **(1b) G'_smooth is not a trig polynomial (proved).** G'_smooth(t0) = kreal(P_V Φ D M(T(t0)) D Φ^*) with M(T) = (c + 1) P_0(T) − |T|^7 / λ_0(T)^7, taken blockwise (A38 identity). Φ D and P_V do not depend on t0, so G'_smooth = 𝓛(M(T(t0))) with 𝓛 linear and t0-independent. M is a spectral function, |x|^7 for the bulk and the Perron projector / λ_0^{-7}. It is **not** a finite Fourier sum. Because |x|^7 ∈ C^6 \ C^7, and the Perron factors are real-analytic while λ_0 stays simple and isolated, G'_smooth is **C^6 in t0 on every interval where the Perron gap is open** (proved). That is enough for G'', G''' and G''''. Exact Fourier expansion of G' itself: **no**.
- **(1c) The cut family is not C² (proved).** G'_cut, the certified build25 family (modes with |λ|^7/λ_0^7 < 1e-7 dropped, τ-shift subtracted), changes its kept-mode set along t0 (144 → … → 172). So the A43 chord theorem, which needs a C² family, applies to **G'_smooth, not G'_cut**. A43/A44 certified the LMIs for G'_cut. Section 2 closes that gap.
- Perron gap at the nodes (numeric, from section 2): max_{k≥1} |λ_k|/λ_0 ≤ 0.7573 at all 17 nodes (0.6277 at t0 = π). Gap ≥ 0.24 λ_0 at the nodes. A **uniform** gap on each I_j would follow from Weyl plus (1a) once Σ|q|‖A_q‖ is built (not done).

### 2. Smooth vs cut vs exact at all 17 nodes (smooth45.py → smooth45.json) [U(1)-false]
- **What "exact" means here.** G'_smooth is the exact S = 2 / SP = 4 model operator: all modes, no cut, no τ shift. It is the operator the A17/A18 tail machinery is stated for. The physical P2opp gap still carries the separate A17 tail shift, which is unchanged here.
- **Result (rigorous* (float), full eigvalsh at each node).** Δ_j = G'_smooth(jπ/16, 0) − G'_cut(jπ/16, 0) satisfies **1.005e-8 ≤ λ_min(Δ_j) ≤ λ_max(Δ_j) ≤ 1.170e-8 for every j = 0..16**. So Δ_j ⪰ 1.005e-8 · I, which is essentially a scalar shift: the spread is ≤ 1.6e-9. This includes the new mode-jump nodes 11, 13, 15: λ_min(Δ) = 1.037e-8, 1.014e-8, 1.025e-8.
- Direct re-check: λ_min(G'_smooth + L_j) − λ_min(G'_cut + L_j) = +1.145e-8 to +1.150e-8 at all 17 nodes. The minimum is λ_min(G'_smooth + L_12) = 2.4787e-6 at t0 = 3π/4.
- **Transfer lemma (proved, U(1)-true).** If A_cut − mP − ΛQ ⪰ v I and Δ ⪰ δ I, then A_cut + Δ − mP − ΛQ ⪰ (v + δ) I. With the A43/A44 verify_lmin values v ∈ [2.09e-10, 1.50e-6] and δ ≥ 1.005e-8, **all 32 endpoint LMIs G'_smooth + L ⪰ m P + Λ Q hold for the exact C^6 family** (rigorous* (float)). The worst margin rises from 2.09e-10 to ≥ 1.03e-8 (I_12, left end).
- Effect on the finite-difference stand-ins: ‖D2_smooth − D2_cut‖_op ≤ max_j (b_{j+1} + b_{j−1} − 2a_j, 2b_j − a_{j+1} − a_{j−1}) / h² = 8.30e-8 (proved from the eigenvalue brackets), against stand-ins of 2–3e-4. That is negligible, and the A44 surpluses stand unchanged for the smooth family, **still conditional** on the stand-ins.

### 3. The certified analytic sup bound on G'': not reached; the obstruction quantified [numeric diagnosis]
- **What is needed.** At h = π/16 the binding slack m/E_Schur per interval is (I_0..I_15): 5.13, 5.38, 5.95, 6.31, 6.33, 6.68, 6.27, 5.60, 4.34, 5.17, 2.49, 1.69, **1.56 (I_12)**, 2.05, 2.48, 3.67. A certified bound on sup_{I_j}‖P G'' P‖, ‖P G'' Q‖ and ‖Q G'' Q‖ must therefore come within about 1.56× of the point values at I_12.
- **What the best available certified-type constants give.** Even at **first** order and at a **single point** (π/4; A39/A40), the P_V-aware bound on ‖∂G'‖ is 2c κ_P ‖x‖ + κ_R ‖∂R‖_F = 0.0181 + 0.0232 = 0.041, against the true 5.70e-4: **72× loose**. The R part alone is 17× loose (0.0232 vs 1.36e-3). The plain bound ‖ΦD‖² ‖∂R‖_op = 0.933 is 1640× loose. In addition, κ_P and κ_R are power-iteration values, i.e. lower bounds on the operator norm and not certified upper bounds. Second- and third-order Daleckii–Krein bounds compound this loss. On top of that come the sup over the interval (Taylor/Cauchy with G''' or G'''') and the uniform-gap requirement. Any route of this kind lands well over 1.56× at I_12. Direct Taylor (h/2)·sup‖G'''‖ or (h²/8)·sup‖G''''‖ with 𝓛-norm constants is several orders too large, because the 10⁴× P_V cancellation (A38) is invisible to norm bounds.
- **Honest conclusion: NO unconditional rigorous* edge theorem in A45.** The edge [0, π] × {0} (all ψ by Thm J) is certified at the 17 nodes, and in the 32 endpoint LMIs, for the exact smooth family. Between nodes it remains **conditional** on the numeric stand-ins.
- **Cost of closing it by refinement (model count, conjectural).** If a certified sup bound is F× the stand-in, interval j needs k_j = ⌈√(F · E_Schur/m)⌉ sub-intervals, provided sub-node witnesses keep (m, Λ). For F = 17: k = (2 ×10, 3, 4, 4, 3, 3, 3), i.e. **24 new nodes**. For F = 72: k = (4 ×8, 5, 4, 6, 7, 7, 6, 6, 5), i.e. **62 new nodes**. One node costs about 2 min to build plus about 5 min of witness ascent.

### 4. Next frontier
- (a) The cheapest honest route to an unconditional edge is **certified 𝓛-norm constants plus refinement**. Build the 13 A_q blocks to get ‖T^{(k)}‖ (rigorous* float) and a uniform Perron gap per I_j. Replace power-iteration κ by a certified upper bound (e.g. a block-Gram trace/Frobenius bound for Ψ_B, or a Lanczos residual bound). Then decide between F = 17 and F = 72 refinement.
- (b) A sharper alternative: a **Taylor model in ΔT**. G'(t) = G'(t_m) + 𝓛 DM[ΔT(t)] + ½ 𝓛 D²M[ΔT, ΔT] + R_3, with ΔT(t) = Σ_q (e^{iqt} − e^{iqt_m}) A_q exact by (1a). This gives exact first- and second-order pieces (13 and 91 matrices through 𝓛), and only R_3 needs a crude bound, of size ∝ ‖ΔT‖³ ~ (h/2)³.
- (c) The 2D t_1 ≠ 0 interior: the same (1a) structure holds jointly, as a degree-(6, 6) trig polynomial in (t0, t1). The Schur simplex theorem (r_Δ²/2) applies to G'_smooth, with endpoint/vertex LMIs transferred by the section 2 lemma.

Telemetry: smooth45.py ran 17 nodes strictly serially (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19). CPU 540 s, peak RSS 580 MiB, MemAvailable 10.4–11.7 GiB, about 40 s per node, 11:41–11:53 PT. No scratch written.



## Addendum 46 (2026-12-11, 12:00–12:20 PT): the 13 harmonic blocks A_q of T_ex(t0, 0) are built; a uniform Perron gap is certified on all 16 intervals I_0..I_15 (min 0.0209 at I_13); T(t_m) is positive definite at all 16 midpoints (numeric lead: |T|^7 = T^7 would make G'_smooth real-analytic); the exact-midpoint G''(t_m) and the certified Taylor remainder were NOT done in this round, so the edge stays conditional [U(1)-false unless noted]

**Status in one line.** Items 1–2 of the A46 plan are done. Item 3 (exact G''(t_m) through 𝓛 plus a certified remainder) is **not done**, so **no interval passes unconditionally yet**. The [0, π] × {0} edge remains conditional on the A44 numeric D2 stand-ins, exactly as in A45.

Scripts: fit46.py → fit46.json and wnorm46.py → wnorm46.json, both in computations/p2opp_tail_s4_2026_12_10/a18/. Scratch: /tmp/ym35/a46/Aq.bin (q = 0..6 rows, texb block offsets, 3.2 GB). It is **not committed**.

### 1. The harmonic blocks A_q (fit46.py) [U(1)-false]
- **Method.** For each charge block b (145 blocks, max size 1468), T_ex(jπ/16, 0)^b at the 17 certified nodes j = 0..16 is fit by real least squares in the basis {1, cos qt, sin qt}, q = 1..6. That is 13 unknowns from 17 samples, so the fit has 4 spare degrees of freedom per entry. Then A_0 = a_0 and A_q = (b_q − i c_q)/2, with A_{−q} = A_q^*. By A45 (1a) (proved), T_ex(·, 0) is exactly a degree-6 trig polynomial, so the fit recovers the exact A_q up to round-off.
- **Reconstruction check (rigorous* float; the Frobenius norm bounds the op norm).** max_b ‖T_ex(jπ/16) − Σ_q A_q e^{iqjπ/16}‖_F lies between 3.5e-13 and 8.5e-13 at the 17 nodes, with a maximum of **8.52e-13** at j = 8. **This is above the 1e-14 target.** The likely cause is the design-matrix condition number cond(X) = 2.80e4: all samples lie on the half period [0, π], so the ~1e-16–1e-17 data round-off is amplified about 3e4× (numeric diagnosis). Because the residual is 1e-12 and not 1e-9, the degree-6 structure is confirmed. Building texb on the full period (13 equispaced points on [0, 2π)) would make the fit well-conditioned. That is a to-do.
- **Certified op norms (rigorous* float; ‖A_q‖ = max_b ‖A_q^b‖_op since A_q is block-diagonal, svdvals per block):**

| q | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| ‖A_q‖_op | 1.9986 | 0.88805 | 0.16603 | 1.3312e-2 | 4.450e-4 | 4.61e-6 | 1.01e-8 |

  The ‖A_6‖ value of 1.0e-8 sits at the fit-noise level times cond(X), so it should be read as an upper-bound-type value. It does not prove that the true A_6 is nonzero.
- **Global derivative bounds (proved from (1a), constants rigorous* float):** ‖T^{(k)}(t)‖ ≤ 2 Σ_{q≥1} q^k ‖A_q‖ = **2.524, 3.358, 5.210, 9.479** for k = 1, 2, 3, 4, uniformly in t ∈ ℝ.
- **Interval perturbation (proved):** sup_{t∈I_j} ‖T(t) − T(t_m)‖ ≤ Σ_{q≥1} 4 sin(q h/4) ‖A_q‖ = **0.24756**, with h = π/16. This is the radius used for every block. The per-block Δ^b is ≤ this value.

### 2. Uniform Perron gap on every interval (rigorous* float; Weyl's inequality per charge block, proved) [U(1)-false]
At each midpoint t_m = (j + ½)π/16, the full spectrum of every block of T(t_m) = Σ A_q e^{iq t_m} was computed with eigvalsh. Since A_q preserves the charge blocks, Weyl gives λ_0(t) ≥ λ_0(t_m) − Δ^{b00} and max_{non-Perron} |λ(t)| ≤ max_b (max |λ^b(t_m)| + Δ^b), plus a float margin of 1e-12.

| I_j | λ_0(t_m) | max\|λ_{≥1}\|(t_m) | λ_0 lower | \|λ_{≥1}\| upper | **gap g_j ≥** | **ρ_j ≤** |
|---|---|---|---|---|---|---|
| 0 | 3.39206 | 2.56869 | 3.14450 | 2.75909 | 0.38541 | 0.8774 |
| 1 | 3.35717 | 2.54171 | 3.10961 | 2.73211 | 0.37751 | 0.8786 |
| 2 | 3.28873 | 2.48875 | 3.04117 | 2.67915 | 0.36202 | 0.8810 |
| 3 | 3.18933 | 2.41179 | 2.94177 | 2.60219 | 0.33958 | 0.8846 |
| 4 | 3.06267 | 2.31365 | 2.81511 | 2.50405 | 0.31106 | 0.8895 |
| 5 | 2.91333 | 2.19779 | 2.66577 | 2.38819 | 0.27758 | 0.8959 |
| 6 | 2.74657 | 2.06817 | 2.49901 | 2.25857 | 0.24044 | 0.9038 |
| 7 | 2.56801 | 1.92898 | 2.32045 | 2.11938 | 0.20107 | 0.9133 |
| 8 | 2.38348 | 1.78449 | 2.13592 | 1.97489 | 0.16103 | 0.9246 |
| 9 | 2.19878 | 1.63884 | 1.95122 | 1.82924 | 0.12198 | 0.9375 |
| 10 | 2.01965 | 1.49589 | 1.77209 | 1.68629 | 0.08580 | 0.9516 |
| 11 | 1.85182 | 1.35916 | 1.60426 | 1.54956 | 0.05470 | 0.9659 |
| 12 | 1.70135 | 1.23174 | 1.45379 | 1.42214 | 0.03165 | 0.9782 |
| 13 | 1.57521 | 1.11632 | 1.32765 | 1.30672 | **0.02093** | **0.9842** |
| 14 | 1.48199 | 1.01522 | 1.23443 | 1.20562 | 0.02881 | 0.9767 |
| 15 | 1.43157 | 0.93040 | 1.18401 | 1.12080 | 0.06322 | 0.9466 |

- **The Perron eigenvalue stays simple and isolated on every I_0..I_15. The uniform gap is ≥ 0.0209 and ρ ≤ 0.9842 (rigorous* float).** So G'_smooth is C^6 on all of [0, π] (A45 (1b), now unconditional on the gap).
- **The certified gaps are thin on [5π/8, π].** The plain Weyl radius 0.2476 is about 50% of the midpoint gap at I_0 and about 95% at I_13. Any Cauchy-contour bound for P_0^{(k)} has to use a contour radius below g_j/2 ≈ 0.010 there. That makes contour constants for the Perron part about 1/0.01^k large on I_11..I_14, unless the first-order term δ‖T'(t_m)‖ replaces the uniform radius. That is a to-do: ‖T'(t_m)‖ per block has not been computed yet.
- The midpoint ratios max|λ_{≥1}|/λ_0 = 0.757 → 0.650 match the A45 node values (0.7573 at 0, 0.6277 at π), which cross-checks the fit.

### 3. 𝓛-norm constants [proved / rigorous* float, partial]
- **W = ΦD (wnorm46.py).** W W^* is **diagonal** on ℂ^{14³}, because W e_I = ph[I_{S0}] kh[I] e_{rest(I)} (proved). So **‖W‖_op² = max_r Σ_s |ph_s kh_{(r,s)}|² = 4.1114** exactly (rigorous* float). The largest single-charge-block contribution is 1.4068.
- kreal is a unitary rotation when the K-leak is zero (leak ≤ 1.3e-17, A45), so it preserves op and Frobenius norms (proved up to the leak).
- **P_V = Π1^{⊗3} is a Frobenius-orthogonal projection** (as Π1 is an orthogonal projector; idempotence/symmetry of Π1 not re-checked this round). It is **not proved to be op→op contractive.** The certified chain therefore currently runs only through Frobenius: ‖X 𝓛(Z) Y‖_op ≤ ‖𝓛(Z)‖_F ≤ ‖W Z W^*‖_F ≤ 4.111 ‖Z‖_F. This is the plain bound that A45 showed is about 1640× loose on ∂G'.
- **The idea of a small-rank P_j does not apply.** The A43/A44 P_j has rank 1323–1931 out of 2744, so P_j Φ D is not a tiny matrix. ‖P_j Φ D‖_op was not computed.
- **No power-iteration κ is used anywhere in A46.** The certified upper bounds that capture the 10⁴× P_V cancellation (κ_P, κ_R) are still **not available**.

### 4. Exact-midpoint G''(t_m) and certified remainder: NOT DONE [honest status]
- The Daleckii–Krein second derivative through 𝓛 has not been computed. It costs an O(Σ m_b³) = 2.8e10 elementwise divided-difference loop per midpoint (about 5 min each, about 80 min for 16). There is also no certified bound yet on (h/2) sup ‖X G''' Y‖ or (h²/8) sup ‖X G'''' Y‖. **Result: 0 / 16 intervals pass unconditionally. All 16 still pass conditionally on the A44 stand-ins (min surplus +8.68e-7 at I_12).**
- **Structural lead (numeric, U(1)-false).** λ_min(T(t_m)^b) ≥ +2.08e-5 > 0 over all 145 blocks and all 16 midpoints. So T(t_m) ≻ 0 and |T|^7 = T^7 there. If T(t0, 0) ⪰ 0 holds for all t0 (to be proved, e.g. from the K^{1/2}(…)K^{1/2} structure or a positivity certificate), then M(T) = (c + 1)P_0(T) − T^7/λ_0^7 is **real-analytic**: T^7 is a polynomial, and P_0 and λ_0 are analytic while the gap of section 2 is open. In that case G'_smooth(z) = 𝓛(M(T(z))) extends to a complex strip, because T(z) = Σ A_q e^{iqz} is entire with ‖T(t_m + w) − T(t_m)‖ ≤ Σ ‖A_q‖(e^{|q||w|} − 1). Cauchy estimates would then bound every Taylor remainder geometrically, as (δ/r)^K, instead of through the C^6 obstruction of |x|^7. That is the cleanest route to beat the 72–1640× 𝓛-norm loss with a high-order Taylor model. The positivity margin is thin, though (2.1e-5 against the Weyl radius 0.25), so it has to be proved structurally, not by Weyl.

### 5. Resources
fit46: strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P). CPU 254 s, peak RSS 608 MiB, MemAvailable 11.3–11.9 GiB, 12:00–12:04 PT. wnorm46: under 10 s, with MemAvailable 11.9 GiB. Disk: /tmp/ym35/a46 = 3.2 GB (76 GB free before), and /workspace is unchanged. Nothing binary was committed.

### Next step
1. **Prove T_ex(t0, 0) ⪰ 0** (structure or certificate). If it holds, **switch to the analytic Cauchy/Taylor model**: exact G'', G''', G'''' at t_m through 𝓛 (T^7 is a polynomial, so the derivatives are matrix products, not divided differences), plus a geometric Cauchy remainder on a complex disc inside the certified gap.
2. Refit A_q from 13 full-period texb builds, to bring cond(X) to about 1 and the residual to ≤ 1e-14.
3. Use first-order per-block perturbation (δ‖T'(t_m)‖ + ½δ² · 3.358) in place of the uniform 0.2476, to widen the certified gaps on I_11..I_14.


## Addendum 47 (2026-12-11, 12:10–12:40 PT): exact harmonic blocks A_q by harmonic index (residual 2.2e-15); T_ex ⪰ 0 is NOT structural at SP = 4 (diagnosis), but |T|^7 = T^7 is not needed exactly (near-PSD transfer lemma, proved); per-block first-order Perron gaps widened 7.1× at I_13; holomorphic Bauer–Fike radius R_j > h/2 on 12/16 intervals; exact G''(t_m) and the certified Cauchy sup were NOT done, so 0/16 intervals pass unconditionally [U(1)-false unless noted]

Script: a47.py → a47.json (computations/p2opp_tail_s4_2026_12_10/a18/). Scratch: /tmp/ym35/a47/Aq.bin (q = 0..6, texb offsets, 3.2 GB) and blk.jsonl. **Not committed.**

### 1. Is T_ex(t0, 0) ⪰ 0 structurally? Diagnosis
- **The exact-compression limit is PSD (proved; U(1)-true as an abstract lemma).** In the rotor basis, the pair operators are compressions of **multiplication operators**: Σ_ab Y_ab ⊗ Y_ab^T is multiplication by χ_t(z_i z_j^{-1}). The twisted pair with phases e^{i t0 (2a−t)} e^{i t1 (2b−t)} is multiplication by χ_t(g(t0) z_3 g'(t1) z_0^{-1}) for torus elements g, g'. Multiplication operators commute. So with untruncated intermediate spins (S' → ∞), M_∞(t0, t1) = P m_F P with F = f(z0 z1^{-1}) f(z1 z2^{-1}) f(z2 z3^{-1}) f(g z3 g' z0^{-1}). If f ≥ 0 pointwise, then M_∞ ⪰ 0 for **all (t0, t1) ∈ ℝ²**, and T_∞ = K^{1/2} M_∞ K^{1/2} ⪰ 0 by congruence.
- **f > 0 (numeric).** f = Σ_{t≤6} (t+1) w^{t(t+2)} χ_t with w = 0.779 has min f = f(−1) = **8.76e-3** and max f(1) = 4.558 on a 20001-point θ grid (numeric, not certified this round). It is positive but small, so min F ≈ 6e-9. Even in the exact limit, the structural margin is essentially nil.
- **The SP = 4 model is not of that form (proved diagnosis).** Moving per-link cutoffs through the multiplication operators gives M_ex = Π_A m01 p1 m12 p2 m23 p3 m_tw p0 Π_A. That is a cyclic chain of non-commuting spin-≤4 compressions, and M_ex is **not Hermitian** (defect 4.2e-3, texb json). T_ex = kh sym(M_ex) kh, and the symmetric part of a product of non-commuting compressions has no Gram or P m_F P factorisation. **So T_ex(t0, 0) ⪰ 0 is NOT proved algebraically.** At SP = 4 it is "exact-limit PSD + truncation error". The 2.08e-5 floor is a truncation-scale number, not a structural one.
- **The certificate route fails at this resolution (rigorous* float).** The exact midpoint minimum is λ_min(T(t_m)) = **+2.077e-5** (all 145 blocks, all 16 t_m; it lies between 2.08e-5 at I_0 and 2.57e-5 at I_9/I_10). The per-block Weyl radius is up to **0.24756**. So Weyl only certifies λ_min(T(t)) ≥ −0.2475 on each I_j, which is useless. An earlier probe on S = sym(M_ex) (block 40: λ_min(S) = 1.44e-2 against Δ_S = 2.13) fails the same way. A grid certificate would need a mesh of about 1e-5.
- **2D (t0, t1) check:** not run this round. Only the exact-limit lemma above covers ℝ².

### 2. Near-PSD transfer lemma (proved; U(1)-true): exact PSD is not needed
For Hermitian T, |T|^7 − T^7 = 2 (T_−)^7 with T_− = max(−T, 0). If λ_min(T(t)) ≥ −ε on I_j, then ‖|T|^7 − T^7‖_op ≤ 2ε^7 and ‖·‖_F ≤ 2ε^7 √N_neg, with N_neg ≤ 14⁴. P_0 and λ_0 are untouched, since the Perron eigenvalue λ_0 > 0. So G'_smooth = G'_poly + E with G'_poly(t) := 𝓛((c+1)P_0 − T^7/λ_0^7), which is **real-analytic and holomorphic** wherever the Perron eigenvalue is isolated, and ‖E‖_op ≤ ‖W‖² · 2ε^7 √N_neg / λ_{0,lo}^7. The A43 chord theorem runs on G'_poly with the endpoint LMIs shifted by η = sup‖E‖, at a cost of 2η in the surplus, and **no derivative of E is needed**. With ‖W‖² = 4.111, √N_neg ≤ 196 and λ_{0,lo} ≥ 1.18, η ≤ 1e-7 needs ε ≤ about 0.05. The current Weyl ε is 0.2475, which is **not enough**. A local certificate of λ_min(T) ≥ −0.05 on each I_j is therefore enough to remove the PSD question entirely. That is a much weaker target than exact PSD.

### 3. Exact A_q by harmonic index (rigorous* float)
- Ptw(t0, 0) = Σ_{q=−6..6} e^{iqt0} Ptw_q, where Ptw_q collects the terms with 2a − t = q. The check Σ_q Ptw_q = Ptw at t0 = 0 holds exactly (difference **0.0**). The chain is linear in Ptw, so M_q is the chain with Ptw_q, B_q = (M_q + M_{−q}^*)/2 and A_q = kh B_q kh (exact algebra).
- **Reconstruction at all 17 certified nodes: max_b ‖T_ex(jπ/16) − Σ A_q e^{iqjπ/16}‖_F = 2.19e-15.** This meets the ≤ 1e-14 target and is 390× better than A46's 8.52e-13. The difference from the A46 least-squares A_q is 2.28e-12 Fro, consistent with A46's cond 2.8e4.
- ‖A_q‖_op for q = 0..6: 1.99859, 0.888048, 0.166034, 1.33118e-2, 4.4500e-4, 4.612e-6, **1.0139e-8**. So A_6 ≠ 0 is genuine (degree exactly 6).

### 4. Widened per-block Perron gaps and holomorphic radii (rigorous* float; Weyl/Taylor/Bauer–Fike per charge block, proved)
- **Per-block first order:** sup_{|t−t_m|≤h/2} ‖T_b(t) − T_b(t_m)‖ ≤ min(Δ_b, r‖T'_b(t_m)‖ + r² Σ q²‖A_{q,b}‖), with r = h/2 and the exact ‖T'_{b00}(t_m)‖ from eigvalsh. The global bound 2Σ q‖A_{q,b}‖ is used for the other blocks.
- **Holomorphic radius R_j:** the largest R with 2Δ_{b00}(R) < λ_0 − λ_1^{b00} and Δ_{b00}(R) + Δ_b(R) < λ_0 − max|λ^b| for all b ≠ b00. Here Δ_b(R) = Σ_{q≥1} 2(e^{qR} − 1)‖A_{q,b}‖ ≥ sup_{|w|≤R} ‖T_b(t_m + w) − T_b(t_m)‖ for complex w. T(t_m) is Hermitian, so by Bauer–Fike the Perron eigenvalue of T(z) stays simple and isolated on the whole disc.

| I_j | gap_mid | A46 gap | **A47 gap ≥** | ρ ≤ | R_j | R_j/(h/2) |
|---|---|---|---|---|---|---|
| 0 | 0.8234 | 0.3854 | 0.4917 | 0.8488 | 0.1647 | 1.678 |
| 2 | 0.8000 | 0.3620 | 0.4523 | 0.8555 | 0.1605 | 1.635 |
| 4 | 0.7490 | 0.3111 | 0.3918 | 0.8647 | 0.1513 | 1.541 |
| 6 | 0.6784 | 0.2404 | 0.3197 | 0.8760 | 0.1383 | 1.408 |
| 8 | 0.5990 | 0.1610 | 0.2471 | 0.8888 | 0.1234 | 1.256 |
| 10 | 0.5238 | 0.0858 | 0.1856 | 0.9009 | 0.1089 | 1.110 |
| 11 | 0.4927 | 0.0547 | 0.1632 | 0.9047 | 0.1029 | 1.048 |
| 12 | 0.4696 | 0.0317 | 0.1496 | 0.9048 | 0.0984 | 1.002 |
| 13 | 0.4589 | **0.0209** | **0.1488** | 0.8978 | 0.0963 | **0.981** |
| 14 | 0.4668 | 0.0288 | 0.1666 | 0.8786 | 0.0978 | 0.997 |
| 15 | 0.5012 | 0.0632 | 0.2108 | 0.8417 | 0.1046 | 1.065 |

  (The odd rows I_1..I_9 interpolate monotonically and are in a47.json.) **The minimum certified gap rises from 0.0209 to 0.1488, a 7.1× gain, and ρ ≤ 0.9048 everywhere.** **R_j > h/2 on 12/16 intervals.** I_13 and I_14 fall just short (0.981 and 0.997), and I_12 is barely above (1.002). Those three need two sub-discs, or the exact per-block ‖T'_b(t_m)‖ for the non-Perron blocks in place of the global 2Σ q‖A_{q,b}‖.

### 5. Exact G''(t_m) and the certified Cauchy sup: NOT DONE [honest status]
Neither the T^7 product-rule G''(t_m) through 𝓛 nor the circle evaluation of G'_poly(z) was run this round. One 𝓛 evaluation (Gfull) costs about 40 s, and (T^7)'' costs about 18 block-matmul sets per point. The certified sup also needs λ_min(T) ≥ −ε with ε ≲ 0.05 (sec. 2), which is not yet certified. **Unconditional intervals: 0 / 16.** The edge remains conditional on the A44 numeric D2 stand-ins (min surplus +8.68e-7 at I_12).

### 6. Resources
a47.py was strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P). CPU 386 s, wall 505 s, peak RSS 751 MiB (734 MiB by run18), MemAvailable 11.3–11.9 GiB, 12:23–12:31 PT. Two earlier attempts aborted: one on a path bug, one at the 1 GiB cap at block 61 (m = 1260) before in-place kh scaling. Neither wrote anything to the repo. Disk: /tmp/ym35/a47 = 3.2 GB, and /workspace is unchanged apart from the script and json.

### Next step
1. **Certify λ_min(T(t)) ≥ −0.05 on each I_j** using the exact A_q. Only the blocks whose midpoint λ_min is below Δ_b need work, and the bottom eigenspaces are kh-suppressed. Use a per-block relative bound ‖T_m^{-1/2}(T(t) − T_m)T_m^{-1/2}‖, or a sub-grid restricted to the bottom spectral window. Then G'_smooth = G'_poly + O(1e-7) by sec. 2.
2. Run the Cauchy-through-𝓛 bound on G'_poly with discs of radius R_j (two sub-discs on I_12..I_14), subtracting the exact Taylor polynomial at t_m, and plug the result into the A43 Schur chord.


## Addendum 48 (2026-12-11, 12:40–12:52 PT): λ_min(T_ex(t0, 0)) ≥ −0.03 certified on ALL of [0, π]; so G'_smooth = G'_poly + E with ‖E‖_op ≤ 4.75e-9 everywhere on the edge, and the exact transfer cost is 2η (proved); the exact G''_poly(t_m) and the Cauchy-through-𝓛 sup were NOT run this round, so 0/16 intervals are unconditional [U(1)-false unless noted]

**Status in one line.** Item 1 of the A47 plan is done, and it is cheaper than planned: ε = 0.03, not 0.05. The analytic surrogate G'_poly(t) = 𝓛((c+1)P_0 − T^7/λ_0^7) now differs from the exact model operator G'_smooth by at most 4.75e-9 in operator norm on every I_j. **Items 2–3 (exact G''_poly(t_m) and the certified sup) were not run.** The edge stays conditional on the A44 numeric D2 stand-ins (min surplus +8.68e-7 at I_12). From now on that surplus is reduced by at most 2η ≤ 9.5e-9.

Script: psd48.py → a48_psd.json (computations/p2opp_tail_s4_2026_12_10/a18/). Input: /tmp/ym35/a47/Aq.bin (exact A_q, A47 sec. 3) and blk.jsonl (A47 per-block midpoint eigvalsh). No scratch was written, and nothing binary was committed.

### 1. Certificate: λ_min(T(t)) ≥ −0.03 for every t ∈ [0, π] (rigorous* (float); U(1)-false)
- **Perturbation lemma (proved).** T_b(t) = A_{0,b} + Σ_{q=1}^{6} (A_{q,b} e^{iqt} + h.c.) per charge block, so sup_{|t−s|≤d} ‖T_b(t) − T_b(s)‖_op ≤ Δ_b(d) := Σ_{q=1}^{6} 4 sin(q d/2) ‖A_{q,b}‖_op. If T_b(s) + (ε − Δ_b(d)) I ≻ 0, Weyl gives λ_min(T_b(t)) ≥ −ε on [s − d, s + d].
- **(i) No new work needed (120/145 blocks on every I_j; rigorous* float from the A47 midpoint eigvalsh):** Tmin_b(t_m) − Δ_b(h/2) ≥ −0.03.
- **(ii) The 25 remaining blocks** (b = 45–48, 54–56, 62–65, 71–73, 79–82, 88–90, 96–99, sizes 512–1468, including the Perron block b00 = 72) fail (i) on all 16 intervals, which gives 400 (block, interval) pairs. Each I_j is split into K_b equal sub-intervals, with K_b the least integer such that Δ_b(h/(2K_b)) ≤ 0.9ε. That gives K_b ∈ {3, 5, 8, 10} and Δ_b ∈ [0.0214, 0.0244]. At each sub-midpoint s, **Cholesky of T_b(s) + (ε − Δ_b(d) − 1e-10) I succeeded**: 1888 Cholesky certificates (118 per interval), **0 failures, 0 adaptive splits**. The worst diagonal shift used is +5.22e-3, so the true sub-point minimum eigenvalue is ≥ −5.2e-3 with room to spare. This is rigorous* (float): a Cholesky backward error of ~m·u·‖T‖ ≈ 1e-12 is far below both the 1e-10 margin and the 5e-3 shift.
- **Conclusion (rigorous* float): λ_min(T_ex(t0, 0)) ≥ −0.03 for all t0 ∈ [0, π]**, and by Thm J for all ψ ∈ [0, π/2]. (The A47 Weyl-only value was −0.2475.) Why it is cheap: the bottom eigenvalues are only ~1e-5 negative-safe, but the per-block derivative radius is about 2.4 · d, so d ≈ 0.01–0.03 suffices.

### 2. ‖E‖_op on each interval (A47 sec. 2 lemma; constants rigorous* float)
η_j := ‖W‖² · 2ε^7 · √N_neg / λ_{0,lo,j}^7, with ‖W‖² = 4.1114, ε^7 = 2.187e-11, √N_neg ≤ 14² = 196, and λ_{0,lo,j} = λ_0(t_m) − min(Δ_{b00}(h/2), first-order A47 radius). The chain is ‖𝓛(Z)‖_op ≤ ‖𝓛(Z)‖_F ≤ ‖W‖² ‖Z‖_F, with ‖|T|^7 − T^7‖_F = 2‖T_−^7‖_F ≤ 2ε^7 √N_neg and P_0, λ_0 unaffected since λ_0 > 0.

| I_j | 0 | 4 | 8 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|
| λ_{0,lo} | 3.2508 | 2.8959 | 2.2220 | 1.8719 | 1.7128 | 1.5718 | 1.4555 | 1.3723 | 1.3316 |
| η_j | 9.2e-12 | 2.1e-11 | 1.3e-10 | 4.4e-10 | 8.2e-10 | 1.49e-9 | 2.55e-9 | 3.85e-9 | **4.75e-9** |

(All 16 rows are in a48_psd.json.) **sup_{[0,π]} ‖G'_smooth − G'_poly‖_op ≤ 4.75e-9.**

### 3. Exact transfer inequality (proved; U(1)-true as an abstract statement)
Let η ≥ sup_{I_j} ‖E‖_op, where G'_smooth = G'_poly + E, and assume the endpoint LMIs G'_smooth(x) + L_x ⪰ mP + ΛQ hold at x ∈ {a, b} (A45: true for all 32).
1. Endpoints: G'_poly(x) + L_x ⪰ mP + ΛQ − ηI = (m − η)P + (Λ − η)Q, using P + Q = I. **The gap Λ − m is unchanged.**
2. G'_poly is real-analytic on I_j, because the Perron eigenvalue is simple there (A46/A47). So the A43 Schur chord theorem applies to G'_poly with (m − η, Λ − η): λ_min(G'_poly(t) + L(t)) ≥ m − η − E_PP − E_PQ²/(Λ − m − E_QQ), with E_XY = (h²/8) sup_{I_j} ‖X G''_poly Y‖.
3. Interior: G'_smooth(t) + L(t) = G'_poly(t) + L(t) + E(t) ⪰ (λ_min(G'_poly + L) − η) I.
**So λ_min(G'_smooth(t) + L(t)) ≥ m − 2η − E_PP − E_PQ²/(Λ − m − E_QQ). The total cost is exactly 2η, the denominator is unaffected, and no derivative of E (which is only C^6) is needed.** On the edge, 2η ≤ 9.5e-9, which is 1.1% of the smallest A44 surplus (8.68e-7 at I_12, where 2η = 3.0e-9). The A44 conditional surpluses therefore carry over to the exact model operator as soon as the stand-ins are replaced by certified sup_{I_j} ‖X G''_poly Y‖.

### 4. Exact G''_poly(t_m) and the Cauchy-through-𝓛 sup: NOT DONE [honest status]
- Not run this round, so there is no comparison with the A44 FD stand-ins yet. **Unconditional intervals: 0/16.**
- **Planned method (with its cost now quantified, conjectural until run):** (a) exact G''_poly(t_m) in the eigenbasis of T(t_m). For x^7, the second divided difference is polynomial, so (T^7)'' = 2 Σ_{q=0}^{5} (X Λ^q X) ∘ h_{5−q}(λ_i, λ_j) + X_2 ∘ g[λ_i, λ_j]. That is about 12 block matmul sets per midpoint (not O(m³) elementwise loops). P_0'', λ_0' and λ_0'' come from rank-one reduced-resolvent formulas in b00. (b) Certified sup: an N-point FFT of 𝓛^ℂ(M(T(z))) on circles |z − c_s| = r_s, with 𝓛^ℂ(Z) := 𝓛(Z_h) + i 𝓛(Z_a) as the holomorphic extension, because kreal/PVfull are only real-linear. Aliasing and Taylor tails are bounded by a crude disc bound M_R ≤ 2‖W‖² sup ‖M(T(z))‖_F times (r/R)^N and (s/R)^K. **The tolerance is looser than A45 assumed:** E_XY = (h²/8)·sup, so an error of 1e-5 in sup‖G''‖ costs only 5e-8 of surplus. Even so, with R_j/(h/2) ∈ [0.98, 1.68], two or three sub-discs and N ≈ 20–30 complex 𝓛-evaluations per sub-disc are needed, i.e. about 40–90 evaluations per interval at about 30–60 s each. That is too long for this round.

### 5. Resources
psd48.py ran strictly serially (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P). CPU 179 s, wall 241 s, peak RSS 417 MiB, MemAvailable 11.0–11.9 GiB, 12:43–12:47 PT. Disk: unchanged.

### Next step
1. Exact G''_poly(t_m) at the 16 midpoints with the eigenbasis polynomial divided-difference formula (about 2–3 min per midpoint), compared with the A44 stand-ins.
2. Cauchy-FFT certified sup on I_0 (R/(h/2) = 1.68), end to end, then I_12–I_14 with sub-discs. Feed the results into sec. 3 with the 2η ≤ 9.5e-9 transfer cost.

## Addendum 49 (2026-12-11): Complex-Linear Cauchy-FFT Tail & Aliasing Theorem; first UNCONDITIONAL edge intervals (I_0, I_1, I_2) [U(1)-false]

Scripts: a18/common49.py, st1_49.py (centre data + crude disc bound), pb49.py (Cauchy-DFT of Z on the circle), pc49.py (L-application, projections, certified sup, Schur chord), chain49.sh; results a18/pc49_c<j>.json, a18/pb49_c<j>.json, a18/st1_49_c<j>.json. Scratch (NOT committed): /tmp/ym35/a49 (DFT coefficient blocks Z<n>.bin).

### 1. Theorem (Complex-Linear Cauchy-FFT Tail & Aliasing) [proved, U(1)-true]
(a) **Complex-linear extension and its norm (constant 1, not sqrt 2).** For Hermitian H, L(H) = kreal(PVfull(W H W^*)) = Re(U^* PVfull(W H W^*) U) with U = Q diag(1_{n+}, i 1_{n-}) unitary (read off from common25.kreal: Gk = [[A, -B],[B, A]] blocks = Re of U^*(Mr + i Mi)U) and PVfull = Pi1^{(x)3} acting entrywise with REAL coefficients, hence complex-linear on complex matrices. Put Y(Z) := U^* PVfull(W Z W^*) U (complex-linear). For Z = Z_h + i Z_a (Z_h = (Z+Z^*)/2, Z_a = (Z-Z^*)/(2i) Hermitian), L_C(Z) := L(Z_h) + i L(Z_a) = Re Y(Z_h) + i Re Y(Z_a) = (Y(Z) + conj(Y(Z^*)))/2, using Y(Z^*) = Y(Z_h) - i Y(Z_a). So L_C is complex-linear, equals L on Hermitian Z, and L_C(Z^*) = conj(L_C(Z)) (L maps Hermitian to real symmetric). Norm: ||L_C(Z)||_op <= (||Y(Z)||_op + ||Y(Z^*)||_op)/2 <= max(||PVfull(WZW^*)||_F, ||PVfull(WZ^*W^*)||_F) <= ||W Z W^*||_F <= ||W||_op^2 ||Z||_F, because PVfull is a Frobenius-orthogonal projection (Pi1 real symmetric idempotent: checked |Pi1 - Pi1^T| = 0, |Pi1^2 - Pi1| <= 1.1e-16; Q orthogonal to 3.1e-15) and ||XY||_F <= ||X||_op ||Y||_F. **Constant 1** (the sqrt 2 suggested before is not needed; it would be the constant for the cruder ||L(Z_h)|| + ||L(Z_a)|| route). ||W||^2 = 4.1114 (A46, exact diagonal W W^*).
(b) **Conjugate symmetry and Hermitian DFT coefficients.** T(z) = sum_{q=-6..6} A_q e^{iqz} with A_{-q} = A_q^* gives T(conj z) = T(z)^*; P_0, lam_0 (simple Perron pair of block b00, holomorphic while the b00 gap is open) inherit it, so Z(z) := (c+1)P_0(T(z)) - T(z)^7/lam_0(z)^7 satisfies Z(conj z) = Z(z)^* and G'_poly = L_C(Z) satisfies G'_poly(conj z) = conj(G'_poly(z)). On z_k = s + r e^{2 pi i k/N} (s real, N even), z_{N-k} = conj(z_k), so only k = 0..N/2 (N/2+1 points, k = 0 and N/2 real) are evaluated. The DFT coefficients Zhat_n = (1/N) sum_k Z(z_k) w^{-kn} are **Hermitian** (Zhat_n^* = (1/N) sum_k Z(z_{-k}) w^{kn} = Zhat_n), and by complex linearity the G-level DFT is chat_n = L_C(Zhat_n) = L(Zhat_n): **one real L-application per coefficient**, not per circle point.
(c) **Cauchy, aliasing, tail.** If G(z) = sum_n c_n (z-s)^n is holomorphic on |z-s| <= R with sup_{|z-s|=R} ||G|| <= M_R, then ||c_n|| <= M_R/R^n (Cauchy integral). For 0 <= n < N the DFT on radius r < R aliases exactly: chat_n = sum_{l>=0} c_{n+lN} r^{n+lN} (no negative powers), so ||c_n - chat_n/r^n|| <= sum_{l>=1} (M_R/R^{n+lN}) r^{lN} = (M_R/R^n) rho^N/(1-rho^N), rho = r/R. For projectors X, Y (||X||, ||Y|| <= 1), d < R, x = d/R and any 2 <= NL <= N:
sup_{|t-s|<=d} ||X G''(t) Y|| <= sum_{n=2}^{NL-1} w_n ||X chat_n Y|| + sum_{n=NL}^{N-1} w_n ||W||^2 ||Zhat_n||_F + Alias + Tail,  w_n = n(n-1) d^{n-2}/r^n,
Alias = (M_R/R^2) [rho^N/(1-rho^N)] sum_{n=2}^{N-1} n(n-1) x^{n-2},  Tail = (M_R/R^2) sum_{n>=N} n(n-1) x^{n-2} = (M_R/R^2) x^{N-2} [N(N-1)/(1-x) + 2N x/(1-x)^2 + 2 x^2/(1-x)^3]
(the closed form is d^2/dx^2 [x^N/(1-x)]; checked against the direct sum to 1e-16 relative). The middle sum uses ||X chat_n Y|| <= ||L_C(Zhat_n)||_op <= ||W||^2 ||Zhat_n||_F from (a). In floating point the computed Zhat_n has a tiny anti-Hermitian part Za; its contribution i L(Za) is bounded by ||W||^2 ||Zhat_n - Zhat_n^*||_F / 2 and added (herm_term, <= 6.4e-16).
(d) **Certified crude disc bound M_R [rigorous* (float)].** Per block, sup_{|w|<=R} ||T_b(s+w) - T_b(s)|| <= Dop_b(R) = sum_q 2(e^{qR}-1)||A_{q,b}||_op, and the same with Frobenius norms DF_b(R) (|e^{+-iqw} - 1| <= e^{qR} - 1). ||(T+E)^7||_F <= ||T^7||_F + ||E||_F((tau+||E||)^7 - tau^7)/||E||, tau = ||T||_op (each of the C(7,k) words with k >= 1 E-factors has Frobenius norm <= ||E||_F ||E||^{k-1} tau^{7-k}); ||T_b(s)^7||_F and tau from eigvalsh at s. Perron block: if Dop_00(R) < g/2 (g = l0(s) - l1(s), the b00-INTERNAL gap; other blocks do not enter the formula for Z, which is defined blockwise), Bauer-Fike/Kato on the circle Gamma = {|zeta - l0| = g/2} gives exactly one eigenvalue lam_0(z) inside, |lam_0(z)| >= l0 - Dop_00 and ||P_0(z)||_op = ||P_0(z)||_F (rank 1) <= (g/2)/(g/2 - Dop_00). Then ||Z(z)||_F^2 <= sum_b [(c+1)||P_0||[b=b00] + ||T_b^7||_F/(l0 - Dop_00)^7]^2 =: M_Z^2 and M_R = ||W||^2 M_Z.

### 2. Certified intervals [rigorous* (float), U(1)-false; zero numeric D2G' stand-ins]
Pipeline per interval I_j = [j pi/16, (j+1) pi/16]: ONE Cauchy disc centred at s = t_m (d = h/2 = pi/32 = 0.09817), R = 0.25 (b00 gap allows it: Dop_00(0.25) < g/2), r = 0.10308 (= 1.05 d, so float roundoff in chat_n/r^n is not amplified), N = 32 (17 complex points), Frobenius coefficients n = 2..31, L applied for n = 2..NL-1 until the remaining Frobenius sum < 2e-7. Perron pair at each complex point by inverse iteration with right AND left vectors, P_0 = v u^T/(u^T v), residuals <= 6e-15, |P_0^2 - P_0|, |T P_0 - lam P_0| <= 2e-15. Schur pair (P, Q, m, Lam) and endpoint LMIs exactly as A43 (re-verified lmin >= 0 in the original basis; transferred to G'_smooth by A45 and to G'_poly by A48 at cost eta_j); surplus = m - 2 eta_j - E_PP - E_PQ^2/(Lam - m - E_QQ), E_XY = (h^2/8) sup.

| I_j | M_R | Alias | Tail | NL | sup PP / PQ / QQ | E_PP / E_PQ / E_QQ | 2 eta_j | E_Schur | **surplus (unconditional)** | A43/A44 conditional surplus |
|---|---|---|---|---|---|---|---|---|---|---|
| I_0 | 177.93 | 1.239e-08 | 3.216e-06 | 9 | 1.185e-04 / 1.646e-04 / 6.323e-04 | 5.711e-07 / 7.932e-07 / 3.047e-06 | 1.838e-11 | 5.861e-07 | **2.248e-06** (PASS) | 2.282e-06 |
| I_1 | 185.40 | 1.291e-08 | 3.351e-06 | 9 | 1.137e-04 / 1.639e-04 / 6.318e-04 | 5.477e-07 / 7.901e-07 / 3.045e-06 | 2.019e-11 | 5.624e-07 | **2.271e-06** (PASS) | 2.307e-06 |
| I_2 | 202.20 | 1.408e-08 | 3.655e-06 | 9 | 1.051e-04 / 1.626e-04 / 6.315e-04 | 5.063e-07 / 7.834e-07 / 3.043e-06 | 2.387e-11 | 5.211e-07 | **2.324e-06** (PASS) | 2.367e-06 |

**Exact G''_poly(t_m) = 2 chat_2/r^2 vs the A43/A44 finite-difference stand-ins** (same P, Q):

| I_j | PP exact / FD | PQ exact / FD | QQ exact / FD | ||G''(t_m)||_op |
|---|---|---|---|---|
| I_0 | 1.052e-04 / 1.123e-04 | 1.417e-04 / 1.418e-04 | 5.659e-04 / 5.624e-04 | 5.947e-04 |
| I_1 | 9.977e-05 / 1.071e-04 | 1.408e-04 / 1.405e-04 | 5.656e-04 / 5.628e-04 | 5.941e-04 |
| I_2 | 9.099e-05 / 9.694e-05 | 1.391e-04 / 1.388e-04 | 5.651e-04 / 5.626e-04 | 5.928e-04 |

**Result: 3 of 16 edge intervals are now UNCONDITIONAL rigorous* (float)** (I_0, I_1, I_2): lambda_min(G'_smooth(t, 0) + L(t)) > 0 for all t in those intervals, hence (Thm J) for all psi in [0, pi/2] there [U(1)-false]. The sup bounds come from the exact holomorphic structure only (no finite differences); the certified sup exceeds the exact midpoint value by only the Taylor variation over the interval (+6–12%), and Alias + Tail <= 3.3e-6 in sup units (<= 1.6e-8 of surplus).
Honest caveats: (i) rigorous* (float) means double-precision eigvalsh/LU/norms without interval arithmetic (perron residuals, Hermiticity and projector identities are reported); ||A_q||_op are A47 float SVDs; (ii) T(z) is the A47 harmonic table (reconstruction residual 2.19e-15 Frobenius vs the texb nodes), which is also the operator A48 used for eta; (iii) the remaining 16 - 3 intervals stay conditional on the A44 D2G' stand-ins.

### 3. Resources
Strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2). Per interval: st1 ~21 s, pb49 (17 complex points x 145 blocks, T^7 + b00 Perron) ~5.5 min CPU ~205 s, pc49 (<= 9 L-applications) ~60 s, peak RSS 648 MiB (pc49) / 495 MiB (pb49), MemAvailable 10.6–12.0 GiB. Scratch /tmp/ym35/a49 (~6 GB per centre, not committed); /workspace unchanged except small JSON/py.

### Next step
Run the same pipeline (chain49.sh, J = next intervals) on the remaining edge intervals: ~7 min each, so I_3..I_15 is ~1.5 h serial. I_12..I_15 have smaller conditional slack (A44: 1.56x at I_12) and larger D2G' (3.3e-3 at 15pi/16); there R is limited by the b00 gap at the centre and may need R < 0.25 or two sub-discs per interval (N = 32 suffices as long as x = d/R <= 0.4). Then apply the same Cauchy-FFT bound to the t1 != 0 simplices (r_Delta^2/2 Schur version).

## Addendum 50 (2026-12-11, 13:19–14:00 PT): b00-gap / safe-radius diagnostics at all 16 edge centres; the A49 pipeline with per-centre (N, R) certifies further edge intervals UNCONDITIONALLY [U(1)-false unless noted]

Scripts: a18/chain50.sh (st1 at centres j = 3..15), a18/chain50b.sh (pb49 -> pc49 per interval with per-centre (N, R); Z<n>.bin scratch deleted after each verified pc49_c<j>.json); results a18/st1_49_c<j>.json (j = 3..15), a18/pb49_c<j>.json, a18/pc49_c<j>.json. The theorem and scripts are those of A49, unchanged; only the arguments (N, R) change. Scratch (NOT committed): /tmp/ym35/a49/c<j>.

### 1. Correction to the A49 plan: R = 0.25 is NOT admissible for j >= 6 [rigorous* (float), U(1)-false]
The A49 crude disc bound needs Dop_00(R) = sum_q 2(e^{qR}-1)||A_{q,b00}||_op < g/2 (b00-internal Perron gap at the real centre s_j). Dop_00 does not depend on s, Dop_00(0.25) = 0.7512, while g/2 falls monotonically from 0.884 (j = 0) to 0.404 (j = 15). So R = 0.25 is admissible only for j <= 5 (pc49 asserts it), and R_max(j) := sup{R : Dop_00(R) < g/2} drops from 0.286 to 0.145. Since Tail ~ x^(N-2) with x = d/R, a smaller R is paid for with a larger N (pb49 cost ~ N/2 + 1 circle points). The per-centre choice below takes the smallest N whose certified budget c8 (Tail + Alias) (c8 = h^2/8) is <= 2e-7 with R < R_max, from the A49 sec. 1(d) M_R formula evaluated on the st1 data (the M_R values are rigorous* (float); the (N, R) choice is a design decision).

The '2 sub-discs' column conservatively reuses the CENTRE data (a disc of radius R + pi/64 around s_j contains each sub-disc of radius R around s_j +- pi/64), which is too lossy for I_11..I_15. A fresh st1 at each sub-centre s_j +- pi/64 is what Addendum 51 should use [plan, numeric].
| centre j | s_j | l0 | l1 | g/2 | Dop_00(0.25) | R=0.25 ok? | R_max (Dop_00(R)=g/2) | best 1-disc (N, R): E-budget c8(Tail+Alias) | 2 sub-discs (d=pi/64, N=32): E-budget |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 0.0982 | 3.3921 | 1.6240 | 0.8840 | 0.7512 | yes | 0.2864 | N=32, R=0.280: 1.0e-09 | R=0.230: 3.9e-16 |
| 1 | 0.2945 | 3.3572 | 1.6068 | 0.8752 | 0.7512 | yes | 0.2841 | N=32, R=0.280: 1.4e-09 | R=0.230: 4.9e-16 |
| 2 | 0.4909 | 3.2887 | 1.5731 | 0.8578 | 0.7512 | yes | 0.2794 | N=32, R=0.275: 2.3e-09 | R=0.225: 9.4e-16 |
| 3 | 0.6872 | 3.1893 | 1.5240 | 0.8327 | 0.7512 | yes | 0.2726 | N=32, R=0.265: 5.5e-09 | R=0.220: 2.5e-15 |
| 4 | 0.8836 | 3.0627 | 1.4615 | 0.8006 | 0.7512 | yes | 0.2638 | N=32, R=0.260: 1.5e-08 | R=0.210: 9.2e-15 |
| 5 | 1.0799 | 2.9133 | 1.3876 | 0.7628 | 0.7512 | yes | 0.2533 | N=32, R=0.250: 6.0e-08 | R=0.200: 4.7e-14 |
| 6 | 1.2763 | 2.7466 | 1.3051 | 0.7208 | 0.7512 | NO | 0.2414 | N=40, R=0.235: 4.2e-10 | R=0.190: 3.6e-13 |
| 7 | 1.4726 | 2.5680 | 1.2164 | 0.6758 | 0.7512 | NO | 0.2285 | N=40, R=0.225: 3.5e-09 | R=0.175: 3.3e-12 |
| 8 | 1.6690 | 2.3835 | 1.1245 | 0.6295 | 0.7512 | NO | 0.2149 | N=40, R=0.210: 4.7e-08 | R=0.160: 5.0e-11 |
| 9 | 1.8653 | 2.1988 | 1.0319 | 0.5834 | 0.7512 | NO | 0.2012 | N=48, R=0.200: 4.4e-09 | R=0.150: 7.6e-10 |
| 10 | 2.0617 | 2.0196 | 0.9414 | 0.5391 | 0.7512 | NO | 0.1877 | N=48, R=0.185: 1.1e-07 | R=0.135: 1.6e-08 |
| 11 | 2.2580 | 1.8518 | 0.8554 | 0.4982 | 0.7512 | NO | 0.1750 | N=64, R=0.170: 1.3e-09 | R=0.125: 5.0e-07 |
| 12 | 2.4544 | 1.7014 | 0.7765 | 0.4624 | 0.7512 | NO | 0.1638 | N=64, R=0.160: 7.9e-08 | R=0.110: 1.1e-05 |
| 13 | 2.6507 | 1.5752 | 0.7080 | 0.4336 | 0.7512 | NO | 0.1546 | none <= 2e-7 at N<=64 | R=0.100: 2.3e-04 |
| 14 | 2.8471 | 1.4820 | 0.6544 | 0.4138 | 0.7512 | NO | 0.1482 | none <= 2e-7 at N<=64 | R=0.095: 1.5e-03 |
| 15 | 3.0434 | 1.4316 | 0.6234 | 0.4041 | 0.7512 | NO | 0.1450 | none <= 2e-7 at N<=64 | R=0.095: 4.0e-03 |

### 2. Newly certified intervals I_3..I_7 [rigorous* (float), U(1)-false; zero numeric D2G' stand-ins]
Same pipeline and checks as A49 sec. 2 (Perron pair by inverse iteration with right and left vectors at every complex point; Pi1 symmetric/idempotent to 1.1e-16, Q orthogonal to 3.1e-15; anti-Hermitian DFT term <= 1.4e-14; Schur pair and endpoint LMIs of A43, transferred to G'_poly at cost 2 eta_j by A45/A48). I_3..I_5 use N = 32, R = 0.25; I_6, I_7 use N = 40 with R = 0.235, 0.225 (R = 0.25 inadmissible there, sec. 1). Honest caveat: max Perron residual is 2.3e-13 / 3.0e-13 / 3.8e-15 / 2.3e-13 / 2.6e-13 at I_3..I_7 (l0 ~ 2.6–3.2, so ~1e-13 relative), above the 1e-13 target used informally in A49 but far below every other term of the bound; all Perron points sit at distance <= 0.097 from l0, inside g/2 >= 0.676.

| I_j | N | R | M_R | Alias | Tail | NL | sup PP / PQ / QQ | E_PP / E_PQ / E_QQ | 2 eta_j | E_Schur | perron res / dist (g/2) | **surplus (unconditional)** | A43 conditional surplus |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| I_3 | 32 | 0.250 | 233.99 | 1.630e-08 | 4.230e-06 | 9 | 1.022e-04 / 1.614e-04 / 6.312e-04 | 4.924e-07 / 7.778e-07 / 3.042e-06 | 3.032e-11 | 5.071e-07 | 2.3e-13 / 0.063 (0.833) | **2.365e-06** (PASS) | 2.417e-06 |
| I_4 | 32 | 0.250 | 301.52 | 2.100e-08 | 5.451e-06 | 9 | 1.037e-04 / 1.609e-04 / 6.313e-04 | 5.000e-07 / 7.753e-07 / 3.042e-06 | 4.128e-11 | 5.147e-07 | 3.0e-13 / 0.076 (0.801) | **2.357e-06** (PASS) | 2.419e-06 |
| I_5 | 32 | 0.250 | 685.08 | 4.771e-08 | 1.238e-05 | 9 | 1.140e-04 / 1.675e-04 / 6.370e-04 | 5.493e-07 / 8.074e-07 / 3.070e-06 | 6.007e-11 | 5.653e-07 | 3.8e-15 / 0.086 (0.763) | **2.530e-06** (PASS) | 2.632e-06 |
| I_6 | 40 | 0.235 | 441.20 | 3.918e-10 | 8.748e-08 | 9 | 1.105e-04 / 1.556e-04 / 6.254e-04 | 5.327e-07 / 7.498e-07 / 3.014e-06 | 9.308e-11 | 5.467e-07 | 2.3e-13 / 0.093 (0.721) | **2.595e-06** (PASS) | 2.640e-06 |
| I_7 | 40 | 0.225 | 625.70 | 3.804e-09 | 7.318e-07 | 9 | 1.292e-04 / 1.585e-04 / 6.323e-04 | 6.228e-07 / 7.639e-07 / 3.047e-06 | 1.527e-10 | 6.376e-07 | 2.6e-13 / 0.097 (0.676) | **2.768e-06** (PASS) | 2.798e-06 |

| I_j | PP exact / FD | PQ exact / FD | QQ exact / FD | ||G2(t_m)||_op |
|---|---|---|---|---|
| I_3 | 8.852e-05 / 9.224e-05 | 1.378e-04 / 1.375e-04 | 5.639e-04 / 5.618e-04 | 5.908e-04 |
| I_4 | 8.862e-05 / 9.192e-05 | 1.368e-04 / 1.365e-04 | 5.620e-04 / 5.602e-04 | 5.885e-04 |
| I_5 | 9.054e-05 / 9.397e-05 | 1.369e-04 / 1.368e-04 | 5.599e-04 / 5.581e-04 | 5.862e-04 |
| I_6 | 9.610e-05 / 1.018e-04 | 1.375e-04 / 1.380e-04 | 5.590e-04 / 5.565e-04 | 5.850e-04 |
| I_7 | 1.073e-04 / 1.238e-04 | 1.390e-04 / 1.406e-04 | 5.617e-04 / 5.634e-04 | 5.874e-04 |

Exact surplus vs A43 conditional surplus: the unconditional surpluses are within a few percent of the conditional ones (the FD stand-ins were accurate), and every interval passes with surplus ~0.8–0.9 m.

### 3. Status of the t1 = 0 edge [U(1)-false]
Unconditional (rigorous* (float), zero numeric D2G' stand-ins): I_0..I_7 = [0, pi/2] x {0}: 8 of 16 intervals, i.e. 100% of [0, pi/2] x {0}, and all psi in [0, pi/2] there by Theorem J (proved). I_8 (N = 40, R = 0.210) and I_9 (N = 48, R = 0.200) were still running serially on my computer when this addendum was written (chain50b.sh); their results land in a18/pc49_c8.json, pc49_c9.json and go into Addendum 51. I_10..I_15 remain conditional on the A44 D2G' stand-ins.

### 4. Plan for I_8..I_15 (Addendum 51) [plan; budgets rigorous* (float) M_R evaluations, choices are design]
- I_8, I_9: finish chain50b (N = 40 / 48).
- I_10: one disc, N = 48, R = 0.185 (budget 1.1e-7). I_11, I_12: one disc, N = 64, R = 0.170 / 0.160 (budgets 1.3e-9 / 7.9e-8; ~2x the pb49 cost).
- I_13..I_15: no single disc with N <= 64 reaches 2e-7 (R_max = 0.155 / 0.148 / 0.145, x = d/R >= 0.63). Use 2 sub-discs per interval (d = pi/64, centres s_j +- pi/64) with fresh st1 at the sub-centres, so x ~ 0.049/0.14 ~ 0.35 and N = 32 suffices; the A43 Schur chord bound only needs sup over I_j, i.e. the max of the two sub-disc sups.

### 5. Resources
Strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2). st1 ~20 s per centre (peak RSS 461 MiB); pb49 ~4.5 min (N = 32) / ~5.5 min (N = 40), peak RSS 537 MiB; pc49 ~1 min, peak RSS 648 MiB (664 MiB under run18). MemAvailable 11.4–12.0 GiB throughout. /tmp scratch Z*.bin (~6 GB per centre) deleted after each verified pc49; c0..c2 scratch deleted first; /tmp stayed >= 69 GB free. /workspace unchanged except small JSON/sh.


## Addendum 51 (2026-12-11): I_8..I_11 UNCONDITIONAL (rigorous* (float), zero numeric D2G' stand-ins); pc49 wired to schur44_g16.json for I_10..I_15; I_12 running [U(1)-false]

### 1. pc49.py wiring for I_10..I_15 [code change; U(1)-false]
pc49.py now reads the Schur pair (Lc, rank, m, Lam, endpoint verify_lmin, FD stand-ins) from schur44_g16.json for j >= 10 (schur43_g16.json for j < 10, unchanged), and the endpoint node matrices from exactly the files schur44.py used (prep44.json: nodes8[k]['A'] = /tmp/ym35/a43/A8_k.bin, nodes16[j]['A'] = /tmp/ym35/a44/A16_j.bin for j = 11, 13, 15). The old path rule would have pointed at the non-existent /tmp/ym35/a43/A16_11.bin. Schema check: schur44_g16.json intervals carry the same fields as schur43_g16.json (i, I, cands[Lc, rank, PP, PQ, QQ, ...], best[Lc, rank, m, Lam, E_*, surplus, verify_lmin]); the rank of the recomputed A_mid spectral projector (eigenvalues < Lc) is asserted equal to best.rank (1931 / 1825 / 1705 at I_10 / I_11 / I_12), and eta_j is read from a48_psd.json with an added assert E[j].j == j. Units are unchanged (same h = pi/16, c8 = h^2/8, same G' normalisation). The output JSON now records schur_src, the node files, and A44_cond_surplus.

### 2. Newly certified intervals [rigorous* (float), U(1)-false]
Same pipeline as A49/A50: Cauchy-DFT on |z - s_j| = r = 1.05 pi/32, d = pi/32, Perron pair by certified inverse iteration (right and left vectors) at every complex point, Complex-Linear Cauchy-FFT Tail & Aliasing Theorem (A49, proved, U(1)-true) with crude certified disc bound M_R (only the b00 gap enters: D00(R) < g/2 asserted), A43 Schur chord inequality with the A48 transfer cost 2 eta_j (proved, U(1)-true). Disc plan from A50: I_8 N=40 R=0.210, I_9 N=48 R=0.200, I_10 N=48 R=0.185, I_11 N=64 R=0.170. Pi1 symmetric/idempotent to 1.1e-16, Q orthogonal to 3.1e-15 on every run; anti-Hermitian DFT term <= 1e-14.

| I_j | N | R | M_R | Alias | Tail | NL | E_PP / E_PQ / E_QQ | 2 eta_j | E_Schur | Pi1 idem / Q orth | perron res / dist (g/2) | D00(R) / (g/2) | **surplus (unconditional)** | A44/A43 conditional surplus |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| I_8 | 40 | 0.210 | 490.36 | 6.411e-08 | 9.640e-06 | 9 | 8.512e-07 / 8.523e-07 / 3.198e-06 | 2.636e-10 | 8.724e-07 | 1.1e-16 / 3.1e-15 | 3.2e-15 / 0.098 (0.630) | 0.613 / 0.630 | **2.689e-06** (PASS) | 2.742e-06 |
| I_9 | 48 | 0.200 | 1300.81 | 7.522e-09 | 9.143e-07 | 9 | 1.007e-06 / 9.307e-07 / 3.442e-06 | 4.739e-10 | 1.031e-06 | 1.1e-16 / 3.1e-15 | 1.4e-13 / 0.097 (0.583) | 0.580 / 0.583 | **2.388e-06** (PASS) | 2.757e-06 |
| I_10 | 48 | 0.185 | 674.04 | 2.454e-07 | 2.184e-05 | 10 | 1.267e-06 / 1.382e-06 / 4.251e-06 | 8.754e-10 | 1.320e-06 | 1.1e-16 / 3.1e-15 | 1.7e-13 / 0.093 (0.539) | 0.530 / 0.539 | **1.708e-06** (PASS) | 1.814e-06 |

| I_j | PP exact / FD | PQ exact / FD | QQ exact / FD | ||G2(t_m)||_op |
|---|---|---|---|---|
| I_8 | 1.342e-04 / 1.670e-04 | 1.437e-04 / 1.481e-04 | 5.736e-04 / 5.859e-04 | 5.995e-04 |
| I_9 | 1.632e-04 / 1.346e-04 | 1.534e-04 / 1.469e-04 | 6.095e-04 / 5.869e-04 | 6.353e-04 |
| I_10 | 1.900e-04 / 2.426e-04 | 2.044e-04 / 2.657e-04 | 7.024e-04 / 7.983e-04 | 7.275e-04 |


Honest notes. (i) At I_9 the exact sup PP (1.632e-4 at t_m) exceeds the A43 FD stand-in (1.346e-4) and QQ likewise (6.095e-4 vs 5.869e-4): the conditional surplus there was optimistic by ~13%; the unconditional surplus 2.388e-6 still passes with margin 0.70 m. At I_8 and I_10 the FD stand-ins were conservative. (ii) Max Perron residual 3.2e-15 / 1.4e-13 / 1.7e-13 at I_8 / I_9 / I_10 (l0 ~ 2.0–2.4, ~1e-13 relative); all Perron points within distance <= 0.098 of l0, inside g/2 >= 0.539. (iii) D00(R) is close to g/2 by design (R chosen near R_max): 0.613/0.630, 0.580/0.583, 0.530/0.539; the bound P0 <= (g/2)/(g/2 - D00) is large there but it is fully included in M_R, and Alias + Tail is then 9.70e-6 / 9.22e-7 / 2.21e-5 in sup units (x c8 = 3.6e-8 / 3.5e-9 / 8.4e-8 in E units), <= 5% of each surplus. (iv) Tail closed form agrees with the direct sum to 1e-15 relative. rigorous* = float64 eigvalsh / LAPACK without interval enclosure.

### 3. I_11, I_12: first attempt failed on memory; fix; rerun running [operational]
pb49 at N = 64 (I_11) died at block b59 with numpy ArrayMemoryError (106 MiB allocation on top of ~700 MiB, under the 1 GiB ulimit -v cap); nothing was certified from it. I stopped the I_12 attempt (same N = 64, would fail identically) and deleted both scratch dirs' Z*.bin. Fix: pb49.py's disk-DFT row chunk is now 40 for N > 48 (96 for N <= 48, so I_0..I_10 are bit-for-bit unaffected); this is a pure memory knob (the DFT over each row chunk is identical). chain51.sh was relaunched serially for I_11 (N = 64, R = 0.170) and I_12 (N = 64, R = 0.160, the tightest interval, A44 conditional surplus 8.675e-7); results land in a18/pc49_c11.json, pc49_c12.json and go into Addendum 52.

### 4. Status of the t1 = 0 edge [U(1)-false]
Unconditional (rigorous* (float), zero numeric D2G' stand-ins): I_0..I_10 = [0, 11 pi/16] x {0}, 11 of 16 intervals, and all psi in [0, pi/2] there by Theorem J (proved). I_11..I_15 remain conditional on the A44 D2G' stand-ins (I_11, I_12 running).

### 5. Next (Addendum 52) [plan]
Record I_11, I_12 from the rerun. Then I_13..I_15 by 2 sub-discs per interval (centres s_j +- pi/64, d = pi/64, N = 32, R ~ 0.100 / 0.095 / 0.095 with M_R evaluated on R + d; budgets from A50 rtable 2.3e-4 / 1.5e-3 / 4.0e-3 are too large as tabulated, so this needs either fresh st1 at the sub-centres (sharper M_R than the centre-based crude bound) or 4 sub-discs; the Schur chord needs only max of the sub-disc sups). pc49 already reads schur44_g16.json for these intervals.

### 6. Resources
Strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2). pb49 ~5.5 min (N=40) / ~7 min (N=48), peak RSS 517 / 566 / 579 MiB at I_8 / I_9 / I_10; pc49 ~1 min, peak RSS 665–687 MiB. Failed N=64 attempt peaked at 708 MiB. MemAvailable 10.9–12.0 GiB throughout; /tmp >= 70 GB free; Z*.bin deleted after every pc49 (and after the failed run).

## Addendum 52 (2026-12-11, ~2:50 PM PT): I_11, I_12 UNCONDITIONAL (incl. the tightest interval I_12) => [0, 13 pi/16] x {0} unconditional (13/16); fresh sub-centre disc data and sub-disc plan for I_13..I_15 [U(1)-false]

### 1. I_11, I_12 from the A51 rerun (pb49 row-chunk 40 for N = 64) [rigorous* (float), U(1)-false]
Both reran cleanly (chain51.sh, strictly serial, CHAIN51_DONE 14:40:53 PT). Same pc49.py as A51 (Schur pair, nodes, m, Lam from schur44_g16.json / prep44.json; eta_j from a48_psd.json; c8 = h^2/8).

| I_j | N | R | M_R | Alias | Tail | NL | E_PP / E_PQ / E_QQ | 2 eta_j | E_Schur | Dop_00(R) / (g/2) | Perron res / dist | **surplus (unconditional)** | A44 conditional |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| I_11 | 64 | 0.170 | 452.95 | 5.177e-9 | 2.569e-7 | 10 | 1.345e-6 / 1.708e-6 / 5.786e-6 | 1.630e-9 | 1.430e-6 | 0.4822 / 0.4982 | 3.6e-14 / 0.086 | **+9.862e-7** (PASS) | 9.840e-7 |
| I_12 | 64 | 0.160 | 526.29 | 4.298e-7 | 1.592e-5 | 11 | 1.502e-6 / 2.317e-6 / 9.326e-6 | 2.975e-9 | 1.711e-6 | 0.4506 / 0.4624 | 4.2e-14 / 0.076 | **+7.041e-7** (PASS) | 8.675e-7 |

Exact midpoint second derivative 2 c_2 / r^2 vs the A44 FD stand-in (PP / PQ / QQ): I_11 2.195e-4 / 2.731e-4 / 9.226e-4 vs 2.803e-4 / 3.525e-4 / 1.143e-3; I_12 2.383e-4 / 3.625e-4 / 1.411e-3 vs 2.843e-4 / 4.515e-4 / 1.831e-3 (exact is 16–23% below FD at the midpoint; the unconditional sup bound over I_j is still larger than FD on I_12 because Alias + Tail = 1.635e-5 sup units (c8 x = 7.9e-8) at x = d/R = 0.614). I_12 is the tightest interval on the edge: unconditional surplus 7.041e-7 = 81% of the conditional 8.675e-7, = 29% of m. Checks (both): Pi1 symmetric exactly, Pi1 idempotency 1.1e-16, Q orthogonality 3.1e-15, max anti-Hermitian term ||W||^2 ||Zh_n - Zh_n^*||_F / 2 <= 2.5e-15, Dop_00(R) < g/2 (margins 0.016 / 0.012), tail closed form = direct sum. Z*.bin for c11 and c12 deleted (only pb.json left).

### 2. Status of the t1 = 0 edge [U(1)-false]
Unconditional (rigorous* (float), zero numeric D2G' stand-ins): I_0..I_12 = [0, 13 pi/16] x {0}, 13 of 16 intervals, and all psi in [0, pi/2] there by Theorem J (proved). I_13..I_15 = [13 pi/16, pi] x {0} remain conditional on the A44 D2G' stand-ins.

### 3. Half-interval sub-disc lemma for I_13..I_15 [proved, U(1)-true]
I_j = I_{j,-} u I_{j,+}, I_{j,+-} = [s_j +- pi/64 - pi/64, s_j +- pi/64 + pi/64]. For any operators X, Y: sup_{I_j} ||X G''_poly Y|| = max(sup_{I_{j,-}}, sup_{I_{j,+}}), and each half-sup is bounded by the A49 Complex-Linear Cauchy-FFT theorem on its own disc |z - (s_j +- pi/64)| <= R_{j,+-} with d = pi/64. The Schur-Complement Decoupled Chord Theorem on I_j uses only these sups (with c8 = h^2/8, h = pi/16) and the unchanged endpoint LMIs / Schur pair, so surplus_j = m - 2 eta_j - E_PP - E_PQ^2/(Lam - m - E_QQ) with E_XY = c8 max(total_-, total_+). Implemented in pc53_sub.py (reads pc49_c<j>m.json / pc49_c<j>p.json; asserts same interval, d = pi/64, sub-centres exact, same m / Lam / eta_j, D00 < g/2, Perron dist < g/2).

### 4. Fresh st1_49 disc data at the 6 sub-centres; plan (r = 1.05 d, d = pi/64) [rigorous* (float), U(1)-false]
R_max solves Dop_00(R) = g/2 (bisection); R minimises Alias + Tail on a 0.0025 grid below 0.995 R_max (gen52.py -> plan52.json).

| sub-centre | s | l0 | l1 | g/2 | R_max | N=32: R | M_R | Alias | Tail | c8(Alias+Tail) | N=40: c8(Alias+Tail) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| c13m | 2.60163 | 1.6040 | 0.7239 | 0.4400 | 0.1566 | 0.1540 | 646.7 | 1.06e-10 | 5.19e-8 | 2.5e-10 | 4.2e-14 |
| c13p | 2.69981 | 1.5484 | 0.6929 | 0.4278 | 0.1527 | 0.1490 | 530.8 | 2.80e-10 | 1.25e-7 | 6.0e-10 | 1.3e-13 |
| c14m | 2.79798 | 1.5017 | 0.6660 | 0.4178 | 0.1495 | 0.1465 | 600.9 | 5.78e-10 | 2.45e-7 | 1.2e-9 | 2.9e-13 |
| c14p | 2.89616 | 1.4650 | 0.6442 | 0.4104 | 0.1471 | 0.1440 | 592.7 | 1.05e-9 | 4.23e-7 | 2.0e-9 | 5.8e-13 |
| c15m | 2.99433 | 1.4397 | 0.6285 | 0.4056 | 0.1455 | 0.1415 | 516.8 | 1.71e-9 | 6.53e-7 | 3.2e-9 | 9.2e-13 |
| c15p | 3.09251 | 1.4267 | 0.6203 | 0.4032 | 0.1447 | 0.1415 | 582.3 | 1.93e-9 | 7.35e-7 | 3.6e-9 | 1.2e-12 |

With x = d/R = 0.32–0.35 and rho = r/R = 0.33–0.36, N = 32 already gives Alias + Tail <= 7.4e-7 sup units, i.e. an E-budget <= 3.6e-9 (<= 0.5% of the smallest conditional surplus on I_13..I_15 scale ~1e-6), versus 7.9e-8 for the single disc on I_12; the A50 rtable sub-disc column (2.3e-4..4.0e-3) was an artefact of evaluating M_R from the interval centre on R + d. Plan for A53: N = 32, NL = 16, r = 0.051542, R as in the table, 6 pb49 + pc49 runs, then pc53_sub.py j for j = 13, 14, 15 (chain53.sh, strictly serial, Z*.bin deleted after each pc49). Expected result (numeric): all three pass, completing [0, pi] x {0}.

### 5. Resources
Strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P). pb49 N = 64: ~9.5 min, peak RSS 692 / 691 MiB (I_11 / I_12); pc49 ~1 min, peak RSS 670 MiB; st1_49 at sub-centres ~15 s each, peak RSS 357–411 MiB. MemAvailable 11.3–12.2 GiB throughout; /tmp 68–70 GB free.


## Addendum 53 (2026-12-11, 14:43–15:25 PT): I_13, I_14, I_15 UNCONDITIONAL by half-interval sub-discs => the whole edge [0, π] × {0} (all ψ ∈ [0, π/2] by Theorem J) is UNCONDITIONAL, 16/16, zero numeric D2G' stand-ins; complete edge ledger; roadmap for the t1 ≠ 0 interior [U(1)-false unless noted]

### 1. The 6 sub-discs (chain53.sh: pb49 + pc49 per sub-centre, N = 32, NL = 16, d = π/64, r = 1.05 d = 0.051542) [rigorous* (float), U(1)-false]
Strictly serial, 14:43:41–15:17:08 PT, CHAIN53_DONE. Z*.bin deleted after every pc49 (all six /tmp/ym35/a49/c1{3,4,5}{m,p}/ contain only pb.json).

| sub-disc | s | R | M_R | NL | Alias + Tail | c8 (Alias + Tail) | Dop_00(R) / (g/2) | Perron res / dist | sup PP / PQ / QQ (incl. Frobenius rem. + Alias + Tail) |
|---|---|---|---|---|---|---|---|---|---|
| c13m | 2.60163 | 0.1540 | 646.7 | 9 | 5.20e-8 | 2.5e-10 | 0.4319 / 0.4400 | 4.3e-14 / 0.032 | 2.488e-4 / 4.495e-4 / 2.390e-3 |
| c13p | 2.69981 | 0.1490 | 530.8 | 10 | 1.25e-7 | 6.0e-10 | 0.4164 / 0.4278 | 4.3e-14 / 0.028 | 2.885e-4 / 5.318e-4 / 2.992e-3 |
| c14m | 2.79798 | 0.1465 | 600.9 | 10 | 2.46e-7 | 1.2e-9 | 0.4087 / 0.4178 | 3.8e-14 / 0.023 | 2.733e-4 / 5.035e-4 / 3.574e-3 |
| c14p | 2.89616 | 0.1440 | 592.7 | 10 | 4.24e-7 | 2.0e-9 | 0.4010 / 0.4104 | 2.8e-14 / 0.018 | 2.896e-4 / 5.468e-4 / 3.999e-3 |
| c15m | 2.99433 | 0.1415 | 516.8 | 10 | 6.54e-7 | 3.2e-9 | 0.3934 / 0.4056 | 1.3e-14 / 0.012 | 2.706e-4 / 5.812e-4 / 4.102e-3 |
| c15p | 3.09251 | 0.1415 | 582.3 | 11 | 7.37e-7 | 3.6e-9 | 0.3934 / 0.4032 | 3.0e-15 / 0.005 | 3.193e-4 / 6.043e-4 / 3.933e-3 |

Checks on all six: Π1 symmetric exactly, Π1 idempotency 1.1e-16, Q orthogonality 3.1e-15, max anti-Hermitian term ≤ 6.8e-15, Dop_00(R) < g/2 (margins 0.008–0.012), Perron points within g/2, tail closed form = direct sum (relative ≤ 4.4e-16). Alias + Tail matches the A52 plan52.json budgets.

### 2. I_13, I_14, I_15 by the A52 half-interval sub-disc lemma (pc53_sub.py; independently recomputed in gen53.py) [rigorous* (float), U(1)-false]
E_XY = c8 · max(sup_-, sup_+), c8 = (π/16)²/8; endpoint LMIs, Schur pair (P, Q), m, Λ from schur44_g16.json; η_j from a48_psd.json (A48).

| I_j | max sup PP / PQ / QQ | E_PP / E_PQ / E_QQ | E_Schur | 2 η_j | **surplus (unconditional)** | A44 conditional | ratio |
|---|---|---|---|---|---|---|---|
| I_13 | 2.885e-4 / 5.318e-4 / 2.992e-3 | 1.390e-6 / 2.563e-6 / 1.442e-5 | 1.811e-6 | 5.09e-9 | **+1.444e-6** (PASS) | 1.671e-6 | 0.86 |
| I_14 | 2.896e-4 / 5.468e-4 / 3.999e-3 | 1.396e-6 / 2.635e-6 / 1.927e-5 | 2.162e-6 | 7.69e-9 | **+1.344e-6** (PASS) | 2.098e-6 | 0.64 |
| I_15 | 3.193e-4 / 6.043e-4 / 4.102e-3 | 1.539e-6 / 2.912e-6 / 1.977e-5 | 2.315e-6 | 9.50e-9 | **+2.501e-6** (PASS) | 3.511e-6 | 0.71 |

Honest note: the unconditional sups over I_13..I_15 (QQ 2.99e-3–4.10e-3) exceed the A44 FD stand-ins (e.g. QQ 2.80e-3 on I_13), so the conditional surpluses were optimistic by 14–36%; all three still pass with ≥ 0.4 m. Alias + Tail contributes ≤ 3.6e-9 to any E (≤ 0.3% of the surplus).

### 3. Complete 16/16 ledger of the t1 = 0 edge (gen53.py → ledger53.json) [rigorous* (float), U(1)-false]

| I_j | (N, R) | E_Schur | 2 η_j | **unconditional surplus** | A43/A44 conditional |
|---|---|---|---|---|---|
| I_0 | 32, 0.25 | 5.861e-7 | 1.8e-11 | 2.248e-6 | 2.282e-6 |
| I_1 | 32, 0.25 | 5.624e-7 | 2.0e-11 | 2.271e-6 | 2.307e-6 |
| I_2 | 32, 0.25 | 5.211e-7 | 2.4e-11 | 2.324e-6 | 2.367e-6 |
| I_3 | 32, 0.25 | 5.071e-7 | 3.0e-11 | 2.365e-6 | 2.417e-6 |
| I_4 | 32, 0.25 | 5.147e-7 | 4.1e-11 | 2.357e-6 | 2.419e-6 |
| I_5 | 32, 0.25 | 5.653e-7 | 6.0e-11 | 2.530e-6 | 2.632e-6 |
| I_6 | 40, 0.235 | 5.467e-7 | 9.3e-11 | 2.595e-6 | 2.640e-6 |
| I_7 | 40, 0.225 | 6.376e-7 | 1.5e-10 | 2.768e-6 | 2.798e-6 |
| I_8 | 40, 0.210 | 8.724e-7 | 2.6e-10 | 2.689e-6 | 2.742e-6 |
| I_9 | 48, 0.200 | 1.031e-6 | 4.7e-10 | 2.388e-6 | 2.757e-6 |
| I_10 | 48, 0.185 | 1.320e-6 | 8.8e-10 | 1.708e-6 | 1.814e-6 |
| I_11 | 64, 0.170 | 1.430e-6 | 1.6e-9 | 9.862e-7 | 9.840e-7 |
| I_12 | 64, 0.160 | 1.711e-6 | 3.0e-9 | **7.041e-7 (min)** | 8.675e-7 |
| I_13 | 2 × (32, 0.154/0.149) | 1.811e-6 | 5.1e-9 | 1.444e-6 | 1.671e-6 |
| I_14 | 2 × (32, 0.1465/0.144) | 2.162e-6 | 7.7e-9 | 1.344e-6 | 2.098e-6 |
| I_15 | 2 × (32, 0.1415/0.1415) | 2.315e-6 | 9.5e-9 | 2.501e-6 | 3.511e-6 |

- **Nodes and endpoint LMIs.** All 17 nodes t0 = kπ/16 have G' + L_k ≻ 0 and all 32 endpoint LMIs G' + L ⪰ m P + Λ Q hold in the original basis (min verify_lmin = 2.09e-10 for G'_cut, I_12 left end; ≥ 1.03e-8 for the exact G'_smooth by the A45 transfer lemma). rigorous* (float).
- **T_ex near-PSD.** λ_min(T_ex(t0, 0)) ≥ −0.03 on all of [0, π] (A48: 145 blocks, 1,888 Cholesky certificates, 0 failures), so ‖G'_smooth − G'_poly‖_op ≤ η_j, max 2η_j = 9.50e-9 (I_15). rigorous* (float).
- **Worst checks over all 13 single discs + 6 sub-discs.** Π1 idempotency 1.1e-16, Q orthogonality 3.1e-15, anti-Hermitian term ≤ 1.4e-14, Perron residual ≤ 3.0e-13, min margin g/2 − Dop_00(R) = 0.0039 (I_9), max c8 (Alias + Tail) = 1.06e-7 (single discs; ≤ 3.6e-9 on every sub-disc), tail closed form vs direct ≤ 4.4e-16 relative.
- **All 16 intervals PASS the Schur-Complement Decoupled Chord Theorem (A43, proved, U(1)-true abstractly) with exact Cauchy-FFT sups of X D²G'_poly Y (A49, proved, U(1)-true) plus the 2η_j transfer (A48, proved, U(1)-true). No numeric D2G' stand-in enters anywhere.**

**Edge Theorem (rigorous* (float), U(1)-false).** For the exact S = 2 / SP = 4 model operator G'_smooth and the piecewise-linear multiplier L(t0) ∈ V⊥ interpolating the 17 node witnesses (within each I_j), λ_min(G'_smooth(t0, 0, ψ) + L_ψ(t0)) ≥ **7.041e-7** for all (t0, ψ) ∈ [0, π] × [0, π/2], where L_ψ = U(ψ) L U(ψ)^* (Theorem J, proved; U(ψ) preserves V⊥). The minimum is attained in the bound at I_12 = [3π/4, 13π/16]. "rigorous*" = float64 eigvalsh / LAPACK without interval enclosure; an arb/interval re-run would upgrade it to rigorous (arb). The A17 tail shift of the physical P2opp gap is separate and unchanged.

### 4. Next frontier: the t1 ≠ 0 interior (read-only inspection of A24, A28, A41, A43, A45, A47) [plan / conjectural unless tagged]
1. **[proved, from the A45 (1a) formula]** T_ex(t0, t1) is a trigonometric polynomial with harmonics (q0, q1) = (2a − t, 2b − t), 0 ≤ a, b ≤ t ≤ 6. So |q0|, |q1| ≤ 6 and q0 ≡ q1 (mod 2): at most 49 + 36 = 85 harmonic blocks A_{q0,q1} (A_{−q} = A_q^* after sym). [plan] Build them by harmonic index as in A47 (not a fit), then 2D Weyl / Bauer–Fike Perron gaps and a 2D A48 near-PSD certificate on each cell.
2. **[proved abstractly, A41/A43, U(1)-true]** On a triangle Δ the Schur chord bound holds with c8 replaced by r_Δ²/2 (smallest-enclosing-ball radius, not diam²/8 for acute Δ) and sup_Δ ‖X ∂_u² G' Y‖ over unit directions u. [plan] A 2D A49: Cauchy-FFT on a bidisc in (z0, z1) bounds ∂_u² = u0² ∂00 + 2u0u1 ∂01 + u1² ∂11 by the three mixed sups; needs 3 common-(P, Q, m, Λ) vertex LMIs per triangle. On right isoceles triangles of a π/16 grid r_Δ²/2 = (π/16)²/4 = 2 c8, so margins are ≈ 2× tighter than on the edge; I_12-type cells will need refinement (conjectural).
3. **[proved, A28/A31]** Theorem J needs t1 ≡ 0 (mod π). Off those lines ψ is a genuine third variable (e.g. (π/2, 3π/2) is certified at ψ = π/2 only; A24: ψ-windows do not transport to 2ρ offsets). [plan] Treat ψ as a third chord direction: G(ψ) is an exact trigonometric polynomial of degree 4 in ψ (A13, recon 2.3e-15), so ∂_ψ² is exact by harmonic index and the simplex theorem runs on tetrahedra in (t0, t1, ψ).
4. **[plan, cheapest next step]** The t1 = π edge [0, π] × {π} is also covered by Theorem J (all ψ from one ψ) and runs through the identical A44–A53 pipeline (17 nodes, 16 intervals, ~3 h serial). It closes the second boundary edge of the fundamental square before any 2D work.
5. **[conjectural]** The A24 mirror G_{−a} = conj(G_a) (numeric at the Gram floor; t ↦ π − t) would halve the 2D domain once derived exactly. Cost estimate (numeric): a π/16 grid on [0, π]² is 289 nodes (~7 min each for build + witness, ~34 h serial), so an adaptive coarse mesh plus the symmetry is needed.

### 5. Resources
Strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2), zero overlap (chain53.sh gated on pgrep). pb49 4.3–4.6 min per sub-disc at N = 32, peak RSS 506–534 MiB; pc49 ~1 min, peak RSS 670 MiB (all six). MemAvailable 11.9–12.2 GiB; /tmp 70 GB free throughout; /workspace unchanged (3.0 GB free). Committed: gen53.py, ledger53.json, pc49_c1{3,4,5}{m,p}.json, pc53_c1{3,4,5}.json, chain53.sh, this addendum. No binaries.


## Addendum 54 (2026-12-11, 15:20–15:45 PT): exact twist-plane and ψ symmetries; the t1 = π, t0 = 0 and t0 = π edges collapse onto the certified [0, π] × {0} edge at zero cost; a new t1 ↦ −t1 / ψ ↦ π/2 − ψ symmetry halves the (t, ψ) domain again; first interior reconnaissance [U(1)-false unless noted]

Scripts (computations/p2opp_tail_s4_2026_12_10/a18): chain54.sh, a54_sym.py → a54_sym.json, chain54b.sh, a54_sym2.py → a54_sym2.json. Scratch: /tmp/ym35/a54/p{1,2,4,6,9,10} (texb22 builds, ~0.9 GB each). **Not committed.**
Probe points: p6 = (3π/16, π), p2 = (π/2, π/4), p9 = (π/2, −π/4), p1 = (π/4, π/4), p10 = (π/4, −π/4), p4 = (π/2, π/2). G'_smooth = the exact S = 2 / SP = 4 model operator (smooth43 Gfull), with the pinned link at q(ψ) = sin ψ + j cos ψ.

### 1. Symmetry group of (t0, t1, ψ)
Already proved: Theorem M (A25), Theorem S (A27), Theorem J (A28). Combined here.
- **(G1) Translations** (proved, A25): T_ex and G(ψ) are invariant under t ↦ t + (mπ, nπ) with m + n even, because every phase e^{i(q0 t0 + q1 t1)} has q0 ≡ q1 (mod 2). The twisted pair is the only t-dependent factor and enters linearly, so this holds verbatim for G(ψ), G'_smooth and P_V. No basis twist appears: the identity is an equality of matrices, not a conjugation.
- **(G2) Point reflection t ↦ −t** (proved, Theorem M(b)): g1 G(ψ; t) g1⁻¹ = G(ψ; −t) for the same ψ, because j fixes q(ψ). [g1, P_V] = [g1, K] = 0. In the K-real basis, g1 = diag(1_{n+}, −1_{n−}), since Q_± are the g1 = ±1 eigenspaces (verified in §2). The antiunitary conj, t ↦ π − t, is (G1)∘(G2) composed with K, so it adds nothing new.
- **(G3) Swap t0 ↔ t1** (proved, Theorem S): S12 G(ψ; t0, t1) S12⁻¹ = G(ψ; t1, t0), with [S12, P_V] = [S12, K] = 0.
- **(G4) NEW: t1 ↦ −t1 together with ψ ↦ π/2 − ψ** (gauge argument at the level of Theorem J, plus a numeric check at 4.8e-18). Gauge by h = j at the t1-vertex, which is the vertex shared by the pinned link and the three free links: U_j = (f ↦ f(j g))^{⊗3} = U(π/2) of Theorem J.
  - It maps the pinned value q(ψ) to j q(ψ) = q(ψ − π/2). Combined with (G5), this is ψ ↦ π/2 − ψ.
  - It conjugates the t1 insertion e^{i t1 X} into e^{−i t1 X}, because j inverts the twist torus (Theorem M step (b)).
  - It leaves the t0 insertion alone, because that insertion sits at the other vertex.
  - [U_j, P_V] = [U_j, K] = 0 (Theorem J step 6).
  - Hence U_j G(ψ; t0, t1) U_j⁻¹ = G(π/2 − ψ; t0, −t1), up to the (G5) reflection in ψ. This is the general-t1 version of Theorem J. At t1 ≡ 0 (mod π), the insertion is central and it reduces to the ψ-shift of Theorem J.
- **(G5) ψ ↦ −ψ and ψ ↦ π − ψ** (numeric at the float floor, at a generic interior twist; implementing operator found in the A27 search). They are exact spectral symmetries at fixed t. ψ ↦ π/2 − ψ **alone** (at fixed t) is **not** a symmetry: the spectral difference is 6.2e-5 at p2, ψ = π/8. ψ = 0 vs π/2 alone is not one either: 1.03e-4.
- **Not symmetries.** t1 ↦ −t1 at fixed ψ is not a symmetry of G' (spectral difference 6.2e-5 / 1.03e-4). It is a symmetry of T_ex alone, though: spec T(p2) = spec T(p9) to 1.3e-15, and spec T(p1) = spec T(p10) to 3.0e-15, as expected since T does not see ψ. Earlier tables give no evidence for any further (anti)unitary symmetry: the A27 search found 388 candidates and no others.

**Fundamental domain (proved from G1–G4, elementary; G4 at gauge-argument level).**
- In s = t0 + t1, d = t0 − t1, (G1) is the lattice (2πZ)². (G2) and (G3) are s ↦ −s and d ↦ −d, which gives the A27 orbifold F = [0, π]_s × [0, π]_d, of area π²/2. (G4) is s ↔ d, paired with ψ ↦ π/2 − ψ.
- **Minimal (t, ψ) domain:** {0 ≤ d ≤ s ≤ π} × ψ ∈ [0, π/2], which is the t-triangle **Δ* = {0 ≤ t1 ≤ t0, t0 + t1 ≤ π}** (vertices (0, 0), (π, 0), (π/2, π/2)) times ψ ∈ [0, π/2]. An equivalent choice is F × [0, π/4].
- Area: π²/4 · π/2. The reduction factors are:
  - **16×** vs the full torus [0, 2π)² × [0, π/2];
  - **4×** vs [0, π]² × [0, π/2];
  - 2× vs the A27 domain F × [0, π/2].
- Correction to A27/A53: [0, π]² is **not** a fundamental square. It covers only the orbits with d̄ ≤ s̄, so the corner (π/2, 3π/2) ≅ (π/2, −π/2) lies outside it. With (G4) that half is now the mirror image (ψ ↦ π/2 − ψ) of the other.
- **The certified edge [0, π] × {0} is the bottom side t1 = 0 of Δ*.** The other two sides of Δ* are the mirror lines t1 = t0 (d = 0) and t0 + t1 = π (s = π). These are new territory.

**Edge collapse (proved; each is a 3-line consequence of G1–G3 plus Theorem J).**
- (i) **t1 = π edge:** G(ψ; t0, π) = G(ψ; t0 − π, 0) by (G1), and this equals g1 G(ψ; π − t0, 0) g1⁻¹ by (G2). So λ_min(G'(t0, π, ψ) + g1 L(π − t0) g1⁻¹) = λ_min(G'(π − t0, 0, ψ) + L(π − t0)) ≥ 7.041e-7, and g1 L g1⁻¹ ∈ V⊥.
- (ii) **t0 = 0 edge:** G(ψ; 0, t1) = S12⁻¹ G(ψ; t1, 0) S12 by (G3).
- (iii) **t0 = π edge:** G(ψ; π, t1) = G(ψ; 0, t1 − π) by (G1), which by (ii) and (G2) is conjugate to G(ψ; π − t1, 0).
- In every case ψ is unchanged and Theorem J transports L to all ψ. **So the whole boundary of [0, π]², and indeed every line t0 ∈ πZ or t1 ∈ πZ, is certified: λ_min ≥ 7.041e-7 for all ψ ∈ [0, π/2]** (rigorous* (float), inherited from A53 at zero compute).

### 2. Numerical confirmation of the t1 = π collapse (a54_sym.py) [rigorous* (float)]
p6 = (3π/16, π) vs node 13 = (13π/16, 0), K-real basis, g1 = diag(1_{1376}, −1_{1368}):

| ψ | max\|G'(p6) − g1 G'(t13) g1\| | spec diff | λ0 (p6 / t13) | λ_min(G'(p6) + g1 L13 g1) | λ_min(G'(t13) + L13) |
|---|---|---|---|---|---|
| π/2 | **1.08e-19** | 8.0e-18 | 1.6347482 / 1.6347482 | 3.33825e-6 | 3.33825e-6 |
| 0 | 1.08e-19 | 6.5e-18 | same | −7.02e-5 | −7.02e-5 |

- At ψ = 0 the **constant** L13 is not the right multiplier. By Theorem J the multiplier must be transported, L(ψ) = U'(ψ) L U'(ψ)^T, as in the A53 Edge Theorem. The point of the row is that both sides agree to 2e-18, i.e. the collapse is an exact matrix identity at every ψ.
- The matrix identity holds at the float floor, about 1e-15 relative to ‖G'‖ = 1.4e-3.

### 3. Interior reconnaissance (texb22 + Gfull; numeric unless tagged)

| point | λ0(T) | max non-Perron | **Perron gap** | ρ | **λ_min(T_ex)** |
|---|---|---|---|---|---|
| p1 (π/4, π/4) | 2.97862 | 2.40784 | 0.5708 | 0.808 | +2.29e-5 |
| p2 (π/2, π/4) | 2.56732 | 2.14020 | 0.4271 | 0.834 | +2.58e-5 |
| p9 (π/2, −π/4) | 2.56732 | 2.14020 | 0.4271 | 0.834 | +2.58e-5 |
| p4 (π/2, π/2) | 2.64779 | 2.25763 | 0.3902 | 0.853 | +2.71e-5 |
| p6 (3π/16, π) ≅ 13π/16 | 1.63475 | 1.17238 | 0.4624 | 0.717 | +2.46e-5 |

- These are full per-block eigvalsh values, rigorous* (float) at the points.
- At all five points T_ex ≻ 0 (min +2.3e-5), so |T|^7 = T^7 there.
- The interior Perron gaps of 0.39–0.57 are far wider than the edge minimum of 0.021 at I_13. The thin-gap region is the far end of the t1 = 0 edge, not the interior (numeric lead).

**ψ-dependence at p2 = (π/2, π/4); L8 = the certified edge witness at node (π/2, 0):**

| ψ | λ_min(G') | λ_min(G' + L8) | ‖G'(ψ) − G'(π/2)‖_op |
|---|---|---|---|
| 0 | −5.863e-5 | −9.850e-5 | 6.40e-4 |
| π/8 | −6.463e-5 | −7.975e-5 | 5.44e-4 |
| π/4 | −7.011e-5 | −6.003e-5 | 4.03e-4 |
| 3π/8 | −6.963e-5 | −4.341e-5 | 2.15e-4 |
| π/2 | −6.749e-5 | −4.024e-5 | 0 |

- The spectrum of G' is genuinely ψ-dependent off t1 ∈ πZ. The variation in op norm (6.4e-4) is about 45% of ‖G'‖.
- At p1 and p4 (ψ = π/2, nearest edge node L): λ_min(G' + L) = −2.59e-5 and −9.50e-5.
- **Edge multipliers do NOT transport into the interior** (numeric): (π/2, π/4) is a quarter period away and is −4.0e-5 short at the best ψ. The interior needs fresh multipliers.
  - The deficit is similar in size to the A24 off-centre deficits, which were closed by re-solves (A24/A25).
  - L must be ψ-dependent, or windowed in ψ, off the edge.
  - A single constant L is ruled out as a matter of design, because ‖ΔG'‖ over ψ is ~10² × the A53 margins.

### 4. Not done this round (honest status)
- **The exact 2D harmonic blocks A_{q0,q1} (85 harmonics, 43 independent) were NOT extracted.** The cost estimate is ~45–60 min serial and 43 × 0.46 GB ≈ 20 GB of /tmp. No reconstruction residual exists yet.
- Structural notes, proved from the A45 (1a) formula:
  - A_q is real, because Y and c_t are real and ph = e^{iq·t}.
  - A_{−q} = A_q^T.
  - (G3) gives A_{q1,q0} = S12 A_{q0,q1} S12^T.
  - (G2) gives A_{−q} = g1 A_q g1⁻¹, so A_q^T = g1 A_q g1⁻¹.
- Neither a 2D Perron-gap/near-PSD certificate nor any interior LMI was attempted.
- **Erratum (A53 §5):** chain53.sh was committed in A52 (6eb3c654), not in A53.

| Item | Status | Tag |
|---|---|---|
| G1 translations (π,π), G2 t ↦ −t (g1), G3 swap (S12) act on G(ψ), P_V, K with ψ unchanged | proved (A25/A27) | U(1)-false |
| G4: G(ψ; t0, −t1) ≅ G(π/2 − ψ; t0, t1) via U_j = U(π/2) | proved at the Theorem J level (gauge argument) + numeric 4.8e-18 | U(1)-false |
| ψ ↦ −ψ, ψ ↦ π − ψ spectral symmetries at fixed t | numeric (4.7e-18) | U(1)-false |
| t1 ↦ −t1 at fixed ψ; ψ ↦ π/2 − ψ at fixed t: NOT symmetries | numeric, decisive (6.2e-5, 1.03e-4) | U(1)-false |
| Minimal domain Δ* × [0, π/2] (16× vs torus, 4× vs [0, π]²); [0, π]² alone is not fundamental | proved (elementary, given G4) | U(1)-false |
| t1 = π, t0 = 0, t0 = π edges ≅ [0, π] × {0}: λ_min ≥ 7.041e-7 for all ψ | rigorous* (float) (A53 + proved collapse); t1 = π checked to 1.1e-19 | U(1)-false |
| Interior T_ex ≻ 0 (min 2.3e-5) and Perron gaps 0.39–0.57 at 5 points | rigorous* (float) pointwise | U(1)-false |
| Edge multipliers fail in the interior (−2.6e-5 … −9.5e-5) | numeric | U(1)-false |
| 2D A_{q0,q1} extraction | not done | — |

### 5. Resources
- Strictly serial: chain54.sh, then chain54b.sh gated on pgrep. ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2.
- texb22: 6 builds at ~40 s each, peak RSS 573 MiB.
- a54_sym: 14 Gfull, peak RSS ~580 MiB, 15:28–15:38 PT.
- a54_sym2: ~580 MiB.
- MemAvailable 11.4–11.9 GiB. /tmp/ym35/a54 ≈ 5.5 GB; /workspace unchanged.
- Committed: the 4 scripts, 2 JSONs, this addendum. No binaries.

### Next step (Addendum 55)
1. Extract the 43 independent A_{q0,q1} into /tmp/ym35/a54. Check the residual against the p1/p2/p4/p9/p10 texb builds and check the G2/G3 identities blockwise.
2. Run a 2D A48-style near-PSD and Perron-gap certificate on Δ*.
3. Solve fresh K-real multipliers at the Δ* vertex (π/2, π/2) (the A18–A25 centre, already certified at c = 0.715) and at the mid-side points (π/2, π/4) and (3π/4, π/4). Start the Schur simplex chord (r_Δ²/2) on Δ*, with ψ ∈ [0, π/2] as the third direction (G'(ψ) exact degree-4 trig polynomial).


---

## Addendum 55 (2026-12-11, 15:47–16:10 PT): interior ψ-structure at the apex, diagonal and interior points of Δ*. The apex (π/2, π/2) is certified at all 5 test ψ by the A22 constant windows. Fresh single-ψ K-real re-solves at (π/2, π/4) and (π/4, π/4) are still negative after short runs. ψ ↦ π/2 − ψ is NOT a symmetry at the apex. The 2D A_{q0,q1} were NOT extracted [U(1)-false unless noted]

Scripts (computations/p2opp_tail_s4_2026_12_10/a18): chain55a.sh (build25 at p4/p2/p1 from the A54 texb22 builds), a55_solve.py, a55_eval.py, chain55b.sh. Outputs: build25_a55p{4,2,1}.json, a55_eval.json, a55_cross.json, a55_solve_{p2_pi2,p2_0,p1_pi2}.json. Scratch: /tmp/ym35/a55/k*, s_* (C_k, L.bin; **not committed**).

Points: p4 = (π/2, π/2) is the apex of Δ*. p1 = (π/4, π/4) lies on the diagonal side. p2 = (π/2, π/4) is interior. G' is the edge pipeline's K-real build25 operator (c = 0.715, cut + tau). Its smooth-vs-cut difference was ≈ 1.2e-8 on the edge (A43); that difference was not re-measured here.

### 1. Exact ψ-harmonic content (build25 Fourier, numeric float)
- G'(t, ψ) = A_0 + Σ_{m=1..4} (A_m cos mψ + C_m sin mψ) exactly. The aliasing norms at m = 5..8 are ≤ 8.3e-18, and the off-grid reconstruction error is ≤ 1.3e-15 relative.
- **All of m = 1, 2, 3, 4 are present, odd m included.** So ψ ↦ ψ + π is only a spectral symmetry, not a matrix identity.
- Op norms (‖A_m‖, ‖C_m‖):

| point | m0 | m1 | m2 | m3 | m4 | Σm‖·‖ | **Σm²‖·‖ ≥ sup‖∂²_ψG'‖** |
|---|---|---|---|---|---|---|---|
| p4 | 2.23e-4 | 1.84e-4, 1.49e-4 | 6.41e-5, 5.08e-5 | 3.13e-5, 8.4e-6 | 4.2e-6, 1.3e-6 | 7.04e-4 | **1.24e-3** |
| p2 | 3.83e-4 | 3.46e-4, 3.72e-4 | 9.71e-5, 1.02e-4 | 1.84e-5, 1.59e-5 | 2.1e-6, 1.5e-6 | 1.23e-3 | **1.88e-3** |
| p1 | 5.04e-4 | 4.98e-4, 5.41e-4 | 1.51e-4, 1.44e-4 | 2.43e-5, 2.48e-5 | 2.0e-6, 1.9e-6 | 1.79e-3 | **2.72e-3** |

- **ψ-chord step-size estimate** (Decoupled Chord Theorem in ψ, Weyl remainder h²M2/8, numeric): with node margin m, the step is h = √(8m/M2).
  - Apex, m = 1e-6: h ≈ 0.080, so **≈ 20 ψ-cells** on [0, π/2]; m = 2e-6 gives ≈ 14.
  - p2: ≈ 24 cells at m = 1e-6. p1: ≈ 29 cells at m = 1e-6.
  - The A22 walk-certified constant windows at the apex are 0.5–0.8 rad long, i.e. 3 windows. So Weyl overestimates the ψ-count by about 5–7×. The Schur variant (A43) should land in between.

### 2. ψ ↦ π/2 − ψ at the apex: NOT a symmetry (numeric, decisive)
- Spectral difference at p4 between ψ = π/8 and 3π/8 is **3.27e-5** (‖G'‖ = 4.1e-4).
- ψ ↦ −ψ gives 2.7e-18 and ψ ↦ π − ψ gives 4.0e-18, so (G5) is confirmed at the apex.
- Reason (proved, elementary): (G4) maps (s, d) = (π, 0) to (0, π). These are different orbits of the s/d lattice (2πZ)² with s ↦ −s and d ↦ −d. The fixed line of G4 is s = d, i.e. t1 = 0 (Theorem J), so the apex is not fixed.

### 3. λ_min(G'(ψ) + L), lowest eigenpair (LAPACK evr; rigorous* (float) pointwise)
Multipliers tested at each ψ:
- the A18–A22 centre windows w715_75, cb3_81_1335, a3_14865 (data18, loaded block-diagonal into the K-real basis);
- the A41 edge witnesses at (π/2, 0) and (π/4, 0);
- the A55 re-solves.

| ψ | p4: λ_min(G') | **p4 best** (multiplier) | p2 best | p1 best |
|---|---|---|---|---|
| 0 | −3.01e-5 | **+3.58e-7** (w715_75) | −1.71e-5 (A55 solve at ψ = 0) | −5.49e-5 |
| π/8 | −3.08e-5 | **+1.90e-6** (w715_75) | −2.48e-5 | −5.59e-5 |
| π/4 | −3.23e-5 | **+3.71e-7** (w715_75) | −3.76e-5 | −4.50e-5 |
| 3π/8 | −3.25e-5 | **+8.88e-7** (cb3_81_1335) | −3.08e-5 | −2.29e-5 |
| π/2 | −3.14e-5 | **+2.00e-7** (a3_14865) | −1.54e-5 (A55 solve at π/2) | −8.08e-6 (A55 solve at π/2) |

- **Apex:** the A22 three-window tiling, previously certified on the Z2×Z2 block pipeline (verify18b), is reproduced in the K-real build25 basis at all 5 test ψ. All values are positive, min +2.0e-7 (rigorous* (float) pointwise).
  - No single ψ-independent multiplier works at the apex. For example, w715_75 is −7.5e-5 at π/2 and a3_14865 is −6.9e-5 at 0.
  - The 3-window constant tiling is the established ψ-structure there.
- **Re-solves (a55_solve.py).** Single-ψ trust-region ascent, 13 trials (9 accepted) in about 165 s each, still climbing when the budget ended:

| solve | warm start | λ_min before → after | ‖P_V L‖_F |
|---|---|---|---|
| p2, ψ = π/2 | edge L(π/2, 0) | −4.02e-5 → **−1.54e-5** | 1.9e-18 |
| p2, ψ = 0 | w715_75 | −3.87e-5 → **−1.71e-5** | 2.0e-18 |
| p1, ψ = π/2 | edge L(π/2, 0) | −1.66e-5 → **−8.08e-6** | 1.9e-18 |

  - Each re-solve improves its own ψ by 2–2.5e-5, but **no positive interior witness exists yet** (numeric search; full-eigvalsh rechecks agree with the model values to 1e-18).
  - The re-solved Ls lose 6–8e-5 a quarter-period away in ψ (cross table in a55_cross.json). This is consistent with ‖ΔG'‖_ψ ≈ M1 · Δψ, and **confirms that L must vary with ψ** at p1 and p2.
- Not done: ψ ∈ {π/8, π/4, 3π/8} re-solves at p1 and p2, and the smooth-Gfull re-evaluation of the re-solves.

### 4. Symmetry-reduced A_{q0,q1} count (proved combinatorics; extraction NOT run)
- 85 harmonics: |q0|, |q1| ≤ 6, q0 ≡ q1 (mod 2), giving 49 even + 36 odd.
- Hermiticity A_{−q} = A_q^T and g1 (A_q^T = g1 A_q g1⁻¹) pair q with −q. That gives **43** independent blocks; g1 is a constraint, not a further reduction.
- Adding the swap S12 (q0 ↔ q1): Burnside on {id, −1, swap, −swap} gives (85 + 1 + 13 + 13)/4 = **28** orbits, not 25.
- Adding t1 ↦ −t1 (dihedral group of order 8): (85 + 1 + 13 + 13 + 7 + 7 + 1 + 1)/8 = **16** orbits, with representatives 0 ≤ q1 ≤ q0 ≤ 6, q0 ≡ q1 (mod 2).
  - But t1 ↦ −t1 is so far only a **spectral** symmetry of T_ex (A54: 1.3e-15). No basis-level implementing operator V on the T block space is known, so the 16-block reduction is **conjectural** until V is written down.
  - S12 on the T block space likewise has to be written as a block/sector permutation before 28 can be used. Until then the safe extraction set is the 43.
- No extraction was run this round, so there is no reconstruction residual.

| Item | Status | Tag |
|---|---|---|
| G'(t, ψ) exact trig polynomial of degree 4 in ψ, all m = 1..4 present, at p1/p2/p4 | numeric (alias ≤ 8e-18) | U(1)-false |
| sup‖∂²_ψG'‖ ≤ 1.24e-3 / 1.88e-3 / 2.72e-3 (p4/p2/p1), Fourier triangle bound | rigorous* (float) | U(1)-false |
| ψ ↦ π/2 − ψ not a symmetry at the apex (3.3e-5); ψ ↦ −ψ, π − ψ are (≤ 4e-18) | numeric + proved orbit argument | U(1)-false |
| Apex: A22 3-window constant multipliers positive at ψ = 0, π/8, π/4, 3π/8, π/2 (min +2.0e-7) in the K-real basis | rigorous* (float) pointwise | U(1)-false |
| p2, p1 re-solves: best −1.54e-5 / −1.71e-5 (p2), −8.08e-6 (p1, π/2); not converged | numeric | U(1)-false |
| Single constant L across ψ fails at p4, p2, p1 | numeric | U(1)-false |
| A_{q0,q1} orbit counts 43 / 28 / 16 | proved (Burnside); 16 conditional on a basis-level t1 ↦ −t1 operator | U(1)-false |
| A_{q0,q1} extraction and reconstruction residual | not done | — |

### 5. Resources
- Strictly serial runs (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2).
- Peak RSS: build25 615 MiB, eval 574 MiB, solves 668–671 MiB, cross 767 MiB.
- MemAvailable 6.9–12.1 GiB. The dips to 6.9–8.0 GiB came from other box load, not these jobs.
- /tmp/ym35/a55 ≈ 4.7 GB. /workspace unchanged apart from small JSON and scripts.

### Next step (Addendum 56)
1. Longer re-solves at p1 and p2. The ascent was still gaining about 1.5e-7 per second when stopped, so run 600–900 s per ψ, plus multi-ψ windows (solve25-style) of width about 0.4 rad. Target: positive margins at all 5 ψ, ≥ 1e-6.
2. Write S12 (and, if it exists, the t1 ↦ −t1 operator) on the T block space, then extract the 28 (or 16) independent A_{q0,q1}, with residuals checked against /tmp/ym35/a54/p{1,2,4,9,10}.
3. Build the 3D Schur chord on Δ* × [0, π/2] with ψ-cells of about 0.1–0.2 rad.


---

## Addendum 56 (2026-12-11, 16:10–16:35 PT): explicit T_ex block-space operators for t1 ↦ −t1 and t0 ↔ t1, verified to 1.1e-16 on all 145 blocks, so the 2D harmonic set is 16 independent A_{q0,q1}, no longer conditional. Interior K-real re-solves are still negative; they improved to −4.07e-6 at p1 and −8.57e-6 at p2, at ψ = π/2 [U(1)-false unless noted]

Scripts (computations/p2opp_tail_s4_2026_12_10/a18): a56_solve.py, chain56.sh, a56_sym.py, a56_symR.py, a56_symX.py, chain56b.sh. Outputs: a56_sym.json, a56_solve_test_p1_pi2.json, a56_solve_p1_pi2.json, a56_solve_p2_pi2.json. Scratch: /tmp/ym35/a56 (L.bin files and the p11 texb22 build; **not committed**).

### 1. Block-space symmetry operators (derived; verified numeric, float)
Single-link basis (s, a, b), d = 14, with charges qL = 2a − s and qR = 2b − s. The twist phase on tw(3,0) is exp(i t0 qL + i t1 qR). Each operator is the 4-fold tensor power, over all four links, of a signed single-link permutation w. It acts blockwise from sector (QL, QR) to the image sector, as T_tgt[k′] = W T_src[k] Wᵀ.

- **R (t1 ↦ −t1):** w_R: (s, a, b) ↦ (s, a, s − b), sign (−1)^b. Derivation: uniform right multiplication of every link by the Weyl element. Every plaquette f(z_i z_j⁻¹) is invariant, and qR ↦ −qR. It acts on the pinned link as well, which is why on G′ it comes paired with ψ ↦ π/2 − ψ (A54).
  - Residuals: T(p9) vs W_R T(p2) W_Rᵀ = **1.1e-16**, and T(p10) vs W_R T(p1) W_Rᵀ = **5.6e-17**, over all 145 blocks (max entry ≈ 1).
  - Without the sign the residual is 7.7e-4, so the sign is essential.
  - Of the 8 sign patterns × 16 per-link R/L choices, the first match is RRRR with (−1)^b.
- **X (t0 ↔ t1):** w_X: (s, a, b) ↦ (s, b, a), no sign, linear. Derivation: the qL ↔ qR transpose.
  - Residual on T(p11 = (π/4, π/2)) vs W_X T(p2 = (π/2, π/4)) W_Xᵀ: **1.1e-16** over all 145 blocks. This is a genuinely off-diagonal pair; p11 was built fresh by texb22.
  - It also fixes the diagonal point p1 (1.1e-16).
- **Byproducts at p10 = (π/4, −π/4)**, residuals ≤ 1.1e-16:
  - inversion I: (s, a, b) ↦ (s, s − b, s − a) gives (t0, t1) ↦ (−t1, −t0);
  - X∘K (antilinear) gives the same map.
- **Consequence (proved given the operator identities, which are exact by derivation and verified numerically):** for the harmonics of T_ex(t0, t1) = Σ A_q e^{i(q0 t0 + q1 t1)},
  - A_{q0, −q1} = W_R A_{q0, q1} W_Rᵀ;
  - A_{q1, q0} = W_X A_{q0, q1} W_Xᵀ;
  - together with Hermiticity and g1, the dihedral group of order 8 acts. So **16 independent blocks** (representatives 0 ≤ q1 ≤ q0 ≤ 6, q0 ≡ q1 mod 2) are now unconditional; the A55 "16 conditional" is resolved.
  - Since W_R and W_X are signed permutations, the reconstruction costs only index maps.

### 2. Interior K-real re-solves (numeric search; final L rechecked by full eigvalsh, rigorous* (float) pointwise)
Solver changes in a56_solve.py:
- Multi-ψ objective (min over ψ), with a K = 32 window.
- Pooled pair and diagonal seeds.
- A momentum probe after each accepted step.

Profiling result: **the P_V projection Qp costs about 5 s per seed, while a K = 32 subset eig costs 1.3 s.** The rich pool (11 seeds per round, 55 s) was therefore slower per wall-second than a lean pool (Q = 1: 2 seeds per round). Model trust stays poor for r ≥ 8e-6, because the bottom cluster is very dense (low5 within 7e-8). Momentum was accepted rarely (≈ 1 in 4).

| point, ψ | start | after A56 | wall (A56) | ‖P_V L‖_F | trials |
|---|---|---|---|---|---|
| p1 = (π/4, π/4), π/2 | −8.08e-6 (A55) | −6.70e-6 (rich pool, 280 s) → **−4.07e-6** (lean pool, 390 s) | 670 s | 2.0e-18 | 11 + 32 |
| p2 = (π/2, π/4), π/2 | −1.54e-5 (A55) | **−8.57e-6** (lean pool) | 300 s | 2.0e-18 | 26 |

- The ascent rate is about 8e-9 /s and slowly decreasing. Reaching +1e-6 at p1 needs at least about 650 s more if the rate holds; there is no evidence yet either way on whether the single-ψ optimum at c = 0.715 is positive at p2. **No positive interior witness so far** (numeric).
- **Not done this round:**
  - ψ = 0, π/8, π/4, 3π/8 re-solves at p1 and p2 (p2, ψ = 0 stays at A55's −1.71e-5);
  - the multi-ψ (0.4-rad window) solve. a56_solve.py supports it via PSIS=ψ1,ψ2,…, but it was not run, because the single-ψ points are not yet positive.
  - The G′_smooth − G′_cut check at the interior points was skipped: there is no positive L to transfer.

| Item | Status | Tag |
|---|---|---|
| W_R: (s,a,b) ↦ (s,a,s−b)·(−1)^b realizes t1 ↦ −t1 on T_ex (resid 1.1e-16 / 5.6e-17, 145 blocks, 2 pairs) | derived + numeric | U(1)-false |
| W_X: (s,a,b) ↦ (s,b,a) realizes t0 ↔ t1 on T_ex (resid 1.1e-16, off-diagonal pair p2 → p11) | derived + numeric | U(1)-false |
| 85 → 16 independent A_{q0,q1} (given W_R, W_X, Hermiticity, g1) | proved (Burnside) modulo the operator identities | U(1)-false |
| p1 (π/4, π/4), ψ = π/2: best λ_min(G′_cut + L) = −4.07e-6, ‖P_V L‖_F = 2.0e-18 | numeric (pointwise rigorous* value of a non-witness) | U(1)-false |
| p2 (π/2, π/4), ψ = π/2: best −8.57e-6, ‖P_V L‖_F = 2.0e-18 | numeric | U(1)-false |
| Interior positivity at p1, p2 | open | — |

### 3. Resources
- Strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2).
- Peak RSS:
  - solves 613–673 MiB;
  - texb22 at p11: 587 MiB;
  - symmetry checks: 218 MiB.
- MemAvailable 10.7–11.9 GiB.
- /tmp/ym35/a56 is 1.1 GB.

### Next step (Addendum 57)
1. Extract the **16** independent A_{q0,q1} (the cost drops 43 → 16, roughly 2.7×) and fill in the rest via W_R and W_X. Check the reconstruction residual against /tmp/ym35/a54/p{1,2,4,9,10} and a56/p11.
2. Interior multipliers. Cut the Qp cost first: precompute Pi1 = R Rᵀ (low rank, if it is) and project low-rank seeds V S Vᵀ in compressed form, so a round costs about 1 eig instead of about 5 s per seed. Then run ≥ 15 min per ψ at p1 and p2 with multi-ψ windows.
   - If p1 or p2 at ψ = π/2 still plateaus below 0, construct a **dual certificate** (X ⪰ 0, tr X = 1, X ∈ V, ⟨G′, X⟩ < 0). That would prove a single-ψ no-go at c = 0.715, and the next move would be a larger c or a refined cut.


## Addendum 57 (2026-12-11, ~4:55 PM PT): structure of P_V, compressed-P_V spectral bundle, interior p1/p2 at ψ = π/2 (still negative; dual not decisive)

### 1. Structure of P_V (a57_qptest.py, data a55p1)
- Pi1 (196×196) is an orthogonal projector of **rank 55** (idempotency 1.3e-15), fixes vec(I_14) (2.2e-16). So P_V = Pi1^{⊗3} has rank 55³ = 166375 out of n² = 7.53e6, and it is **unital and trace preserving**. *proved (exact algebra) + numeric check; U(1)-false.*
- P_V is **not positivity preserving**: P_V(uu*) for a random unit u has λ_min = −1.87e-2 and negative mass 2.95. So "X = P_V(Y), Y ⪰ 0" is not automatically a dual-feasible point. *numeric; U(1)-false.*
- **G′ ∈ V exactly:** ‖(I − P_V)G′(π/2)‖_F = 5.6e-18 vs ‖G′‖_F = 5.5e-3. Hence ⟨G′, P_V X⟩ = ⟨G′, X⟩, and the dual is min{⟨G′, X⟩ : X ⪰ 0, tr X = 1, X ∈ V}. tr G′ = 0.1441 (p1), 0.1380 (p2). *numeric; U(1)-false.*
- **Dual certificate recipe (proved, U(1)-true abstractly):** take any X ⪰ 0 with tr X = 1 and set d ≥ max(0, −λ_min(P_V X)). Then X_V = (P_V X + d I)/(1 + n d) is in V, is PSD, and has trace 1 (P_V unital and trace preserving, I ∈ V). So p* ≤ (⟨G′, X⟩ + d·tr G′)/(1 + n d). Also d ≤ ‖(I − P_V)X‖_F.

### 2. Qp acceleration
- **Old Qp** (rotor_parts → PVfull ×2 → kreal) costs 4.67 s per seed. About 75% of that is the four dense 2744³ Q-conjugations, not P_V itself.
- **Route 1:** apply P_V to rank-1 seeds in the original basis (u = Q diag(1, i) v, which is O(n²)). This costs 1.71 s, a 2.7× speedup, and agrees with the old route to 6.5e-19. kreal (1.9 s) is needed only once per step, not once per seed.
- **Route 2 (compressed P_V):** c(ab*) = (Wᵀ)^{⊗3}(a ⊗ b̄) is a 55³ coefficient tensor built by four tensordots. Because ⟨P_V M, M′⟩ = Re⟨c(M), c(M′)⟩, the **exact** bundle Hessian ‖(I − P_V)(V S Vᵀ)‖_F² = sᵀ(D − Γ)s comes from a Gram matrix of compressed pair tensors. For K = 14 (105 pairs) that takes 5.6 s on p1 (11.6 s on p2), about 0.05 s per projected direction versus 4.67 s before (**~85×**). P_V(V S Vᵀ) is rebuilt from c by three mode products. Exactness: the final ‖P_V L‖_F is 2.2e-18 (p1) and 1.9e-18 (p2).
- A first test run had a stray index transpose in comp(); that produced ‖P_V L‖_F = 8.8e-7. I caught it and fixed it before the production runs, and that test L was discarded.

### 3. Proximal spectral bundle at ψ = π/2 (a57_sb.py, chain57.sh; KN = 10 new eigenvectors + KP = 4 kept + aggregate; ~420 s each)
| Point | A56 warm | A57 final λ_min (full eigvalsh) | iters (serious) | ‖P_V L‖_F | Status | Tag |
|---|---|---|---|---|---|---|
| p1 (π/4, π/4) | −4.070e-6 | **−3.630e-6** | 26 (19) | 2.2e-18 | rigorous* (float) value of a non-witness; still climbing ~1.5e-8/iter | U(1)-false |
| p2 (π/2, π/4) | −8.569e-6 | **−8.037e-6** | 17 (13) | 1.9e-18 | same; still climbing | U(1)-false |
- At both points the bottom of the spectrum is a **flat cluster**: the 5 lowest eigenvalues lie within 2.3e-9 (p1) and 5.9e-9 (p2). So the active face is high-dimensional, and a 14-vector bundle captures it poorly. This explains the slow, steady ascent. *numeric.*
- **Dual side: not decisive.** The best bundle dual estimate is +5.2e-5 (p1) and +5.0e-5 (p2). For S restricted to span(V_bundle), ‖(I − P_V)VSVᵀ‖_F ≥ 0.20 to 0.25, so the identity-shift penalty d·tr G′ ≈ 3e-2 overwhelms ⟨G′, X⟩. **No no-go certificate at c = 0.715, and no positive witness.** Both questions stay open. *numeric; U(1)-false.*
- ⟨∂G′/∂c, X⟩ was not computed. build25 bakes c into C_k, so the c-coefficient part is not on disk separately.

### 4. 16-block A_{q0,q1} extraction: not started
Target 1 used the whole serial budget, so no 2D A_q binaries were produced and nothing was verified.

### 5. Resources
- Strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P).
- Peak RSS 800 MiB (sb, dominated by the 105 × 55³ complex pair tensors, 280 MB), 533 MiB (qptest).
- MemAvailable 10.5–11.9 GiB.
- Scratch lives in /tmp/ym35/a57 (L.bin, not committed).

| Item | Status | Tag |
|---|---|---|
| Pi1 rank 55, P_V unital + trace preserving, not positive; G′ ∈ V | proved/numeric | U(1)-false |
| Identity-shift dual certificate lemma | proved | U(1)-true |
| Compressed P_V Gram (exact bundle Hessian), ~85× per direction | numeric (exactness 2e-18) | — |
| p1 ψ=π/2: −3.630e-6; p2 ψ=π/2: −8.037e-6 | rigorous* (float) values of non-witnesses | U(1)-false |
| Interior positivity / no-go at c = 0.715 | open | — |

### Next step (Addendum 58)
1. **Wide bundle, streamed from disk.** Use K ≈ 48–64 (1.2k–2k compressed pairs), with the Gram matrix accumulated blockwise from /tmp so it stays under the 1 GiB cap, to match the flat cluster. Run at least 15 min per point. Alternatively, solve the dual directly in V coordinates, using X = Σ c_abc W_a⊗W_b⊗W_c restricted to the bottom ~200 eigenvectors.
2. After that, extract the 16 A_{q0,q1} with a chain script.

## Addendum 58 (2026-12-11, 17:00–17:20 PT): full-rank ADMM with exact P_V. **First positive interior witnesses at c = 0.715**: p1 (π/4, π/4) and p2 (π/2, π/4), ψ = π/2 [U(1)-false unless noted]

### 1. Exact full-matrix P_V via the rank-55 basis U1 (a58_admm.py, bench mode; `/tmp/ym35/a58/bench/bench.json` → a58_bench.json)
- P_V(M) is computed as 3 contractions with U1ᵀ (196 → 55), then 3 expansions with U1, on the exact reshape (14,14,14;14,14,14) → (196,196,196). Pi1 = U1U1ᵀ.
- On a random symmetric M it takes **0.084 s** (old dd.PVfull: 0.28 s). ‖P_V,new(M) − P_V,old(M)‖_F / ‖P_V,old(M)‖_F = 1.6e-15, and idempotence holds to 1.2e-15 (relative). *numeric (exactness check).*
- The K-real P_V uses block rotor/kreal: 2.26 s (A57 route: 3.51 s). It agrees with the A57 route to 1.4e-15 relative, and ‖(I − P_V)G′‖_F = 8.3e-18.
- The low-rank lift P_V(VSVᵀ) takes 1.2 s at r = 20 and agrees with the dense route to 7e-17.
- Timings: eigh top-k (evr) 1.2–1.3 s, full eigvalsh 1.25 s, full eigh 2.1 s (1 thread).

### 2. ADMM / Douglas–Rachford in L-form (ρ-invariant)
- Problem: min ⟨G′, X⟩ s.t. X ⪰ 0, tr X = 1, X ∈ V. The split is X ∈ S₊¹, Z ∈ V, and U ∈ V⊥ after the first step. Write L = ρU⊥ and H = G′ + L.
- Updates: X ← Π_{S₊¹}(Z − H/ρ), using top-k eigh with an exact simplex-threshold check (k doubled until the threshold falls below the smallest computed eigenvalue). Then Y = P_V X (exact low-rank lift), Z ← αY + (1−α)Z, H ← H + ρα(X − Y), with α = 1.6.
- Sign check (proved): at a fixed point, G′ + ρU = μI + S with S ⪰ 0 and S X = 0, so the primal certificate is **L = +ρ(I − P_V)U**.
- Primal LB (weak duality, proved, U(1)-true): ⟨G′, X⟩ = ⟨G′ + L, X⟩ ≥ λ_min(G′ + L) for every feasible X whenever P_V L = 0.
- Dual UB: the A57 identity-shift lemma (proved, U(1)-true), applied to Z_s = sym(Z)/tr Z ∈ V.
- Warm start: L = L_A57 (sb_p1 / sb_p2), Z⁰ = 0.
- Quick ρ probes at p1 (8 iterations each, no adaptation):

| ρ | λ_min(G′ + L) after 8 it | rank X |
|---|---|---|
| 3e-6 | −3.476e-6 | 192 |
| 3e-5 | −2.675e-6 | 288 |
| 3e-4 | **+1.017e-6** | 667 |

- Main runs: ρ₀ = 1e-3, Boyd residual balancing on relative residuals, 20 iterations, 230 s each, checks every 10 iterations (chain58.sh).
- The adaptation drove ρ to 0.032. The best primal came at iteration 9; after that the iterate drifted, so later checks were negative. Only the best certificates are kept.

### 3. Certified intervals for p* at ψ = π/2 (cut G′, c = 0.715)
| Point | primal LB = λ_min(G′+L) (full eigvalsh) | dual UB | ‖P_V L‖_F (new / A57 route) | ‖(I−P_V)Z_s‖_F, d | Verdict | Label | Tag |
|---|---|---|---|---|---|---|---|
| p1 (π/4, π/4) | **+1.5227e-6** (next: 2.65e-6, 2.70e-6) | +1.169e-5 | 5.3e-19 / 1.13e-18 (‖L‖_F = 9.67e-3) | 1.2e-16, 4.17e-5 | **CERTIFIED FEASIBLE (> 0)** | rigorous* (float) | U(1)-false |
| p2 (π/2, π/4) | **+1.3799e-6** (next: 2.57e-6, 2.61e-6) | +1.104e-5 | 5.3e-19 / 1.12e-18 (‖L‖_F = 9.63e-3) | 1.2e-16, 3.90e-5 | **CERTIFIED FEASIBLE (> 0)** | rigorous* (float) | U(1)-false |
- p* ∈ [+1.52e-6, +1.17e-5] at p1 and p* ∈ [+1.38e-6, +1.10e-5] at p2.
- The A57 values −3.630e-6 and −8.037e-6 were bundle stalls, not the optimum. The flat 5-cluster was the signature of a degenerate face that a 14-vector bundle cannot span; full-rank X (rank 600–1700) resolves it.
- Independent recheck (a58_recheck.py, json a58_recheck_p{1,2}.json): the witnesses were reloaded from /tmp/ym35/a58/p{1,2}/L.bin. The A57 P_V route was used, plus a fresh LAPACK eigvalsh.
  - The recheck reproduces λ_min = +1.52272750822044e-6 and +1.3798821443167236e-6.
  - L is symmetric to 3e-20, and the eigenvalue float allowance is n·ε·‖G′+L‖₂ ≈ 4e-15 ≪ 1.4e-6.
  - The P_V-residual perturbation is ‖P_V L‖_F ≈ 1e-18 ≪ 1.4e-6.
  - Label: **rigorous* (float)**, pointwise at a single (t, ψ).
- Scope: these are pointwise witnesses on the cut G′ at ψ = π/2 only. Covering Δ* × [0, π/2] still needs ψ-cells (A55: sup‖∂²_ψ G′‖ ≤ 1.88e-3 interior), t-cells, and the G′_smooth − G′_cut transfer. G′_smooth − G′_cut was not checked this addendum.
- Margin: 1.4e-6 against sup‖∂²_ψ G′‖ ≈ 1.9e-3 gives a ψ-cell half-width ≈ √(2·1.4e-6/1.9e-3) ≈ 0.038 if the ψ-derivative of L is matched. *numeric estimate.*

### 4. 16-block A_{q0,q1} extraction: deferred to Addendum 59
Goal 1 was settled first, within the time cap, so no A_q binaries were produced.

### 5. Resources
- Strictly serial: run18.sh (ulimit -v 1 GiB, 1 thread, nice 19, python -P).
- Peak RSS: 820 MiB (probe ρ = 3e-5), 789 MiB (p1), 770 MiB (p2), 523 MiB (bench), 430 MiB (recheck).
- MemAvailable 10.7–12.0 GiB.
- Scratch lives in /tmp/ym35/a58 (L.bin, Zs.bin, not committed).

| Item | Status | Tag |
|---|---|---|
| Exact U1 mode-contraction P_V (1.6e-15 vs old) | numeric (exactness) | U(1)-false |
| L-form ADMM sign L = +ρ(I−P_V)U; weak duality LB | proved | U(1)-true |
| p1 ψ=π/2: p* ≥ +1.523e-6 | rigorous* (float) | U(1)-false |
| p2 ψ=π/2: p* ≥ +1.380e-6 | rigorous* (float) | U(1)-false |
| dual UBs +1.17e-5 / +1.10e-5 | rigorous* (float) | U(1)-false |

### Next step (Addendum 59)
1. Run fixed ρ ≈ 3e-4 to 1e-3 (cap the adaptation) to push the LB margin.
2. Get witnesses at the A55 ψ-grid and at the other interior points p4, p9, p10, p11. Then build ψ-cells with a trig-degree-1/2 L(ψ) and certify cells via sup‖∂²_ψ‖.
3. Run the 16 A_{q0,q1} extraction.



## Addendum 59 (2026-12-11, 17:20–17:50 PT): fixed-ρ ADMM doubles the p1 margin at ψ = π/2 (+3.661e-6); 5-node ψ-sweep at p1 = (π/4, π/4); first interior ψ-fiber certificate: ψ ∈ [7π/32, π/2] at p1 certified (56% of the fiber) [U(1)-false]

Scripts (computations/p2opp_tail_s4_2026_12_10/a18): a59_admm.py (= a58_admm.py with ψ from env PSI; run with ADAPT=0, fixed ρ = 3e-4, α = 1.6, CHK = 4, 36 iters, 230 s budget per node), a59_recheck.py (A58 recheck at env ψ, old A57 P_V route), a59_fiber.py, chain59.sh. Outputs: a59_admm_p1_psi{0..4}.json, a59_recheck_p1_psi{0..4}.json, a59_fiber_p1.json (ψ_k = kπ/8). Scratch: /tmp/ym35/a59 (L.bin, Lam*.bin; **not committed**). Data: K-real build25 at p1 (/tmp/ym35/a55/kp1, BTAG a55p1), c = 0.715.

### 1. Fixed-ρ widening and ψ-sweep at p1 = (π/4, π/4) [rigorous* (float), U(1)-false]
Each witness L_k is cleaned (L − P_V L), then λ_min(G'(p1, ψ_k) + L_k) is taken from a full LAPACK eigvalsh. The independent recheck uses the old A57 P_V route. The eigensolver error allowance is n·eps·‖G'+L‖₂ ≈ 4.0e-15. The ψ = π/2 run was warm-started from A58 p1; every other node was warm-started from the adjacent ψ.

| ψ | primal LB λ_min(G'+L) | shifted-dual UB | ‖P_V L‖_F (old-route recheck) | status |
|---|---|---|---|---|
| π/2 | **+3.661e-6** (A58: +1.523e-6, so ×2.4) | +1.674e-5 | 1.1e-18 | **certified**, still climbing at stop (+3.4e-8 / 4 it) |
| 3π/8 | **+3.100e-6** | +2.918e-5 | 1.1e-18 | **certified** |
| π/4 | **+2.058e-6** | +3.602e-5 | 1.1e-18 | **certified** |
| π/8 | −2.972e-7 | +3.747e-5 | 1.1e-18 | not yet; climbing ~+6e-7 / 4 it when the budget ran out (−8.8e-6 → −2.97e-7) |
| 0 | −2.838e-6 | +3.850e-5 | 1.0e-18 | not yet; still climbing |

- The dual UBs come from the A57 identity-shift lemma. They stay positive at every node, so **no node is dual-infeasible at c = 0.715**. The [LB, UB] brackets are still wide (1–4e-5). Fixed ρ = 3e-4 gives monotone LB growth with no auto-ρ overshoot, unlike A58.
- G4 equivalence: p1 at ψ = 0 is equivalent to p10 = (π/4, −π/4) at ψ = π/2 (gauge-level, A54). That makes **p10 at ψ = π/2 open** at −2.84e-6.

### 2. ψ-fiber certificate at p1 (a59_fiber.py) [chord lemma proved; values rigorous* (float); U(1)-false]
- **Chord lemma (proved).** On [a, b] with h = b − a: λ_min S(ψ) ≥ min(λ_min S(a), λ_min S(b)) − (h²/8)·sup‖S''‖_op. This follows from the Taylor integral remainder with operator norm, Weyl, and concavity of λ_min along the linear interpolant.
- **S'' bound.** Since G' is an exact degree-4 trig polynomial in ψ, sup‖S''‖ ≤ Σ_m m²‖[A_m B_m]‖, where ‖[A B]‖ = √λmax(A² + B²).
- **Interpolants**, both identically in V⊥ because V⊥ is linear:
  - (a) trig: L(ψ) ∈ span{1, cos 2ψ, sin 2ψ, cos 4ψ, sin 4ψ} through the 5 nodes (cond 14.6);
  - (b) piecewise-linear L between nodes, so S'' = G'' on each coarse interval.
- **Bounds:**
  - sup‖∂²_ψ G'(p1)‖ ≤ **1.648e-3**. Per m: m=1 5.97e-4, m=2 1.81e-4·4, m=3 3.17e-5·9, m=4 2.6e-6·16.
  - Trig interpolant: sup‖∂²_ψ(G' + L)‖ ≤ **2.055e-3**. L lives only on m = 2, 4 and adds to those harmonics; the dominant m = 1 harmonic of G' cannot be cancelled by any π/2-periodic L.
  - **Answer to "does L(ψ) cancel ∂²G'?": no.** The obstruction is the m = 1 term (ψ-period 2π). A cancelling L would need cos ψ / sin ψ terms, i.e. at least 9 nodes for a full degree-4 L.
- **Dense grid.** ψ_i = iπ/64 (33 points, full eigvalsh), h = π/64. Chord penalties: trig 6.19e-7, p.l. 4.96e-7. Per cell, the better of (a)/(b) is taken.
  - λ_min(trig) runs from −3.20e-6 (ψ ≈ π/32) through 0 near ψ ≈ 0.54 up to +3.66e-6 at π/2.
- **Result: cells 14–31 certified, i.e. ψ ∈ [7π/32, π/2] at (π/4, π/4) is certified for c = 0.715 (18/32 cells, 56% of the fiber), rigorous* (float).** The minimum certified cell LB is > 0. The cells on [0, 7π/32] fail only because the ψ = 0 and π/8 node witnesses are not yet positive.
- **Requirement to close the fiber:** positive witnesses at ψ = 0 and π/8 with margin ≳ 6e-7 + the interpolation dip. Equivalently, refine nodes to π/16 there with a margin of about 1.5e-7 per p.l. cell at h = π/64.

### 3. Other interior points: reduced by symmetry; p2 / p4 deferred (not run this addendum)
- **Reductions:**
  - p11 = (π/4, π/2) is the G3 image (t0 ↔ t1, proved, same ψ) of p2 = (π/2, π/4), so p11 at ψ = π/2 inherits the A58 p2 witness, conjugated by S12: **+1.380e-6** (rigorous* (float) via A58, U(1)-false).
  - p9 = (π/2, −π/4) at ψ = π/2 is the G4 image of p2 at ψ = 0. p10 at π/2 is equivalent to p1 at ψ = 0 (§1, open).
  - p4 = (π/2, π/2) is the apex, certified at all 5 ψ in A55.
  - p6 lies on the t1 = π edge, certified by A54.
- **Deferred:** p2 widening at ψ = π/2, p2 at ψ = 0 (= p9), and the rest of the p2 sweep. They were queued in chain59.sh but stopped to keep this addendum within its time window.
- **16-block A_{q0,q1} extraction (Goal 2): not started; deferred to A60.**

### 4. Resources
- Strictly serial, 1 GiB AS cap, 1 thread.
- Peak RSS: 829 MiB for ADMM, 415 MiB for recheck, 361 MiB for fiber.
- MemAvailable stayed at 11.8–12.0 GiB throughout. ADMM 230 s per node; fiber 140 s CPU.

### 5. Next
1. Push ψ = 0 and π/8 at p1 positive. They are still climbing linearly at ρ = 3e-4; try 2–3× the iterations or ρ = 5e-4 warm from /tmp/ym35/a59/p1_{0,1}/L.bin. Then re-run a59_fiber.py to close the whole p1 fiber.
2. Run the p2 sweep and fiber (which also covers p9 and p11).
3. 16-block A_q extraction.

| item | label | U(1) |
|---|---|---|
| p1 ψ = π/2, 3π/8, π/4 witnesses +3.661e-6 / +3.100e-6 / +2.058e-6 | rigorous* (float) | U(1)-false |
| p1 ψ = π/8, 0 LB −2.97e-7 / −2.84e-6 (open; dual UB > 0) | numeric | U(1)-false |
| chord lemma with exact trig sup‖S''‖ bound | proved | U(1)-true |
| p1 fiber ψ ∈ [7π/32, π/2] certified | rigorous* (float) | U(1)-false |
| m = 1 harmonic of G' not cancellable by π/2-periodic L | proved (elementary) | U(1)-false |
| p11 ≅ p2 (G3), p9 ≅ p2@ψ=0, p10 ≅ p1@ψ=0 (G4) | proved / gauge-level (A54) | U(1)-false |


---

## Addendum 60 (2026-12-11): COMPLETE psi-fiber at p1 = (pi/4, pi/4): 32/32 cells of psi in [0, pi/2] certified at c = 0.715  [U(1)-false]

Scope: cut G'(t0, t1, psi) of the interior SDP at c = 0.715 (A54-A59), interior twist point p1 = (pi/4, pi/4), the whole fiber psi in [0, pi/2].
All items U(1)-false.  Scratch /tmp/ym35/a60 (not committed).  Box: strictly serial jobs under run18.sh (1 GiB AS cap, 1 thread, nice 19).

**A60.1 Dual warm start (numeric, method).**  `a60_admm.py` = `a59_admm.py` + optional dual warm start (WARMZ = trace-normalised Z in V saved by
the previous run) + early stop at a target certified LB (STOPLB).  Restarting with both H = G' + L and Z (instead of Z = 0) cut the first-iteration
primal residual from 0.15 to 0.016 and roughly doubled the LB climb rate (p1_1: +4e-7 per 4 iterations with no sign of stalling).  Fixed rho = 3e-4 (ADAPT = 0), alpha = 1.6.
Driver `chain60.sh`, `chain60b.sh`; midpoint warm start = average of the neighbouring nodes' L and Z (`a60_avg.py`; V-perp and V are linear, so both stay in their spaces).

**A60.2 Node witnesses at p1 (rigorous* (float), U(1)-false).**  Each is lambda_min(G'(psi) + L) from a full LAPACK eigvalsh of the dense 2744 x 2744 matrix, rechecked
independently from disk (`a59_recheck.py`: old A57 P_V route, fresh eigvalsh, float allowance n eps ||S|| <= 4.0e-15):

| psi | source | iters | certified lambda_min (primal LB) | ||P_V L||_F (old route) | dual UB |
|---|---|---|---|---|---|
| 0 | A60 (warm L+Z from A59 -2.838e-6) | 39 | **+8.085e-7** | 1.02e-18 | +3.28e-5 |
| pi/16 | A60 midpoint (new) | 16 | **+2.079e-6** | 1.01e-18 | +3.07e-5 |
| pi/8 | A60 (warm L+Z from A59 -2.97e-7) | 27 | **+1.952e-6** | 1.04e-18 | +3.16e-5 |
| 3pi/16 | A60 midpoint (new, early stop) | 4 | **+2.027e-6** | 1.04e-18 | +4.12e-5 |
| pi/4 | A59 | - | +2.058e-6 | (A59) | +3.60e-5 |
| 3pi/8 | A59 | - | +3.100e-6 | (A59) | +2.92e-5 |
| pi/2 | A59 | - | +3.661e-6 | (A59) | +1.67e-5 |

Both open A59 nodes (psi = 0, pi/8) are now positive.  Note psi = 0 at p1 is the gauge partner of p10 = (pi/4, -pi/4) at psi = pi/2 (A56/A59), so p10 at psi = pi/2 is
also certified at +8.085e-7 (same matrix up to the A56 signed permutation; rigorous* (float)).

**A60.3 Complete psi-fiber theorem at p1 (rigorous* (float), U(1)-false).**  L(psi) = piecewise linear interpolation of the 7 node witnesses
{0, pi/16, pi/8, 3pi/16, pi/4, 3pi/8, pi/2} (in V-perp for every psi).  On each grid cell [a, a + h], h = pi/64, S'' = G'' (L is linear there), and the A59 chord lemma
(proved: Weyl + concavity + Taylor remainder) gives lambda_min(S(psi)) >= min(lambda_min S(a), lambda_min S(a + h)) - (h^2/8) sup||G''||,
with sup||G''||_op <= sum_m m^2 ||[C_m C_{4+m}]||_op = 1.6478e-3 (recomputed, matches A59), chord penalty 4.963e-7.
Full eigvalsh at all 33 grid points (`a60_fiber.py`, arbitrary node set):

- First pass with the 5 nodes {0, pi/8, pi/4, 3pi/8, pi/2}: 26/32 cells, fails 0..5 (psi in [0, 3pi/32]; min cell -5.28e-7).
- Final pass with the 7 nodes: **32/32 cells PASS.  Global certified bound min_{psi in [0, pi/2]} lambda_min(G'(psi) + L(psi)) >= +3.122e-7** (cell 0, psi in [0, pi/64],
  grid values +8.09e-7, +9.74e-7).  Grid lambda_min (units 1e-6, psi = k pi/64, k = 0..32):
  0.809 0.974 1.248 1.685 2.079 1.948 1.803 1.859 1.952 1.956 1.972 2.015 2.027 2.042 2.014 2.029 2.058 2.047 1.941 1.982 2.172 2.510 2.956 3.126 3.100 3.301 3.411 3.483 3.545 3.610 3.665 3.686 3.661.

Hence: at the interior twist point p1 = (pi/4, pi/4) the c = 0.715 cut G' admits a feasible witness L(psi) in V-perp for EVERY psi in [0, pi/2], i.e. p*(p1, psi) >= +3.12e-7 > 0
on the whole fiber (rigorous* (float); the float allowance 4e-15 is negligible).  Status: rigorous* (float) — not arb; upgrading needs an interval eigen-bound on 33 dense matrices
plus interval sup||G''||.  This is a single twist point (t0, t1); covering the 2D interior (t0, t1) still needs a (t0, t1) chord/Lipschitz step (open).

**A60.4 Resources.**  Peak RSS 824-833 MiB (ADMM), 415-430 MiB (rechecks), 351 MiB (fiber); min MemAvailable 10.8 GiB; wall ~21 min total.

**A60.5 Not done.**  16-block A_{q0,q1} extraction (A56 W_R, W_X): deferred to A61 (Goal 1 used ~21 min; the extraction needs a harmonic-resolved T_ex build, which the six
fixed-(t0, t1) builds on disk cannot supply alone).  p2 fiber, p4, p9-p11 fibers open.

Committed: a60_admm.py, a60_fiber.py, a60_avg.py, chain60.sh, chain60b.sh, a60_admm_p1_{psi0,psi1,m1,m3}.json, a60_recheck_p1_{psi0,psi1,m1,m3}.json, a60_fiber_p1_{5node,7node}.json.



## Addendum 61 (2026-12-11, 18:15–18:40 PT): the 16 independent 2D harmonics A_{q0,q1} of T_ex(t0, t1) are built exactly (Route A, exponent tagging); all 85 rebuilt by W_R, W_X and checked against 10 texb22 builds to ≤ 2.2e-15; global 2D derivative bounds; T_ex ≻ 0 with an open Perron gap on the π/8 grid of Δ [U(1)-false unless noted]

Scripts (computations/p2opp_tail_s4_2026_12_10/a18): a61_harm.py, a61_verify.py, a61_bounds.py, chain61.sh. Outputs: a61_harm.json, a61_verify_pts.json, a61_verify_edge.json, a61_bounds.json. Scratch: /tmp/ym35/a61/Aq2d/A2d.bin (16 rows × texb offsets, complex128, 7.3 GB), A2d_off.npy, A2d.json (**not committed**).

### 1. Exact extraction by exponent tagging (Route A) [proved construction; numeric float values]
- The twist enters M_ex = A3 A2 A1 A0 only through A0 = Ptw(t0, t1) = Σ_t c_t Σ_{a,b ≤ t} e^{i t0 (2a − t)} e^{i t1 (2b − t)} Y_ab ⊗ Y_abᵀ (mgap.py; A45 (1a)). So Ptw = Σ_q e^{i q·t} Ptw_q, where Ptw_q collects the (t, a, b) with 2a − t = q0 and 2b − t = q1.
- **Support (proved):** q0 ≡ q1 ≡ t (mod 2) and |q0|, |q1| ≤ t ≤ T = 6. The harmonic set is therefore max(|q0|, |q1|) ≤ 6 with q0 ≡ q1 (mod 2), which is 7² + 6² = **85** harmonics. (Correction to the earlier wording "|q0| + |q1| ≤ 6": the count of 85 is right, but the support is the ℓ∞ ball, not the ℓ1 ball.) All 85 Ptw_q are nonzero (11,292 nnz in total). Harmonics outside this set are **identically zero by construction**, not just numerically small.
- **Check:** Σ_q e^{iq·(π/2, π/2)} Ptw_q − Ptw(apex) = 1.2e-32.
- **One chain product per block.** Yt = A1ᵀ A2ᵀ A3ᵀ is twist-free and is built once per charge block. Then M_qᵀ = A0_qᵀ Yt (a cheap sparse product), and A_q = kh (M_q + M_{−q}^†)/2 kh exactly, because sym is linear; A_{−q} = A_q^† holds by construction. The 16 representatives 0 ≤ q1 ≤ q0 ≤ 6, q0 ≡ q1 (mod 2), were written for all 145 blocks. A_{0,0} is Hermitian to 1.4e-17.
- Telemetry: 499 s wall, 470 s CPU (194 s of it svdvals), peak RSS 660 MiB, MemAvailable 11.2–11.9 GiB.

### 2. Rebuilding all 85 from 16, and verification (a61_verify.py) [rigorous* (float) residuals; U(1)-false]
- **Rebuild.** ⟨R, X⟩ acts on ℤ² as D4 (order 8, enumerated from words; −I = (RX)²). Each g gives A_{g q}[g k] = W_g A_q[k] W_gᵀ, a block-to-block signed permutation. The 16 orbits produce exactly **85 distinct images**.
- **Consistency checks:**
  - Different words that reach the same image (stabilisers of the diagonal and axis reps) agree to **0.0**.
  - The −I route against Hermiticity, A_{−q} = A_q^† (an independent identity), agrees to **1.4e-17**.
- **Against the texb22 builds on disk** (T_rebuilt(t) = Σ_85 A_q e^{iq·t} vs the symmetrised raw blocks, max over the 145 blocks of the Frobenius residual; entries up to about 4.3):

| point | (t0, t1) | ‖T_rebuilt − T_disk‖_F (max block) |
|---|---|---|
| a54/p1 | (π/4, π/4) | 1.29e-15 |
| a54/p2 | (π/2, π/4) | 1.10e-15 |
| a54/p4 | (π/2, π/2) | 1.96e-15 |
| a54/p9 | (π/2, −π/4) | 1.13e-15 |
| a54/p10 | (π/4, −π/4) | 1.31e-15 |
| a56/p11 | (π/4, π/2) | 1.11e-15 |
| a54/p6 | (3π/16, π) | 1.07e-15 |
| data27/tc00 (edge) | (0, 0) | 2.18e-15 |
| data27/tch0 (edge) | (π/2, 0) | 8.0e-16 |
| data27/tcp0 (edge) | (π, 0) | 1.35e-15 |

  All of these are below the 1e-13 target by about 45×.
- **Edge sum against the A46 1D fit:** ‖Σ_{q1} A_{q0,q1} − A_{q0}^{A46}‖_F (max block) = 2.28e-12, 2.10e-12, 1.53e-12, 9.9e-13, 3.9e-13, 1.2e-13, 2.0e-14 for q0 = 0..6. This sits at the known A46 least-squares noise level (fit residual 8.5e-13, cond(X) = 2.8e4) and is **not** a defect of the 2D blocks: at the edge nodes the 2D rebuild agrees with the direct builds to ≤ 2.2e-15. The exact 2D blocks therefore **supersede** /tmp/ym35/a46/Aq.bin. Since ‖A_6^{2D}‖ is at the 1e-9 level, the q0 = 6 sum is genuinely nonzero, and A46's ‖A_6‖ = 1.01e-8 was of the right order.
- Telemetry: pts 176 s (peak RSS 818 MiB); edge 109 s (peak RSS 692 MiB); MemAvailable 11.4–11.9 GiB.

### 3. Harmonic norms and global 2D derivative bounds (a61_bounds.py) [proved from (1a) + orbit invariance; constants rigorous* (float)]
- ‖A_{gq}‖ = ‖A_q‖, because signed permutations and † preserve the norm. Hence sup_{t ∈ ℝ²} ‖∂0^a ∂1^b T_ex(t)‖ ≤ Σ_{85 q} |q0|^a |q1|^b ‖A_q‖. These bounds hold on all of ℝ², in particular on Δ.
- ‖A_q‖_op (svdvals, max over blocks), one value per rep:

| (q0,q1) | (0,0) | (1,1) | (2,0) | (2,2) | (3,1) | (3,3) | (4,0) | (4,2) |
|---|---|---|---|---|---|---|---|---|
| ‖A‖_op | 1.9758 | 0.65535 | 6.707e-2 | 0.11041 | 4.860e-3 | 8.230e-3 | 1.578e-4 | 1.367e-4 |

| (q0,q1) | (4,4) | (5,1) | (5,3) | (5,5) | (6,0) | (6,2) | (6,4) | (6,6) |
|---|---|---|---|---|---|---|---|---|
| ‖A‖_op | 2.617e-4 | 1.332e-6 | 1.340e-6 | 2.551e-6 | 2.39e-9 | 2.65e-9 | 2.77e-9 | 5.32e-9 |

- **Global bounds (op-norm route):**
  - sup ‖T_ex‖ ≤ **5.382**
  - sup ‖∂_{t0} T_ex‖ = sup ‖∂_{t1} T_ex‖ ≤ **3.958**
  - sup ‖∂²_{t0} T_ex‖ = sup ‖∂²_{t1} T_ex‖ ≤ **5.448**
  - sup ‖∂_{t0}∂_{t1} T_ex‖ ≤ **4.827**
  - sup ‖∂³_{t0} T_ex‖ ≤ 8.790 and sup ‖∂⁴_{t0} T_ex‖ ≤ 16.61
- **Fully certified-type route.** Using min(‖·‖_F, √(‖·‖_1 ‖·‖_∞)) in place of svdvals, which avoids trusting the LAPACK top singular value, gives 7.413, 5.391, 7.430, 6.376, 7.430.
- The ∂_{t0} bound (3.958) is uniform in t1. It is looser than the A46 edge-only value of 2.524 because the edge sum Σ_{q1} lets harmonics cancel.

### 4. T_ex spectrum on the π/8 grid of Δ = {0 ≤ t1 ≤ t0, t0 + t1 ≤ π} (25 points; exact T_ex from the shared Yt; full eigvalsh, all 145 blocks) [rigorous* (float) pointwise; U(1)-false]
- **λ_min(T_ex) > 0 at all 25 points**: the minimum is **+2.076e-5** at (0, 0) and the maximum +2.71e-5 at (π/2, π/2). So T_ex ≻ 0 on the grid, which is consistent with the A46 numeric lead that T ≻ 0 makes |T|^7 = T^7 and G'_smooth real-analytic.
- **The Perron gap is open everywhere on the grid.** λ_0 is the top eigenvalue of block (0,0); λ_1 is the largest |λ| over everything else.
  - Minimum gap λ_0 − |λ_1| = **0.3551** at (3π/4, π/4).
  - Maximum ratio |λ_1|/λ_0 = **0.8526** at the apex (π/2, π/2).
  - Edge row (t1 = 0): ratio 0.628 to 0.757, matching A45/A46 (0.7573 at t0 = 0, 0.6277 at t0 = π).
  - The interior is tighter: ratio 0.77 to 0.85, increasing toward the apex.
- **Uniform gap on all of Δ** (from these node values together with the §3 bound sup‖∂_u T‖ ≤ 3.958·(|u0| + |u1|) and Weyl): at grid spacing h = π/8 the Weyl radius is far larger than the gap, so a uniform 2D gap certificate needs either a finer mesh or the A46-style midpoint/per-block Δ^b construction. This is **not done**; it is the next step.

| Item | Status | Tag |
|---|---|---|
| Support of T_ex harmonics = {max(\|q0\|,\|q1\|) ≤ 6, q0 ≡ q1 mod 2} (85); all others identically 0 | proved (construction) | U(1)-false |
| 16 reps A_{q0,q1} built exactly via exponent tagging (one twist-free chain product per block) | numeric (float), exact up to round-off | U(1)-false |
| 85 rebuilt by D4 = ⟨W_R, W_X⟩: stabiliser agreement 0.0, −I vs † 1.4e-17 | rigorous* (float) | U(1)-false |
| T_rebuilt vs 10 texb22 builds (6 interior + p6 + 3 edge): ≤ 2.18e-15 Frobenius per block | rigorous* (float) | U(1)-false |
| Σ_{q1} A_{q0,q1} vs A46 1D fit: ≤ 2.3e-12 (A46 fit noise) | numeric | U(1)-false |
| Global sup bounds ‖T‖ ≤ 5.382, ‖∂_i T‖ ≤ 3.958, ‖∂_i² T‖ ≤ 5.448, ‖∂0∂1 T‖ ≤ 4.827 (op); 7.41 / 5.39 / 7.43 / 6.38 (F/√(1·∞)) | proved + rigorous* (float) constants | U(1)-false |
| λ_min(T_ex) ≥ +2.08e-5 and Perron gap ≥ 0.355 (ratio ≤ 0.853) at the 25 π/8 grid points of Δ | rigorous* (float) pointwise | U(1)-false |
| Uniform Perron gap / T_ex ≻ 0 on all of Δ | open (needs mesh + per-block Weyl) | — |
| p2 = (π/2, π/4) ψ-sweep | not run (deferred to A62) | — |

### 5. Next (Addendum 62)
- p2 = (π/2, π/4) ψ-sweep (dual warm-started a60_admm.py, ψ ∈ {π/2, 3π/8, π/4, π/8, 0}; p2 also covers p9 and p11 by symmetry).
- Uniform 2D Perron gap and T ≻ 0 on Δ: per-block Weyl radii from the 16 rep norms on a π/16–π/32 mesh. Evaluating T from A2d.bin is now pure index maps, and the direct Yt route costs about 8 min for 25 points × 145 blocks.
- Use the exact A_{q0,q1} for the A45 §4(b) Taylor model in ΔT on 2D cells.

Resources: strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2); peak RSS 818 MiB; MemAvailable 11.2–11.9 GiB throughout.

Committed: a61_harm.py, a61_verify.py, a61_bounds.py, chain61.sh, a61_harm.json, a61_verify_pts.json, a61_verify_edge.json, a61_bounds.json.


## Addendum 62 (2026-12-11): global 2D T_ex lower bound and global 2D Perron gap on 100% of Δ (hence ℝ²); p2 = (π/2, π/4) at ψ = 3π/8 [U(1)-false]

### 1. Method (proved lemmas + rigorous* (float) evaluations)
- **Per-block harmonic bounds** (a62_blocks.py → a62_blocks.json). For each of the 145 blocks b, the exact image list of all 85 harmonics A_{q,b} comes from the A61 reps and the A56 D4 block maps (‖A_{gq}[b]‖ = ‖A_q[src_g(b)]‖, since signed permutations are orthogonal). Bounds use ν = min(‖·‖_F, √(‖·‖_1‖·‖_∞)):
  - N_b = Σ_{q≠0} ν(A_{q,b})
  - S_ii^b = Σ q_i² ν(A_{q,b})
  - λ_min(T_b) ≥ λ_min(A_{00,b}) − N_b (analytic) and ‖T_b‖ ≤ ‖A_{00,b}‖ + N_b.
  - [proved given norms; rigorous* (float); U(1)-false]
- **Lemma B (bilinear interpolation, proved).** Let F be matrix-valued and C² on a square cell of side h, and let I F be the bilinear interpolant of its 4 corner values. Then ‖F − I F‖ ≤ (h²/8)(sup‖∂0²F‖ + sup‖∂1²F‖) =: E_b. Proof: the Peano kernel is ≥ 0 and I_x is contractive. I F(t) is a convex combination of the corner matrices. So:
  - λ_min(T_b(t)) ≥ min_corners λ_min − E_b (concavity of λ_min);
  - λ_max(T_b(t)) ≤ max_corners λ_max + E_b (convexity);
  - (λ_0+λ_1)(T_b0(t)) ≤ max_corners (λ_0+λ_1) + 2E_b0 (Ky Fan convexity).
  - Here sup‖∂_i²T_b‖ ≤ min(S_ii^b, 5.448), the second being the A61 global op bound.
- **λ_0 lower bound (Courant–Fischer, proved).** λ_0(T_b0(t)) ≥ r_j(t) = v_j†T_b0(t)v_j for each corner Perron vector v_j. r_j is a scalar trig polynomial with exact coefficients c_j(q) = v_j†A_q v_j. It is minimised on a 9×9 sub-grid of each cell plus scalar Lemma B, with ‖r_j''‖ ≤ 2Σ q_i²|c_j(q)|. Self-check: r_j(t_j) = λ_0(t_j) to 1.6e-14.
- **Vertex pass** (a62_vertices.py, mesh h = π/22, 132 cells covering Δ, 166 vertices). T_b(v) is assembled exactly from all 85 harmonics as S + S†, with S = A_00/2 + Σ_{half-plane} A_q e^{iq·v}.
  - Every mesh block: LAPACK zpotrf of T_b + 1e-4·I. All 13,446 vertex tests succeeded, with 0 eigvalsh fallbacks, so λ_min(T_b(v)) > −1e-4 at every vertex.
  - Perron block (0,0): top-2 eigenpairs (evr).
  - 24 competitor blocks (charges |k_i| ≤ 3, sup bound ≥ 0.9): λ_max(T_b(v)) < λ_0(v) − G, certified by zpotrf of (λ_0 − G)I − T_b with G bisected in steps of 0.075.
  - 29,382 Cholesky factorisations in total.

### 2. Global 2D T_ex lower-bound theorem [rigorous* (float); U(1)-false]
- **λ_min(T_ex(t0, t1)) ≥ −0.02788 on 100% of Δ, all 145 blocks** (threshold −0.03 from A47–A48: PASS). So the A47–A48 hypothesis holds on 100% of ℝ² by the D4 × ℤ2 symmetry used since A61.
- 64 blocks pass analytically with no mesh points; the worst analytic value is −0.02534.
- 81 blocks were checked on the mesh, and 132/132 cells pass. The worst is block (0,0) at cell [0, h]², where the bound −0.02788 = −1e-4 − E_b0 (E_b0 = 0.02778) is entirely interpolation slack: the vertex values themselves are all > −1e-4, and A61 found λ_min ≈ +2e-5 on the grid.

### 3. Global 2D Perron-gap theorem [rigorous* (float); U(1)-false]
- **λ_0(t) − max_{j≥1}|λ_j(t)| ≥ g* = 0.1009 on 100% of Δ** (all 145 blocks; 132/132 cells positive). Hence the gap holds on ℝ² by symmetry.
- Worst cell: [16h, 17h] × [5h, 6h] ≈ t ∈ [2.285, 2.427] × [0.714, 0.857], near the A61 grid minimum at (3π/4, π/4). In that cell, λ_0 ≥ 1.968, the competitor bound is 1.867, and the in-block λ_1 ≤ 0.931.
- In every cell the binding term is a competitor block ((±1,±1), (±2,0), ...), never the Perron block's own λ_1. Blocks off the mesh are bounded by sup ≤ 0.821. Vertex λ_0 ranges over [1.425, 3.396].
- **Uniform 2D analyticity strip:** ‖T(t+is) − T(t)‖ ≤ Σ_q ‖A_q‖_op (e^{(|q0|+|q1|)R} − 1) < g*/2 for |s_i| < **R* = 6.32e-3**, uniformly in t ∈ ℝ². By Kato, the Perron eigenvalue and projector P_0(t0, t1), and hence G'_smooth(t0, t1, ψ), extend holomorphically to that strip. R* is conservative because it uses the triangle bound with per-rep op maxima. [rigorous* (float); U(1)-false]

### 4. p2 = (π/2, π/4) ψ-sweep (fixed ρ = 3e-4, dual warm start from A58 p2; c = 0.715) [rigorous* (float); U(1)-false]
| ψ | iters | primal LB λ_min(G'+L) | dual UB | ‖P_V L‖_F (independent old-route recheck) | status |
|---|---|---|---|---|---|
| π/2 (A58) | 22 | +1.380e-6 | +1.104e-5 | 5.3e-19 | certified (A58) |
| 3π/8 | 7 | **+2.271e-6** (low5 2.27–2.44e-6, eig err ≤ 4.0e-15) | +4.067e-5 | 1.09e-18 | **certified** |
| π/4 | 15 (120 s budget) | −5.77e-7 (climbing from −1.80e-6 at it 11) | +3.78e-5 | 1.05e-18 | open (dual UB > 0) |
| π/8, 0 | — | — | — | — | not run (time) |
- The p2 fiber (32 cells) was not attempted: a60_fiber.py needs nodes covering [0, π/2], and the π/4 node is still open. By the proved t0 ↔ t1 symmetry, p11 = (π/4, π/2) inherits the ψ = 3π/8 certificate.

| Item | Status | Tag |
|---|---|---|
| Per-block harmonic bounds N_b, S_i^b, S_ii^b (145 blocks) | proved + rigorous* (float) constants | U(1)-false |
| Lemma B (matrix bilinear interpolation) + λ_min concave / λ_max, Ky Fan convex | proved | U(1)-true |
| λ_min(T_ex) ≥ −0.02788 on 100% of Δ (≥ −0.03 PASS) | rigorous* (float) | U(1)-false |
| Perron gap ≥ 0.1009 on 100% of Δ; strip R* = 6.32e-3 | rigorous* (float) | U(1)-false |
| p2 ψ = 3π/8: +2.271e-6 | rigorous* (float) | U(1)-false |
| p2 ψ = π/4: −5.77e-7 | numeric (open) | U(1)-false |

### 5. Next (Addendum 63)
- p2 ψ = π/4 (warm start from p2_2, longer budget), then π/8 and 0; then the 32-cell fiber. p1 needed 25–38 iterations at its lower nodes.
- Tighten T_ex to a positive lower bound with a finer mesh on block (0,0) only (E ∝ h²), plus per-block op norms.
- Tighten R* with per-block op norms and the Perron-block-only perturbation.

Resources: strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2). Vertex pass 924 s, peak RSS 802 MiB; ADMM peak RSS 758 MiB; MemAvailable 10.4–11.9 GiB throughout.

Committed: a62_common.py, a62_blocks.py, a62_vertices.py, a62_cells.py, chain62.sh, chain62b.sh, chain62c.sh, a62_blocks.json, a62_vertices.json, a62_tex2d.json, a62_perron2d.json, a62_admm_p2_3.json, a62_recheck_p2_3.json, a62_admm_p2_2.json, a62_recheck_p2_2.json.

## Addendum 63 (2026-12-11, 19:12–19:45 PT): tightened 2D analyticity strips (b00 Perron projector vs global); p2 = (π/2, π/4) ψ-fiber [U(1)-false unless noted]

Scripts: a18/a63_strip.py → a18/a63_strip.json; a18/chain63.sh (a60_admm.py, a59_recheck.py, a60_fiber.py unchanged). Scratch (NOT committed): /tmp/ym35/a63/p2_{2,1,0} (L.bin, Zs.bin), /tmp/ym35/a63/fib_p2.

### 1. Which spectral gap governs G'_smooth [proved, U(1)-false]
- **Theorem (strip of G'_poly).** As used in A45 (1b) and A49 (b)/(d), Z(t) := (c+1) P_0(T(t)) − T(t)^7 / λ_0(t)^7 and G'_poly = 𝓛_C(Z). Here P_0 and λ_0 are the simple top eigenpair **of block (0,0) only** (b00, size 1468), and T^7 is a polynomial (entire). Since every harmonic A_q is block-diagonal across the 145 charge blocks, the complexified T(t + is) stays block-diagonal, and Z is computed blockwise. So G'_poly is holomorphic on every complex neighbourhood where λ_0 stays isolated **inside b00**. Kato/Riesz: a circle of radius ρ about λ_0(t), with T_b00(t) Hermitian, gives this when 2 D_00 < g00(t), where g00 = λ_0 − λ_1 of b00. **No other block's gap enters G'_poly.**
- **The competitor blocks enter only through the global Perron property** (λ_0 is the spectral radius of all of T_ex). The condition is D_00 + D_b < dist(λ_0(t), spec T_b(t)) for every b ≠ b00. It is needed for the "Perron" reading of M and for the A62 Perron-gap theorem, not for the holomorphy of the formula Z.
- **Caveat on G'_smooth itself (proved).** G'_smooth uses |T|^7, not T^7. They agree wherever T_ex ⪰ 0, and the difference is 𝓛((|T|^7 − T^7)/λ_0^7), which is supported on negative eigenvalues. A62 gives λ_min(T_ex) ≥ −0.02788 on ℝ², so ‖(|T|^7 − T^7)/λ_0^7‖ ≤ 2 (0.02788)^7 / 1.425^7 ≤ 2.2e-12 (rigorous* (float)). G'_smooth is real-analytic exactly where no eigenvalue of any block crosses 0. Otherwise it is C^6, and it equals G'_poly up to this ≤ 2.2e-12·‖𝓛‖ term (A47/A48 transfer). So the strip below is the strip of **G'_poly** (and of P_0, λ_0), and G'_smooth inherits it modulo that term.

### 2. Tightened strips (a63_strip.py, rigorous* (float), U(1)-false)
Perturbation bound (proved from A61 (1a)): ‖T_b(t+is) − T_b(t)‖ ≤ D_b(R) = Σ_{q≠0} ‖A_{q,b}‖ (e^{k(q)R} − 1). Here k(q) = |q0| + |q1| on the ℓ∞ polydisc |s_0|, |s_1| < R, and k(q) = max(|q0|, |q1|) on the ℓ1 ball |s_0| + |s_1| < R. The bound uses |e^{−q·s} − 1| ≤ e^{|q·s|} − 1. For b00 the 84 non-constant harmonics use **exact** spectral norms (LAPACK SVD of the 16 reps; 30–45% below the A62 ν = min(Frobenius, √(ℓ1 ℓ∞)) values). The other blocks use ν. Gaps are applied **per cell** on the certified A62 h = π/22 mesh (l0lb, l1ub_b0, cmp_ub), and R_* = min over the 132 cells.
- **b00 gap on Δ (correction).** The uniform b00-internal gap is min_cells(l0lb − l1ub_b0) = **0.6617** (worst cell (18, 0), on the t1 = 0 edge near t0 ≈ 2.6, where A50 already showed g/2 falling to 0.40). It is **not 1.037**: 1.037 is the b00 gap at the cell where the cross-block gap 0.1009 is worst. Still 6.6× the cross-block gap.
- b00 per-harmonic spectral norms: ‖A_{(±1,±1)}‖ = 0.65535, ‖A_{(±2,±2)}‖ = 0.11041, ‖A_{(±2,0)}‖ = ‖A_{(0,±2)}‖ = 0.06707, ‖A_{(±3,±3)}‖ = 8.23e-3, ‖A_{(3,1)}‖-orbit = 4.86e-3, q = 4: ≤ 2.6e-4, q = 5: ≤ 2.6e-6, q = 6: ≤ 5.3e-9. Σ_{q≠0} ‖A_{q,b00}‖ = 3.406 − ‖A_00‖ (‖A_{00,b00}‖ = 1.97578).

| strip | ℓ∞ polydisc (|Im t_i| < R) | ℓ1 ball (|Im t_0| + |Im t_1| < R) |
|---|---|---|
| **R_*^{(0,0)}** (P_0, λ_0, G'_poly; exact b00 op norms) | **0.03966** | **0.07346** |
| R_*^{(0,0)} with ν norms (A62-type) | 0.02954 | 0.05376 |
| **R_*^{glob}** (global Perron projector; per-block norms, competitors + others) | **0.006266** | **0.011464** |
| A62 R_* (global harmonic norms) | 0.006322 (stated) | — |
| 1D edge (s_1 = 0), b00 only, uniform gap | 0.07909 | |

- Per-cell and uniform-gap values coincide because D_b(R) does not depend on t and the worst cell sets the minimum. **R_*^{(0,0)} ≈ 6.3× (ℓ∞) the A62 strip.** R_*^{glob} does not improve: it is pinned by the cross-block gap 0.1009 (at R = 0.00627 the competitor term max_cmp D_b = 0.0509 alone uses half of it). The A62 value 6.32e-3 used g*/2 with global harmonic norms; the per-block two-sided criterion D_00 + D_b < g lands at essentially the same place. Since G'_poly needs only b00, **the analyticity radius for the Cauchy/Taylor machinery on G' is R_*^{(0,0)} = 0.0397 (ℓ∞) / 0.0735 (ℓ1)**.
- Telemetry: 71 s wall, peak RSS 167 MiB, MemAvailable 11.8–11.9 GiB.

### 3. p2 = (π/2, π/4): ψ-nodes (rigorous* (float), U(1)-false, c = 0.715, cut G')
Fixed ρ = 3e-4 ADMM (a60_admm.py), chained L + Zs dual warm start, CHK = 4. Every witness was rechecked independently with a59_recheck.py: the old A57 P_V route plus a fresh LAPACK eigvalsh, with float allowance ≤ 4.0e-15.

| ψ | node | iters | primal LB λ_min(G'+L) | dual UB | ‖P_V L‖_F (old route) | next eigenvalues |
|---|---|---|---|---|---|---|
| 0 | A63 p2_0 (warm p2_1) | 47 | **+1.2320e-6** | 2.915e-5 | 9.7e-19 | 1.266e-6, 1.270e-6 |
| π/16 | A63 p2_m1 (midpoint, warm p2_1) | ≥16 (the ADMM process then stopped on the 1 GiB ulimit-v with a MemoryError in PVo after the last checkpoint wrote L.bin; no res.json. The witness rests entirely on the independent recheck) | **+8.918e-7** | — | 1.03e-18 | 9.97e-7, 1.003e-6 |
| π/8 | A63 p2_1 (warm p2_2) | 38 | **+1.4458e-6** | 3.134e-5 | 1.00e-18 | 1.497e-6, 1.505e-6 |
| π/4 | A63 p2_2 (warm A62 p2_2) | 16 | **+2.1750e-6** | 3.412e-5 | 1.05e-18 | 2.281e-6, 2.289e-6 |
| 3π/8 | A62 p2_3 | — | +2.271e-6 | — | (A62) | — |
| π/2 | A58 p2 | — | +1.3799e-6 | 1.104e-5 | (A58) | — |

ψ = 0 at p2 is also the gauge partner of **p9 = (π/2, −π/4) at ψ = π/2**, so p9 is certified there.

### 4. Complete ψ-fiber theorem at p2 (and p11) [rigorous* (float), U(1)-false]
- a60_fiber.py, R = 8 (h = π/64, 33 grid points, full eigvalsh), piecewise-linear L(ψ) in V⊥. The exact bound is sup‖∂_ψ² G'(p2, ψ)‖ ≤ Σ_m m²‖[C_m C_{4+m}]‖ = **1.1438e-3** (m = 1: 4.255e-4, m = 2: 1.218e-4, m = 3: 2.18e-5, m = 4: 2.20e-6). Chord penalty h²/8 · sup = 3.445e-7.
- The 5-node run (0, π/8, π/4, 3π/8, π/2) gave 28/32. Cells 2–5 (ψ ∈ [π/32, 3π/32]) FAILED, with fiber LB −2.15e-7, because the linear interpolation between ψ = 0 and π/8 dips there. One midpoint node at ψ = π/16 fixed this.
- **6-node run: 32/32 cells PASS. Over the whole ψ-fiber, min_{ψ ∈ [0, π/2]} λ_min(G'(p2, ψ) + L(ψ)) ≥ +3.742e-7.** The minimum grid value is 7.19e-7 and the worst cells are 2–3 at 5.42e-7 before the chord penalty. **So 100% of ψ ∈ [0, π/2] at p2 = (π/2, π/4) is certified.**
- By the proved t_0 ↔ t_1 symmetry W_X (A56), **100% of the ψ-fiber at p11 = (π/4, π/2) is certified too.** Complete interior fibers now: p1 (A60), p2 and p11 (A63).

### 5. Resources
Strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2), 19:14–19:41 PT. ADMM: 186 / 405 / 469 / ~210 s wall, peak RSS 829 MiB. Rechecks: peak 415 MiB. Fibers: 62 s CPU, 359 MiB. MemAvailable 11.5–11.95 GiB throughout. Scratch is in /tmp/ym35/a63 only.

### Next
Use the R_*^{(0,0)} = 0.0397 (ℓ∞) strip for the 2D Cauchy-FFT sup bound of ∂²G' on interior simplices: (t_0, t_1)-cells of Δ with node fibers at p1, p2, p11, p9, p10. Then fill in the ψ-fibers at p4/p9/p10 and the remaining interior nodes.


## Addendum 64 (2026-12-11, 19:46–20:20 PT): apex p4 = (π/2, π/2) ψ-nodes by full-rank ADMM (3 of 5 certified: π/4, 3π/8, π/2, fiber NOT closed); global 2D transfer error η_2D ≤ 1.77e-9 on 100% of Δ; interior mesh estimate (Hessian stand-in, NOT certified); polarized 2D Cauchy-FFT NOT run [U(1)-false unless noted]

Scripts (a18): chain64.sh, chain64b.sh, chain64c.sh (a60_admm.py, a59_recheck.py unchanged), a64_eta2d.py → a64_eta2d.json, a64_apex.json (node table). Scratch (NOT committed): /tmp/ym35/a64/p4_k, p4b_k, p4c_4 (L.bin, Zs.bin, recheck.json).

### 1. Apex ψ-nodes (c = 0.715, cut G', K-real build25 at p4 = /tmp/ym35/a55/kp4) [rigorous* (float) pointwise, U(1)-false]
- No saved A55 L.bin exists for p4. A55's apex values came from the A18–A22 constant windows loaded block-diagonally (not stored as K-real L.bin), so every p4 witness was built from scratch. Each started from the p2 witness at the same ψ (L + Zs; P_V does not depend on the point, so L stays in V⊥) and ran fixed ρ = 3e-4 ADMM with CHK = 4.
- Every witness was rechecked independently with a59_recheck.py: the old A57 P_V route plus a fresh LAPACK eigvalsh, with float allowance ≤ 3.94e-15.

| ψ | pass 1 (warm p2, ~25–30 it, 200 s) | pass 2 (own warm, ≤ 150 s) | pass 3 | ‖P_V L‖_F (old route) | status |
|---|---|---|---|---|---|
| 0 | not run (time budget) | — | — | — | open |
| π/8 | −2.905e-6 | not run | — | 9.7e-19 | open |
| π/4 | −2.307e-6 | **+5.776e-7** (15 it, UB 2.99e-5) | — | 9.6e-19 | **certified** |
| 3π/8 | −2.630e-6 | **+7.106e-7** (15 it, UB 3.34e-5) | — | 1.00e-18 | **certified** |
| π/2 | −4.353e-6 | −7.965e-8 (16 it) | **+1.1893e-6** (7 it, warm p4b_4, UB 3.46e-5) | 9.8e-19 | **certified** |

- Pass-2 climb rate was about +2.9e-6 per 15 iterations. The two remaining nodes (π/8 and 0, both negative or unrun) plus probable midpoints are each about 3–6 more minutes of ADMM.
- **The apex fiber is NOT closed this round. a60_fiber.py was not run, so there is no 32-cell result.** The sup‖∂²_ψ G'(p4, ψ)‖ entering the chord is the A55 Fourier triangle bound ≤ 1.24e-3 (rigorous* (float)). With h = π/64 that gives a chord penalty of (π/64)²/8 · 1.24e-3 = 3.73e-7. The a60_fiber per-m [C_m C_{4+m}] bound (≤ the A55 value) was not evaluated at p4. The penalty already exceeds the π/4 node margin (5.78e-7) by less than 2×, so the fiber will need node margins around 1e-6 or a midpoint between each pair of nodes.

### 2. Global 2D transfer error η_2D (a64_eta2d.py) [rigorous* (float), U(1)-false; the abstract lemma is A47/A48, proved]
- A47 sec. 2 lemma gives ‖G'_smooth − G'_poly‖_op ≤ ‖W‖² · 2ε^7 · √N_neg / λ_{0,lo}^7. Inputs:
  - ε = 0.027876, the A62 2D lower bound λ_min(T_ex) ≥ −0.02788 on all of ℝ².
  - λ_{0,lo} = 1.42504, the A63 minimum certified cell lower bound of the b00 Perron eigenvalue over the 132 A62 cells of Δ.
  - ‖W‖² = 4.1114 (A46 wnorm46.json) and √N_neg ≤ 14² (A48).
- **η_2D ≤ 1.766e-9 for all t ∈ Δ (hence ℝ²) and all ψ**, and the transfer cost is 2η_2D ≤ 3.53e-9. That is ≤ 1.2% of the smallest certified fiber margin (+3.12e-7 at p1). Caveat: as in A48, ‖W‖² is taken to be ψ-independent; the twist enters G_a(ψ) only through unit-modulus phases (A25/A46).

### 3. Polarized 1D Cauchy-FFT bounds on D²_t G'_poly at p1, p2, p4: NOT RUN [honest status]
- The plan is unchanged and costed. Along u ∈ {(1,0), (0,1), (1,1), (1,−1)}, f(z) = 𝓛_C(Z(t_* + z u)) is holomorphic on |z| < R_u, with R_u ≥ R_*^{(0,0)} = 0.0397 for the axis directions (ℓ∞) and ≥ 0.0735/2 for the diagonals (ℓ1 ball: |Im z|·2 < 0.0735). Then ∂_0∂_1 = (∂²_{(1,1)} − ∂²_{(1,−1)})/4 by polarization, with the A49 alias + tail theorem on each line.
- Cost: one A49 pb49 + pc49 pass is about 5–6 min per (point, direction) at N = 32 (17 complex points × 145 blocks). 3 points × 4 directions is about 70 min serial. That does not fit a round that also runs the serial ADMM chain, so **no certified interior Hessian exists yet.**
- One extra caveat for the interior: the small R_u (0.04 vs 0.16–0.28 on the edge) forces the Cauchy disc radius r < 0.04. The resulting sup bound covers only |Δt| ≲ 0.03 per disc, so the certified sup over a cell of side h_t needs about (h_t/0.06)² discs.

### 4. Interior 2D mesh estimate (bilinear cell lemma A62 Lemma B, trilinear in (t_0, t_1) at each ψ grid point) [numeric stand-in; conjectural until §3 runs]
- Stand-in for sup‖∂²_{t_i} G'‖: the exact edge values ‖∂²_{t_0} G'_poly(t_m, 0)‖_op from pc49 (A49–A52) are 5.85e-4 to 6.0e-4 for t_0 ≤ 1.77 and rise to 1.44e-3 at t_0 = 2.45. A44 FD gives ~3.3e-3 near t_0 = π.
- Spare margin after the ψ-chord is about 3.7e-7, from the p2 grid minimum 7.19e-7 minus the 3.44e-7 chord. The condition is (h_t²/8)(M_00 + M_11) ≤ spare, so h_t = √(8·spare/(2M)):

| M each | spare 2e-7 | spare 3.7e-7 | spare 1e-6 |
|---|---|---|---|
| 6.0e-4 | h_t 0.0365 (≈1850 cells) | **0.0497 (≈1000 cells, ≈1060 vertices)** | 0.0816 (≈370) |
| 1.44e-3 | 0.0236 (≈4450) | 0.0320 (≈2400) | 0.0527 (≈890) |
| 3.3e-3 | 0.0156 (≈10200) | 0.0212 (≈5500) | 0.0348 (≈2040) |

(Area of Δ* = π²/4.) Each vertex needs a full ψ-fiber (5–7 ADMM nodes; about 0.5–4 min each with neighbour warm starts). So closing 100% of Δ × [0, π/2] with the present constant-c ADMM route is about 10³ vertices × ~6 nodes, i.e. on the order of 50–400 serial hours (estimate). Improving node margins to ~1e-6 roughly divides the vertex count by 2.7.
- Certified 2D neighbourhood radii around p1/p2/p4: **not computed**. This needs a certified sup‖∇_t G'‖ (first-order chord with a t-constant L), which is part of §3.

| Item | Status | Tag |
|---|---|---|
| p4 ψ = π/4: λ_min(G'+L) ≥ +5.776e-7, ‖P_V L‖_F = 9.6e-19 | rigorous* (float) | U(1)-false |
| p4 ψ = 3π/8: λ_min ≥ +7.106e-7, ‖P_V L‖_F = 1.0e-18 | rigorous* (float) | U(1)-false |
| p4 ψ = π/2: λ_min ≥ +1.189e-6, ‖P_V L‖_F = 9.8e-19 | rigorous* (float) | U(1)-false |
| p4 ψ = 0, π/8; apex 32-cell fiber | open (not certified) | U(1)-false |
| η_2D = sup_{Δ×ψ} ‖G'_smooth − G'_poly‖ ≤ 1.766e-9 | rigorous* (float) (lemma proved) | U(1)-false |
| Polarized 2D Cauchy-FFT Hessians at p1/p2/p4 | not run | — |
| Interior h_t ≈ 0.03–0.05, ~1000–2400 cells | numeric stand-in / conjectural | U(1)-false |

### 5. Resources
Strictly serial (run18.sh: ulimit -v 1 GiB, 1 thread, nice 19, python -P, venv2), 19:46–20:14 PT. ADMM peak RSS 764–815 MiB; rechecks ~390 MiB; MemAvailable 11.4–11.9 GiB throughout. a64_eta2d.py is pure arithmetic on committed JSON (<1 s).

### Next
1. Apex: run the π/8 and 0 nodes (warm from p4b_2 / p4_1), polish all nodes to ≥ 1e-6, then run a60_fiber.py R = 8 (expect midpoints).
2. Run the polarized Cauchy-FFT (§3) at p1 first (largest margin) in a dedicated round.

## Addendum 65 (2026-12-11, A65): apex p4 = (π/2, π/2) complete ψ-fiber (32/32); trig-polynomial L(ψ) no-go; Cauchy-FFT not run [U(1)-false]

### 1. Apex p4 = (π/2, π/2): complete ψ ∈ [0, π/2] fiber at c = 0.715 (rigorous* (float), U(1)-false)
New fixed-ρ (3e-4) full-rank ADMM nodes (a60_admm.py, each warm from the best certified witness L + dual Zs so far). Every node was independently rechecked with the old A57 P_V route and a full LAPACK eigvalsh of G'(p4, ψ) + L (a59_recheck.py):

| ψ | witness | λ_min(G' + L) | ‖P_V L‖_F (old route) | warm start |
|---|---|---|---|---|
| 0 | a65 q0_2 | +1.3347e-6 | 9.24e-19 | A65 ψ = π/8 witness (pass 1 +5.78e-7, pass 2 +1.335e-6) |
| π/16 | a65 qm1 | +1.4728e-6 | 9.23e-19 | average of the ψ = 0 and π/8 witnesses (L and Zs) |
| π/8 | a65 q1_2 | +1.5125e-6 | 9.45e-19 | A64 p4_1 (−2.905e-6) → pass 1 +1.188e-6 → pass 2 +1.513e-6 |
| π/4 | a65 q2_1 | +1.4972e-6 | 9.79e-19 | A64 p4b_2 (+5.776e-7) polished |
| 3π/8 | A64 p4b_3 | +7.106e-7 | 1.00e-18 | (A64, unchanged; polishing stopped for time) |
| π/2 | A64 p4c_4 | +1.189e-6 | 9.80e-19 | (A64) |

- a60_fiber.py computes sup_ψ ‖∂_ψ² G'(p4, ψ)‖_op ≤ Σ m² ‖[C_m C_{4+m}]‖ = **8.440e-4** directly (per m: 2.068e-4, 7.159e-5, 3.130e-5, 4.32e-6). This replaces A55's figure. Chord penalty on h = π/64 is 2.542e-7.
- 5-node fiber {0, π/8, π/4, 3π/8, π/2}: **25/32**. Cells 0–6 fail because the p.l. interpolant between ψ = 0 and π/8 dips to −1.69e-6 at ψ = π/16.
- **6-node fiber (+ π/16): 32/32 cells PASS, min_{ψ ∈ [0, π/2]} λ_min(G'(p4, ψ) + L(ψ)) ≥ +9.43e-8** (rigorous* (float), U(1)-false). The smallest grid value is +3.486e-7 at ψ = 21π/64 (the 3π/8 node at +7.1e-7 is the weak spot). The minimum grid value on [0, π/8] is +5.93e-7.
- Status: the ψ-fibers at all three interior anchors p1 (A60), p2/p11 (A63) and p4 (A65) are now complete. The p4 margin is the thinnest (9.4e-8). Re-polishing 3π/8, or adding 5π/16 and 7π/16 nodes, would lift it to about 3e-7.

### 2. Trig-polynomial L(ψ) interpolation of the certified witnesses: negative (rigorous* (float) numbers; U(1)-false)
Idea: put L_trig(ψ) = Σ_j a_j(ψ) L_j with a_j in a trig space and a_j(ψ_i) = δ_ij. This is **proved** to keep the node certificates and to stay in V^⊥ (‖P_V L_trig(ψ)‖_F ≤ Σ|a_j| · max‖P_V L_j‖ ≤ 1.99 × 1.0e-18). G' + L_trig is again in span(coefs), so the chord lemma applies with sup‖S''‖ ≤ Σ m²‖[S_m S_{4+m}]‖. We used a65_trig.py, R = 8 (33 eigvalsh grid points):

| point | variant | sup‖S''‖ bound | p.l. sup‖G''‖ | min grid λ_min | cells PASS |
|---|---|---|---|---|---|
| p4 | trig2 {1, cos2ψ, sin2ψ, cos4ψ, sin4ψ}, 5 nodes | 1.564e-3 | 8.44e-4 | −1.96e-6 | 11/32 |
| p4 | minD2 (9-dim, weighted min-norm Σ m⁴c², 6 nodes) | 1.232e-3 | 8.44e-4 | −2.40e-6 | 13/32 |
| p2 | trig2, 5 nodes | 1.614e-3 | 1.144e-3 | −1.73e-7 | 26/32 |
| p1 | trig2, 5 nodes | 2.138e-3 | 1.648e-3 | −1.22e-6 | 25/32 |

Verdict (numeric/rigorous* (float), U(1)-false): **no margin amplification.** The witnesses L_j are separate ADMM solutions and do not depend smoothly on ψ. Trig interpolation multiplies them by Lagrange weights with Σ|a_j| up to 1.99, which overshoots between nodes, and it raises the curvature bound by 1.3–1.9×. Piecewise-linear L (S'' = G'' exactly within a cell) remains strictly better. A smooth-in-ψ witness would have to be solved jointly: one SDP over trig-coefficient matrices L_k ∈ V^⊥ with λ_min(G'(ψ_i) + L(ψ_i)) maximised on a fine ψ grid. This stays open (conjectural benefit).

### 3. Polarized 1D Cauchy-FFT at p1: not run (time budget; the serial queue was used by §1–2).

| Item | Status | Tag |
|---|---|---|
| p4 nodes ψ = 0, π/16, π/8, π/4 at +1.33e-6 to +1.51e-6, ‖P_V L‖_F ≤ 9.8e-19 | rigorous* (float) | U(1)-false |
| sup_ψ‖∂_ψ² G'(p4, ψ)‖ ≤ 8.440e-4 | rigorous* (float) | U(1)-false |
| Complete apex fiber p4: 32/32 cells, λ_min ≥ +9.43e-8 on ψ ∈ [0, π/2] | rigorous* (float) | U(1)-false |
| Node-interpolating trig L(ψ) stays in V^⊥ and keeps node values | proved | U(1)-true (pure linear algebra; P_V ψ-independent) |
| Trig L(ψ) amplification at p1/p2/p4 | negative (numeric/rigorous* (float)) | U(1)-false |
| Polarized Cauchy-FFT 2D Hessian at p1 | not run | — |

### 4. Resources
Strictly serial runs under run18.sh (1 GiB ulimit -v, 1 thread, nice 19, python -P, venv2), 20:16–20:42 PT. ADMM peak RSS 724–818 MiB, rechecks 415–489 MiB, fiber and trig runs about 360 MiB. MemAvailable stayed at 11.6–11.9 GiB. Process note: chain65.sh lost its ψ = 0 warm-start copy in an edit, so its ψ = 0 passes exited at once without computing anything. The 3π/8 polish was stopped for time. chain65c.sh and chain65d.sh did the actual ψ = 0, π/16 and fiber runs.

### Next
1. Re-polish p4 at 3π/8 (or add 5π/16 and 7π/16) to lift the apex margin from 9.4e-8 to about 3e-7.
2. Polarized Cauchy-FFT u = (1, 0) at p1 (bilinear cell lemma needs only ∂_0² and ∂_1²; these are equal at p1 by t_0 ↔ t_1).
3. Joint ψ-smooth witness SDP (see §2) as the route to fewer ψ-nodes per 2D vertex.


## ADDENDUM 66 (11 Dec, 20:45–21:25 PT): first interior Cauchy-FFT at p1 = (π/4, π/4) along u = (1, 0); first certified neighbourhoods of p1; apex p4 run not completed

Script a66_cauchy1d.py (A49 Complex-Linear Cauchy-FFT Tail & Aliasing Theorem, interior version). It builds T(t* + z e0) from the 85 A61 2D harmonics (A56 D4 images), forms Z = (1+c)P_0 − Σ_b T_b^7/λ0^7 (c = 0.715), takes the Cauchy-DFT on |z| = r (N = 24, conjugate symmetry), and applies the exact maps L_ψ for n = 1..4. L_ψ(Y) is a degree-4 trig polynomial in ψ: 9 samples give the exact harmonics (off-grid check at ψ = 0.4321 matches to ≤ 2.5e-21 abs). sup_ψ‖L_ψ(Y)‖ ≤ ‖C_0‖ + Σ_m ‖[C_m C_{4+m}]‖ (A60). Terms n ≥ 5 use ‖W‖²‖Ẑ_n‖_F, plus aliasing and tail with M_R = ‖W‖² M_Z (A49 §1(d), 1D e0 version). The ‖W‖² = 4.1114 ψ-uniformity caveat of A48/A64 applies. By t_0 ↔ t_1 (A56 W_X, p1 on the diagonal), every ∂_0 bound is also a ∂_1 bound on the e1-line through p1.

### 1. p1 = (π/4, π/4), u = (1, 0) (rigorous* (float), U(1)-false); a66_cauchy_p1.json
- b00 at p1: λ0 = 2.97862, λ1 = 1.35096, internal gap 1.6277. **R_loc(p1, e0) = 0.2821** (2 D00 < g, 1D |q0| radius; 7.1× the global A63 ℓ∞ strip 0.0397). Local 2D ℓ∞ radius 0.0910. Used R = 0.85 R_loc = 0.2398, r = 0.35 R = 0.0839, ρ^N = 1.1e-11. M_Z = 45.92, M_R = 188.8 (D00 = 0.6706 < g/2). Perron inverse iteration: residual ≤ 1.1e-13, dist to λ0 ≤ 0.033 < g/2.
- Exact sup_ψ‖L_ψ(Ẑ_n)‖: n = 1: 7.440e-5, 2: 3.741e-6, 3: 2.608e-7, 4: 9.395e-9 (K-leak ≤ 3.2e-19, anti-Hermitian term ≤ 1.5e-14).
- **Certified at p1, uniform in ψ:** ‖∂_0 G'_poly‖ ≤ 8.865e-4, ‖∂_0² G'_poly‖ ≤ 1.062e-3, ‖∂_0³‖ ≤ 2.648e-3, ‖∂_0⁴‖ ≤ 4.561e-3 (= the ∂_1 values).
- Disk sups (|z| ≤ δ on the e0-line, all ψ): ∂_0: δ = 0.01: 8.972e-4, 0.02: 9.085e-4, 0.03: 9.206e-4. ∂_0²: 1.094e-3 / 1.156e-3 / 1.278e-3. ∂_0⁴: 0.300 / 0.604 / 0.917. The ∂⁴ disk sups are dominated by the Frobenius terms n ≥ 5, which are about 4000× loose; exact L for n ≤ 8 would remove this.
- Sanity vs the A55 disk build kp1 at z = 0 (ψ = 0, π/3, π/2): ‖L_ψ(Z(p1)) − G'_disk(p1, ψ)‖_op = 1.153e-8–1.156e-8, max-abs 1.14e-8. This equals τ/n = 3.1431e-5/2744 = 1.1455e-8, the t-independent −τ/n diagonal shift of the disk build. It does not affect any t-derivative. The goal of < 1e-13 is therefore not met literally; the offset is explained (numeric).
- Peak RSS 670–700 MiB (run18 1 GiB cap), MemAvailable 10.6–11.9 GiB, wall 675 s.

### 2. First certified neighbourhoods of p1 (rigorous* (float), U(1)-false); a66_nbhd.json
Spare = fiber min 3.122e-7 (A60/A62) − 2η_2D 3.53e-9 (A64) = 3.087e-7. Inequality: λ_min(G'_smooth(t,ψ) + L_{p1}(ψ)) ≥ spare − ‖G'_poly(t) − G'_poly(p1)‖ for all ψ ∈ [0, π/2]. This is inherited A64 bookkeeping, with G'_disk(p1) = G'_smooth(p1) up to the constant τ shift, which cancels in differences.
- **Axis lines through p1** (t0 or t1 varying): δ_* = **3.48e-4** (δ·S_1(δ) < spare).
- **Full 2D ℓ∞ box:** δ_* = **2.9e-6**; **ℓ1 ball:** δ_* = **5.8e-6**. Path p1 → p1 + s1 e1 → p1 + s. The off-line leg uses a crude 2-variable Cauchy mixed bound M_R^2D/(R2 − δ)² ≈ 3.6e4 (M_R^2D = 241.1, R2 = 0.9·0.0910). This crude term dominates. With a true interior mixed-derivative bound the first-order radius would be 1.74e-4.

### 3. Δ tiling sizing with interior derivatives at p1 (numeric/conjectural: line sups at p1 stand in for box sups over Δ)
Bilinear (h²/4)M_2 with M_2 = 1.094e-3 (δ = 0.01 line sup): spare 9.43e-8 → h = 0.0186, about 7,160 cells; 3.12e-7 → h = 0.0338, about 2,160; 1e-6 → h = 0.0605, about 675. Tensor cubic (h⁴/192)M_4: with the loose disk M_4 = 0.300, about 318 / 175 / 98 cells. With the centre value M_4 = 4.56e-3, about 39 / 22 / 12 cells (stand-in only; the A65 overshoot caveat for interpolated witnesses applies). Area(Δ) = π²/4.

### 4. Not done
- The p4 = (π/2, π/2) run was not completed. The first run hit an mmap/1 GiB virtual-memory cap; the second p1 run lost its result to an underflow in the tail sum (R^n → 0, fixed). There was no time left for a p4 run, which takes about 11 min.
- Exact L for n = 5..8 (tightens the ∂⁴ disk sups) and a true 2D mixed derivative (polarized diagonal FFT or 2D Cauchy grid) to lift the 2D δ_* toward about 1.7e-4.

| Item | Status | Tag |
|---|---|---|
| R_loc(p1, e0) = 0.282; ‖∂_0^k G'_poly(p1)‖ ≤ 8.87e-4, 1.06e-3, 2.65e-3, 4.56e-3 (k = 1..4), uniform in ψ | rigorous* (float) | U(1)-false |
| t_0 ↔ t_1 transfer to ∂_1 on the diagonal | proved (A56 signed permutation) | U(1)-false |
| Axis-line neighbourhood δ_* = 3.48e-4; 2D ℓ∞ δ_* = 2.9e-6; ℓ1 δ_* = 5.8e-6 at p1 | rigorous* (float) | U(1)-false |
| Δ tiling counts | numeric/conjectural | U(1)-false |
| p4 Cauchy-FFT | not run | — |


## Addendum 67 (2026-12-11, 21:25–21:55 PT): apex p4 interior Cauchy-FFT along e0 and certified p4 neighbourhoods; first certified macroscopic interior t-segments [p1, p1 + h e0], h = 0.04 and 0.08, at ψ = π/2 [U(1)-false]

Setting is A55–A66 (K-real basis, n = 2744, ex model, c = 0.715). Scripts in computations/p2opp_tail_s4_2026_12_10/a18: a66_cauchy1d.py (unchanged, run at p4), a67_nbhd.py (a66_nbhd.py arithmetic, falling factorial computed as a product: the A66 factorial quotient up to n = 4000 made the 100-step bisections very slow, so the A66 p4 pass was never reached), a67_lmid.py, a67_segment.py, chain67.sh (texb22 + build25 at the new t points; fixed-ρ ADMM; rechecks). Outputs: a66_cauchy_p4.json, a67_nbhd.json, a67_segment.json, build25_a67{e0.04,m0.04,e0.08,m0.08}.json. Scratch in /tmp/ym35/a67 (C_k, L.bin, Zs.bin; **not committed**).

### 1. Apex p4 = (π/2, π/2): 1D Cauchy-FFT along e0 (rigorous* (float), U(1)-false); a66_cauchy_p4.json, a67_nbhd.json
- Run: N = 24, NL = 5, R = 0.85·R_loc, r = 0.35·R; data /tmp/ym35/a55/kp4 (BTAG a55p4). Wall 674 s, peak RSS 689 MiB, MemAvailable 10.6–11.7 GiB.
- Perron block (0,0) at p4: λ_0 = 2.6478, λ_1 = 0.7560, internal gap 1.8918. **R_loc(p4, e0) = 0.3579**; **R_loc^2D(p4, ℓ∞) = 0.1039**. Both are wider than at p1 (0.282 / 0.0910). R = 0.3043, r = 0.1065, M_R(1D) = 545.3, M_R^2D = 648.1 (R2 = 0.0935).
- **Centre bounds at p4, uniform in ψ ∈ [0, π/2]:** ‖∂_0 G'_poly‖ ≤ 4.885e-4, ‖∂_0²‖ ≤ 1.936e-3, ‖∂_0³‖ ≤ 2.674e-3, ‖∂_0⁴‖ ≤ 8.534e-3. The same bounds hold for ∂_1 by t_0 ↔ t_1 (A56 W_X; p4 is on the diagonal; proved).
- The first-derivative bound is not 0, even though p4 is a fixed point of t ↦ (π, π) − t. This is a sup bound with truncation and aliasing terms, not a value. Exact vanishing of ∂_0 G'(p4) has not been checked.
- Disk sups on the e0-line, |z| ≤ δ, all ψ: ∂_0: 5.080e-4 / 5.279e-4 / 5.488e-4 at δ = 0.01 / 0.02 / 0.03. ∂_0²: 1.968e-3 / 2.030e-3 / 2.152e-3. ∂_0³: 4.21e-3 / 8.70e-3 / 1.62e-2. ∂_0⁴: 0.300 / 0.599 / 0.905. The ∂⁴ sups are Frobenius-tail dominated, as at p1.
- z = 0 sanity vs the A55 disk build kp4 (ψ = 0, π/3, π/2): ‖L_ψ(Z(p4)) − G'_disk(p4, ψ)‖_op = 1.156e-8–1.159e-8. This is the same t-independent −τ/n diagonal shift as A66 (1.1455e-8). K-leak ≤ 4.4e-18.
- **Certified p4 neighbourhoods.** Spare = A65 fiber min 9.43e-8 − 2η_2D 3.53e-9 = 9.077e-8, so λ_min(G'_smooth(t, ψ) + L_{p4}(ψ)) > 0 for all ψ ∈ [0, π/2] on:
  - **axis lines through p4: δ_* = 1.857e-4**;
  - **2D ℓ∞ box: δ_* = 1.10e-6**;
  - **ℓ1 ball: δ_* = 2.20e-6**.
  As at p1, the crude 2-variable Cauchy mixed term (M_R^2D/(R2 − δ)² ≈ 7.4e4) dominates the 2D radii. The p4 radii are smaller than p1's only because the p4 fiber minimum (+9.43e-8, thin spot at 21π/64 beside the unpolished 3π/8 node) is 3.3× smaller.
- p1 is unchanged from A66 (re-derived in a67_nbhd.json). It adds S_k(0.04): ∂_0² ≤ 1.492e-3, and S_k(0.08): ∂_0² ≤ 4.015e-3.

### 2. First certified macroscopic interior t-segments at ψ = π/2 (rigorous* (float), U(1)-false); a67_segment.json
**Construction.** New K-real builds (texb22 + build25, c = 0.715) were made at p1 + h e0 and p1 + (h/2) e0, i.e. t = (π/4 + h, π/4) and (π/4 + h/2, π/4), for h = 0.04 and 0.08. All points lie in Δ.

**Lemma (proved, given A64 η_2D and the A66 Cauchy sups).** Take the path t(s) = p1 + s h e0 and the multiplier L(s) = (1 − s) L_a + s L_b. P_V is t-independent (Pi1^{⊗3} in the fixed data18 K-real basis), so L(s) is admissible. Write
G'_s(t) + L(s) = (1 − s)[G'_s(a) + L_a] + s[G'_s(b) + L_b] + chord.
Split G'_s = f + e, with f = G'_poly plus the constant −τ/n shift and ‖e‖ ≤ η_2D. Then ‖chord‖ ≤ (h²/8) sup_{|z| ≤ h} ‖∂_0² f(p1 + z e0)‖ + 2η_2D.

The sup must be taken over |z| ≤ h around p1, where the A66 disk is centred. That gives S_2(h), not S_2(h/2), so the chord at h = 0.04 is 2.98e-7, not 2.56e-7.

**Endpoint witnesses** (independent recheck: old A57 P_V route + LAPACK eigvalsh; float allowance n·eps·‖·‖ ≈ 4.0e-15):
- **a = p1:** A59 witness, λ_min = +3.6613e-6, ‖P_V L‖_F = 1.11e-18.
- **b = p1 + 0.04 e0:** fixed-ρ = 3e-4 ADMM (α = 1.6, CHK = 4), warm-started from A59 p1_4 L.bin + Zs.bin. It stopped at the first check (it 3, STOPLB = 2e-6) with λ_min = **+3.6300e-6**, ‖P_V L‖_F = 1.08e-18 on recheck. ADMM wall 51 s (52 s including run18 setup), 4 iterations. ‖L_b − L_a‖_F/‖L_a‖_F = 5.80e-4.
  - The unchanged A59 witness L(p1) already gives **+3.6396e-6** at b, so at this step size the multiplier hardly needs to move.
- **b = p1 + 0.08 e0:** L(p1) alone gives +2.3221e-6. ADMM (same settings) brings this to **+3.6173e-6** in 46 s (48 s with setup), 4 iterations, ‖P_V L‖_F = 1.10e-18 on recheck. Relative ‖ΔL‖_F = 1.24e-3.

**Midpoint checks (pointwise, rigorous* (float)):**
- At p1 + 0.02 e0, L_mid = (L_a + L_b)/2 gives +3.6499e-6 (L(p1) gives +3.6585e-6).
- At p1 + 0.04 e0 (the h = 0.08 midpoint), L_mid gives +3.6517e-6 (L(p1) gives +3.6396e-6). This reproduces the independent h = 0.04 endpoint build to all printed digits.
- All midpoint ‖P_V L‖_F ≤ 1.14e-18.

**Certified segment lower bounds** (min endpoint λ_min − float allowance − chord − 2η_2D):
- **[p1, p1 + 0.04 e0], ψ = π/2:** min λ_min ≥ 3.6300e-6 − 2.984e-7 − 3.5e-9 = **+3.328e-6 > 0**, certified. That is 115× the p1 axis neighbourhood (3.48e-4).
- **[p1, p1 + 0.08 e0], ψ = π/2:** S_2(0.08) = 4.015e-3, chord 3.212e-6, giving min ≥ 3.6173e-6 − 3.212e-6 − 3.5e-9 = **+4.01e-7 > 0**, certified. This is a length-0.08 interior segment, 230× the axis neighbourhood. Here the chord uses most of the margin, because S_2(δ) grows quickly past δ ≈ 0.04 (Frobenius-tail terms).

**Caveats.**
- This is one fiber value only (ψ = π/2). The full ψ ∈ [0, π/2] fiber at the new points has not been done.
- The η_2D caveat (ψ-independent ‖W‖² = 4.1114, A48/A64) is inherited.
- The −τ/n disk shift is taken to be t-independent (A66). The new builds agree with the A66 identity only through the reproducibility check above; the shift was not re-measured at the new points.

### 3. Tiling implication (numeric/conjectural)
At ψ = π/2 near p1, a neighbour warm start costs about 50 s per node, and the multiplier moves only about 1e-3 relative per 0.08 step. With the best-polished interior margins (about 3.6e-6), the certified chord allows h ≈ 0.08 along e0. The 2D box/ψ version still needs (i) full ψ-fibers at the new nodes (min about 1e-7–3e-7 rather than 3.6e-6, so h shrinks to about 0.02–0.03 unless the thin ψ ∈ [0, π/8] region is polished), and (ii) a sharper mixed ∂_0∂_1 bound.

| Item | Status | Tag |
|---|---|---|
| R_loc(p4, e0) = 0.358, R_loc^2D(p4, ℓ∞) = 0.104; ‖∂_0^k G'_poly(p4)‖ ≤ 4.88e-4, 1.94e-3, 2.67e-3, 8.53e-3 (k = 1..4), uniform in ψ; disk sups δ = 0.01–0.03 | rigorous* (float) | U(1)-false |
| ∂_1 bounds at p4 via t_0 ↔ t_1 | proved (A56) | U(1)-false |
| p4 neighbourhoods (all ψ): axis 1.857e-4, 2D ℓ∞ 1.10e-6, ℓ1 2.20e-6 | rigorous* (float) | U(1)-false |
| Chord/segment lemma for interpolated multipliers | proved (given A64, A66 inputs) | U(1)-false |
| Endpoint witnesses p1 + 0.04 e0 (+3.630e-6), p1 + 0.08 e0 (+3.617e-6); midpoints +3.650e-6, +3.652e-6 | rigorous* (float) | U(1)-false |
| Segment [p1, p1 + 0.04 e0] at ψ = π/2: λ_min ≥ +3.328e-6 | rigorous* (float) | U(1)-false |
| Segment [p1, p1 + 0.08 e0] at ψ = π/2: λ_min ≥ +4.01e-7 | rigorous* (float) | U(1)-false |
| Tiling sizing | numeric/conjectural | U(1)-false |

**Resources.** Strictly serial: p4 Cauchy-FFT 674 s, then chain67. Peak RSS: a66_cauchy1d 689 MiB, a60_admm 751 MiB, build25 617 MiB, texb22 553 MiB. MemAvailable 10.6–11.9 GiB. run18 settings: 1 GiB cap, nice 19, 1 thread, python −P.


---

## Addendum 68 (2026-12-11, 10:30 PM PT): diagonal Cauchy-FFT at p1, first interior mixed-derivative bound, wider p1 neighbourhood, diagonal segment, first full-ψ interior slab [p1, p1 + 0.02 e0] × [0, π/2]  [U(1)-false]

Scripts: `a18/a68_cauchy_dir.py` (a66_cauchy1d.py generalised to an integer direction u), `a18/a68_post.py` (pure arithmetic), `a18/chain68.sh`, `a18/chain68b.sh`. Results: `a68_cauchy_p1diag.json`, `a68_post.json`, `a68_fiber_{m,e}_7node.json`. Scratch is in /tmp/ym35/a68 and is not committed. Coordinates: t_i = π/2 + T_i (texb22), p1 = (π/4, π/4).

### 1. Diagonal Cauchy-FFT at p1 along u = (1, 1)  [rigorous* (float), U(1)-false]
- **Parametrisation.** t(z) = p1 + z(1, 1), so d/dz = D_+ = ∂_0 + ∂_1 and d²/dz² = ∂_0² + 2∂_0∂_1 + ∂_1². Harmonics regroup by s = q0 + q1 (|s| ≤ 12, against |q0| ≤ 6 along e0). The B_s slots are streamed from disk to stay under the 1 GiB cap.
- **Settings.** Same pipeline as A66: N = 24, NL = 5, R = 0.85 R_loc, r = 0.35 R.
- **Locality and Perron isolation.** **R_loc(p1, (1,1)) = 0.1707**, R = 0.1451, r = 0.0508, M_R = 168.9. The block-(0,0) gap is 1.628 and the max Perron drift is 0.0386, which is below g/2.
- **Sanity at z = 0 against the kp1 disk build.** op-diff is 1.153e-8 to 1.156e-8 at ψ = 0, π/2, 1.0471. This equals the known t-independent −τ/n shift, identical to A66. K-leak ≤ 7.2e-18.
- **Centre bounds, uniform in ψ.** ‖D_+^k G'_poly(p1)‖ ≤ **1.496e-3, 4.949e-3, 1.300e-2, 8.46e-2** for k = 1..4.
- **Disc sups S2_diag(δ).** 5.18e-3, 6.03e-3, 8.15e-3, 1.222e-2, 1.944e-2, 5.87e-2 for δ = 0.01, 0.02, 0.03, 0.04, 0.05, 0.06.
- **Run.** 708 s wall, peak RSS 619 MiB.

### 2. Interior mixed derivative and wider certified 2D neighbourhood of p1 (all ψ)  [rigorous* (float), U(1)-false]
- **Mixed derivative.** Polarisation gives ∂_0∂_1 = ½(D_+² − ∂_0² − ∂_1²). The bound then uses only the triangle inequality plus ‖∂_1² G'(p1)‖ = ‖∂_0² G'(p1)‖. The equality holds because t_0 ↔ t_1 (A56 W_X, a signed permutation) conjugates ∂_0² G'(p1) to ∂_1² G'(p1). They are equal in norm only, and **are not claimed equal as matrices**. Result: **‖∂_0∂_1 G'_poly(p1)‖ ≤ ½·4.949e-3 + 1.062e-3 = 3.537e-3**, uniform in ψ.
- **Taylor bound.** Expand to second order at p1 with the centre bounds S1 = 8.865e-4, S2 = 1.062e-3, M11 = 3.537e-3. The third-order remainder uses Cauchy on the A66 ℓ∞ polydisc: R2 = 0.9 R_loc_2D = 0.0819, M_R^2D = 241.1 (crude A49 1(d) bound). Remainder forms:
  - box: R3 ≤ M x³(4 − 3x)/(1 − x)²;
  - ℓ1 ball: R3 ≤ M x³/(1 − x), with x = d/R2.
- **Spare margin.** 3.1225e-7 − 2η_2D.
- **New radii.**
  - **2D ℓ∞ box: 5.00e-5**, against A66's 2.9e-6 (17×). Budget: first-order 8.87e-8, second-order 1.2e-11, R3 2.20e-7.
  - **ℓ1 ball: 8.13e-5**, against 5.8e-6 (14×).
  - The crude M_R^2D remainder is now the bottleneck.

### 3. Diagonal segment [p1, p1 + 0.04(1,1)] at ψ = π/2  [rigorous* (float), U(1)-false]
- **New builds.** Fresh texb22 + build25 (c = 0.715) at T_0 = T_1 = −π/4 + 0.04 (endpoint) and −π/4 + 0.02 (midpoint).
- **A59 p1 witness, unchanged.** At the endpoint it gives λ_min = +2.223e-6; at the midpoint, +3.640e-6.
- **Warm-started ADMM at the endpoint** (fixed ρ = 3e-4, warm L and Z from A59 p1_4): 4 iterations in 46 s, reaching **+3.6186e-6**. Independent recheck (old P_V route + eigvalsh): ‖P_V L‖_F = 1.09e-18.
- **Chord lemma along z.** The chord term is (0.04²/8)·S2_diag(0.04) = 2.444e-6.
  - Using L linear from L(p1) to L_admm: **λ_min ≥ min(3.6613e-6, 3.6186e-6) − 2.444e-6 − 3.5e-9 = +1.171e-6 > 0, certified.**
  - Using the constant L(p1) only: −2.25e-7, which does not certify.
  - The diagonal S2 is about 8× the e0 one (|s| ≤ 12).

### 4. Full-ψ fibers at m = p1 + 0.02 e0 and e = p1 + 0.04 e0, and the interior slab  [rigorous* (float), U(1)-false]
Builds are the A67 build25_a67m0.04 / a67e0.04 builds. The fiber check is a60_fiber.py with R = 8 (32 cells), using the A60 7-node set ψ/π ∈ {0, 1/16, 1/8, 3/16, 1/4, 3/8, 1/2}. sup‖∂_ψ² G'‖ is recomputed at each point: m 1.636e-3, e 1.624e-3.
- **p1 witnesses unchanged.**
  - m: fiber −6.22e-7 (cells 0–1 fail; grid λ_min at ψ = 0 is −1.30e-7).
  - e: fiber −1.65e-6 (14 cells fail).
- **Re-solve ψ = 0 and π/16 at m and e** (warm-started from the p1 witnesses, ~70 s each, ‖P_V L‖_F ≤ 1.04e-18 on recheck):
  - m: ψ = 0 gives +1.220e-6, π/16 gives +2.140e-6.
  - e: ψ = 0 gives +1.159e-6, π/16 gives +2.139e-6.
- **Fiber results after the re-solve.**
  - **m: 32/32 cells, fiber λ_min ≥ +6.295e-7** (larger than p1's +3.122e-7).
  - **e: 25/32 cells**, fiber −4.04e-7. Cells 7–10 and 14–16 (near ψ/π = 1/8 and 1/4) still need re-solved nodes; not done in this addendum.
- **Slab [p1, m] × [0, π/2], certified.** For each ψ, L(t_0, ψ) is the linear t_0-interpolation of the two certified fiber families; P_V is t-independent, so L stays in V^⊥ with leak ≤ 1.1e-18. The t_0-chord, uniform in ψ, is (0.02²/8)·S2_e0(0.02) = 5.78e-8. Result: **min over [π/4, π/4 + 0.02] × [0, π/2] of λ_min(G'_smooth + L) ≥ min(3.1225e-7, 6.295e-7) − 4e-15 − 5.78e-8 − 3.5e-9 = +2.509e-7 > 0.** This is the first full-ψ macroscopic interior 2D slab.
- **Slab [m, e]** (chord 7.46e-8) and **single h = 0.04 [p1, e]** (chord 2.98e-7): **not certified**, because the e fiber is still negative. The single-segment chord alone would leave only 3.12e-7 − 2.98e-7 − 3.5e-9 ≈ 1e-8 even with a fully certified e fiber, so the m split is effectively needed.

**Caveats.**
- The A64 η_2D carries the ψ-independent ‖W‖² = 4.1114 caveat.
- The −τ/n disk shift is assumed t-independent. It was re-confirmed only at p1, where the diagonal z = 0 sanity check matches A66 to 1e-17.
- t_0 ↔ t_1 is used only for the norm equality at p1.
- M_R^2D is a crude bound, so the 2D radius is remainder-limited.
- The S_k values are float-assembled (rigorous* (float), not arb).
- Fiber minima use eigvalsh at grid points with an n·eps·‖·‖ allowance of ≤ 4e-15.

| Item | Status | Tag |
|---|---|---|
| R_loc(p1,(1,1)) = 0.1707; ‖D_+^k G'_poly(p1)‖ ≤ 1.50e-3, 4.95e-3, 1.30e-2, 8.46e-2 | rigorous* (float) | U(1)-false |
| ‖∂_0∂_1 G'_poly(p1)‖ ≤ 3.537e-3 (polarisation + triangle inequality) | rigorous* (float) | U(1)-false |
| p1 neighbourhood: ℓ∞ 5.00e-5, ℓ1 8.13e-5 (all ψ) | rigorous* (float) | U(1)-false |
| Diagonal segment [p1, p1+0.04(1,1)] at ψ = π/2: ≥ +1.171e-6 | rigorous* (float) | U(1)-false |
| Fiber at m = p1 + 0.02 e0: 32/32, ≥ +6.295e-7 | rigorous* (float) | U(1)-false |
| Fiber at e = p1 + 0.04 e0: 25/32 (open) | numeric | U(1)-false |
| Slab [p1, p1 + 0.02 e0] × [0, π/2]: ≥ +2.509e-7 | rigorous* (float) | U(1)-false |
| Slab [p1 + 0.02 e0, p1 + 0.04 e0] × [0, π/2] | open | U(1)-false |

**Resources.** Strictly serial. Peak RSS: a68_cauchy_dir 618 MiB (run18 632,700 KiB), a60_admm ≤ 788 MiB, build25 ≤ 617 MiB, a60_fiber 359 MiB. MemAvailable stayed at 10.8–12.2 GiB. Settings: 1 GiB cap, nice 19, 1 thread, python −P.


---

## Addendum 69 (2026-12-11, 10:55 PM PT): e = p1 + 0.04 e0 fiber closed, R = 16 refined fibers at p1 / m / e / dm, full-ψ slab [p1, p1 + 0.04 e0] × [0, π/2] certified, dm corner fiber certified  [U(1)-false]

Scripts: `a18/chain69.sh` (strictly serial), `a18/a69_post.py` (pure arithmetic). Results: `a69_post.json`, `a69_fiber_{e_R8,e_R16,p1_R16,m_R16,dm_R16_mwit}.json`. Scratch is in /tmp/ym35/a69 and is not committed. Coordinates: t_i = π/2 + T_i, p1 = (π/4, π/4), m = p1 + 0.02 e0, e = p1 + 0.04 e0, dm = p1 + 0.02(1, 1).

### 1. e = p1 + 0.04 e0: three ψ-nodes re-solved  [rigorous* (float), U(1)-false]
- Method: fixed-ρ ADMM (ρ = 3e-4), warm-started (L and dual Z) from the A60/A59 p1 witnesses on the A67 build25_a67e0.04. Each node was then rechecked independently via the old P_V route plus a fresh eigvalsh.
- ψ = π/8: 4 iterations, 68 s, **λ_min = +2.0318e-6**, ‖P_V L‖_F = 1.04e-18.
- ψ = 3π/16: 4 iterations, 64 s, **+2.3236e-6**, ‖P_V L‖_F = 1.05e-18.
- ψ = π/4: 4 iterations, 62 s, **+2.3179e-6**, ‖P_V L‖_F = 1.06e-18.
- eigvalsh allowance ≤ 3.98e-15.

### 2. Full-ψ fibers (a60_fiber.py, 7-node piecewise-linear L(ψ), chord lemma, full eigvalsh at every grid point)  [rigorous* (float), U(1)-false]
Node set: ψ/π ∈ {0, 1/16, 1/8, 3/16, 1/4, 3/8, 1/2}.

| point | R | cells | fiber λ_min ≥ | ψ-chord |
|---|---|---|---|---|
| e (A68 q0, qm1 nodes + the 3 new nodes + A59 p1_3, p1_4) | 8 | 32/32 | **+6.701e-7** | 4.89e-7 |
| e | 16 | 64/64 | **+1.0370e-6** | 1.22e-7 |
| p1 (A60 witnesses, unchanged) | 16 | 64/64 | **+6.845e-7** (A60 R = 8: +3.122e-7) | 1.24e-7 |
| m (A68 witnesses, unchanged) | 16 | 64/64 | **+9.991e-7** (A68 R = 8: +6.295e-7) | 1.23e-7 |
| dm = p1 + 0.02(1,1) (A68 build k_dm; **m's 7-node witnesses unchanged, no ADMM needed**) | 16 | 64/64 | **+2.195e-7** | 1.22e-7 |

sup‖∂_ψ² G'‖ is recomputed at each point. The dm witnesses are m's witnesses, which lie in V^⊥ by construction (P_V is t-independent), so no new solve or recheck was required. The dm R = 8 fiber was not run.

### 3. Slab [p1, p1 + 0.04 e0] × [0, π/2] (all ψ)  [rigorous* (float), U(1)-false]
For each ψ, L(t0, ψ) is the linear t0-interpolation of the certified fiber families. It stays in V^⊥ because P_V is t-independent. The chord is (h²/8)·S2_e0, with the A66 disc sups about p1: S2(0.02) = 1.156e-3 and S2(0.04) = 1.492e-3.
- **R = 8, split at m:**
  - [p1, m]: ≥ +2.509e-7.
  - [m, e]: ≥ min(6.295e-7, 6.701e-7) − 4e-15 − 7.46e-8 − 3.5e-9 = +5.514e-7.
  - **Slab ≥ +2.509e-7, certified.**
- **R = 16, split at m:**
  - [p1, m]: ≥ +6.231e-7.
  - [m, e]: ≥ +9.210e-7.
  - **Slab ≥ +6.231e-7, certified.**
- **R = 16, single h = 0.04 step [p1, e]:** chord 2.984e-7, giving **≥ min(6.845e-7, 1.0370e-6) − 2.984e-7 − 3.5e-9 = +3.825e-7, certified without the m split.** At R = 8 the single step gives only +1.03e-8.
- **p1 2D neighbourhood with the R = 16 p1 fiber (spare 6.81e-7, same arithmetic as A68 §2):**
  - ℓ∞ box: **6.83e-5** (A68: 5.00e-5).
  - ℓ1 ball: **1.099e-4** (A68: 8.13e-5).

### 4. Square Q = [π/4, π/4 + 0.02]² and cube Q × [0, π/2]: NOT certified in this addendum  [open, U(1)-false]
- **Corner fibers.** Certified full-ψ fibers now exist at p1, m and dm.
- **The m' corner is not yet certified.** m' = (π/4, π/4 + 0.02) is the t0 ↔ t1 image of m. Its certification needs the W_X conjugation verified at the G' (K-real, n = 2744) level, including W P_V = P_V W. That check was **not done**: A56 verified X only at the T_ex block level. Until it is done, m' has no certified fiber.
- **The 2D sup is not yet bounded.** The interior bound sup_Q ‖∂_0² G'_poly‖ needs a 2D Cauchy-FFT, and a69_cauchy2d.py was **not written or run**.
- **The isotropic N = 12 grid is not enough.** Sizing for the planned 2D Cauchy-FFT at p_c = (π/4 + 0.01, π/4 + 0.01) uses the crude M_R^2D ≈ 241 and R2 ≈ 0.082, so x = δ/R2 ≈ 0.12. Under those values the Cauchy tail Σ_{a≥N} a(a−1) x^(a−2) M/R2² is about 5e-3 for N = 12. That swamps the true S2 ≈ 1.5e-3.
- **The planned grid is larger and needs more time.** An anisotropic N0 ≥ 14, N1 ≥ 10 grid with r ≈ 0.011 is needed, about 72 conjugation-distinct points. Exact L_ψ is also needed for all (a, b) with a ≥ 2 and a + b ≤ 5. The estimated run is about 40 min, which did not fit this run's budget.
- **The required precision is within reach.** chord_2D = (h²/4)·sup_Q‖∂_0²G'‖ = 1e-4·S, so S ≲ 2e-3 would suffice against min(p1, m, dm) = 2.195e-7.
- **Conjugation symmetry is unverified.** The relation T_b(p_c + z̄) = T_b(p_c + z)^† was **not numerically verified** here.

**Caveats.**
- The A64 η_2D carries the ψ-independent ‖W‖² = 4.1114 caveat.
- The −τ/n disk shift is assumed t-independent.
- The S_k values are float-assembled (rigorous* (float), not arb).
- Fiber minima use eigvalsh at grid points with an n·eps·‖·‖ allowance of ≤ 4e-15.
- The slab chord uses the A66 1D disc sups along the e0 line through p1, which is exactly the slab's t0-line at t1 = π/4.

| Item | Status | Tag |
|---|---|---|
| e nodes ψ = π/8, 3π/16, π/4: +2.03e-6, +2.32e-6, +2.32e-6 (‖P_V L‖ ≤ 1.06e-18) | rigorous* (float) | U(1)-false |
| Fiber e: R=8 32/32 ≥ +6.70e-7; R=16 64/64 ≥ +1.037e-6 | rigorous* (float) | U(1)-false |
| Fiber p1 R=16 64/64 ≥ +6.845e-7; m R=16 64/64 ≥ +9.99e-7 | rigorous* (float) | U(1)-false |
| Fiber dm = p1+0.02(1,1) R=16 64/64 ≥ +2.195e-7 (m witnesses) | rigorous* (float) | U(1)-false |
| Slab [p1, p1+0.04 e0] × [0, π/2]: ≥ +6.23e-7 (R=16, split), ≥ +3.83e-7 (single step), ≥ +2.51e-7 (R=8) | rigorous* (float) | U(1)-false |
| p1 neighbourhood: ℓ∞ 6.83e-5, ℓ1 1.10e-4 (all ψ) | rigorous* (float) | U(1)-false |
| m' fiber via W_X; 2D Cauchy-FFT sup_Q‖∂_0²G'‖; square Q; cube Q × [0, π/2] | open | U(1)-false |

**Resources.** Strictly serial. Peak RSS: a60_admm ≤ 772 MiB, a59_recheck ≤ 430 MiB, a60_fiber ≤ 359 MiB. MemAvailable was 11.6–12.2 GiB, except one dip to 6.3 GiB from another process on my computer during the p1 R = 16 fiber. Settings: 1 GiB cap, nice 19, 1 thread, python −P.


---

## Addendum 70 (2026-12-11): W_X (t0 ↔ t1) verified at the G' level; m' = (π/4, π/4 + 0.02) full-ψ fiber certified; 2D Cauchy-FFT sized but NOT run; square Q / cube Q × [0, π/2] still open  [U(1)-false]

Scripts (a18/): `a70_symX_G.py`, `a70_symX_diag.py`, `a70_sizing.py`, `a70_post.py`, `chain70a.sh`, `chain70b.sh`. Results: `a70_symX_G.json`, `a70_symX_diag.json`, `a70_sizing.json`, `a70_post.json`, `a70_fiber_mp_R16.json`, `build25_a70mp.json`, `build25_a70p11.json`. Scratch in /tmp/ym35/a70 (not committed).

### 1. W_X at the G' (K-real, n = 2744) level  [numeric (float), U(1)-false]
- **Correction to the A56/A69 expectation.** The plain rest-link permutation p_X: (s,a,b) → (s,b,a) with trivial signs (the A56 T_ex-level map) does **not** intertwine G': residual relative 2.0 on every C_k, including the self-check p1 → p1. A search over the 8 A56 sign patterns × {linear, antilinear} (`a70_symX_diag.py`, on C_0, C_1, C_5 at p1 and m → m') finds exactly one consistent map up to the trivial ±1 overall gauge: **linear, per-link sign (−1)^(a+b), same ψ** (residual ≤ 5.3e-15 relative). The antilinear and ψ → −ψ alternatives fail with residual ~2.
- **Operator.** Π3 = ⊗_{3 rest links} (signed p_X); K-real U_X = Q^T Π3 Q.
  - (+,−) blocks of Q^T Π3 Q: ‖·‖_F = 6.35e-14. These are dropped, so U_X is real block-diagonal.
  - ‖U_X^T U_X − I‖_max = 4.0e-15 and ‖U_X² − I‖_max = 4.0e-15, so U_X is an involution.
- **P_V commutes with U_X.**
  - Pi1 (196 × 196) commutes with the signed p ⊗ p to 5.6e-17 (max abs). Since P_V = ⊗ Pi1, this gives U_X P_V = P_V U_X.
  - Random check: ‖U_X P_V(M) U_X^T − P_V(U_X M U_X^T)‖_max = 2.8e-15 (scale 0.90). For a random (1 − P_V)M, P_V(U_X L U_X^T) has Frobenius norm 9.1e-13 (rounding scale for ‖M‖ ~ 10²).
- **G' intertwining on all 9 ψ-Fourier coefficients, so for all ψ:** max_k ‖U_X C_k(src) U_X^T − C_k(tgt)‖_max.
  - m = (π/4 + 0.02, π/4) → m' = (π/4, π/4 + 0.02), fresh A70 texb22 + build25: **4.1e-19** (relative ≤ 3.1e-13).
  - p2 = (π/2, π/4) → p11 = (π/4, π/2), fresh build25 from A56 texb: **1.7e-18** (relative ≤ 2.9e-13).
  - p1 → p1: **2.6e-19**.
  - dm → dm: **2.6e-19**.
  - Hence G'(t1, t0, ψ) = U_X G'(t0, t1, ψ) U_X^T to rounding on all four tested points, including the −τ/n shift, which commutes with U_X.
- **Not done.** The direct check of the polynomial-model intertwining L_ψ[Π4 Z Π4^T] = U_X L_ψ[Z] U_X^T was not run. That check is the one that supports sup_Q‖∂_1² G'_poly‖ = sup_Q‖∂_0² G'_poly‖. The disk-build checks above support it but do not replace it.

### 2. m' corner fiber, certified directly  [rigorous* (float), U(1)-false]
- Witnesses: the 7 m-node witnesses conjugated, U_X L_m U_X^T (ψ/π ∈ {0, 1/16, 1/8, 3/16, 1/4, 3/8, 1/2}).
  - ‖P_V(U_X L U_X^T)‖_F ≤ 3.13e-18 by the old P_V route (originals ≤ 1.13e-18).
- a60_fiber.py, R = 16 (64 cells), run on the **fresh m' build** (it does not rely on the symmetry argument): **64/64 cells, fiber λ_min ≥ +9.9914e-7.**
  - ψ-chord 1.232e-7; sup‖∂_ψ² G'‖ = 1.6362e-3, the same as at m.
  - Gridpoint λ_min differences vs the A69 m fiber are ≤ 3.8e-19.
  - Wall time 115 s.
- A first run with the unsigned U_X failed (fiber_LB = −1.37e-4, 2/64 cells). That run was discarded and superseded; it is how the sign error was found.

### 3. 2D Cauchy-FFT at p_c = (π/4 + 0.01, π/4 + 0.01): sized, NOT run  [open]
- **Sizing** (`a70_sizing.py`, pure arithmetic): uses the A68 p1 2D values M_R^2D = 241.1 and R2 = 0.0819 as stand-ins for p_c, with δ = 0.01 and conjugate pairing Z(p_c + z̄) = Z(p_c + z)^†.
  - N0 = 14, N1 = 11, r0 = r1 = 0.0105 (79 distinct points): crude tail + aliasing in sup‖∂_0² G'_poly‖ = **1.25e-4**.
  - N0 = 15, N1 = 11 (84 points): 4.3e-5.
  - N0 = 12 is inadequate.
- **Cost.** The estimated run is about 35 min (pass 1 ≈ 2.5 min, about 15 s per point, and 10 exact L_ψ coefficient sets at about 60 s each). This did not fit this run. `a70_cauchy2d.py` was **not written or run**.
- **Not checked.** The conjugation symmetry T_b(p_c + z̄) = T_b(p_c + z)^† was **not numerically checked**.

### 4. Square Q = [π/4, π/4 + 0.02]² and cube Q × [0, π/2]: conditional only  [conjectural / open, U(1)-false]
Bilinear lemma: λ_min ≥ min_corners − 4e-15 − 2η_2D − (h²/4) S, where S = sup_Q ‖∂_0² G'_poly‖, and ∂_1² is handled through W_X (see §1 caveat).
- **ψ = π/2.** Corners: p1 3.6613e-6, m 3.6585e-6, m' 3.6585e-6, dm 3.6399e-6. Spare 3.636e-6, so the square is **certified iff S < 3.64e-2**.
  - The 1D sups are of order 1.2–1.5e-3 (A66: S2_e0(0.02) = 1.156e-3), so this is expected to pass with large margin.
  - It is **not certified**, because S is unbounded until the 2D Cauchy-FFT runs.
- **Cube, all ψ.** Corners: R16 fibers p1 6.845e-7, m 9.991e-7, m' 9.991e-7, dm 2.195e-7. Spare 2.159e-7, so the cube is **certified iff S < 2.159e-3**.
  - This is tight against the expected S ≈ 1.3e-3 + 1.25e-4 crude.
  - A dm node touch-up, lifting dm above 6e-7, would relax the threshold to ≈ 6e-3.

**Caveats.**
- The A64 η_2D carries the ψ-independent ‖W‖² = 4.1114 caveat.
- The −τ/n shift is assumed t-independent.
- All results are float, not arb.
- Fiber minima use eigvalsh at grid points with an n·eps allowance of ≤ 4e-15.
- U_X was found by search and verified numerically. No proof of the (−1)^(a+b) gauge is given here.

| Item | Status | Tag |
|---|---|---|
| U_X (signed X, (−1)^(a+b)) orthogonal 4e-15, [U_X, P_V] = 0 (Pi1 5.6e-17), G' intertwining m→m', p2→p11, p1, dm ≤ 1.7e-18 abs | numeric (float) | U(1)-false |
| m' = (π/4, π/4+0.02) R=16 fiber 64/64 ≥ +9.9914e-7 (fresh build, conjugated witnesses) | rigorous* (float) | U(1)-false |
| 2D Cauchy-FFT at p_c: sized (N0=14, N1=11, r=0.0105, crude 1.25e-4), not run | open | U(1)-false |
| Square Q at ψ=π/2 (needs S < 3.64e-2); cube Q × [0, π/2] (needs S < 2.16e-3) | conjectural (conditional) | U(1)-false |

**Resources.** Strictly serial. Peak RSS: texb22 553 MiB, build25 ≤ 617 MiB, a70_symX_G 751 MiB, symX diagnostic 731 MiB, a60_fiber 359 MiB. MemAvailable was 10.9–12.3 GiB. Settings: 1 GiB cap, nice 19, 1 thread, python −P.


## Addendum 71 (2026-12-11): 2D polydisc Cauchy-FFT at p_c = (pi/4+0.01, pi/4+0.01); first macroscopic interior square Q = [pi/4, pi/4+0.02]^2 (psi = pi/2) and first full 3D interior cube Q x [0, pi/2]  [U(1)-false]

Scripts (a18/): a71_cauchy2d.py, a71_post.py. Results: a71_cauchy2d_pc.json, a71_post.json. Scratch /tmp/ym35/a71 (not committed; temporaries deleted).

1. Preflight 1 (conjugate pairing, numeric (float), U(1)-false): T_b(p_c + conj z) vs T_b(p_c + z)^dagger from the FULL 85-term harmonic sum, every block, at z = (0.007+0.004i, -0.005+0.006i): max rel err 2.899e-16; half-set evaluation (A_{-q} = A_q^dagger) vs full sum: 5.423e-16; b00 Z level incl. Perron projector: rel 6.528e-15, |lambda(conj z) - conj lambda(z)| = 1.408e-15. Hence the 14 x 11 grid needs only 78 of 154 solves.
2. Preflight 2 (d1^2 = d0^2 reduction checked directly on the actual Taylor coefficients, numeric (float)): ||U_X L_pi/2(Zhat_ab) U_X^T - L_pi/2(Zhat_ba)||_op / ||L(Zhat_ba)||_op for (a,b) = (2,0),(2,1): 5.554e-11, 3.801e-09 (U_X = A70 signed rest-link swap (-1)^(a+b); the separate random-Z test of the linear-map identity L_psi[Pi4 Z Pi4^T] = U_X L_psi[Z] U_X^T was NOT run this round).
3. 2D Cauchy-FFT at p_c (rigorous* (float), U(1)-false): N0 = 14, N1 = 11, r0 = r1 = 0.0105; center l0 = 2.971, gap g00 = 1.627; R_loc_2D(p_c) = 0.09096 (own, not borrowed from p1); R = 0.08186 (0.9 R_loc), M_R^2D(p_c) = 242.6; Perron max |lambda - l0| = 0.007875 <= D00(r) = 0.08427, max residual 8.032e-14.
   Exact L_psi (sup over all psi) for a >= 2, a + b <= 4: (2, 0): 5.815e-08; (2, 1): 9.23e-10; (2, 2): 1.778e-11; (3, 0): 5.206e-10; (3, 1): 1.171e-11; (4, 0): 2.322e-12. a = 0, 1 rows are annihilated by d0^2 (contribute 0).
   S = sup_{Q, all psi} ||d0^2 G'_poly|| <= 0.00126 = exact 0.001099 + frob (||W||^2 ||Zhat||_F, a+b > 4) 3.425e-05 + aliasing 1.89e-05 + tail 0.0001075. chord_2D = (0.02^2/4) S = 1.26e-07. Center check ||Zhat_00 - Z(p_c)||_F = 2.563e-15.
4. Square Q at psi = pi/2 (rigorous* (float), U(1)-false): min corner 3.64e-06 - EIG 4e-15 - 2 eta_2D 3.533e-09 - chord_2D -> lambda_min >= 3.51e-06 (CERTIFIED).
5. Cube Q x [0, pi/2] (rigorous* (float), U(1)-false): min corner fiber LB 2.195e-07 (dm) -> lambda_min >= 8.997e-08 (CERTIFIED; S threshold 0.002159, margin 0.0008997).
6. Resources: maxrss 706 MiB (run18 1 GiB AS cap), wall 2888 s, min MemAvailable during run 5348 MiB; exit=0 end 2026-12-12T00:08:31-08:00 peakRSS_KiB=723564 memavail_MiB=12030.
Caveats (all U(1)-false): NEX = 4 extra (a+b>4) tail handled by Frobenius bound + aliasing + tail terms above; A64 eta_2D uses ||W||^2 = 4.1114; the -tau/n shift is assumed t-independent; all numbers float (rigorous*), not arb; the (-1)^(a+b) sign of U_X is checked numerically (A70 + item 2), not proved; corner fiber LBs from A69/A70.


## Addendum 72 (2026-12-12): reach scaling of the A71 2D Cauchy-FFT; W_X random-Z test closed and its (-1)^(a+b) sign derived; Branch B (no new cube)  [U(1)-false]

Scripts (a18/): a72_reach.py, a72_symZ.py. Results: a72_reach.json, a72_symZ.json. Scratch /tmp/ym35/a72 (nothing committed from it).

1. Reach scaling (rigorous* (float), U(1)-false; pure arithmetic on a71_cauchy2d_pc.json, same A71 bound, best R over the stored A71 candidates, f = 0.9 everywhere): S(d) = sup over |x0|,|x1| <= d about p_c and all psi of ||d0^2 G'_poly|| (= sup ||d1^2|| by W_X), chord_2D(h = 2d) = (h^2/4) S:
   d = 0.01: S = 1.260e-3 (tail 1.08e-4), chord 1.26e-7 | d = 0.0125: 2.867e-3 (tail 1.66e-3), chord 4.48e-7 | d = 0.015: 1.728e-2, chord 3.89e-6 | d = 0.0175: 1.123e-1 | d = 0.02: 6.115e-1 | d = 0.025: 1.19e1 | d = 0.03: 1.76e2.
   Q_1 box |x0| <= 0.03, |x1| <= 0.01: S0 = 7.60e1, S1 = 2.71 (both tail-dominated), chord(h = 0.02) = 3.9e-3 -> Branch A FAILS. Off-centre squares [pi/4, pi/4+h]^2: h = 0.025: chord 2.7e-6; h = 0.03: 1.4e-4 -> no wider cube from the existing FFT.
   Cause: the Cauchy tail M_R R^-2 sum_{a>=14 or b>=11} a(a-1) x^(a-2+b) with M_R = 242.6, R = 0.0819 (x = d/R), plus the 1e-15 float floor of Zhat_ab amplified by d^(a+b-2)/r^(a+b) at r = 0.0105. The A71 grid is a d = 0.01 instrument only.
   Design for re-centred macro-cube FFTs (numeric design model: per-order Taylor coefficient of L_psi G_poly fitted to the A71 exact L_psi coefficients, K = 4.42e-4, rho = 1.10; target S < 2.5e-3): h = 0.04: r = 0.020, N0 = N1 = 19 (~182 solves), S ~ 2.06e-3, chord ~ 8.2e-7; h = 0.05: r = 0.024, N = 23 (~266), S ~ 1.80e-3, chord ~ 1.13e-6; h = 0.06: r = 0.030, N = 27 (~366), S ~ 2.06e-3, chord ~ 1.86e-6. The floor S >= 2 E(2,0)/r^2 ~ 1.05e-3 means chord(h) >= 2.6e-4 h^2, so macro-cubes need corner fiber LBs >= ~1e-6 (h = 0.04) or more.
2. W_X random-Z test (numeric (float), U(1)-false): L_psi[Pi4 Z Pi4^T] vs U_X L_psi[Z] U_X^T for 2 random block-Hermitian Z (full 4-link charge-block structure, Pi4 maps block (Q_L,Q_R) -> (Q_R,Q_L)), psi = 0, 0.4321, pi/2, 2.0, four Pi4 sign patterns:
   sign (-1)^(a+b) on ALL 4 links: max rel op error 2.22e-15; NO sign on any link: 2.22e-15; sign on the 3 rest links only: 1.43 (FAIL); sign on the psi-link only: 1.34 (FAIL). Peak RSS 695 MiB, min MemAvailable 11219 MiB.
3. Derivation of the sign (paper-level; group step proved, Peter-Weyl step conjectural pending a check of the dmat/rotor.py Wigner convention):
   (i) proved: z_a -> z_a^T on all four dynamic links (no link permutation) is an exact symmetry of K (Casimirs) and maps M(t0,t1) to M(t1,t0): b0, b1 are diagonal, so tr(z4 b1 z1^-1 b0)^T = tr(b0 z1^-T b1 z4^T) = tr(z4^T b0 (z1^T)^-1 b1), and tr(z_a z_{a+1}^-1) -> tr((z_{a+1}^-1 z_a)^T) is unchanged.
   (ii) in the Wigner basis D^s_{ab}(z^T) = (-1)^(a-b) D^s_{ba}(z) (small-d symmetry d_{m'm} = (-1)^(m-m') d_{mm'}, m - m' = a - b), giving the single-link map (s,a,b) -> (s,b,a) with sign (-1)^(a+b).
   (iii) proved (elementary): the product of the four link signs is (-1)^(sum_l (a_l - b_l)) = (-1)^((Q_L - Q_R)/2), constant on each charge block, so at the block-diagonal Z level the all-4 sign and the unsigned map agree (exactly what item 2 sees), while the K-real G' = L_psi[.] map after fixing the psi-link needs the 3 rest-link signs (A70). Status: numeric -> derived modulo (ii)'s convention check; not yet promoted to proved.
4. Branch B outcome (U(1)-false): no wider cube is certifiable from the A71 FFT; Q_1, Q_1', Q_2 stay open; the A71 square Q (>= 3.51e-6 at psi = pi/2) and cube Q x [0, pi/2] (>= 8.997e-8) are unchanged. Not done this round (time): the dm 1-node warm-start ADMM touch-up and the batched 2D-FFT block-loop benchmark.
Caveats: A64 eta_2D uses ||W||^2 = 4.1114; all numbers float (rigorous*) not arb; the item 1 design numbers are a model, not a bound.
Next (A73): a re-centred 2D Cauchy-FFT at dm = (pi/4+0.02, pi/4+0.02) with r = 0.020, N = 19 (~182 solves, about 2x A71 wall time, so the batched block loop comes first) to cover [pi/4, pi/4+0.04]^2 x [0, pi/2] using corners p1, e, e' (W_X) and de (already built, /tmp/ym35/a68/k_de; R = 16 fiber still needed); dm ADMM touch-up; check the rotor.py convention to promote item 3(ii).

## Addendum 73 (2026-12-12): W_X sign PROVED via z -> h z^T h^-1 (corrects A72 (ii)); p1 and dm R=16 fibers lifted (cube Q x [0,pi/2] LB 9.0e-8 -> 8.70e-7); Cauchy-FFT block-loop profile + fast path  [U(1)-false]

1. W_X sign (proved; numeric check a73_wigner.py/json, U(1)-false). Correction to A72 (ii): in the rotor/dmat convention D^s(g) = exp(-i alpha n.J) (Jx, Jz real symmetric, Jy imaginary antisymmetric) one has D^s(g^T) = D^s(g)^T EXACTLY, with NO sign (g^T has axis (nx,-ny,nz); numeric max err 7.9e-16 on s = 0,1,2; the signed variant fails, err 1.98). Same in the fastphi convention used by L_psi/G' (calibration P): phi(z^T)_{sab} = phi(z)_{sba} (err 0.0e+00; signed fails 2.82).
   The sign comes from the constant diagonal h = diag(i,-i): D^j(h) = diag(e^{i pi m}), so D_ab(h g h^-1) = (-1)^(a-b) D_ab(g) = (-1)^(a+b) D_ab(g) (err 0.0e+00), and the symmetry actually realised at the G' level is sigma: z -> h z^T h^-1 on all four links: phi(sigma z)_{sab} = (-1)^(a+b) phi(z)_{sba} (err 0.0e+00).
   Proof that sigma is the W_X symmetry: (i) class functions are invariant (tr(h X^T h^-1) = tr X), so K (Casimirs, tr(z_a z_{a+1}^-1)) is fixed (check 2.5e-16); (ii) h commutes with the diagonal b0, b1, so the A72 (i) computation goes through verbatim and M(t0,t1) -> M(t1,t0) (check 0.0e+00); (iii) the psi-link value q_psi = (sin psi,0,cos psi,0) is a real rotation matrix fixed by sigma for EVERY psi (err 0.0e+00), whereas z -> z^T alone sends psi -> pi - psi. Hence after fixing the psi-link, W_X acts on the 3 rest links by (s,a,b) -> (s,b,a) with sign (-1)^(a+b) and keeps psi: exactly the A70 signed rest-link swap and the A72 random-Z pattern (all-4 or none agree since the 4-link sign product is block-constant). Status: numeric (A70/A72) -> proved (paper-level algebra), U(1)-false.
2. Corner fibers R = 16 (64 cells, rigorous* (float), U(1)-false; warm-start ADMM CHK=4 ADAPT=0 K0=900 STOPLB=2e-6, budget 110-200 s/node; the fiber re-evaluates lambda_min along psi with the witnesses, so it is the certificate; chain73b.sh, scratch /tmp/ym35/a73):
   p1: psi = 0 node re-solved warm from m's psi=0 witness (A60 p1_0 had stalled at 8.09e-7 after 38 its): node LB 1.861e-6 -> fiber 1.6557e-06 (64/64; was 6.845e-7).
   dm = p1 + 0.02(1,1): nodes psi/pi = 0, 1/8, 3/16, 1/4 re-solved warm from m's witnesses (node LBs 1.476e-6, 2.110e-6, 2.357e-6, and psi = pi/4): fiber 1.3534e-06 (64/64; was 2.195e-7).
   de = p1 + 0.04(1,1) with e's 7-node witnesses UNCHANGED: fiber -7.413e-07, fails cells 0-4 (psi near 0; node lmin -6.2e-7 at psi = 0); 6 de nodes (psi/pi = 0..3/8) are being re-solved after this commit (not part of A73). e stays at +1.0370e-6 (A69).
   Cube Q x [0,pi/2], Q = [pi/4, pi/4+0.02]^2 (A70/A71 bilinear lemma, same S = 1.2596e-03, chord_2D = 1.2596e-07, 2 eta_2D = 3.533e-09, EIG 4e-15): corners p1 1.656e-06, m 9.991e-7, m' 9.991e-7 (W_X image, now proved), dm 1.353e-06 -> min corner 9.991e-7, certified lambda_min >= 8.6965e-07 (was 8.997e-8; 9.7x). S margin: certifies for any S < 9.96e-03 (was 2.16e-3).
3. Cauchy-FFT block loop (a73_cauchy2d_fast.py, numeric timing, A71 grid N0=14, N1=11, r=0.0105 at p_c, 78 points): old (A71 logic) vs fast (in-RAM B stack, all-point trig sum as one BLAS product E @ B_flat, Zm kept in RAM, no P.tmp round trip):
   block 19 (m=76): old 0.16 s (trig 0.069, T7 0.046, io 0.020, fft 0.025) vs fast 0.04 s -> 3.72x; Zhat max |diff| / max|Zhat00| = 4.3e-16 (< 1e-13); per-coefficient rel diff <= 3.8e-09 (small high-order coefficients at the rounding floor).
   block 28 (m=196): old 1.15 s (trig 0.573, T7 0.190, io 0.113, fft 0.273) vs fast 0.70 s -> 1.64x; Zhat max |diff| / max|Zhat00| = 2.2e-16 (< 1e-13); per-coefficient rel diff <= 4.3e-09 (small high-order coefficients at the rounding floor).
   block 31 (m=196): old 1.70 s (trig 0.611, T7 0.193, io 0.173, fft 0.723) vs fast 0.70 s -> 2.43x; Zhat max |diff| / max|Zhat00| = 2.4e-16 (< 1e-13); per-coefficient rel diff <= 1.1e-08 (small high-order coefficients at the rounding floor).
   T^7 microbench (4 ZGEMM, 1 thread): m = 942/1260/1468: 0.238/0.603/0.885 s; real 3M (Gauss) variant ratio 1.03/1.13/0.98 (no gain -> keep ZGEMM; 4 products is already minimal for x^7). Model: T7 ~ 601 s of the A71 loop (2375 s); the rest (~1773 s: file-backed per-point harmonic reads, trig axpys, P.tmp I/O, fft2) is the bottleneck, cut 3.11x by the fast path on measured blocks.
   Projection (model, not measured) for the h = 0.04 macro-cube FFT at dm (N0 = N1 = 19, r = 0.02, 181 distinct points): old path ~6024 s (1.7 h), fast path ~3253 s (0.9 h) (loop speedup 2.01x; L_psi stage unchanged).
Resources: all jobs serial under run18.sh (1 GiB AS, 1 thread, nice 19); peak RSS 804 MiB (ADMM), 757 MiB (benchmark), 359 MiB (fibers); MemAvailable 5.5-12.3 GiB (dips from other box processes).
Caveats: all float (rigorous*), not arb; A64 eta_2D uses ||W||^2 = 4.1114; fast path benchmarked only on blocks m <= 196 (Zm in RAM); blocks m > ~250 need the point-grouped streaming variant (one read per harmonic per group), not yet benchmarked, so the N = 19 projection extrapolates the measured non-T7 ratio; the A71 baseline wall included box contention. Next (A74): finish de (6 nodes) to >= 1e-6, then run the N = 19 macro-cube FFT at dm with the streaming fast path for [pi/4, pi/4+0.04]^2 x [0, pi/2] (needs S < ~2.5e-3 at min corner ~1e-6).
   A73 follow-up (same session, after commit 49affd08): de's 6 nodes psi/pi = 0, 1/16, 1/8, 3/16, 1/4, 3/8 re-solved warm from e's witnesses (psi = 0 node LB 1.563e-6, others 2.25e-6 .. 3.21e-6); de R = 16 fiber = +1.4429e-6 (64/64, chord 1.204e-7; rigorous* (float), U(1)-false). All four corners of the h = 0.04 macro-cube [pi/4, pi/4+0.04]^2 x [0,pi/2] are now >= +1.0e-6: p1 1.656e-6, e 1.037e-6, e' 1.037e-6 (W_X image of e, sign now proved), de 1.443e-6 -> min corner 1.037e-6, above the ~8.2e-7 design chord_2D (macro-cube FFT at dm still to run; not certified).

## Addendum 74 (2026-12-12): point-grouped streaming fast path; dm-centred 2D Cauchy-FFT (N = 20, r = 0.02); macro-square [pi/4, pi/4+0.04]^2 and macro-cube [pi/4, pi/4+0.04]^2 x [0, pi/2]  [U(1)-false]

Scripts (a18/): a74_cauchy2d_fast.py (A71 pipeline + fast path; A74_BENCH mode), a74_grid.py, a74_post.py. Results: a74_bench.json, a74_grid.json, a74_cauchy2d_dm.json, a74_post.json. Scratch /tmp/ym35/a74 (not committed; temporaries deleted).

1. Fast path (numeric (float) timing/accuracy, U(1)-false). Blocks with 43 m^2 16 B <= 2e8 (m <= 539): B stack in RAM, T for a group of points = B0 + E_+ @ B_flat + (conj(1/E) @ B_flat)^dagger (BLAS). Blocks m >= 586 (incl. b00, m = 1468): B_q^dagger written once to a contiguous file; per group of G = floor(1.5e8/(16 m^2)) points each B_q, B_q^dagger file is read once in column chunks and T_flat[group, cols] = [1, e_q, 1/e_q] @ [B0; B_q; B_q^dagger][:, cols] (one ZGEMM, K = 85). Downstream (Perron, T^7, P.tmp, chunked fft2, L_psi, bound) = A71 code verbatim.
   Benchmark vs the A71 point loop (14 x 11, r = 0.0105 at dm, 78 points, all 154 Zhat_ab compared by chunked fft2): m = 942 streaming ZGEMM: points phase 48.3 s -> 29.14 s (1.66x), max|dZhat|/max|Zhat00| = 3.001e-16; m = 476 in-RAM: 8.14 s -> 3.69 s (2.21x), 3.416e-16; first streaming variant (per-group axpys, superseded): 47.47 s -> 41.99 s (1.13x), bit-identical (0.0). fft2 per block unchanged (6.15 s at m = 942). The remaining time is T^7 (4 ZGEMM/point) + P.tmp I/O, so the end-to-end gain is ~1.3-2x, not more.
2. Grid choice (numeric design model, A72 model with A71 R/M_R; a74_grid.json): d = 0.02 is tail-dominated: S(17x17) ~ 1.3e-2, S(18x18) ~ 4.4e-3, S(19x19) ~ 2.06e-3 (tail 8.9e-4), so N = 20 (202 distinct points) chosen for margin (target S < 2.58e-3). Asymmetric grids are dominated: with r0 = r1 and W_X proved, S1 = sup||d1^2|| uses Zhat_ba and coefficients with b >= N1 do not exist, so S1(N0 x N1) is the Nmin x Nmin bound (19x15: S ~ 0.156; 19x17: S ~ 1.3e-2). r = 0.02 vs 0.0205/0.021: alias only (1e-6..3e-6 at N = 19), r = 0.02 kept.
3. dm-centred 2D Cauchy-FFT (rigorous* (float), U(1)-false): N0 = N1 = 20, r0 = r1 = 0.02, 202 of 400 points solved (conjugate pairing; preflight T_conj 3.452e-16, half-vs-full 4.068e-16, b00 Z level 1.033e-14, |lambda(conj z) - conj lambda(z)| 2.891e-15); center l0 = 2.964, g00 = 1.626; R_loc_2D(dm) = 0.09093 (own); R = 0.08638 (0.95 R_loc), M_R = 352.7; Perron max |lambda - l0| = 0.01498 <= D00(r) = 0.1625.
   Exact sup_psi ||L_psi Zhat_ab|| / r^(a+b) inputs (a >= 2, a + b <= 4): (2, 0): 2.093e-07; (2, 1): 6.543e-09; (2, 2): 2.36e-10; (3, 0): 3.665e-09; (3, 1): 1.545e-10; (4, 0): 3.081e-11. W_X direct check ||U_X L(Zhat_ab) U_X^T - L(Zhat_ba)||_op/||L(Zhat_ba)||_op: 4.728e-12, 8.655e-11.
   S = sup_{|x0|,|x1| <= 0.02, all psi} ||d0^2 G'_poly|| <= 0.001531 = exact 0.001139 + frob 0.0002771 + alias 1.062e-07 + tail 0.0001148; chord_2D = (0.04^2/4) S = 6.124e-07. Center check ||Zhat00 - Z(dm)||_F = 3.604e-15.
4. Macro-square [pi/4, pi/4+0.04]^2 at psi = pi/2 and macro-cube [pi/4, pi/4+0.04]^2 x [0, pi/2] (rigorous* (float), U(1)-false): corners p1 1.656e-06, e 1.037e-06, e' = W_X(e) 1.037e-06, de 1.443e-06 (R = 16 fibers, min over psi); min 1.037e-06 - EIG 4e-15 - 2 eta_2D 3.533e-09 - chord_2D 6.124e-07 -> lambda_min >= 4.212e-07 (CERTIFIED; S threshold 0.002584). The square uses the same fiber minima (conservative). Volume 4x the A73 cube Q x [0, pi/2].
5. Resources: maxrss 686 MiB (run18 1 GiB AS cap), wall 3588 s, min MemAvailable during run 10478 MiB; exit=0 end 2026-12-12T02:13:57-08:00 peakRSS_KiB=702668 memavail_MiB=11998. Large blocks: b72 m=1468 570.0s; b54 m=942 93.34s; b55 m=1172 173.9s; b56 m=942 90.0s; b63 m=1260 212.86s; b64 m=1260 212.24s.
Caveats: all float (rigorous*), not arb; A64 eta_2D uses ||W||^2 = 4.1114; the -tau/n shift is assumed t-independent; e' corner taken from e by the (proved) W_X symmetry, not re-solved; grid choice from a numeric model (the certified S is the computed one).



## Addendum 75 (2026-12-12, YM Bot) — global Δ_2D survey of the 2D transfer data; Sub-Cell Single-FFT Lemma + covering budget; e/e' corner lift, macro-cube LB ×1.96  [U(1)-false]

Scripts/JSON: computations/p2opp_tail_s4_2026_12_10/a18/{a75_delta_map.py,.json; a75_tiling.py,.json; a75_fiber_e_R16.json; a75_post.py,.json; chain75.sh}. Compute strictly serial via run18.sh (1 GiB AS, 1 thread, nice 19); peak RSS: Δ-map 503 MiB, ADMM 744 MiB, fiber 350 MiB; MemAvailable ≥ 9.7 GiB throughout.

**(i) Δ_2D survey (a75_delta_map.py; rigorous* (float) per point, U(1)-false; a SAMPLE of 15 points, not a sup/inf certificate).** Same harmonic sum (A61 A2d.bin, 85 harmonics), ν_q data and M_Z/M_R formula as the A74 CENTER step. Validation: the reference point dm reproduces A74 exactly (R_loc_2D = 0.0909284, M_R(0.95) = 352.679). Hermiticity of T(t) ≤ 1.1e-16 at every point.

| point | l0 | l1 | g00 | R_loc_2D | M_R(0.90) | M_R(0.95) | max_{b≠00}‖T_b‖/l0 |
|---|---|---|---|---|---|---|---|
| V(0,0) | 3.3965 | 1.6262 | 1.7703 | 0.0980 | 210.7 | 308.4 | 0.757 |
| V(π,0) | 1.4250 | 0.6193 | **0.8058** | **0.0478** | 265.2 | 382.2 | 0.628 |
| V(π/2,π/2) | 2.6478 | 0.7560 | 1.8918 | 0.1039 | 648.1 | **927.2** | 0.853 |
| (π/4,0) | 3.1291 | 1.4943 | 1.6348 | 0.0913 | 212.9 | 311.3 | 0.756 |
| (π/2,0) | 2.4761 | 1.1707 | 1.3055 | 0.0746 | 220.0 | 321.0 | 0.750 |
| (3π/4,0) | 1.7740 | 0.8149 | 0.9591 | 0.0562 | 236.6 | 343.3 | 0.729 |
| (π/8,π/8) | 3.2659 | 1.5567 | 1.7092 | 0.0950 | 213.4 | 311.9 | 0.772 |
| (π/4,π/4)=p1 | 2.9786 | 1.3510 | 1.6277 | 0.0910 | 241.1 | 348.6 | 0.808 |
| (3π/8,3π/8) | 2.7352 | 1.0463 | 1.6890 | 0.0940 | 358.4 | 508.5 | 0.841 |
| (3π/4,π/4) | 2.0541 | 0.6958 | 1.3583 | 0.0774 | 465.0 | 657.7 | 0.827 |
| (5π/8,3π/8) | 2.4748 | 0.7387 | 1.7361 | 0.0963 | 597.5 | 851.1 | 0.847 |
| (π/2,π/4) | 2.5673 | 1.0198 | 1.5475 | 0.0870 | 329.9 | 468.8 | 0.834 |
| (π/2,π/8) | 2.5042 | 1.1281 | 1.3761 | 0.0783 | 246.6 | 356.0 | 0.803 |
| (3π/8,π/8) | 2.8257 | 1.3067 | 1.5191 | 0.0856 | 230.8 | 335.0 | 0.796 |
| (5π/8,π/8) | 2.1663 | 0.9435 | 1.2228 | 0.0703 | 267.7 | 384.2 | 0.805 |

Findings: g00 > 0 and the Perron block dominates (other-block ratio ≤ 0.853) at every sample. R_loc_2D ranges over [0.0478, 0.1039]: it does NOT shrink at (0,0) or (π/2,π/2) (0.098, 0.104) but falls steadily along the t1 = 0 edge toward the vertex (π,0) (0.091 → 0.075 → 0.056 → 0.048), tracking g00 (0.81 at (π,0)). M_R(0.95) ranges over [308, 927], largest at the vertex (π/2,π/2) and along the anti-diagonal edge t0 + t1 = π (658–927). Worst vertex for radius: (π,0); worst for M_R: (π/2,π/2).

**(ii) Sub-Cell Single-FFT Lemma (proved, elementary) + design model (numeric), a75_tiling.py.** If one 2D polydisc Cauchy-FFT about p_c certifies S ≥ sup_{|x0|,|x1|≤d, ψ} max(‖∂0²G'_poly‖, ‖∂1²G'_poly‖) (∂1² by W_X on the diagonal, otherwise a second set of L_ψ norms), then for every axis-parallel sub-square C of side h' in the tile, the A70 lemma on C gives λ_min ≥ min_corners(C) LB − EIG − 2η_2D − (h'²/4)S, because the second-derivative sup over C is ≤ the sup over the tile. With an M×M subgrid (h' = 2d/M): chord_sub = d²S/M². Proof: the A70 lemma only uses C's corner values and the second-derivative sup over C. ∎
Model: S = core (measured A74 Taylor data; the |c_k| stay flat at ~2–3 for k ≤ 9, so the true analyticity radius is ≫ R_loc and the Cauchy majorant M_R/R^k is extremely pessimistic) + DFT noise + alias + Cauchy tail (M_R, R = 0.95 R_loc from (i)). Check: the model reproduces A74's S at d = 0.02 (1.53081e-3 vs 1.53088e-3). Cost model: 12.3 s per solved point (A74), +7 min L_ψ, +6 min for the extra ∂1² coefficients off the diagonal (0,2),(1,2),(0,3),(1,3),(0,4) (5 coefficients; no extra T^7 solves), ~10 min per corner (k-dir + 7-node ADMM + R=16 fiber; estimate). Chord target 4e-7.
Interior values (dm: R = 0.0864, M_R = 353):

| h=2d | N | r | points | S | M | chord_sub | tiles | corners | FFT h | corner h | total h |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 0.04 | 28 | 0.040 | 420 | 1.64e-3 | 2 | 2.0e-7 | 1638 | 6360 | 2698 | 1060 | 3758 |
| 0.06 | 36 | 0.047 | 684 | 2.43e-3 | 3 | 2.0e-7 | 750 | 6360 | 1910 | 1060 | 2970 |
| **0.08** | 48 | 0.054 | 1200 | 3.86e-3 | 4 | 3.9e-7 | 434 | 6360 | 1869 | 1060 | **2929** |
| 0.10 | 68 | 0.061 | 2380 | 6.11e-3 | 7 | 3.1e-7 | 286 | 12357 | 2383 | 2060 | 4443 |
| 0.12 | 100 | 0.068 | 5100 | 1.01e-2 | 10 | 3.6e-7 | 204 | 17452 | 3594 | 2909 | 6503 |

Worst case (pessimistic combination min R_loc = 0.0478 with max M_R = 927): only d ≤ 0.03 is feasible (d = 0.02: N = 52, 1404 points), and a uniform covering would take 9.3k h; h = 0.08–0.12 tiles cannot be used near (π,0). Conclusion (numeric): the best uniform covering is h = 0.08, M = 4, at ~2.9k serial hours (~4 months). Corners at a fixed 0.02 spacing (6360 R=16 fibers) are an irreducible ~1.1k h. Brute-force covering is therefore expensive. The big levers are (a) adaptive tile size (R_loc is ~0.09–0.10 on most of Δ), (b) corner LBs well above 1e-6, which allow a larger h_sub (corner count ∝ 1/h_sub²), and (c) a sharper tail (the true radius ≫ R_loc).

**(iii) e/e' corner lift (rigorous* (float), U(1)-false).** The e fiber (A69, +1.037e-6) was limited only by the ψ = 0 node (node λ_min 1.159e-6; the other nodes were ≥ 2.03e-6). Warm-start ADMM at ψ = 0 on k_e0.04 (CHK=4 ADAPT=0 K0=900, 110 s budget) gave a node LB of 1.612e-6. The R=16 refiber (64/64 cells, chord_pl 1.223e-7) gives **e fiber LB = +1.4894e-6** (was +1.0370e-6), and e' = W_X(e) has the same value.
**Macro-cube [π/4, π/4+0.04]² × [0, π/2]:** corners p1 1.6557e-6, e = e' 1.4894e-6, de 1.4429e-6 (now binding); the A74 S = 1.5309e-3 gives chord 6.124e-7, 2η_2D = 3.53e-9, EIG = 4e-15. **Certified λ_min ≥ +8.270e-7** (was +4.212e-7, ×1.96).

Caveats: the A64 ‖W‖² = 4.1114 caveat applies throughout; (i) is pointwise at 15 samples (a Δ-wide inf/sup still needs Lipschitz control of g00 between samples, or a denser grid); the (ii) budget is a model (the core coefficients are taken from dm, and fiber LBs ~1e-6 are assumed at all corners, which is unverified away from the p1 region, especially near (π,0) and the anti-diagonal edge).


## Addendum 76 (2026-12-12, YM Bot): distant Δ_2D probes I1 = (π/2, π/4) and V_π0 = (π, 0) (witness transfer fails, ADMM margins); tube/strip/Bernstein-ellipse lemma vs A75 polydisc covering  [U(1)-false]

Scripts/JSON: computations/p2opp_tail_s4_2026_12_10/a18/{chain76.sh, a76_strip_bound.py, a76_strip_bound.json, a76_probe.json}. Scratch /tmp/ym35/a76 (k-data, ADMM witnesses, fibers; NOT committed). All jobs strictly serial via run18.sh (1 GiB AS, 1 thread, nice 19). Peak RSS: texb 0.55 GiB, build25 0.61 GiB, ADMM 0.83 GiB, fiber 0.36 GiB. MemAvailable 10.4-12.2 GiB throughout.

**(i) Distant corners (rigorous* (float) for every stated LB, U(1)-false).** The k-data were built exactly as A67/A68 k_de: texb22.py (t0 = π/2 + TA, t1 = π/2 + TB) followed by build25.py with c = 0.715. I1: TA = 0, TB = −π/4. V_π0: TA = π/2, TB = −π/2. Measured cost: texb 42-43 s, build 102-114 s, R = 16 fiber 121-156 s, ADMM node 132-140 s.
- Witness transfer (e's A75 7-node witnesses, unchanged, R = 16, 64 cells): **I1 fiber LB = −4.159e-5** (0/64 cells positive; node λ_min −4.15e-5 … −3.65e-5). **V_π0 fiber LB = −8.514e-5** (0/64; node λ_min −8.50e-5 … −6.88e-5). A fixed witness from the p1 region does not transfer to either point; the transfer reach stays ~0.02-0.04 (A68/A73).
- Warm-start ADMM (CHK=4 ADAPT=0 K0=900 STOPLB=2e-6, 110 s budget, 15 iterations, stopped by budget):
  I1, ψ = π/2 (warm from p1_4): **LB = +2.171e-6**, UB = 4.204e-5 (positive node certificate). I1, ψ = 0 (warm from e's ψ=0): **LB = −1.224e-6**, UB = 3.621e-5 (not yet positive; still rising, rd ~ d = 4.2e-4).
  V_π0, ψ = π/2: **LB = −9.645e-6**, UB = 9.679e-5. V_π0, ψ = 0: **LB = −1.720e-5**, UB = 9.293e-5. Neither is positive within budget. The duality gap is ~1e-4 (2-3x I1's) and the residual d is ~1.5e-3 (3-4x).
- Refibers with the re-solved ψ = 0 and π/2 nodes (other 5 nodes still e's): I1 −4.10e-5 (1/64 cells; node values −1.22e-6 at ψ = 0, +2.17e-6 at π/2). V_π0 −8.51e-5 (0/64). Neither is certified.
Honest reading: UB is far above zero at both points (λ_min* ∈ [LB, UB], i.e. I1 ψ=π/2 ∈ [2.17e-6, 4.2e-5]; V_π0 ∈ [−9.6e-6, 9.7e-5] at ψ=π/2), so positivity is NOT refuted anywhere. I1 behaves like the p1 region (positive at π/2 after one warm solve). At V_π0 (R_loc smallest, g00 = 0.806) the warm start from p1 data is poor and 110 s is insufficient. A long ADMM / adaptive-ρ cold solve is needed before any margin claim. The "~1e-6 everywhere" assumption of the A75 budget is unverified at V_π0.

**(ii) Lemma A (tube cover; proved).** The A75 perturbation bound ‖T(x+w) − T(x)‖ ≤ D2op(|w|_∞) = Σ_q expm1(|q|_1 |w|_∞)‖A_q‖ holds for every real base point x and complex w. If a real grid x_j of sup-spacing 2s covers a real box B, then tube(B, η) = {x + w : x ∈ B, |w|_∞ ≤ η} ⊂ ∪_j polydisc(x_j, s + η). Hence G'_poly is analytic on the tube with ‖G'_poly‖ ≤ max_j M_R95(x_j) whenever s + η ≤ 0.95 R_loc_2D(x_j). The real half-width d of a tile is therefore NOT limited by R_loc: the A75 constraint d < R is an artefact of one centred polydisc. ∎
**Lemma B (Bernstein ellipse in the tube; proved).** The ellipse with foci ±d and semi-minor axis b lies within distance b of [−d, d]. Off the segment, the distance to the endpoint is (a − d c) ≤ b²/a < b, using a² = d² + b². Numeric check: max dist/b = 1.000. So E_η × E_η ⊂ tube(B, η), with ρ = (η + √(d²+η²))/d. ∎
Standard estimates (Trefethen ATAP 8.1/8.2, Banach-valued): |a_jk| ≤ 4Mρ^{−j−k}; interpolation error ≤ 2 × truncation; max|T_j''| = j²(j²−1)/3. Periodic analogue: |c_k| ≤ M e^{−|k|_1 η}.

**(iii) Sizing (numeric model, a76_strip_bound.json; tail target 2e-4, 12.3 s/point, +13 min L_ψ per tile).** 2D Chebyshev-strip tiles, total sampling hours for Δ_2D:

| scenario (η, s, M) | h=0.04 | 0.08 | 0.16 | 0.24 | 0.40 |
|---|---|---|---|---|---|
| interior (0.06, 0.02, 353) | 2821 (N=20) | 1518 (N=30) | **1286 (N=54)** | 1424 (N=82) | 1770 (N=140) |
| typical (0.05, 0.02, 650) | 3313 | 2122 | 1896 | 2186 | 2724 |
| worst (0.035, 0.01, 927) | 5058 | 3948 | 4108 | 4808 | 6145 |

Key finding (honest): N ≈ (d/η)·log(M/(η²·tail)), so the point density per unit area (~1.2e5-4.3e5) is essentially INDEPENDENT of the tile size. The strip removes d < R, but only the log factor and η set the cost. The gain over A75's 2929 h polydisc budget is at most ~2.3x (interior η), and there is none in the worst case.
Global trigonometric interpolation on the torus (strip η, using the 16-fold Δ symmetry, which is assumed and not verified for the sampling grid): interior 291 h (N = 1168/dim), typical 452 h, worst (η = 0.035) 1025 h. This is the cheapest option, but it needs g00 > 0 and the tube bound on the WHOLE torus (only 15 samples so far). η scan (M = 927): η = 0.1 → 101 h, 0.2 → 22 h, 0.3 → 9 h, 0.5 → 2.7 h. A larger certified analyticity strip is therefore the dominant lever. The A74 Taylor data (|c_k| ~ 2-3 flat to k = 9) suggest a true radius ≫ R_loc (conjectural).
Tube-cover data (real survey grid, 21.2 s/point measured A75): s = 0.02: 1638 points, 9.6 h; s = 0.01: 6360 points, 37 h (cheap).
What still scales with h: the model curvature core S_core(d) grows fast (1.4e-3 at d = 0.02, 3.5e-3 at 0.04, 2.1e-2 at 0.08, 0.38 at 0.2; model extrapolated from the dm Taylor data). Corner spacing is set by chord_sub = h_sub² S/4 ≤ 4e-7, so h_sub ≈ 0.032 (S = 1.53e-3) to 0.023 (S = 3e-3), i.e. 2480-4792 corners, independent of the FFT/Chebyshev choice. Corner hours with the measured A76 costs: full 7-node re-solve 873-1687 h; witness reuse (k-build + fiber only) 198-382 h; reuse + 2 re-solved nodes 489-945 h. Witness reuse requires a reach ≥ h_sub, but measured reach is only ~0.02-0.04 near p1 and 0 at I1/V_π0 from p1 witnesses, so reuse must be local (piecewise-constant per ~0.03 patch).
Caveats: float only (rigorous*), not arb; the A64 ‖W‖² = 4.1114 caveat applies; the budgets are models (M from 15 samples; S_core extrapolated); ADMM LBs at V_π0 are budget-limited, not converged.
Next (A77): long/cold adaptive-ρ ADMM at V_π0 (ψ = 0, π/2) and the I1 ψ = 0 node to get converged margins; a dense real survey grid (s = 0.02, ~10 h) to certify g00 > 0 / R_loc on all of Δ_2D (the tube lemma input); and an attempt at a sharper analyticity strip η (resolvent check at complex sample points) to cut the global-Fourier cost toward ≤ 100 h.

## Addendum 77 (2026-12-12, YM Bot): exact 16-fold torus symmetry; TRUE complex analyticity strip of the b00 Perron data (η_sing ∈ (0.5, 0.7), set at V_π0); converged-positive ADMM nodes at I1 ψ=0 and V_π0 ψ=0, π/2  [U(1)-false]

Scripts/JSON: computations/p2opp_tail_s4_2026_12_10/a18/{chain77.sh, a77_complex_strip.py, a77_complex_strip.json, a77_admm.json}. Scratch /tmp/ym35/a77 (ADMM witnesses L.bin/Zs.bin; NOT committed). All jobs strictly serial via run18.sh (1 GiB AS, 1 thread, nice 19). Peak RSS: ADMM 0.77-0.79 GiB (run18 sampler; 0.83 GiB ru_maxrss), strip 0.53 GiB. MemAvailable 8.6-12.3 GiB throughout.

**(i) Exact torus symmetry (algebra proved; numerics rigorous* (float), U(1)-false).** Every harmonic q of T has q0 + q1 even (85 harmonics, |q|_1 ≤ 12). Hence T(t + (π,π)) = T(t) exactly. The D4 signed permutations act as T(g t) = W_g T(t) W_g^T (A56 images; b00 = key (0,0) is mapped to itself). The symmetry group of T on T² = R²/2πZ² is therefore D4 ⋉ {0, (π,π)}, of **order 16**. That matches area(T²)/area(Δ_2D) = 4π²/(π²/4) = 16, so Δ_2D is a genuine fundamental domain. Numerical check at t = (0.73, 0.41): all 16 images give the same full b00 spectrum (1468 eigenvalues) with relative difference ≤ 9.97e-16, and ‖T(t+(π,π)) − T(t)‖_max/‖T‖_max = 1.09e-16. Negative control (t0 + π, t1): relative difference 0.416, so it is NOT a symmetry. The verified order is 16, not 32. (y → −y is T → T^† and preserves norms. Within each ray scan it is a separate conjugation symmetry.)

**(ii) True complex strip (numeric, U(1)-false).** b00 (m = 1468) is the worst M_Z block at all 15 A75 points. Z_00 = (1+c)P − (T/λ0)^7 is analytic wherever λ0 is simple and nonzero (T^7 is entire), so its only singularities are eigenvalue collisions of the non-Hermitian T(x+iy). I used rays y = η u (directions reduced by the stabiliser of x) with η ∈ {0, 0.1, 0.2, 0.3, 0.5, 0.7, 1.0}. At each point: λ0 by shift-invert continuation, complex gap_c (ARPACK, nearest 4), ‖P‖ = eigenvalue condition number, sup of ‖(ζ−T)^{-1}‖ on 4 points of |ζ−λ0| = gap_c/2, Kato radius R_loc_c, and M00 = ‖W‖²‖Z_00‖_F (Hutchinson, 16 probes). Check at η = 0: R_loc_c reproduces A75's R_loc_2D (0.0980, 0.0909, 0.0870, 0.1039, 0.0478).

| point | dir u | gap_c at η=0 / 0.3 / 0.5 / 1.0 | ‖P‖ at 0.3 / 0.5 / 1.0 | M00 at 0 / 0.3 / 0.5 / 1.0 |
|---|---|---|---|---|
| V_00 | (1,0) | 1.770 / 1.791 / 1.829 / 2.022 | 1.03 / 1.10 / 1.49 | 3.0 / 3.1 / 3.3 / 4.6 |
| V_00 | (1,1) | 1.770 / 1.816 / 1.916 / 2.795 | 1.08 / 1.28 / 4.33 | 3.0 / 3.2 / 3.8 / 12.6 |
| dm | (1,1) | 1.626 / 1.574 / 1.460 / 1.140 | 1.09 / 1.35 / 6.34 | 2.9 / 3.0 / 3.5 / 474 |
| dm | (1,−1) | 1.626 / 1.701 / 1.851 / 2.923 | 1.10 / 1.36 / 3.74 | 2.9 / 3.2 / 3.8 / 72 |
| I1 | (1,1) | 1.548 / 1.497 / 1.405 / 1.420 | 1.08 / 1.29 / 3.39 | 2.6 / 2.7 / 3.2 / 15.6 |
| I1 | (1,−1) | 1.548 / 1.622 / 1.772 / 2.815 | 1.12 / 1.42 / 6.00 | 2.6 / 3.0 / 3.8 / 26 |
| V_pp | (1,−1) | 1.892 / 1.990 / 2.181 / 3.339 | 1.13 / 1.43 / 4.74 | 3.0 / 3.2 / 4.0 / 16.2 |
| **V_π0** | (1,0) | 0.806 / 0.716 / 0.518 / 0.029 | 1.16 / 1.73 / 3.2 | 3.1 / 3.7 / 5.8 / 2.1e6 |
| **V_π0** | (1,1) | 0.806 / 0.686 / 0.420 / 0.000 | 1.39 / **10.3** / 124 | 3.1 / 4.4 / **73** / 6.9e7 |

The remaining rays (V_00 and dm (1,0), I1 (1,0)/(0,1), V_pp (1,0)/(1,1)) stay benign through η = 1.0: M00 ≤ 6.4 and ‖P‖ ≤ 2.4. At V_π0, |λ0| goes 1.425 → 1.23 (η = 0.5) → 0.22/0.11 (η = 0.7). Between η = 0.5 and 0.7 the Perron eigenvalue either hits a branch point or loses dominance (the continuation step is coarse, so it is not resolved which). By η = 1.0 along (1,1) the gap is 0 to 4 digits. So **η_sing ∈ (0.5, 0.7)** (numeric bracket, sampled rays only, b00 block only). It is set by the worst-radius vertex V_π0, as A75's R_loc suggested, but it is ~10× larger than R_loc = 0.048. The strip maximum relative to the real axis, max over rays of M00(η)/M00(0): **1.036 (η=0.1), 1.158 (0.2), 1.429 (0.3), 23.7 (0.5)**. min gap_c/|λ0| ≥ 0.521 up to η = 0.3. So A75's small R_loc was an artefact of the triangle-inequality D2op, not of a resolvent pole.

**(iii) Complex-boundary tube lemma (proved) + sizing (numeric).** Lemma A (A76) holds with a complex base point. If T(z_c) has an isolated λ0 and ‖ΔT‖ < 1/sup_{|ζ−λ0|=r}‖(ζ−T(z_c))^{-1}‖, the Riesz projector and Z_00 are analytic on the polydisc around z_c where D2op(|w|_∞) satisfies that bound (Kato). Polydiscs centred on a ladder of complex heights 0 → η therefore certify analyticity on the whole tube |Im t| ≤ η, without needing R_loc(x) > η. The maximum principle then bounds M on the distinguished boundary. Sizing (16-fold symmetry, conjugation halving, M_model = 927 × measured strip ratio, a76 four_N tail 2e-4, 12.3 s/point; certification centres at sup-spacing 2s, s = 0.95 R_loc_c,min/√2, ~24 s/centre):

| η | M_model | N/dim | Fourier h | min R_loc_c (≤η) | cert centres | cert h | total h |
|---|---|---|---|---|---|---|---|
| 0.1 | 960 | 688 | 101 | 0.0374 | 7.7e3 | 52 | **153** |
| 0.2 | 1073 | 320 | 22 | 0.0269 | 1.2e5 | 774 | 796 |
| 0.3 | 1325 | 208 | 9.2 | 0.0170 | 1.6e6 | 1.1e4 | — |

Honest reading: the analyticity strip is wide (η ≈ 0.3-0.5 with M within 1.4× of real, and η = 0.3 would cost only ~9 h of Fourier sampling). The new bottleneck is certifying that strip. The Kato radius still uses the crude D2op, so R_loc_c shrinks with height (0.048 → 0.017 at V_π0 by η = 0.3), and the 4D centre count grows like (η/R)². Best combined budget now: **~153 h at η = 0.1** (vs 1025 h worst-case in A76 and 2929 h in A75), plus corners.

**(iv) ADMM continuations (rigorous* (float) LB, U(1)-false).** Settings: a60_admm.py with ADAPT=1 (adaptive ρ, 3e-4 → 0.019-0.077), CHK=4, K0=900, warm L+Z from the A76 nodes, budgets 230/290/290 s.
- **I1 ψ = 0: LB = +1.360e-6** (was −1.224e-6), UB 1.442e-5, 20 iterations, d 8.5e-5.
- **V_π0 ψ = π/2: LB = +2.378e-6** (was −9.645e-6), UB 2.683e-5, 31 iterations.
- **V_π0 ψ = 0: LB = +1.335e-6** (was −1.720e-5), UB 2.588e-5, 32 iterations. (Iteration 23 dipped to 5.3e-7; the best certificate is kept.)

All three nodes are now positive certificates, with duality gaps of ~1.3e-5 to 2.5e-5 (not converged; the true λ_min* lies in [LB, UB]). Adaptive ρ was decisive. These are node certificates, not R = 16 fibers: refibers at I1/V_π0 still need all 7 ψ-nodes re-solved, since e's witnesses do not transfer (A76).

Caveats: everything is float (rigorous*), not arb. The A64 ‖W‖² = 4.1114 caveat applies. (ii) uses sampled rays (not all of |Im| ≤ η) and the b00 block only (other blocks enter M_Z in quadrature and are unmeasured off the real axis); the Hutchinson Frobenius estimate and the power-iteration resolvent norms are numeric estimates. The η_sing bracket is coarse (0.2 steps). The cert-centre model is a 4D box count, not a construction.
Next (A78): (a) replace D2op in the complex-centre Kato step with a sharper perturbation bound: exact ‖T(z_c + w) − T(z_c)‖ on small polydiscs via derivative norms, or interval evaluation at the complex centre. This raises R_loc_c and makes η = 0.3 certifiable (~9 h Fourier). (b) Refine η_sing at V_π0 (0.02 steps, full spectrum) and scan more rays around (π,0). (c) Solve the remaining 5 ψ-nodes at I1 and V_π0 with adaptive ρ and refiber at R = 16.

---

## Addendum 78 (2026-12-12): Local-Taylor sharp complex-centre certification radius; full R = 16 fiber at the worst-radius vertex V_π0 = (π, 0)  [U(1)-false]

Scripts / data: computations/p2opp_tail_s4_2026_12_10/a18/{a78_sharp_cert.py, a78_sharp_cert.json, a78_vpi0_fiber.json, chain78.sh, chain78b.sh}; scratch /tmp/ym35/a78 (not committed).
Resources: strictly serial under run18.sh (1 GiB AS cap, 1 thread, nice 19). Peak RSS 783 MiB (ADMM nodes), 359 MiB (fiber), 504 MiB (a78_sharp_cert). MemAvailable 5.5–12.2 GiB (other box load dipped it to ~5.5 GiB at one point during the sharp-cert run).

### (1) Local-Taylor Perturbation Lemma (proved, U(1)-false)
For T(z) = Σ_q A_q e^{iq·z}, z = x + iy, and complex w with |w|_∞ ≤ r: T(z+w) − T(z) = Σ_q A_q e^{iq·z}(e^{iq·w} − 1), |e^{iq·z}| = e^{−q·y}, |q·w| ≤ |q|_1 r, and |e^ζ − Σ_{k<n} ζ^k/k!| ≤ e^{|ζ|} − Σ_{k<n}|ζ|^k/k!. Hence
- Δ_1(r) = r(‖∂_0T(z)‖ + ‖∂_1T(z)‖) + Σ_q ‖A_q‖ e^{−q·y}(e^{|q|_1 r} − 1 − |q|_1 r),
- Δ_2(r) = Δ_1-linear term + (r²/2)(‖∂_00T‖ + 2‖∂_01T‖ + ‖∂_11T‖) + Σ_q ‖A_q‖ e^{−q·y}(e^s − 1 − s − s²/2), s = |q|_1 r,
both bound ‖T(z+w) − T(z)‖ (the linear term i(q·w) = w_0(iq_0) + w_1(iq_1) is kept in exact phase-cancelled operator norms ∂_jT(z) = Σ iq_j e^{iq·z}A_q).
**Correction to A77 (honest):** the A77 code's D2op(r) = Σ‖A_q‖(e^{|q|_1 r} − 1) omitted the centre weight e^{−q·y}; it is NOT a valid bound off the real axis. The valid triangle-inequality bound is Δ_cc(r) = Σ‖A_q‖e^{−q·y}(e^{|q|_1 r} − 1). A77's crude radii were therefore optimistic by up to (0.0170/0.0142)^4 ≈ 2.1× in centre count at η = 0.3. Both are reported below.
Kato step as in A77: r_cert = sup{r : Δ(r) < 1/sup_ζ ‖(ζ − T(z))^{-1}‖}, contour |ζ − λ0| = gap_c/2; the resolvent sup is the same 4-point, 5-step inverse-power estimate as A77 (numeric, a lower estimate of the sup, so r_cert is numeric, not rigorous). ∂-norms: Lanczos on the Gram operator (numeric), matching dense Gram eigh to ≤ 1e-15 relative at all 5 η = 0 centres.

### (2) Complex-tube symmetry (rigorous* (float) check of proved algebra, U(1)-false)
At z = (0.73 + 0.13i, 0.41 − 0.07i): T(x − iy) = T(x + iy)^† entrywise to 9.7e-17 rel; all 16 complexified maps g(x+iy) = (Ax+b) + iAy (D4 × {0, (π,π)}) preserve tr T, tr T², tr T³, ‖T‖_F, ‖T‖_2 to ≤ 2.4e-14 rel (16/16); control (x_0 + π, x_1) fails (0.80 rel). So the 32-element group G × {conj} acts on T² × [−η, η]², and Δ_2D × ([0, η] × [−η, η]) is a fundamental domain: exactly 1/32 of the tube (what the A77 sizing already assumed).

### (3) Sharp vs crude r_cert on b00 (numeric, U(1)-false; min over the A77 rays at each point)
| point | η | r_crude (A77 code) | r_crude corrected | r_sharp1 | r_sharp2 | (r_sharp/r_A77)^4 | vs corrected |
|---|---|---|---|---|---|---|---|
| V_00 | 0 / 0.1 / 0.2 / 0.3 | .0980/.0971/.0933/.0862 | .0980/.0953/.0865/.0725 | .185/.176/.156/.127 | .225/.211/.183/.145 | 27.6/22.2/14.7/7.9 | 27.6/24.0/19.9/15.8 |
| dm | same | .0909/.0832/.0741/.0639 | .0909/.0816/.0686/.0536 | .169/.155/.134/.107 | .205/.187/.160/.125 | 25.7/23.0/16.5/9.0 | 25.7/24.8/22.4/18.2 |
| I1 | same | .0870/.0794/.0708/.0610 | .0870/.0779/.0655/.0511 | .169/.156/.137/.108 | .210/.194/.167/.124 | 33.8/30.1/20.9/11.9 | 33.8/32.5/28.5/24.0 |
| V_pp | same | .1039/.1024/.0837/.0725 | .1039/.1005/.0775/.0609 | .202/.191/.149/.115 | .252/.235/.178/.131 | 34.7/27.5/20.5/10.8 | 34.7/29.7/27.9/21.7 |
| V_π0 | same | .0478/.0375/.0269/.0170 | .0478/.0367/.0249/.0142 | .129/.107/.080/.051 | .175/.144/.105/.064 | 180/207/230/194 | 180/215/272/344 |
At η = 0 the crude radius equals the A75 R_loc_2D (0.0478 at V_π0), as it should. Second order (Δ_2) beats first order everywhere; the gain is largest at the worst vertex V_π0, where the crude bound wasted the most phase cancellation (‖∂_jT‖ ≈ 0.81 vs Σ|q_j|‖A_q‖ much larger).

### (4) Updated budget (numeric model; A77 Fourier hours, A77 tube-centre formula with r → global min over the sampled centres, conj + 16-fold reduction)
| η | Fourier h (A77) | cert h: A77 reported | crude corrected | sharp1 | sharp2 | **total (Fourier + sharp2 cert)** |
|---|---|---|---|---|---|---|
| 0.1 | 101.0 | 52.1 | 55.9 | 0.78 | 0.24 | **101.2 h** |
| 0.2 | 21.8 | 773.6 | 1067 | 9.9 | 3.4 | **25.2 h** |
| 0.3 | 9.2 | 10 860 | 22 607 | 130.6 | 56.1 | **65.3 h** |
The certification grid is no longer the bottleneck at η ≤ 0.2; the best total is now **η = 0.2 at ~25 h** (was ~153 h at η = 0.1 in A77). Caveats: min r is over sampled rays/points (V_π0 along (1,1) binds), not a proved inf over the tube; the resolvent sup is numeric; Fourier hours inherit A77's M model (927 × M00 ratio) and the 2e-4 tail target.

### (5) Refined η_sing at V_π0 along (1,1) (numeric, U(1)-false)
Continuation of λ0 for η = 0.3, 0.4, 0.45, …, 0.75: gap_rel 0.530, 0.491, 0.461, 0.416, 0.344, 0.237, 0.163, 0.131, 0.115; eigenvalue condition number ‖P‖ 1.39, 1.99, 2.65, 4.00, 7.46, **13.3 (η = 0.60)**, 10.5, 8.4, 7.5. ‖P‖ peaks at η ≈ 0.60 and then falls with no exact collision on the ray, so this looks like an avoided crossing with a branch point slightly off the ray. Nearest-singularity estimate: **η_sing ≈ 0.55–0.65** along (1,1) (refines A77's (0.5, 0.7)). λ0 stays simple and well isolated (‖P‖ ≤ 4) for η ≤ 0.5.

### (6) Off-real sub-leading block (block 80, m = 1260, the A75 argmax_other_block at V_π0 and dm; numeric/rigorous* (float), U(1)-false)
- V_π0: ρ(T_80)/|λ0| = 0.628 (η = 0) → 0.635, 0.646 (η = 0.2, 0.3 along (1,0)), 0.642 (η = 0.2 along (1,1)); ‖T_80‖/|λ0| ≤ 0.674; ‖(T_80/λ0)^7‖_F / ‖Z_00‖_F = 0.076 → 0.080–0.085.
- dm: ρ/|λ0| = 0.810 → 0.811–0.817; ‖T_80‖/|λ0| ≤ 0.883 (η = 0.3, (1,−1)); ratio of Z norms 0.32 → 0.31–0.35.
So off the real axis b00 still dominates (sub-leading block ≤ 0.35 of ‖Z_00‖_F), and λ0 stays separated from block 80's spectrum by a ≥ 18% margin up to η = 0.3. (Exact Frobenius norms; this checks one block, not all of them.)

### (7) Full R = 16 fiber at V_π0 = (π, 0) — CERTIFIED (rigorous* (float), U(1)-false)
The remaining 5 ψ-nodes were solved with adaptive-ρ ADMM (ADAPT=1, STOPLB = 2.2e-6), warm-started by continuation from the nearest solved V_π0 node:
| ψ/π | 0 (A77) | 1/16 | 1/8 | 3/16 | 1/4 | 3/8 | 1/2 (A77) |
|---|---|---|---|---|---|---|---|
| LB | 1.335e-6 | 4.577e-6 | 4.304e-6 | 2.891e-6 | 2.260e-6 | 4.254e-6 | 2.378e-6 |
| UB | 2.59e-5 | 1.05e-4 | 9.33e-5 | 9.18e-5 | 8.82e-5 | 9.77e-5 | 2.68e-5 |
| iters | 32 | 3 | 3 | 3 | 7 | 3 | 31 |
The R = 16 piecewise-linear fiber gives **fiber_LB = +1.2416e-6, 64/64 cells positive**, chord_pl = 9.35e-8, sup|∂²G| bound 1.24e-3, binding cell 0 (ψ = 0 end). So the worst-radius vertex of Δ_2D now has a full ψ-fiber certificate, at a margin comparable to the 3D interior cube corners (1.44–1.66e-6). The early-stopped nodes have large duality gaps, because STOPLB stops each node as soon as it is good enough, not at the optimum.

### Caveats
Everything here is float (rigorous*), not arb. The A64 ‖W‖² = 4.1114 caveat applies. The fiber is at a single 2D point (no 2D Cauchy neighbourhood yet). r_cert and the budgets are numeric (sampled rays, numeric resolvent sup); the Local-Taylor lemma itself is proved.

### Next (A79)
(a) Make the Kato step rigorous: exact σ_min(ζ − T(z)) on a certified contour (dense SVD at contour points plus a Lipschitz bound in ζ), so r_cert becomes rigorous* (float). (b) Pilot the η = 0.2 global Fourier + sharp2 certification on one Δ_2D sub-cell next to V_π0 to measure true per-centre cost against the ~25 h model. (c) A 2D Cauchy/Taylor neighbourhood around V_π0 using the new fiber (like the A71/A74 cubes), and fibers at 1–2 more A75 survey points (E0(3π/4, 0), Ea(3π/4, π/4)).

## Addendum 79 (2026-12-12): rigorous* contour-resolvent Kato radius (Weyl Lipschitz lemma), true M_strip, full R = 16 fiber at I1, witness-reuse reach test at V_π0  [U(1)-false]

Scripts / data: computations/p2opp_tail_s4_2026_12_10/a18/{a79_rigorous_cert.py, a79_rigorous_cert.json, a79_post.py, a79_i1_fiber.json, a79_vnear_reuse.json, chain79a.sh, chain79b.sh}; scratch /tmp/ym35/a79 (not committed).
Resources: strictly serial under run18.sh (1 GiB AS cap, 1 thread, nice 19). Peak RSS 835 MiB (ADMM nodes), 359 MiB (fibers), 587 MiB (k-builds), 404 MiB (a79_rigorous_cert). MemAvailable 4.2–12.0 GiB (dips to 4.2–5.4 GiB were other box load).

### (1) Weyl Contour Lemma (proved, U(1)-false) and rigorous* Kato radius
σ_min(ζ − T) is 1-Lipschitz in ζ (Weyl). With M_ζ equispaced samples on Γ = {λ0 + ρe^{iθ}}, every ζ ∈ Γ is within chord 2ρ sin(π/(2M_ζ)) of a sample (note: this, not ρ sin(π/M_ζ), is the correct chord; the two differ by cos(π/2M_ζ)), so inf_Γ σ_min ≥ s_rig := min_k σ_min(ζ_k − T(z)) − 2ρ sin(π/(2M_ζ)) − 10 m ε(‖T‖_F + |λ0| + ρ). σ_min by dense LAPACK SVD at every sample (rigorous* float); derivative norms by dense Gram eigh (upper bounds, rigorous* float); Δ_2 = A78 Local-Taylor lemma. Eigenvalue count inside Γ checked by full dense eigvals at V_π0, η = 0.2: exactly 1 (stable, since σ_min ≫ ε‖T‖ on Γ). ρ = gap_c/2 as in A78, M_ζ = 16.
| V_π0, ray (1,1), η | 0 | 0.1 | 0.2 | 0.3 |
|---|---|---|---|---|
| min_k σ_min (16 samples) | 0.4029 | 0.3109 | 0.2209 | 0.1380 |
| A78 1/sup_res (4 pts, inverse power) | 0.4029 | 0.3116 | 0.2209 | 0.1380 |
| s_rig (after Lipschitz loss) | 0.3239 | 0.2332 | 0.1469 | 0.0707 |
| r_sharp2_rig (rigorous*) | **0.1505** | **0.1156** | **0.0745** | **0.0343** |
| A78 r_sharp2 (numeric) | 0.1751 | 0.1440 | 0.1049 | 0.0636 |
So A78's sampled resolvent estimate was accurate at the sample points (the minimum sits at a sampled angle), but the sup over the whole circle is not sampled: the Lipschitz loss 2ρ sin(π/32) ≈ 0.196ρ ≈ 0.074 is large relative to σ_min at η ≥ 0.2, so the rigorous radius is 0.71× (η = 0.2) and 0.54× (η = 0.3) of A78's. Measured cost per centre under run18.sh: build (T + 5 derivatives) 9–24 s, λ0 0.2–0.9 s, 5 dense norms ~5 s, 16 SVDs 25–38 s (1.6–2.4 s each), so 40–67 s per centre (median 45.1 s; A78 assumed 24.2 s). Only V_π0 was benchmarked: the wall cap stopped the run before V_pp/dm/I1/V_00. In A78 V_π0 was binding at every η by ≥ 1.5×, so the sizing below uses V_π0 only. That is a sampled inf, not a proved inf over the tube.

### (2) True M_strip (numeric for the all-block part; b00 exact float)
M00 = ‖W‖²‖Z00‖_F, exact dense powers, at V_π0 (1,1): 2.94 / 3.03 / 3.35 / 4.10 at η = 0 / 0.1 / 0.2 / 0.3. All blocks at V_π0, η = 0.2 (Hutchinson, 8 probes, for the other blocks): M_all = 3.40, all/b00 = 1.014. **So the true M_strip(0.2) is ≈ 3.4 at the binding point, about 270× below the A75 polydisc bound 927** (which came from the crude Kato P-bound ≈ 18 and the crude F7 bound). The model uses M_true = max sampled M00 × 1.014 × 1.25 safety = 3.84 / 4.25 / 5.19 (η = 0.1 / 0.2 / 0.3). Caveat: the max over x is sampled at one point here (A77 had the real M00 max ≈ 3.1 over its 5 points).

### (3) Updated budget (numeric model: a77 four_N, tail 2e-4, 16-fold symmetry, SEC_PT 12.3 s; cert = A78 ncent with r_sharp2_rig and the measured 45.1 s/centre)
| η | N/dim (M_true) | N/dim (M = 927 model) | Fourier h | cert centres | cert h | **total** |
|---|---|---|---|---|---|---|
| 0.1 | 560 | 688 | 66.9 | 85 | 1.1 | **68.0 h** |
| 0.2 | 256 | 320 | 14.0 | 1 964 | 24.6 | **38.6 h** |
| 0.3 | 160 | 208 | 5.5 | 97 976 | 1 228 | 1 233 h |
The log dependence on M is weak (N drops only ~20%), so the 270× smaller M saves ~1.6× on Fourier hours. The rigorous radius plus the measured centre cost raise cert hours at η = 0.2 from 3.4 h to 24.6 h. **Net best: ~39 h at η = 0.2** (A78's numeric model said 25 h). η = 0.15/0.25 were not run (wall cap). Cheap wins: larger M_ζ (32 halves the loss for 2× SVDs), or an arc-adaptive Lipschitz refinement only near the minimising angle.

### (4) Full R = 16 fiber at I1 = (π/2, π/4): CERTIFIED (rigorous* (float), U(1)-false)
Adaptive-ρ ADMM (ADAPT=1, STOPLB 2.2e-6, warm continuation from the nearest I1 node):
| ψ/π | 0 (A77) | 1/16 | 1/8 | 3/16 | 1/4 | 3/8 | 1/2 (A76) |
|---|---|---|---|---|---|---|---|
| LB | 1.360e-6 | 2.201e-6 | 2.653e-6 | 2.811e-6 | 1.533e-6 | 2.006e-6 | 2.171e-6 |
| iters | – | 3 | 3 | 3 | 11 (270 s cap) | 11 (270 s cap) | – |
R = 16 piecewise-linear fiber: **fiber_LB = +1.2739e-6, 64/64 cells positive**, chord_pl = 8.61e-8.

### (5) Witness-reuse reach test at V_π0 (rigorous* (float), U(1)-false; V_π0's 7 A77/A78 nodes, ZERO ADMM iterations)
- V_near = (π − 0.04, 0.02) (distance 0.0447): fiber_LB = **−2.770e-7**, 59/64 cells positive (fails at cells 23, 24, 31–33, around ψ ≈ 3π/16 and π/4).
- V_near = (π − 0.02, 0.01) (distance 0.0224): fiber_LB = **+1.1457e-6, 64/64 positive** (chord 9.40e-8).
So pure witness reuse at the hardest vertex reaches between 0.022 and 0.045 in t. The measured cost of a reuse corner is k-build ≈ 3.6 min + fiber ≈ 2.3 min, about 6 min per corner, with no ADMM.

### Caveats
Float (rigorous*), not arb. The A64 ‖W‖² = 4.1114 caveat applies. r_sharp2_rig is rigorous* at the sampled centres only. M_true and the budgets are numeric (sampled points; Hutchinson for the non-b00 blocks). Fibers are at single 2D points.

### Next (A80)
(a) Arc-adaptive contour (M_ζ 32–48 near the minimising angle) to recover ~1.3× in r at η = 0.2, and the remaining 4 points plus η = 0.15/0.25 to locate the true optimum. (b) Reuse-reach bisection at V_π0 (δ ≈ 0.03) and a 1-node touch-up at (π − 0.04, 0.02) (fail cells near ψ = π/4) to set the corner spacing. (c) Pilot one η = 0.2 Fourier sub-cell next to V_π0.

## Addendum 80 (2026-12-12): Cholesky-verified σ_min + arc-adaptive Weyl contour (sharp2 Kato radius at 5 points, η ∈ [0, 0.3]); V_π0 witness reuse: 2-node touch-up at d = 0.045, pure reuse at d = 0.034  [U(1)-false]

Scripts / data: computations/p2opp_tail_s4_2026_12_10/a18/{a80_chol_cert.py, a80_chol_cert.json, a80_post.py, a80_reuse.json, a80_audit_gen.py, chain80.sh}; scratch /tmp/ym35/a80 (not committed).
Resources: strictly serial under run18.sh (1 GiB AS cap, 1 thread, nice 19). Peak RSS (MiB): a80_chol 538, admm80_Vn04_q3 713, admm80_Vn04_q5 735, build80_Vn03 552, build80_Vn04 570, fiber80_Vn03 350, fiber80_Vn04_t1 350, fiber80_Vn04_t2 350, p80 3, texb80_Vn03 539, texb80_Vn04 512. MemAvailable 6.5–12.2 GiB during the run (dips were other box load).

### (1) Two proved lemmas (U(1)-false)
**Cholesky lower-bound lemma (proved; rigorous* (float) in use).** For A = ζI − T(z) and c > 0: if fl(A^H A) − c²I has a float Cholesky factor U, then by the standard backward-error bounds (Higham Thm 10.3 for Cholesky, γ-bound for the Gram product, plus the diagonal-shift rounding) A^H A − c²I ⪰ −δ I with δ = γ(‖A‖_F² + ‖U‖_F²) + ε(‖A‖_F² + √m c²), γ = 2γ_{m+2} (generous complex constant), so σ_min(A) ≥ √(c² − δ). c is set just below an inverse-iteration estimate, c = est·(1 − τ) with τ = 1e-5 (τ × 10 after a failed factorisation). The cost per node is one zherk, two zpotrf and 12 triangular solves.
**Arc-adaptive Weyl contour lemma (proved).** σ(ζ) = σ_min(ζ − T) is 1-Lipschitz. On an arc of angular width D from ζ_k to ζ_{k+1} of Γ = {λ0 + ρe^{iθ}}, the point at angle φ is at chord 2ρ sin(φ/2) from ζ_k and 2ρ sin((D − φ)/2) from ζ_{k+1}. So σ ≥ max(g1, g2), with g1 = s_k − 2ρ sin(φ/2) decreasing and g2 = s_{k+1} − 2ρ sin((D − φ)/2) increasing, and for any bisection bracket lo ≤ hi of g1 − g2, inf_arc σ ≥ min(g1(hi), g2(lo)). This dominates the one-sided bound min(s_k, s_{k+1}) − 2ρ sin(D/4). The midpoint geometry was checked: at the arc midpoint the chord to the nearer endpoint is 2ρ sin(D/4), which for uniform M gives 2ρ sin(π/(2M)), the A79 formula. Greedy refinement bisects the worst arc, starting from 8 uniform nodes, up to 40 nodes. s_rig then also subtracts the A79 float term 10mε(‖T‖_F + |λ0| + ρ). Sanity test on a random 60×60 matrix: s_arc = 0.01447 ≤ the true min 0.01817 over 4000 dense SVD samples.

### (2) Benchmark at V_π0, (1,1), η = 0.2, 16 uniform nodes (rigorous* (float))
Dense SVD 1.52 s/node vs Cholesky certificate 0.51 s/node (**3.0× faster**). The estimate matches LAPACK σ_min to 4.8e-12. The certified lower bound sits 2.2e-06–3.5e-06 below σ_svd: this is the deliberate τ = 1e-5 back-off, while δ itself is ~1e-11 a priori (the a posteriori residual is smaller still). So it is not a 1e-12 match, but it is a strictly valid lower bound and negligible against the chord losses (~1e-2). The build of T plus 5 derivatives (8–36 s) is now the dominant fixed cost.

### (3) r_sharp2_chol (rigorous* (float) at the sampled centres; greedy 40-node contour)
| point | ray | η | ρ | min node σ (cert) | s_rig | **r_sharp2_chol** | r (no Lipschitz loss) | A79 r_rig | A78 r (numeric) | M00 | fixed s | s/node |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| V_pi0 | (1,1) | 0.00 | 0.4029 | 0.3695 | 0.3633 | **0.1632** | 0.1651 | 0.1505 | 0.1751 | 2.940 | 13.3 | 0.40 |
| V_pi0 | (1,1) | 0.10 | 0.3966 | 0.3109 | 0.3041 | **0.1415** | 0.1438 | 0.1156 | 0.1440 | 3.032 | 12.8 | 0.39 |
| V_pi0 | (1,1) | 0.15 | 0.3886 | 0.2653 | 0.2609 | **0.1235** | 0.1250 | – | – | 3.157 | 13.0 | 0.38 |
| V_pi0 | (1,1) | 0.20 | 0.3772 | 0.2208 | 0.2165 | **0.1032** | 0.1049 | 0.0745 | 0.1049 | 3.354 | 13.0 | 0.74 |
| V_pi0 | (1,1) | 0.25 | 0.3621 | 0.1781 | 0.1739 | **0.0824** | 0.0841 | – | – | 3.650 | 41.1 | 0.72 |
| V_pi0 | (1,1) | 0.30 | 0.3430 | 0.1379 | 0.1339 | **0.0619** | 0.0636 | 0.0343 | 0.0636 | 4.097 | 23.1 | 0.65 |
| dm | (1,1) | 0.20 | 0.8021 | 0.6463 | 0.6270 | **0.1564** | 0.1600 | – | – | 3.049 | 17.3 | 1.05 |
| dm | (1,1) | 0.25 | 0.7955 | 0.5992 | 0.5863 | **0.1409** | 0.1432 | – | – | 3.118 | 16.1 | 0.37 |
| I1 | (1,-1) | 0.20 | 0.7898 | 0.6561 | 0.6198 | **0.1549** | 0.1616 | – | – | 3.090 | 14.2 | 0.40 |
| I1 | (1,-1) | 0.25 | 0.7991 | 0.6159 | 0.5964 | **0.1392** | 0.1427 | – | – | 3.181 | 14.3 | 0.37 |
| V_pp | (1,-1) | 0.20 | 0.9674 | 0.7388 | 0.7204 | **0.1746** | 0.1777 | – | – | 3.098 | 14.5 | 0.36 |
| V_pp | (1,-1) | 0.25 | 0.9798 | 0.6843 | 0.6708 | **0.1520** | 0.1542 | – | – | 3.193 | 14.6 | 0.37 |
| V_00 | (1,1) | 0.20 | 0.8947 | 0.7651 | 0.7501 | **0.1689** | 0.1713 | – | – | 3.033 | 14.9 | 2.08 |
| V_00 | (1,1) | 0.25 | 0.9005 | 0.7905 | 0.7421 | **0.1547** | 0.1621 | – | – | 3.091 | 13.2 | 0.39 |
| V_pi0 | (1,0) | 0.20 | 0.3835 | 0.2711 | 0.2665 | **0.1264** | 0.1280 | – | – | 3.132 | 15.2 | 0.35 |
| V_pi0 | (1,0) | 0.25 | 0.3721 | 0.2381 | 0.2338 | **0.1122** | 0.1138 | – | – | 3.256 | 14.4 | 0.38 |

The arc-adaptive contour recovers almost the whole Lipschitz loss: r_sharp2_chol is within ~2–3% of the no-loss radius and essentially matches A78's numeric radius, which is now rigorous*. The minimum sits at θ = π (toward the nearest other eigenvalue) at every η > 0 at V_π0. Measured 5-point M_strip (b00 exact float, sampled on the boundary ray): max M00 = 2.94 (η=0.00), 3.03 (η=0.10), 3.16 (η=0.15), 3.35 (η=0.20), 3.65 (η=0.25), 4.10 (η=0.30).

### (4) Updated budget (numeric model: A79 four_N with M_true = max sampled M00 × 1.014 × 1.25; A78 ncent with the binding r; the measured s/centre = fixed + nodes × s/node; best node cap per η)
| η | centres sampled | binding | node cap | r_min | s/centre | N/dim | Fourier h | cert centres | cert h | **total h** |
|---|---|---|---|---|---|---|---|---|---|---|
| 0.10 | 2 | V_pi0 | 24 | 0.1374 | 22.8 | 560 | 66.9 | 42 | 0.3 | **67.2** |
| 0.15 | 3 | V_pi0 | 24 | 0.1184 | 22.2 | 352 | 26.4 | 174 | 1.1 | **27.5** |
| 0.20 | 9 | V_pi0 | 32 | 0.1017 | 26.4 | 256 | 14.0 | 566 | 4.1 | **18.1** |
| 0.25 | 15 | V_pi0 | 32 | 0.0814 | 26.4 | 208 | 9.2 | 2155 | 15.8 | **25.0** |
| 0.30 | 16 | V_pi0 | 24 | 0.0597 | 23.6 | 160 | 5.5 | 10740 | 70.4 | **75.9** |

**Optimal: η = 0.20, ~18.1 h total** (A79: 38.6 h at η = 0.2). Caveat: at η = 0.1/0.15/0.3 only V_π0 was sampled (binding at every η in A78/A80 where tested). All 16 planned centres ran (no WALLCAP skips).

### (5) V_π0 witness reuse (rigorous* (float) per fiber, U(1)-false)
- (π − 0.04, 0.02), d = 0.0447. A79 pure reuse gave LB −2.77e-7 (59/64). **1 node** (ψ = π/4, adaptive-ρ warm start from the V_π0 node; 3 iterations, 63 s): node LB 3.902e-06, fiber LB **-6.853e-08, 62/64** (fails [23, 24]). **2 nodes** (+ ψ = 3π/16; 3 iterations, 60 s): node LB 4.075e-06, fiber LB **+8.6961e-07, 64/64 positive**. So 2 nodes are needed and suffice, not 1.
- (π − 0.03, 0.015), d = 0.0335, pure reuse (V_π0's 7 witnesses, zero ADMM): fiber LB **+6.1571e-07, 64/64 positive**. So the pure-reuse reach at the hardest vertex is ≥ 0.0335 (and < 0.0447).
- Corner-fiber model (numeric; one point per (2·reach)² square of Δ_2D; anchors not counted): pure reuse, reach 0.0224 (A79 certified): 1229 points, 282 s each, 96 h; pure reuse, reach 0.0335 (certified here): 550 points, 282 s each, 43 h; 1-node touch-up, reach 0.0447: 309 points, 345 s each, 30 h; 2-node touch-up, reach 0.0447: 309 points, 408 s each, 35 h. The reach was measured only at V_π0, so this is a model, not a cover.

### Caveats
Float (rigorous*), not arb. The A64 ‖W‖² = 4.1114 caveat applies. r_sharp2_chol is rigorous* at the sampled centres only (not a proved inf over the tube). The dense derivative norms are float Gram-eigh values, not certified upper bounds. M_strip is sampled on boundary rays, with the all-block ratio 1.014 measured at one point (A79). Budgets are numeric models. Fibers are at single 2D points.

### Next (A81)
(a) Cut the per-centre build (now the dominant fixed cost, 8–36 s) by caching harmonic images or using a shared-exponent recursion, and replace the dense derivative norms with certified upper bounds (Cholesky of ‖D‖²I − D^H D). (b) Pilot one η = 0.20 Fourier sub-cell next to V_π0, end to end. (c) Set the corner spacing from the measured reach (pure 0.034, 2-node touch-up 0.045) and test reach at a second hard point (A75 E0(3π/4, 0)).

## Addendum 81 (2026-12-12): Cholesky-verified derivative norms + single-pass staged build; FIRST actual 4D complex-tube cover at η = 0.20 next to V_π0 (100% verified, two boxes); E0 = (3π/4, 0) anchor: 3 of 7 ψ-nodes positive  [U(1)-false]

Scripts / data: computations/p2opp_tail_s4_2026_12_10/a18/{a81_tube_pilot.py, a80_chol_cert_lib.py (import-only copy of the A80 helpers), a81_tube_pilot.json, a81_tube_pilot_big.json, a81_post.py, a81_e0_fiber.json, chain81a.sh, chain81b.sh, chain81c.sh}; scratch /tmp/ym35/a81 (not committed; Astack.bin staged and deleted per run).
Resources: strictly serial under run18.sh (1 GiB AS cap, 1 thread, nice 19). Peak RSS (MiB): texb81_E0 540, build81_E0 569, a81_tube 439, a81_tube_big 439, admm81_E0_q0 806, admm81_E0_q4 753, admm81_E0_q1 735. MemAvailable 10.2–12.3 GiB.

### (1) Lemmas (proved; U(1)-false)
**Cholesky upper-bound lemma (proved; rigorous* (float) in use).** For D (m × m) and c > 0: fl(G) = D^H D + E1 with |E1| ≤ γ|D^H||D|. Set H = c²I − fl(G); the shift error is E3. If H has a float Cholesky factor U, then U^H U = fl(H) + E2 with ‖E2‖_F ≤ γ‖U‖_F² (Higham Thm 10.3). So c²I − D^H D ⪰ −δI, with δ = γ(‖D‖_F² + ‖U‖_F²) + ε(‖D‖_F² + √m c²) and γ = 2γ_{m+2}. Hence **‖D‖₂ ≤ √(c² + δ)**. In use, c = √(Lanczos est)·(1 + 10⁻⁶), with τ × 10 after a failed factorisation; none failed. The float build error of D is added on top: ‖fl(D) − D‖₂ ≤ 4(n_q + 4)ε Σ_q |w_q| ‖A_q‖_F, with n_q = 85 and ‖A_q‖_F computed at staging. The same bound enters the s_rig float term. Every norm in r_sharp2_chol is now certified: σ_min on the contour (A80 Cholesky lower bound + arc-adaptive Weyl) and all 5 derivative norms.
**Anisotropic Local-Taylor lemma (proved; A78 Δ₂ with per-coordinate complex radii).** If |w₀| ≤ r₀ and |w₁| ≤ r₁, then ‖T(z+w) − T(z)‖ ≤ r₀n₀ + r₁n₁ + ½(r₀²n₀₀ + 2r₀r₁n₀₁ + r₁²n₁₁) + Σ_q ‖A_q‖e^{−q·y}(e^k − 1 − k − k²/2), with k = |q₀|r₀ + |q₁|r₁. The proof is the same power-series argument as A78. A real 4D box with half-widths (a₀, a₁, b₀, b₁) lies in the polydisc r_j = hypot(a_j, b_j). **Correction of a convention:** an L_∞ ball of radius r in (x₀, x₁, y₀, y₁) needs polydisc radius r√2, so the isotropic L_∞ radius that r_sharp2 certifies is r_sharp2/√2, not r_sharp2. The A78–A80 ncent model already used s = 0.95 r/√2.
**Kato (A78).** If Δ(box) < s_rig, then for every z′ in the box Γ encloses exactly one eigenvalue, and ‖P(z′)‖₂ ≤ ρ/(s_rig − Δ).

### (2) Speedups (rigorous* (float); V_π0, y = (0.2, 0.2))
- **Build:** the 85 harmonic images are staged once into /tmp in chunk-major layout (10.2 s, 2.9 GB). All 6 matrices (T and its 5 derivatives) then come from one (6 × 85) ZGEMM per chunk: **16.7 s → 2.6 s (6.4×)**. The result matches the A80 build to max |Δ| = 2.8e-17.
- **Derivative norms:** dense Gram-eigh took 4.81 s; Lanczos + Cholesky certificate takes **1.77 s (2.7×)**. Certified upper bound minus dense value is +8.8e-7 to +1.0e-6, which is the deliberate τ = 10⁻⁶ back-off; build error is ~5e-13.
- **Measured cost per centre:** build 2.0–2.9 + eig0 0.3 + norms 1.8–2.2 + contour 9–10.7 (≤ 24 nodes) + Z00 1.1 = **15.2–16.3 s/centre**. A80 was 26.4 s.

### (3) 4D complex-tube covers at η = 0.20 (rigorous* (float) on the covered box; U(1)-false)
The algorithm is recursive grid subdivision. A leaf is accepted iff the anisotropic lemma holds at its own centre with Cholesky-certified s_rig and norms. An exact verifier then re-walks the tree: child endpoints partition each parent exactly, the child boxes equal the grid cells, and every leaf is re-tested.
| box | 4D volume | centres evaluated | leaves | cover verified | wall (tree) | min r_sharp2_chol | min s_rig | min ρ | max M00 (centres) | max ‖P‖ bound (leaves) |
|---|---|---|---|---|---|---|---|---|---|---|
| A: [π−0.08, π] × [0, 0.08] × [0, 0.2] × [−0.2, 0.2] | 5.12e-4 | 3 | 2 | **100% (exact)** | 48 s | 0.1358 | 0.2932 | 0.3977 | 3.031 | 5.25 |
| B: [π−0.32, π] × [0, 0.32] × [0, 0.2] × [−0.2, 0.2] | 8.19e-3 | 13 | 12 | **100% (exact)** | 199 s | 0.1279 | 0.2800 | 0.3972 | 3.066 | 12.23 |
Box B's grid is 2 × 2 × 1 × 3 after one root evaluation. Its leaves have half-widths (0.08, 0.08, 0.1, 0.067), which are larger than the isotropic L_∞ radius (≈ 0.09). This works because the anisotropic polydisc test spends the radius budget per coordinate. Centre eigenvalues: Re λ₀ ∈ [1.415, 1.495], Im λ₀ ∈ [−0.072, 0.031]. **Empirical global extrapolation** (numeric; volume scaling to the 1/32 tube Δ_2D × [0, 0.2] × [−0.2, 0.2], volume 0.1974, counting all evaluated centres including split parents): from box A, 1157 centres / **5.2 h**; from box B (a 4.2% sample of the tube, next to the binding vertex), 313 centres / **1.3 h**. With A80's 14.0 h Fourier, the best measured total at η = 0.2 is about **15.3 h** (A80 model: 18.1 h; cert 4.1 h → 1.3 h).

### (4) E0 = (3π/4, 0) second boundary anchor (rigorous* (float) single-node LBs, U(1)-false)
Built with texb22 + build25 (c = 0.715). Adaptive-ρ ADMM (ADAPT = 1, STOPLB 2.2e-6):
| ψ/π | warm start | LB | UB | iters | wall |
|---|---|---|---|---|---|
| 0 | A77 V_π0 ψ = 0 node | **+1.010e-6** | 1.36e-5 | 44 | 570 s |
| 1/2 | A77 V_π0 ψ = π/2 node | **+2.542e-6** | 5.95e-5 | 12 | 122 s |
| 1/16 | E0 ψ = 0 node | **+3.317e-6** | 7.12e-5 | 4 | 59 s |
**Not done this addendum (wall cap):** the other 4 ψ-nodes (1/8, 3/16, 1/4, 3/8), the R = 16 fiber at E0, and the E0_near = (3π/4, 0.03) pure-reuse test. The E0 R = 16 fiber is therefore **not certified**.

### Caveats
Float (rigorous*), not arb. The A64 ‖W‖² = 4.1114 caveat applies. The 4D covers certify that the isolated Perron eigenvalue and Riesz projector persist (rank 1 inside Γ) on the covered boxes, with ‖P‖ bounds. **Branch identity across adjacent leaves is checked only numerically** (|Δλ₀| ≪ ρ) and is not certified. M00 is exact float at the centres only; it is not a certified supremum over the box. The global hours are a volume extrapolation from two boxes near V_π0, the binding point in A78/A80. Elsewhere the radii were larger, so the extrapolation is expected to be conservative, but this is not proved. Boxes A and B extend past t₀ + t₁ = π (the torus), which is harmless.

### Next (A82)
(a) Cover the full 1/32 tube at η = 0.20 with the anisotropic tree (estimated ~1–5 h serial, in resumable chunks), and add certified branch gluing on leaf faces (a disc-containment or pseudospectral check). (b) Finish E0: 4 ψ-nodes + R = 16 fiber + E0_near reuse (about 15–25 min). (c) Re-run the η sweep (0.15/0.25) with the new per-centre cost to see whether the optimum moves.


## Addendum 82 (2026-12-12): E0 = (3pi/4, 0) full R=16 fiber + pure reuse; first RESUMABLE global eta=0.20 complex-tube cover (37.5% of Delta_2D); branch-continuity and leaf-wide M00 lemmas proved but NOT yet effective [U(1)-false]

All numerics float64 (rigorous* (float)), not arb; ||W||^2 = 4.1114 caveat from A64.  Strictly serial under run18.sh (1 GiB cap, 1 thread, nice 19); peak RSS 787 MiB (ADMM), 449 MiB (tube); MemAvailable 6.8-12.3 GiB.
Files: a18/chain82a.sh, chain82b.sh, a82_global_tube.py, a82_tube_verify.py, a82_e0_fiber.json, a82_global_tube.json.  Scratch /tmp/ym35/a82 (tube_ckpt.json, vecs/, w_E0/; not committed).

1. E0 = (3pi/4, 0) (rigorous* (float), U(1)-false).  Remaining 4 interior psi-nodes, adaptive-rho ADMM warm-started from adjacent E0 nodes (3-11 iters, ~1-2 min each):
   psi = pi/8 +3.055e-6, 3pi/16 +2.941e-6, pi/4 +2.511e-6, 3pi/8 +2.770e-6 (A81: 0 +1.010e-6, pi/16 +3.317e-6, pi/2 +2.542e-6).
   Full R = 16 fiber (A59 chord lemma, proved): fiber_LB = +8.725e-7, 64/64 cells positive, chord_pl = 1.378e-7.
   E0_near = (3pi/4, 0.03) (dist 0.03), ZERO ADMM, E0's 7 witnesses: fiber_LB = +9.492e-7, 64/64 cells positive.
2. New lemmas (proved; statements in a82_global_tube.py docstring): (K1) Kato projection perturbation ||P(z)-P(z_i)|| <= eps_P = rho Delta/(s(s-Delta));
   (K2) eigenvalue enclosure |lam(z)-lam_i| <= rho eps_P; (BC) branch continuity across intersecting leaves via ||P_i(z_i)-P_j(z_j)|| + eps_P(i) + eps_P(j) < 1
   (distinct rank-1 spectral projections of one operator have ||P_i - P_j|| >= 1) or eigenvalue-disc nesting; (M) leaf-wide M00 bound via Frobenius Local-Taylor + K1/K2.
3. Global tube cover of Delta_2D x [0,0.2] x [-0.2,0.2] (A81 leaf acceptance unchanged), tiles pi/8 x pi/8 (20 tiles meet Delta_2D), checkpointed per tile, far-from-V_pi0 first.
   In the 1247 s wall cap: 8/20 tiles completed (0_0,1_0,1_1,2_0,2_1,2_2,3_2,3_3), 72 centres / 64 leaves, 1191 s, ~16.5 s/centre, every tile 9 evals/8 leaves.
   Verifier (rigorous* (float)): every leaf re-accepted, leaves interior-disjoint, leaf volumes sum to tile volume -> 100% cover of completed tiles = 37.5% of area(Delta_2D)
   (0.9253 of pi^2/4, exact polygon clipping); min s_rig 0.607, min rho 0.763.  Real-axis anchor: leaf 0 contains real points, top eigenvalue 3.3877 of the Hermitian T at
   (0.098, 0.098) lies inside its Gamma (dist 0.0092 < rho 0.885; second eigenvalue 1.622).
   HONEST NEGATIVE: with A81-size leaves (Delta ~ 0.6-0.85 s) eps_P = 3.8 median (max 6.1), so (BC-a) certifies 0/376 adjacent pairs even though the measured
   max ||P_i(z_i)-P_j(z_j)|| is only 0.198; (BC-b) also 0/376 (dlam = rho eps_P > rho).  Components = 64 (no continuity certified).  Leaf-wide M00 bound is vacuous
   (Infinity: mu = |lam_i| - dlam <= 0; the Frobenius X^7 term is also ~1e6-1e8 where finite).  Centre values max M00 = 2.978 (numeric at centres only).
   So A82 certifies: one simple eigenvalue inside each leaf's Gamma on 37.5% of the tube (A81 sense), anchored to Perron on one leaf; NOT yet one global analytic branch, NOT a leaf-wide M00.
4. A83 fixes (conjectural sizing): continuity needs eps_P < ~0.4, i.e. Delta <= ~0.25 s at the centre; instead of shrinking leaves, add a second small contour (radius rho/3)
   per centre to enclose lam(z) within rho/3 whenever Delta < s_small (disc nesting then trivially holds), and bound M00 through the 2-norm resolvent split Z00 = c P - X^7(I-P)
   on an outer contour rather than Frobenius telescoping; resume tube_ckpt.json for the remaining 12 tiles (~33 min at the observed rate, more near V_pi0).



## Addendum 83 (2026-12-12): global eta=0.20 complex-tube cover 16/20 tiles = 81.25% of Delta_2D (147 leaves, verified); branch continuity CERTIFIED (1006/1006 adjacent pairs, ONE component, Perron-anchored); first FINITE certified leaf-wide sup M00 = 306.3 [U(1)-false]

All numerics float64 (rigorous* (float)), not arb; ||W||^2 = 4.1114 caveat from A64.  Strictly serial under run18.sh (1 GiB cap, 1 thread, nice 19); peak RSS 439 MiB (tube), 200 MiB (verify), 214 MiB (certify); MemAvailable 10.7-12.2 GiB.
Files: a18/a83_global_tube.py (resume copy of a82_global_tube.py, identical leaf acceptance, additionally stores centre residual and ||T||_F), a83_tube_verify.py (path copy of a82 verifier), a83_tube_certify.py, chain83.sh, chain83b.sh, a83_global_tube_verify.json, a83_tube_certify.json.  Scratch /tmp/ym35/a83 (tube_ckpt.json, vecs/; A82 vecs in /tmp/ym35/a82/vecs; not committed).

1. Cover (rigorous* (float), U(1)-false).  Resumed from the A82 checkpoint (8 tiles); in the 1680 s wall cap 8 more pi/8 tiles completed (4_3, 3_1, 3_0, 4_2, 4_1, 5_2, 4_0, 5_1; ~130 s/tile except 4_0: 28 evals/27 leaves/414 s); tile 5_0 was interrupted by the cap; 5_0 and the remaining 3 tiles nearest V_pi0 are NOT covered.
   Verifier: every leaf re-accepted, leaves interior-disjoint, leaf volumes sum to tile volume on all 16 tiles -> 100% cover of the completed tiles = 81.25% of area(Delta_2D) (2.0048 of pi^2/4, exact polygon clipping); 163 centres / 147 leaves, 2528 s tile wall in total.
   The A82 K1/K2/BC criteria still certify 0/1006 pairs (kept for comparison).
2. New lemmas (proved; full statements in the a83_tube_certify.py docstring):
   (L1) max-principle resolvent bound: h(zeta) = (zeta - lam_i) R_i(zeta) is analytic on the closed Gamma_i disc, so ||R_i(zeta)|| <= (rho_i + e_i)/(s_i |zeta - lam_i|), and any eigenvalue mu of T_i + E in the disc obeys |mu - lam_i| <= ||E|| (rho_i + e_i)/s_i;
   (L2) centre error e_i <= res_i rho_i/(s_i - res_i) (the computed eigenvalue is exact for a rank-1 residual perturbation; res float-slacked);
   (L3) inner disc: lam_i(z) lies in D(lt_i, d(z)(rho_i + e_i)/s_i + e_i) for every z in B_i;
   (L4) point-bridge continuity: at one z_* in B_i cap B_j, |lt_i - lt_j| + r_j(z_*) < rho_i (or i<->j) forces lam_i = lam_j at z_*, and by open/closed connectedness on all of B_i cap B_j (the intersection is convex);
   (M') finite leaf-wide M00: ||P(z)|| <= rho/(s - d) (contour + Neumann), |lam(z)| >= mu = |lt| - r_in > 0, ||X^7||_F <= min(((tau+d)/mu)^6 (||T_i||_F + dF)/mu, 7 (tau+d)^6 dF/mu^7 + X7F (|lt|/mu)^7).
3. Branch continuity (rigorous* (float)): every one of the 1006 adjacent leaf pairs (closed boxes meeting, including across tiles) certified by L4 (z_* = best of the clipped centres/midpoint in the face); min margin 0.0057, median 0.392.
   Components = 1 (all 147 leaves).  Anchor: leaf 0 contains real points; the top eigenvalue 3.3877 of the Hermitian T at (0.098, 0.098) (defect 5.6e-17) lies in its Gamma (dist 0.0092 < rho 0.885; second eigenvalue 1.622).
   => on the covered 81.25% of the 1/32 tube there is ONE analytic eigenvalue branch, the continuation of the real-axis Perron eigenvalue, simple and isolated by a certified contour on every leaf.
   Centre residuals max 1.2e-4 (eig0 accuracy is lower than expected; L2 absorbs it: max e = 1.5e-4).
4. Leaf-wide M00 (rigorous* (float)): finite on 147/147 leaves; certified sup M00 = 306.3 (median 122.1), against max M00 = 3.007 at centres (numeric).  Inner radius r_in/rho median 0.74, max 0.91; min mu/|lam| = 0.729; max ||P|| bound 14.0.
   The bound is loose (~100x) because the A81 leaves are accepted at d/s = 0.55-0.83, so rho/(s - d) and ((tau+d)/mu)^6 dominate.  It is finite and proved, and in the Fourier sampling count M enters only through log(M/eps), so moving from ~3 to ~306 costs about log(306/3)/log(1/eps) more nodes (conjectural sizing, not re-run here).
5. Not yet: tiles 5_0 and the 3 tiles nearest V_pi0 (18.75% of Delta_2D); no arb; ||W||^2 caveat; the global Fourier step itself has not been run.

### Next (A84)
(a) Finish the last 4 tiles (5_0 and the tiles nearest V_pi0; 4_0 needed 27 leaves, so expect ~15-25 min) and re-run a83_tube_verify.py + a83_tube_certify.py for 20/20.  (b) Tighten sup M00 by re-certifying the worst leaves at d <= s/2 (split only the M00-binding leaves) or with a bulk contour |zeta| = R_b.  (c) Feed the certified M into the global Fourier sampling bound at eta = 0.20 and start the ~14 h Fourier run in resumable chunks.

## Addendum 84 (2026-12-12): global eta = 0.20 tube cover 18/20 tiles = 90.625% of Delta_2D; 1310/1310 continuity pairs, 1 component; certified sup M00 = 306.3 -> certified b00 Fourier grid N = 304 (19.7 h) [U(1)-false]

Scripts / data: computations/p2opp_tail_s4_2026_12_10/a18/{a84_global_tube.py, a84_tube_verify.py, a84_tube_certify.py (path-only copies of the A83 scripts), a84_fourier.py, a84_blocks.py, a84_audit_gen.py, chain84.sh, chain84b.sh} and compact JSON {a84_global_tube_verify.json, a84_tube_certify.json, a84_fourier.json, a84_blocks.json}; scratch /tmp/ym35/a84 (resumed from a copy of /tmp/ym35/a83/tube_ckpt.json + vecs; not committed). All U(1)-false; float, not arb; ||W||^2 = 4.1114 caveat (A64).

**1. Tube cover (rigorous* (float), lemmas K1/K2/BC/M proved in a82_global_tube.py).** Resumed run added tiles 5_0 (28 centres / 27 leaves / 816 s) and 6_1 (13 / 12 / 259 s). I stopped the run by hand (SIGTERM, exit 143) after 6_1 at 1,102 s because the last two tiles 6_0 and 7_0 (the ones containing / touching V_pi0) were projected at >= 800 s each; the checkpoint only records completed tiles, so nothing partial entered. Verifier: 18 tiles, every leaf re-accepted, exact non-overlapping cover (cover_ok_all = True), 186 leaves / 204 evaluations, certified area 2.236082 of pi^2/4 = 2.467401, **90.625% of Delta_2D** (cumulative tile wall 3603 s over A82-A84). By the proved 32-fold complex-tube symmetry this is 90.625% of T^2 x [-0.2, 0.2]^2. **Not 100%: tiles 6_0, 7_0 remain (9.375%).**

**2. Branch continuity + leaf-wide sup M00 (L1-L4, M-prime proved in a83_tube_certify.py docstring; numbers rigorous* (float)).** On the 18 finished tiles: adjacent pairs 1310, certified 1310, uncertified 0, **components = 1 (size [186]), Perron-anchored on leaf 0 (lam_top = 3.3877)**; min / median edge margin 0.005694 / 0.352; max r_in/rho 0.910; min mu/lam 0.729; max ||P|| 14.00; max float error 1.51e-04. **Certified leaf-wide sup M00 = 306.3** (unchanged from A83: the binding leaf is #143 in tile 5_1), median 120.6, max M00 at centres 3.022 (numeric). Top leaves: #143 (5_1) 306.3, #180 (6_1) 283.2, #144 (5_1) 274.9, #139 (5_1) 263.9, #182 (6_1) 261.9; 20 of 186 leaves exceed 200, 137 exceed 100, so splitting ~5-10 leaves would NOT cut sup by 10x (the bound is uniformly ~100x loose from the d/s = 0.55-0.83 acceptance, not set by a few outliers).

**3. Certified eta = 0.20 b00 Fourier grid (tail formula proved = a76-a80 four_N; runtime numeric, SEC_PT = 12.29 s/point, 16-fold reduction N^2/16).**

| M00 used | tail | N0 = N1 | points in Delta_2D | hours |
|---|---|---|---|---|
| cert_sup_M00 = 306 | 2e-04 | 304 | 5776 | 19.7 |
| cert_sup_M00 = 306 | 1e-04 | 304 | 5776 | 19.7 |
| median_leafwide_cert = 121 | 2e-04 | 288 | 5184 | 17.7 |
| median_leafwide_cert = 121 | 1e-04 | 304 | 5776 | 19.7 |
| max_centres = 3.02 | 2e-04 | 256 | 4096 | 14.0 |
| max_centres = 3.02 | 1e-04 | 256 | 4096 | 14.0 |
| M3.4 = 3.4 | 2e-04 | 256 | 4096 | 14.0 |
| M3.4 = 3.4 | 1e-04 | 256 | 4096 | 14.0 |
| M50 = 50 | 2e-04 | 288 | 5184 | 17.7 |
| M50 = 50 | 1e-04 | 288 | 5184 | 17.7 |

Because the tail decays like e^{-eta N/2}, the 100x looseness of the certified sup costs only 256 -> 304 per dimension (14.0 h -> 19.7 h). Caveat: the certified sup is over 90.625% of Delta_2D only; tiles 6_0/7_0 could raise it (V_pi0 is binding for the radius).

**4. Non-b00 block inventory at eta = 0.20, u = (1,1) (spectra rigorous* (float) at the centres only; Hutchinson ||Z_b||_F numeric).** 145 blocks, total dim 38416, largest m_b [1468, 1260, 1260, 1260, 1260, 1172].
- V_pi0: |lam0| = 1.3693, b00 second/lam0 = 0.4491; max_{b != 00} rho(T_b)/|lam0| = 0.6441 (block [1, 1], m = 1260); #blocks with rho/|lam0| > 0.5: 4, > 0.8: 0; sum_{b != 00} ||Z_b||_F = 0.2815 (l2 0.1301), i.e. W^2-weighted 1.157. Top: (1, 1) m=1260 rho 0.644 Z 0.069; (-1, -1) m=1260 rho 0.644 Z 0.069; (-1, 1) m=1260 rho 0.642 Z 0.060; (1, -1) m=1260 rho 0.642 Z 0.061; (0, 2) m=1172 rho 0.437 Z 0.005
- dm: |lam0| = 2.9589, b00 second/lam0 = 0.4590; max_{b != 00} rho(T_b)/|lam0| = 0.8114 (block [1, -1], m = 1260); #blocks with rho/|lam0| > 0.5: 6, > 0.8: 2; sum_{b != 00} ||Z_b||_F = 0.5830 (l2 0.2934), i.e. W^2-weighted 2.397. Top: (1, -1) m=1260 rho 0.811 Z 0.208; (-1, 1) m=1260 rho 0.811 Z 0.176; (1, 1) m=1260 rho 0.684 Z 0.088; (-1, -1) m=1260 rho 0.684 Z 0.064; (-2, 2) m=942 rho 0.529 Z 0.011

**Not yet / caveats.** Tiles 6_0, 7_0 (9.375% of Delta_2D, at V_pi0) not covered; continuity and sup M00 hold on the 18 tiles only; float, not arb; ||W||^2 = 4.1114 caveat; Fourier step itself not run; non-b00 blocks only sampled at two centres.

### Next (A85)
(a) Finish 6_0 and 7_0 (expect ~15-30 min each; consider splitting each into 4 sub-tiles with their own checkpoints) and re-run verify + certify for 20/20. (b) Tighten sup M00 uniformly (re-accept leaves at d <= s/2 or use a bulk contour bound), since it is not outlier-driven. (c) Start the certified eta = 0.2 b00 Fourier pass (N = 304, ~20 h serial, checkpointed). (d) Extend leaf-wide certification to the sub-leading blocks from the inventory.

## Addendum 85 (2026-12-12): global eta = 0.20 tube cover COMPLETE 20/20 tiles (100.000% of Delta_2D); 1839/1843 continuity pairs, 1 component(s); certified sup M00 = 3062.7 -> certified b00 Fourier N = 320 (21.8 h) [U(1)-false]

Scripts / data: computations/p2opp_tail_s4_2026_12_10/a18/{a85_global_tube.py (A84 copy + 2x2 checkpointed sub-tiles of 6_0, 7_0), a85_tube_verify.py (A84 copy + tile-level partition check), a85_tube_certify.py, a85_fourier.py (path-only copies), a85_blocks.py, a85_audit_gen.py, chain85.sh} and compact JSON {a85_global_tube_verify.json, a85_tube_certify.json, a85_fourier.json, a85_blocks.json}; scratch /tmp/ym35/a85 (resumed from a copy of /tmp/ym35/a84/tube_ckpt.json; not committed). All U(1)-false; float64, not arb (rigorous* (float)); ||W||^2 = 4.1114 caveat (A64).

**1. Tube cover (rigorous* (float); lemmas K1/K2/BC/M proved in a82_global_tube.py).** Tiles 6_0 and 7_0 were split 2x2 in (x0, x1); the sub-tile 7_0.11 meets Delta_2D only in the point (15pi/16, pi/16) (area 0) and is dropped, so 7 sub-tiles carry the remaining 9.375%. New sub-tiles (centres / leaves / wall s): 6_0.00 6/4/111; 6_0.01 4/3/82; 6_0.10 20/17/338; 6_0.11 4/3/81; 7_0.00 20/17/334; 7_0.01 4/3/77; 7_0.10 20/17/350. Verifier: 25 checkpoint entries (18 tiles + 7 sub-tiles), every leaf re-accepted, exact non-overlapping leaf cover in every entry (cover_ok_all = True); tile-level partition: pairwise interior overlaps = 0, y-tube [0, 0.2] x [-0.2, 0.2] in every entry = True, certified area 2.467401100272339 vs pi^2/4 = 2.467401100272339 (relative error 0.0e+00) => **full_cover_Delta = True: 100.000% of Delta_2D x [0, 0.2] x [-0.2, 0.2]**, hence by the proved 32-fold complex-tube symmetry 100.000% of T^2 x [-0.2, 0.2]^2. Totals: 250 leaves / 282 evaluations, cumulative tile wall 4977 s (A82-A85).

**2. Branch continuity + leaf-wide sup M00 (L1-L4, M-prime proved in a83_tube_certify.py docstring; numbers rigorous* (float)).** Over all entries: leaves 250, adjacent pairs 1843, certified 1839, uncertified 4, **components = 1 (sizes [250]), Perron-anchored on leaf 0 (lam_top = 3.3877, anchor ok = True)**; min / median edge margin -0.01825 / 0.298; max r_in/rho 0.997; min mu/lam 0.718; max ||P|| 405.54; max float error 1.51e-04. **Certified leaf-wide sup M00 = 3062.7**, median 113.9, max M00 at centres 3.130 (numeric). Top 5 leaves: #192 (6_0.00) 3062.7, #213 (7_0.01) 502.0, #215 (7_0.01) 458.0, #193 (6_0.11) 456.7, #195 (6_0.11) 412.8. Max over the new 6_0/7_0 leaves: 3062.7 (above the A84 value 306.3; the new sup is set by the V_pi0 sub-tiles).

**2b. Honest gap (U(1)-false, conjectural for these edges).** 4 adjacent pairs are NOT certified (tile 6_1 leaves #175, #181 against sub-tile 6_0.11 leaves #193, #195 and 7_0.01 leaves #213, #215, adjacent to V_pi0; margins [-0.0162, -0.0182, -0.0048, -0.0106]; |dlam| 0.19-0.22 between the centres). The leaf graph is still ONE connected component through certified edges, so the Perron branch is certified-continued to every leaf along certified chains; but agreement across these 4 uncertified overlaps (i.e. ruling out monodromy between two chains) is not certified here. Fix in A86: split the 6 leaves involved (#175, #181, #193, #195, #213, #215) once and re-certify.

**3. Certified eta = 0.20 b00 Fourier grid (tail formula proved = a76-a80 four_N; runtime numeric, SEC_PT = 12.29 s/point, 16-fold reduction N^2/16).**

| M00 used | tail | N0 = N1 | points in Delta_2D | hours |
|---|---|---|---|---|
| cert_sup_M00 = 3.06e+03 | 2e-04 | 320 | 6400 | 21.8 |
| cert_sup_M00 = 3.06e+03 | 1e-04 | 336 | 7056 | 24.1 |
| median_leafwide_cert = 114 | 2e-04 | 288 | 5184 | 17.7 |
| median_leafwide_cert = 114 | 1e-04 | 304 | 5776 | 19.7 |
| max_centres = 3.13 | 2e-04 | 256 | 4096 | 14.0 |
| max_centres = 3.13 | 1e-04 | 256 | 4096 | 14.0 |
| M3.4 = 3.4 | 2e-04 | 256 | 4096 | 14.0 |
| M3.4 = 3.4 | 1e-04 | 256 | 4096 | 14.0 |
| M50 = 50 | 2e-04 | 288 | 5184 | 17.7 |
| M50 = 50 | 1e-04 | 288 | 5184 | 17.7 |

**4. Bonus: dominant non-b00 blocks (+-1, +-1), m = 1260, at worst-margin 6_0/7_0 leaf centres (ARPACK at centres only: numeric; U(1)-false).** all dominated (rho/|lam0| < 1) = True, max ratio 0.6792.
- 7_0.10 z = [3.0925, 0.0491, 0.15, -0.1333]: s = 0.2558, |lam0| = 1.4010, max rho/|lam0| = 0.6596 ((-1, -1) 0.634, (-1, 1) 0.660, (1, -1) 0.660, (1, 1) 0.634)
- 7_0.10 z = [3.0925, 0.0491, 0.15, 0.1333]: s = 0.2559, |lam0| = 1.4008, max rho/|lam0| = 0.6582 ((-1, -1) 0.635, (-1, 1) 0.658, (1, -1) 0.658, (1, 1) 0.635)
- 7_0.10 z = [3.0925, 0.1473, 0.15, 0.1333]: s = 0.2615, |lam0| = 1.4144, max rho/|lam0| = 0.6792 ((-1, -1) 0.656, (-1, 1) 0.679, (1, -1) 0.679, (1, 1) 0.656)

**Not yet / caveats.** Float64, not arb; ||W||^2 = 4.1114 caveat (A64); U(1)-false throughout; the certified sup M00 is a uniformly loose (not outlier-driven) leaf-wide bound; the Fourier pass itself has not been run; non-b00 blocks are not leaf-wide certified.

### Next (A86)
(a) Start the certified eta = 0.2 b00 Fourier pass at the N in row 1 (serial, checkpointed per point). (b) Tighten sup M00 uniformly (re-accept leaves at d <= s/2 or a bulk contour bound). (c) Leaf-wide certification of the (+-1, +-1) blocks on the same tube cover (same K1/K2/M machinery per block). (d) arb re-run of the binding leaves.

## Addendum 86 (2026-12-12): surgical split of 9 leaves -> global eta = 0.20 tube: 100% exact cover, branch continuity 2234/2234 pairs (0 failed), 1 component, Perron-anchored; certified sup M00 = 306.34 (from 3062.7) -> certified b00 Fourier N = 304 (19.7 h) [U(1)-false]

Scripts / data: computations/p2opp_tail_s4_2026_12_10/a18/{a86_split.py (machinery = a85_global_tube.py up to the tile loop; tile loop replaced by a targeted leaf bisection), a86_tube_verify.py, a86_tube_certify.py, a86_fourier.py (path-only copies of the A85 scripts), chain86.sh} and compact JSON {a86_global_tube_verify.json, a86_tube_certify.json, a86_fourier.json}; scratch /tmp/ym35/a86 (copy of /tmp/ym35/a85/tube_ckpt.json + vecs; /tmp/ym35/a85 untouched; not committed). All U(1)-false; float64, not arb (rigorous* (float)); ||W||^2 = 4.1114 caveat (A64).

**1. Surgical split (rigorous* (float); same centre / leaf acceptance as A82-A85).** Targets (A85 indices): the 4 continuity-failing leaves' endpoints #175, #181 (6_1) and #193, #195 (6_0.11), #213, #215 (7_0.01), the M00 outlier #192 (6_0.00), and additionally #186, #188 (6_0.01), whose A85 certified M00 (398.5, 352.3) also exceeded 310. Each was bisected in (x0, y0) (the complex t0-direction; chosen by predicted Local-Taylor d with the parent centre's bounds, which preferred it for all 9) into 4 children, each accepted at first try: 36 new evaluations, 0 recursive refinements, wall 887 s, children d/s 0.54-0.72 (parents 0.77-0.997). One round sufficed (no second round needed).

**2. Exact cover (rigorous* (float)).** 25 tile entries, 277 leaves / 318 evaluations; every leaf re-accepted, exact non-overlapping leaf partition in every entry (cover_ok_all = True), tile overlaps 0, y-tube [0, 0.2] x [-0.2, 0.2] in every entry, certified area 2.4674011002723395 = pi^2/4 (relative error 0.0) => **full_cover_Delta = True: 100% of Delta_2D x [0, 0.2] x [-0.2, 0.2]**, hence 100% of T^2 x [-0.2, 0.2]^2 by the proved 32-fold symmetry.

**3. Branch continuity (L1-L4 proved, a83_tube_certify.py docstring; numbers rigorous* (float)).** **Adjacent pairs 2234, certified 2234, failed 0; components = 1 (size 277), anchored on leaf 0 to the real-axis Hermitian Perron eigenvalue 3.3877 (anchor ok).** min / median edge margin 0.00569 / 0.290; max r_in/rho 0.910 (A85: 0.997); min mu/lam 0.729. Since every overlapping pair is certified same-branch (L4), the A85 monodromy gap is closed: ONE analytic Perron branch on 100% of the tube with no uncertified overlaps (rigorous* (float), U(1)-false).

**4. Certified leaf-wide sup M00 (M-prime proved).** **sup M00 = 306.34** (A85: 3062.7; A84: 306.3), median 106.8, max at centres 3.130 (numeric); max ||P|| bound 14.0 (A85: 405.5). Top 5 leaves: 5_1 306.34, 6_1 283.2, 5_1 274.9, 5_1 263.9, 6_1 261.9 -- the sup is now set by an untouched A84 leaf in 5_1, not by the V_pi0 region.

**5. Certified eta = 0.20 b00 Fourier grid (tail formula proved; runtime numeric, 12.29 s/point, N^2/16 points).** With certified sup M00 = 306.34: **N0 = N1 = 304 for tail 2e-4 and for tail 1e-4 (5,776 points in Delta_2D, 19.7 h)**, vs N = 320 / 336 (21.8 / 24.1 h) in A85.

**Not done / caveats.** The bonus leaf-wide spectral-radius bound for the (+-1, +-1) dim-1260 blocks was not attempted (time); those blocks remain only centre-checked (A85, numeric, max rho/|lam0| 0.679). Float64, not arb; ||W||^2 = 4.1114 (A64); U(1)-false throughout; the b00 Fourier pass itself has not been run.

### Next (A87)
(a) Start the certified eta = 0.20 b00 Fourier pass at N = 304 (19.7 h, serial, checkpointed per point). (b) Leaf-wide certified spectral-radius bound for the (+-1, +-1) blocks on the same 277-leaf cover (pilot on the worst 7_0.10 / 6_0.11 corner leaves first). (c) Optional: split leaf 5_1 #143 to push sup M00 below ~285 (no change in N at these tails). (d) arb re-run of the binding leaves.

## Addendum 87 (2026-12-12): real-axis b00 Fourier evaluator benchmarked (1.11 s/pt, 1.83 h for the full N = 304 Delta_2D grid, was modelled at 19.7 h); 96-point checkpointed pilot; 144/144 non-b00 blocks plain-norm dominated at both hard corners; leaf-wide plain-Weyl (+-1,+-1) dominance 10/15 worst V_pi0 leaves  [U(1)-false]

Scripts (a18/): a87_b00_bench.py, a87_four_pilot.py, a87_blocks.py. Results: a87_b00_bench.json, a87_four_pilot.json, a87_blocks.json. Scratch is in /tmp/ym35/a87 (the staged 1.5 GB B00.tmp was deleted; the 276 MB pilot factors are kept for resume and not committed). Compute was strictly serial via run18.sh (1 GiB AS cap, 1 thread, nice 19). Peak RSS: bench 736 MiB, pilot 750 MiB, blocks 347 MiB. MemAvailable stayed at or above 10.5 GiB throughout. All results are float64 (rigorous* at most), not arb. The A64 ||W||^2 = 4.1114 caveat applies.

**1. Real-axis b00 evaluator (U(1)-false).** The Fourier pass needs the full Z00(x) = (1+c)P - (T/lam0)^7 (c = 0.715) at each grid point (A71/A74 pipeline). On y = 0, T(x) = B0 + U + U^dagger with U = sum_{q in H} e^{iq.x} B_q (one zgemm, K = 42 half-set slots; A_{-q} = A_q^dagger checked to 0). One Hermitian eigendecomposition then gives Z00 = c v0 v0^dagger - sum_{j>=1} (w_j/w_0)^7 v_j v_j^dagger. This is an exact identity (proved).
- Bench (10 points: V(pi,0), dm, I1, E0, V(0,0), V(pi/2,pi/2), (pi/2,0), (3pi/4,pi/4), (pi/8,pi/8), (2.0,0.6)). Grouped build 0.19 s/pt. Full eigh + dense Z 3.27 s/pt (evd) or 1.82 s/pt (evr). The reference A74/A85 evaluator (85-image direct sum + LU Perron + 4-zgemm T^7) takes 14.5 s/pt. Agreement: max |Z_fast - Z_ref| / max|Z_ref| = 2.06e-14 and Frobenius relative error 1.59e-14 (both <= 1e-13). Build error 1.9e-15; |lam diff| <= 2.7e-15. (rigorous* (float) at the sampled points only.) T is genuinely complex (Im/|T| up to 0.24), so DGEMM does not apply. At all 10 points w_min > 0 and the non-Perron ratio is <= 0.48. ||Z00||_F = 0.7150, i.e. c plus a non-Perron remainder of order 1e-5. Ranks needed for a relative Frobenius truncation: 68 / 115 / 191 at 1e-10 / 1e-12 / 1e-14 (max over the 10 points).
- Truncation lemma (proved): with only the top-r eigenpairs, the dropped mass satisfies ||Z - Z_r||_F <= (D2/w0^2)^{7/2}, where D2 = ||T||_F^2 - sum_kept w^2 (+ 4 m eps ||T||_F^2 for float). This avoids the dense 1468^3 reconstruction and the 199 GB full-Z storage (5776 x 34.5 MB; 100 GB even using Hermitian halves). Neither fits on /tmp (~26 GB free).
- **Pilot (a87_four_pilot.py, rank 128, checkpointed JSONL + per-point factors).** 96 / 5929 grid points of Delta_2D (exact integer test, boundary included; 5776 = N^2/16 interior-weighted). Mean **1.113 s/pt -> 1.83 h for all 5929 points** (numeric runtime; vs A86 model 19.7 h, a 10.6x reduction). Max truncation bound 2.15e-9 (rigorous* (float); relative 3.0e-9). Lowest kept |w|/w0 <= 7.4e-3. Drift check on 3 points (dense full-eigh vs low-rank): ||diff||_F <= 2.9e-15, |dl0| <= 8.9e-15. Storage is 3.0 MB/pt, so 17.8 GB for the full grid (fits /tmp; rank 96 or a tighter tail would bring it to ~13 GB). Caveat: the pilot points all lie near V(0,0) (rows j <= 13). Rank and timing at V_pi0 come from the 10-point bench only.

**2. Non-b00 dominance (U(1)-false).**
- (i) Corners (float; ARPACK rho numeric). zA = V_pi0 + 0.2i(1,1), |lam0| = 1.3693: **144/144 blocks have ||T_b||_2 < |lam0|** (no contour needed). Max ||T_b||/|lam0| = 0.6825 for (+-1,+-1), with ||T_b^2||^{1/2}/|lam0| = 0.6760 and rho/|lam0| = 0.6441. zB = dm + 0.2i(1,-1), |lam0| = 3.0069: **144/144 plain-norm dominated**. Max = 0.8414 for (+-1,-+1) (sq 0.8335, rho 0.8133). The four (+-1,+-1) blocks pair up: (1,1) and (-1,-1) agree, and (1,-1) and (-1,1) agree, to 1e-15 at both corners. This suggests a 4 -> 2 reduction (numeric only; the conjugation/D4 map is not yet proved for the tube leaves).
- (ii) Leaf-wide plain-Weyl dominance lemma (proved; a87_blocks.py docstring): sup_B rho(T_b) <= C_b + Delta_b. Here C_b is the A81 Cholesky-certified ||T_b(z_c)||_2 and Delta_b is the A81 anisotropic Taylor bound with Frobenius derivative norms (+ float build error), compared against the A86 certified mu_leaf <= |lam0| on B. Run worst-first on the 15 lowest-mu leaves of 7_0.10 / 6_0.11 (all 4 blocks each): **10/15 certified** (rigorous* (float)). The failures are 7_0.10 at 1.239 / 1.028 / 1.015 / 1.0004 and 6_0.11 #212 at 1.351 (ub/mu). For #212 the centre norm already exceeds mu (1.032), because mu (the A86 inner-disc bound) is loose against |lam0(centre)|. Delta_b ~ 0.20 on most leaves and 0.36-0.39 on the two worst. 32.7 s/leaf gives **2.52 h projected for 277/277 leaves** (4 blocks).

**Next (A88).** (a) Run the full b00 real-axis Fourier sampling pass (5929 points, ~1.9 h, resumable runner, rank 128, 17.8 GB on /tmp), then the chunked fft2 from the low-rank factors and L_psi on the in-band coefficients. (b) For the 5 failing leaves, split them in 2 along y (Delta scales roughly linearly), or replace mu by the exact centre |lam0| minus the A86 r_in, or use a circle-contour rho bound. Then run the remaining 262 leaves (~2.4 h) or prove the 4 -> 2 block symmetry first to halve that. (c) Check the 140 smaller blocks leaf-wide with the same lemma (cheap: m <= 1172). (d) arb re-run of the binding leaves.


## Addendum 88 (2026-12-12): C-T pairing lemma (4 -> 2 for (+-1,+-1), 144 -> 72 for all non-b00 blocks, proved); block-only refinement certifies 3 of the 5 A87-failing V_pi0 leaves (13/15 worst leaves now certified, 2 still open); N = 304 b00 Fourier pass at 416/5929 points  [U(1)-false]

Scripts (a18/): a88_sym.py, a88_leafsplit.py, a88_four_run.py. Results: a88_sym.json, a88_leafsplit_summary.json (rebuilt from the run log; see 2), a88_four_run.json. Scratch is in /tmp/ym35/a88 (the B00.tmp staging file, 1.48 GB, is kept for resume) and /tmp/ym35/a87/four (factors). Compute was strictly serial via run18.sh (1 GiB AS cap, 1 thread, nice 19). Peak RSS: sym 231 MiB, leafsplit 463 MiB, four 757 MiB. MemAvailable stayed at or above 10.5 GiB throughout. All numbers are float64 (rigorous* at most), not arb. The A64 ||W||^2 = 4.1114 caveat applies.

**1. C-T pairing lemma (proved, given the data identity (D); U(1)-false).** By construction A_{gq}[b] = P_g A_q[g^{-1}b] P_g^T for the 8 D4 elements (signed permutations). (C) The central element c (rotation by pi, A62 index 7) sends q -> -q and every block b = (Q_L,Q_R) -> -b. This was checked for all 145 blocks. (D) A_{-q}[b] = A_q[b]^T for every harmonic. Equivalently, with real-axis Hermiticity, every A_q[b] is real. Then T_b(z) = P_c T_{-b}(z)^T P_c^T EXACTLY for all z in C^2. So b and -b have identical eigenvalues, singular values, norms and derivative norms, and therefore identical plain-Weyl bounds (C_b, Delta_b, ub). Certifying (1,1) and (1,-1) certifies all four (+-1,+-1) blocks, and the 144 non-b00 blocks pair into 72 orbits (halving every block cost).
- Data check (D) on 5 block pairs ((1,1), (1,-1), (-8,6), (-4,4), (2,2), each with its -b), all 85 harmonics, 43 q/-q pairs each: max |Im A_q| = 0.0 exactly; max |A_{-q} - A_q^T| <= 1.4e-17 (float-level rounding from the D4 images). The resulting defect enters as an additive build error of at most 85 e^{0.2 |q|max} * 1.4e-17 * m, which is negligible. rigorous* (float).
- At the generic point z = (0.73 + 0.17i, 0.41 - 0.13i): ||T_b - P_c T_{-b}^T P_c^T||_max / ||T_b||_max <= 1.8e-16; sorted singular values agree to 3.2e-16 (relative); matched eigenvalues agree to 5.8e-15 (all <= 1e-14). (1,1): ||T||_2 = 2.2750, rho = 2.2582. (1,-1): 2.5173 / 2.4714. rigorous* (float), numeric.

**2. Block-only refinement of the 5 A87-failing leaves (U(1)-false).** The A86 tube cover is NOT modified. Each failing leaf is bisected in one complex coordinate (A86 rule; 4 kids). Each kid gets a fresh b00 centre (A82-A86 centre(): Cholesky-certified s, derivative bounds, residual e from L2), an inner disc r_K = d(rho+e)/s + e (L3), and mu_K = |lt_K| - r_K - 1e-5. NESTED L4 (proved): K lies inside B, so the open Gamma_P disc holds exactly one eigenvalue of T(z_K), the A86 Perron branch. If |lt_K - lt_P| + e_K < rho_P, the kid's eigenvalue is that branch on all of K, so |lam_Perron| >= mu_K on K. This held for all 20 kids. The A87 plain-Weyl lemma was then run for (1,1) and (1,-1) only (section 1 covers the other two). Note: A87's suggested |lam0(centre)| - r_in is exactly the A86 mu, so it gives nothing new. The gain here comes from smaller kid boxes (smaller d and Delta) and kid-centred discs.
- Leaf 263 (7_0.10, was 1.028): kids max ub/mu = 0.9448 -> **certified**. Leaf 272 (was 1.015): max 0.9317 -> **certified**. Leaf 267 (was 1.0004): max 0.9180 -> **certified**.
- Leaf 268 (7_0.10, was 1.239): kids 1.0218 / 1.0642 / 0.9952 / 1.0386, so 1/4 kids certified. **Still open.** Kid mu 1.158-1.208 with r_in 0.23-0.26.
- Leaf 212 (6_0.11, was 1.351): kids 1.1188 / 1.1418 / 1.1136 / 1.1400, 0/4 certified. **Still open.** The kid centre norm of (1,-1) already sits near mu (r_in 0.27-0.29 is too large).
- **Worst-15 status: 13/15 leaves certified for all four (+-1,+-1) blocks** (rigorous* (float); A87 10 + A88 3). Open: 268 and 212.
- The 140-block timing pass ran at the end of the same job (leaf 268, 120 s cap), but its final JSON write failed (numpy int64 not JSON-serialisable). The timing numbers were lost and are NOT reported; the script is fixed (default=float) for the A89 re-run. The truncated a88_leafsplit.json was replaced by a88_leafsplit_summary.json, rebuilt from the KID/LEAF log lines. Kid runtime: ~30-45 s per kid (b00 centre ~20 s + 2 blocks).

**3. N = 304 real-axis b00 Fourier pass (U(1)-false).** Resumed /tmp/ym35/a87/four. The B00 half-set was re-staged to /tmp/ym35/a88/B00.tmp (1.48 GB, kept).
- Storage decision: streaming in-band DFT coefficients needs (2K+1)^2 dense 1468^2 matrices (34.5 MB each; K = 10 gives 15 GB), and every coefficient needs all grid points, so streaming is not smaller than storing factors. An adaptive-rank factor store with target tail 1e-9 was implemented. **However, the proved tail bound never reaches 1e-9 below rank 128 (bound 2.1e-9 to 2.8e-9 at rank 128 in this batch), so every point kept rank 128 (3.0 MB/pt).** Projected total is 17.8 GB, which fits: /tmp has 21 GB free after this batch. That fit is tight, and A89 should use a sharper tail bound (below).
- Rank-128 safety (full eigh): V(pi,0): lemma bound 2.44e-7, EXACT dropped mass 2.39e-13. dm: bound 3.69e-9, exact 5.7e-15. So rank 128 is safe by about 6 orders of magnitude at the hardest corners. The D2 lemma (each dropped |w| <= sqrt(D2)) is very loose: a Weyl/Cauchy-interlacing bound on the dropped eigenvalues, or a smaller certified rank, should cut storage 2x or more.
- Batch: **320 new points (96 -> 416 / 5929 = 7.0%)** in 329 s, 1.005 s/pt. Max tail bound in the batch is 2.79e-9 (rigorous* (float)). Drift (dense full eigh vs low-rank) at 3 batch points: ||diff||_F <= 3.3e-15, |dl0| <= 9.8e-15. Disk: factors 1.25 GB plus staging 1.48 GB. **Remaining: 5513 points, about 1.54 h**, in about 5-6 resumable batches.

**Next (A89).** (a) Leaves 268 and 212: a second bisection level (MODE all / both coordinates, 16 kids) or a pseudospectral (circle) rho bound on the kids instead of the norm bound. (b) Re-run the 140-block timing (72 orbit representatives by the C-T lemma), then sweep the remaining 262 leaves with 2 blocks per leaf (about 1.2 h, half of A87's 2.5 h). (c) Continue the Fourier pass (1.54 h), optionally with a sharper tail bound to cut storage. (d) Chunked fft2 and L_psi on the in-band coefficients.


## Addendum 89 (2026-12-12): leaf 268 closed by second-level block-only refinement, so 14/15 worst V_pi0 leaves are certified (leaf 212 is 62.5% by volume); 72-orbit timing gives 59 s/leaf (4.5 h for 277); sharper truncation Lemma S (proved) cuts b00 factor rank from 128 to about 27-46 (17.8 GB -> 4.8 GB projected); N = 304 b00 Fourier pass at 688/5929  [U(1)-false]

Scripts (a18/): a89_leafsplit.py, a89_four_run.py. Results: a89_leafsplit.json, a89_four_run.json. Scratch: /tmp/ym35/a89 (leafsplit staging, removed), /tmp/ym35/a87/four (factors, resumed in place), /tmp/ym35/a88/B00.tmp (staging, reused). Compute was strictly serial via run18.sh (1 GiB AS cap, 1 thread, nice 19). Peak RSS: leafsplit 444 MiB, four 768 MiB. MemAvailable stayed at or above 10.7 GiB. All numbers are float64 (rigorous* at most), not arb. The A64 ||W||^2 = 4.1114 caveat applies.

**1. Recursive block-only refinement of leaves 268 and 212 (nested L4 + plain-Weyl + C-T pairing, all proved; numbers rigorous* (float); U(1)-false).** Same machinery as A88. The level-1 kids were re-derived deterministically (they reproduce A88 to 4 digits: 268 kid (0,0) ub/mu 1.0218). Each failing box is bisected again by the A86 rule, using the split coordinates chosen from the box's own centre. NESTED L4 is checked against the A86 parent at every depth, which is valid because every descendant lies in B; it held in all 32 boxes. Blocks are checked in the order (1,-1), then (1,1), with early exit on failure; the C-T pairing lemma covers (-1,+-1). Depth cap 2, wall cap 1020 s.
- **Leaf 268 (7_0.10): CERTIFIED.** The 3 failing A88 kids give 12 grandkids, all certified, with max ub/mu 0.9326 (range 0.878-0.933). Together with A88's certified kid (1,0) (0.9952), that is 13 boxes tiling B exactly (volume fraction 1.0). Grandkid mu is 1.246-1.295 and r_in is 0.153-0.175 (the kids had r_in 0.23-0.26).
- **Leaf 212 (6_0.11): 62.5% by volume, still OPEN.** Kid (0,0) gives 4/4 grandkids certified (max 0.9944), and kid (1,0) gives 4/4 (max 0.9868). Kid (0,1) gives 2/4: 0.9962 and 0.9926 are certified, while [(0,1),(1,0)] at 1.0119 and [(0,1),(1,1)] at 1.0082 fail at the depth cap. Kid (1,1) (1.1398) was not split before the wall cap. Ten certified boxes cover 0.625 of B.
- **Worst-15 status: 14/15 leaves certified for all four (+-1,+-1) blocks** (rigorous* (float)). Leaf 212 is open on 3/8 of its volume: two depth-2 boxes about 1% over, and one unsplit kid. The depth-2 margin trend (1.14 -> 0.97-1.01) suggests one more level closes it (about 8 more boxes for the 2 near-misses plus 4-16 for kid (1,1), roughly 10-15 min). This is a numeric expectation, not a result.

**2. 72-orbit timing (numeric; plain-Weyl results rigorous* (float); U(1)-false).** The 140 smaller non-b00 blocks were checked to form exactly 70 C-T orbits {b,-b}: every partner exists, and one representative was taken per orbit. With the 2 (+-1,+-1) representatives, that is 72 block evaluations per leaf. On leaf 268 (A86 centre and box, A86 mu = 1.0747), **all 70 smaller orbit representatives were evaluated (none extrapolated) in 39.5 s, and all 70 are plain-Weyl certified, max ub/mu = 0.823.** The 2 main representatives take 19.3 s (mean from the refinement runs). That gives **58.8 s per leaf for all 72 orbits, so 4.52 h for all 277 leaves** (serial, 1 thread). This excludes any extra refinement of failing leaves.

**3. Lemma S (sharper truncation, proved).** Let T be Hermitian with top-r eigenpairs kept (algebraic order, as eigh returns them). Let a = max(w_r, tau), where w_r is the largest dropped eigenvalue and lambda_min(T) > -tau. Then every dropped |w_j| <= a. With D2 = ||T||_F^2 - sum_{kept} w^2 >= sum_{dropped} w_j^2:
||sum_{dropped} (w_j/w0)^7 v_j v_j^dagger||_F = (sum_{dropped} (w_j/w0)^14)^{1/2} <= (a/w0)^6 sqrt(D2)/w0.
Proof: orthonormality of the v_j, and |w_j|^14 <= a^12 w_j^2 termwise. The A87/A88 lemma is the case a = sqrt(D2). Note: the "|w_j| <= |w_{r+1}|" step needs the negative side controlled, and tau does that.
Float realisation (rigorous* (float)): tau = 1e-3 w0 is certified at every point by fl-Cholesky of T + (tau - c) I, with c = 4 gamma_{m+2} tr(T + tau I) (Rump-type, factor 2 for complex). Eigenvalue rounding delta = 10 m eps ||T||_F is added to a and subtracted from w0. D2 is inflated by 4 m eps ||T||_F^2.
- V(pi,0): lambda_min/l0 = +1.67e-5 (T is PD there numerically). **Minimal certified rank r = 46** (bound 7.9e-10), versus the exact minimal rank 38 (exact tail at r = 46 is 3.3e-10). Bound vs rank: r = 32: 9.7e-9; 48: 7.4e-10; 64: 2.5e-10; 127: 7.9e-13. 1.08 MB/pt.
- dm: **r = 29** (bound 8.7e-10, exact minimal 25, exact tail 2.8e-10). 0.68 MB/pt.
- Rank 128 is kept for the 416 earlier points. The file format (row 0 = kept eigenvalues, then the V columns) is unchanged, so old and new files load identically.

**4. N = 304 b00 Fourier pass, resumed with Lemma S (U(1)-false).** Top-64 eigh first, falling back to 128 if needed (0 fallbacks).
- **272 new points: 416 -> 688 / 5929 (11.6%)** in 308 s, at 1.105 s/pt (numeric). The batch was capped at 300 s to fit the session, so it is smaller than the planned 800-1000 points.
- Rank: min 27, max 29, **mean 27.5**. The Cholesky tau certificate succeeded at all 272 points. Max tail bound is 9.9995e-10 <= 1e-9 (rigorous* (float)). Storage is **0.646 MB/pt vs 3.0 MB/pt at rank 128 (4.65x smaller)**.
- Drift at 3 batch points ((28,10), (32,24), (36,21)): stored factors vs dense eigh truncated at the same rank: ||diff||_F <= 1.09e-15. |dl0| <= 8.4e-15. Dense full Z00 vs the stored rank-r factors: 3.0e-10 to 4.1e-10, below the per-point bound of 9.4e-10 to 1.0e-9. That is the intended truncation, not drift.
- Disk: factors 1.43 GB, plus 1.48 GB staging. **Projected total 4.81 GB (was 17.84 GB at rank 128).** **Remaining: 5241 points, about 1.61 h.**

**Next (A90).** (a) Leaf 212: a depth-3 split of [(0,1),(1,0)] and [(0,1),(1,1)], and a depth-2 split of kid (1,1), to reach 15/15. (b) Finish the Fourier pass (1.61 h, about 5 batches), then the chunked fft2 from the rank-r factors and L_psi on the in-band coefficients. (c) Start the 72-orbit sweep over the 277 leaves (4.5 h, checkpointed per leaf). (d) arb re-run of the binding boxes.


## Addendum 90 (2026-12-12): leaf 212 closed (28 boxes, exact tiling, max ub/mu 0.9962), so 15/15 worst V_pi0 leaves are certified for all four (+-1,+-1) blocks; N = 304 b00 Fourier pass at 1304/5929 (22.0%), 1.37 h remaining  [U(1)-false]

Scripts (a18/): a90_leafsplit.py, a90_four_run.py. Results: a90_leafsplit.json, a90_four_run.json. Scratch: /tmp/ym35/a90 (leafsplit staging; Astack.bin removed), /tmp/ym35/a87/four (factors, resumed in place), /tmp/ym35/a88/B00.tmp (staging, reused). Compute was strictly serial via run18.sh (1 GiB AS cap, 1 thread, nice 19). Peak RSS: leafsplit 441 MiB, four 767 MiB. MemAvailable stayed at or above 10.3 GiB. All numbers are float64 (rigorous* at most), not arb. The A64 ||W||^2 = 4.1114 caveat applies.

**1. Leaf 212 (6_0.11) CERTIFIED (nested L4 + plain-Weyl + C-T pairing, all proved; numbers rigorous* (float); U(1)-false).** The machinery is unchanged: a90_leafsplit.py runs a89_leafsplit.py verbatim up to its driver. The 10 A89-certified boxes are reused from a89_leafsplit.json, which is valid because that code is deterministic. The 3 open boxes were re-evaluated and bisected by the A86 rule, with DMAX = 5. 23 new box evaluations were needed.
- [(0,1),(1,0)] (A89 1.0119, re-evaluated identically) -> 4/4 depth-3 boxes certified, max 0.9469. [(0,1),(1,1)] (1.0082) -> 4/4, max 0.9433.
- Kid (1,1) (1.1400): its depth-2 boxes (0,0) and (0,1) are certified at 0.9906 and 0.9872. Boxes (1,0) at 1.0070 and (1,1) at 1.0036 -> 8/8 depth-3 boxes certified, max 0.9432.
- **28 certified boxes in total** (12 at depth 2, 16 at depth 3). **Exact tiling was checked in rational arithmetic** (Fraction of the float endpoints): all boxes lie inside B, there are 0 interior overlaps, and the volume sum equals vol(B) exactly (fraction 1.0). NESTED L4 branch identity holds in every box.
- Max ub/mu by block: (1,-1) 0.9962 (A89 box [(0,1),(0,0)]; min margin 0.0038), and (1,1) 0.8572. Min mu is 1.392 (parent A86 mu 1.213). Max r_in is 0.190.
- **Worst-15 status: 15/15 worst V_pi0 leaves certified for all four (+-1,+-1) blocks** (rigorous* (float)). Blocks (-1,+-1) are covered by the A88 C-T pairing lemma.

**2. N = 304 b00 Fourier pass (Lemma S unchanged; bounds rigorous* (float); timings numeric; U(1)-false).** Wall cap was 660 s.
- **616 new points: 688 -> 1304 / 5929 (22.0%)** in 664 s, at 1.065 s/pt. The Cholesky tau certificate succeeded at all 616 points. There were 0 top-128 fallbacks.
- Rank: min 27, max 29, **mean 28.93**. Max tail bound is 9.99999e-10 <= 1e-9. Storage is 0.680 MB/pt.
- Drift at 3 new points ((36,22), (44,6), (50,28)): stored factors vs dense eigh at the same rank give ||diff||_F <= 9.4e-16, and |dl0| <= 8.0e-15. Dense full Z00 vs the rank-r factors is 2.9e-10 to 3.2e-10, below the per-point bounds of 8.9e-10 to 9.7e-10. That is the intended truncation, not drift.
- Disk: factors 1.85 GB (directory 1.8 GB), plus 1.48 GB staging. Projected total is 4.99 GB. /tmp has 23 GB free. **Remaining: 4625 points, about 1.37 h** (numeric).

**Next (A91).** (a) Finish the Fourier pass (1.37 h; about 6 batches of 11 min, or fewer longer ones), then the chunked fft2 from the rank-r factors and L_psi on the in-band coefficients. (b) Start the checkpointed 72-orbit sweep over the remaining 262 leaves (about 4.5 h; 2 main reps plus 70 small orbit reps per leaf). Use recursive block-only refinement for any leaf that fails. (c) arb re-run of the binding box of leaf 212 (margin 0.0038), and of leaf 268.

## Addendum 91 (2026-12-12): N = 304 real-axis b00 Fourier pass, 1304 -> 2656 / 5929 [U(1)-false]

Setting unchanged from A87-A90: Lemma S (proved) adaptive-rank truncation with absolute tolerance 1e-9, fl-Cholesky certificate lambda_min(T) > -1e-3 w_0 (rigorous* (float)), float64, A64 ||W||^2 = 4.1114 caveat still applies. Script a18/a91_four_run.py (A90 script with output a91_four_run.json), run via run18.sh (1 GiB AS, 1 thread, nice 19), wall cap 1500 s. Resumed in place from /tmp/ym35/a87/four/ckpt.jsonl.

**1. Progress (numeric timings, rigorous* (float) bounds).**
- **1352 new points: 1304 -> 2656 / 5929 (44.8%)** in 1506.5 s, mean 1.108 s/pt (last point (72,27)).
- Cholesky tau certificate passed at all 1352 new points. Top-128 fallbacks: 0.
- Rank: min 28, max 30, **mean 28.93**. **Max tail bound 9.99988e-10 <= 1e-9.** Storage 0.680 MB/pt.
- Safety re-check at V(pi,0) and dm (full spectrum): both Cholesky-certified, dm rank 29 (bound 8.7e-10, exact dropped mass 2.8e-10, minimal exact rank 25).

**2. Drift check (3 new points: (50,29), (62,27), (72,27)).** Stored factors vs dense eigh cut at the same rank: ||diff||_F = 1.16e-15, 7.2e-16, 3.6e-16 (all <= 1e-14), |dl0| <= 7.5e-15. Dense full Z00 vs rank-r factors: 2.9e-10, 3.1e-10, 3.5e-10, below per-point bounds 8.8e-10, 8.7e-10, 8.6e-10 (intended truncation, not drift).

**3. Resources.** Factors 2.77 GB (directory 2.6 GB with du), staging 1.48 GB, projected total 4.99 GB; /tmp 22 GB free (83% used). **Remaining: 3273 points, about 1.01 h** (numeric). Peak RSS 775 MiB (793,820 KiB by run18 monitor); MemAvailable min 7.1 GiB during the run, 10.5-11.9 GiB typical.

**Next (A92).** Finish the Fourier pass (~1.0 h, ~3 batches of 25 min), then chunked fft2 from the rank-r factors and L_psi on in-band coefficients; start the checkpointed 72-orbit sweep over the remaining 262 leaves (~4.5 h); arb re-run of the binding boxes of leaves 212 and 268.


## Addendum 92 (2026-12-12): N = 304 real-axis b00 Fourier pass 4328 / 5929 (73.0%) [U(1)-false]

Setting unchanged from A87-A91: Lemma S (proved) adaptive-rank truncation with absolute tolerance 1e-9, fl-Cholesky certificate lambda_min(T) > -1e-3 w_0 (rigorous* (float)), float64, A64 ||W||^2 = 4.1114 caveat still applies. Script a18/a92_four_run.py (= a91_four_run.py with output a92_four_run.json), run via run18.sh (1 GiB AS, 1 thread, nice 19), wall cap 1600 s. Resumed in place from /tmp/ym35/a87/four/ckpt.jsonl.

**1. Progress (numeric timings, rigorous* (float) bounds).**
- **1672 new points: 2656 -> 4328 / 5929 (73.0%)** in 1602.7 s, mean 0.953 s/pt (last point (96,51)).
- Cholesky tau certificate passed at all 1672 new points. Top-128 fallbacks: 0.
- Rank: min 28, max 36, **mean 31.25**. **Max tail bound 9.99949e-10 <= 1e-9.** Storage 0.735 MB/pt.
- Safety re-check at V(pi,0) and dm (full spectrum): both Cholesky-certified, V(pi,0) rank 46 (bound 7.9e-10), dm rank 29 (bound 8.7e-10).

**2. Drift check (3 new points: (72,28), (83,48), (96,51)).** Stored factors vs dense eigh cut at the same rank: ||diff||_F = 1.16e-15, 9.5e-16, 8.1e-16 (all <= 1e-14), |dl0| <= 6.7e-15. Dense full Z00 vs rank-r factors: 3.5e-10, 3.3e-10, 3.3e-10, below per-point bounds 8.4e-10, 7.8e-10, 7.7e-10 (intended truncation, not drift).

**3. Resources.** Factors 3.99 GB, staging 1.48 GB, projected total 5.17 GB; /tmp 21 GB free (84% used). **Remaining: 1601 points, about 0.42 h** (numeric; one final batch). Peak RSS 775 MiB in-script (787,736 KiB by run18 monitor); MemAvailable min 10.3 GiB, max 11.5 GiB in 20 s samples.

**Next (A93).** Finish the last 1601 points (~25 min), then chunked fft2 from the rank-r factors and L_psi on in-band coefficients; start the checkpointed 72-orbit sweep over the remaining 262 leaves (~4.5 h).


## Addendum 93 (2026-12-12): N = 304 real-axis b00 Fourier grid COMPLETE 5929 / 5929 (100.0%), full integrity audit, legacy factors re-certified [U(1)-false]

Setting unchanged from A87-A92: Lemma S (proved) adaptive-rank truncation with absolute tolerance 1e-9, fl-Cholesky certificate lambda_min(T) > -1e-3 w_0 (rigorous* (float)), float64, A64 ||W||^2 = 4.1114 caveat still applies. Scripts a18/a93_four_run.py (= a92_four_run.py, wall cap 2100 s), a18/a93_recert.py, a18/a93_audit.py (+ JSON outputs), all via run18.sh (1 GiB AS, 1 thread, nice 19), strictly serial. Resumed in place in /tmp/ym35/a87/four.

**1. Final batch (numeric timings, rigorous* (float) bounds).**
- **1601 new points: 4328 -> 5929 / 5929 (100.0%)** in 1772.9 s, mean 1.10 s/pt; last point (152, 0) = V(pi,0) itself.
- Cholesky certificate passed at all 1601 new points; top-128 fallbacks 0; rank min 32, max 46, mean 38.82 (0.912 MB/pt); max tail bound 9.99929e-10 <= 1e-9.
- Safety re-check (full spectrum): V(pi,0) rank 46 (bound 7.9e-10; exact minimal rank 38), dm rank 29 (bound 8.7e-10; exact minimal 25), both Cholesky-certified.

**2. Drift check (3 new points, incl. V(pi,0) = (152,0)).** Stored factors vs dense eigh cut at the same rank: ||diff||_F = 5.3e-16 at (96,52), 7.2e-16 at (113,19), **1.11e-15 at (152,0) = V(pi,0)** (all <= 1e-14); |dl0| <= 4.4e-15. Dense full Z00 vs rank-r factors: 3.3e-10, 3.0e-10, 3.3e-10, below per-point bounds 7.5e-10, 9.99e-10, 7.9e-10 (intended truncation, not drift).

**3. Legacy re-certification (finding).** The first 416 points (96 A87 pilot + 320 A88) had been stored with fixed rank 128 and the OLD lemma, with tail bounds up to 2.79e-9 > 1e-9 (and no Cholesky flag, 96 had no rank field). They were recomputed with the A93 Lemma S evaluator (a93_recert.py, 485 s): rank 26-27 (mean 26.94), max tail bound 9.998e-10, Cholesky 416/416, 0 fallbacks, dense-vs-lowrank 3.9e-10 and same-rank drift 9.0e-16 on a 3-point check. New factors replaced the old files and ckpt records in /tmp/ym35/a87/four (backups: /tmp/ym35/a93/ckpt_pre_swap.jsonl, /tmp/ym35/a93/legacy_old/, /tmp/ym35/a93/ckpt_before.jsonl). Freed 1.0 GB. This closes the gap that the global bound was only <= 2.79e-9 before.

**4. Complete 5929 / 5929 integrity audit (a93_audit.py, rigorous* (float) bookkeeping).**
- ckpt.jsonl: 5929 lines, 5929 unique, 0 duplicates, 0 missing, 0 extra vs expected grid {(j,k): 0<=k<=j, j+k<=152}. p_j_k.npy: 5929 files, 0 missing, 0 extra, **5929 load cleanly**, 0 corrupt/inconsistent (shape (1469, rank) complex128, all finite, w real ascending, w[-1] = l0 > 0 matching ckpt to 1e-12, rank matches ckpt).
- Column norms |v|=1: max deviation 1.2e-15.
- **Global rank over all 5929: min 26, max 46, mean 32.05, median 30; 0 points at rank 128.**
- **Global max tail bound over all 5929: 9.99999e-10 (0 points above 1e-9).**
- **Cholesky: 5929 / 5929 pass (0 fail), all 5929 records Lemma S, 0 K=128 fallbacks.**
- Factor disk: 4.467 GB (4.2 GiB by du; mean 0.753 MB/pt, vs 17.8 GB at fixed rank 128). Staging file /tmp/ym35/a88/B00.tmp (1.48 GB) removed after verification; /tmp 21 GB free (85% used); /tmp/ym35/a87/four kept intact.

**5. Resources.** Peak RSS 775 MiB (769,312 KiB by run18 monitor) for the Fourier pass, 774 MiB for the recert (790,940 KiB monitor), audit about 41 MiB monitor. MemAvailable 10.5-11.7 GiB typical; it dipped to 3.9 GiB and 4.6 GiB for two stretches, which coincided with an external sand-host process (RSS about 3.4 GB), not with this job (job RSS stayed under 800 MiB). No overlap of my heavy jobs.

**Status.** The certified N = 304 real-axis b00 Fourier sample grid (5929 points on Delta_2D) is complete and every point is stored as a rank-26..46 factorisation with certified tail <= 1e-9. The 2D Fourier coefficients themselves (fft2 over the 32-fold symmetric torus grid) and L_psi have NOT yet been computed; no claim about the sup bound on T^2 follows from this addendum alone.

**Next (A94).** Chunked fft2 over T^2 from the rank-r factors (Delta_2D -> full 304 x 304 via the proved symmetry), accumulating in-band coefficients with the truncation tail budget, then L_psi on in-band coefficients; then the checkpointed 72-orbit non-b00 sweep (~4.5 h) over the remaining 262 leaves.

## Addendum 94 (2026-12-12): matrix-level 16-fold symmetry of Z00 verified (<= 8.4e-16, real orthogonal congruence, no transpose/conjugation); orbit-reduced chunked 304x304 fft2 pipeline validated (Parseval 8.0e-16); certified tail + rank-truncation budget for the global b00 d0^2 bound; FULL fft2 running (checkpointed) [U(1)-false]

Scripts / data: computations/p2opp_tail_s4_2026_12_10/a18/{a94_sym.py, a94_fft_pilot.py, a94_fft_full.py, a94_summary.py, a94_audit_md.py} + JSON {a94_sym.json, a94_fft_pilot.json}; scratch /tmp/ym35/a94 (row-band transposes of the A87-A93 factors, Q checkpoint qck.npz; not committed). Strictly serial under run18.sh (1 GiB AS, 1 thread, nice 19). Peak RSS: sym 369 MiB, pilot 537 MiB, full run 686 MiB (so far). MemAvailable 11.4-11.9 GiB throughout. All U(1)-false; float64 (rigorous* (float)), not arb; ||W||^2 = 4.1114 caveat (A64).

**1. Matrix-level symmetry (algebra proved; check rigorous* (float), U(1)-false).** Lemma Sym94: A_(f q) = W_f A_q W_f^T (A56 real signed permutations W_f, b00 -> b00) and q0+q1 even for all 85 harmonics (A77) give T(f x) = W_f T(x) W_f^T (reindex q -> f(q), f orthogonal) and T(x + (pi,pi)) = T(x). Z00 = (1+c)P0 - (T/l0)^7 is a spectral function of T, hence **Z00(f x + s(pi,pi)) = W_f Z00(x) W_f^T for all 16 elements: a real orthogonal congruence with NO transpose and NO complex conjugation.** Direct dense check at x = (0.73, 0.41) (85-image reference evaluator, full eigh, all 16 elements): max|Z(gx) - W Z W^T| / max|Z| <= 8.4e-16, Frobenius rel <= 1.3e-15, | ||Z(gx)||_F - ||Z(x)||_F | <= 6.0e-15, T spectra agree to 2.4e-15. Negative controls: the transpose and conjugate variants W Z^T W^T, W conj(Z) W^T fail at 0.400 relative. Consequences (proved): Zhat_(f k)[pl a, pl b] = sg_a sg_b Zhat_k[a,b]; Zhat_k = 0 for k0+k1 odd; ||Zhat_(fk)||_F = ||Zhat_k||_F; every unitarily invariant functional (||.||_F, ||.||_op, M00 = ||W||^2 ||Z00||_F of the Bernstein-strip lemma) is invariant. The exact sup_psi ||L_psi(.)|| transforms with the A70/A73 W_X sign rule and is NOT used here. Grid level: the 16 images of the 5929 Delta_2D grid points cover all 92416/92416 torus points (max multiplicity 8). Index orbits of the 8 permutations on b00: 256 (16 of size 1, 117 of size 4, 123 of size 8).

**2. fft2 pipeline pilot (rigorous* (float)).** Orbit-closed principal sub-block A (n = 17, the orbits of the largest Perron entries) on the FULL torus, rebuilt from the stored rank-r factors by Sym94: every torus point filled; multiply-hit boundary points agree to 3.6e-16 (grid-level symmetry check); **Parseval rel 8.0e-16**; odd-(k0+k1) energy exactly 0; Lemma O (proved: sum over an entry orbit of |Zhat_k[e]|^2 = (1/|Stab e0|) sum_g |Zhat_(g^-1 k)[e0]|^2) reproduces the direct P(k) to 1.1e-15 with 57 reps instead of 289 entries; k0^2 and k1^2 sums agree to 1e-15 (swap symmetry). Decay of the sub-block max ||Zhat_k||_F at |k|_1 = 0, 2, 4, 8, 16, 32, 64, 152: 0.446, 0.134, 2.1e-2, 5.1e-4, 2.2e-6, 9.4e-11, 9.8e-14, 2.9e-14 (float floor from |k|_1 ~ 48 on). 1.58 ms per 304x304 fft2: full direct 0.47 h of fft, orbit-reduced 0.06 h.

**3. Certified error budget for the global b00 bound (proved lemmas; numbers rigorous* (float)).**
- Strip tail (a76-a84 four_N, eta = 0.20, M00 = 306.34 (A86), N = 304): sup ||d0^2 (f - I_N f)|| <= **8.668e-5** (truncation 8.651e-5 + aliasing 1.74e-7); sup ||f - I_N f|| <= 6.97e-9.
- Lemma T94 (rank truncation, proved): with ||Z(x_j) - Ztilde(x_j)||_F <= tau = 1.0e-9 (A89 Lemma S, max over 5929 points 9.99999e-10), the interpolant of the error obeys sup ||I_N e||_F <= Lambda_N^2 tau and sup ||d0^2 I_N e||_F <= K^2 Lambda_N^2 tau (Banach-valued Bernstein in x0, K = 152); Lambda_304 = 4.1608 (numeric sample max over one cell, + 1e-3 margin) => **4.0e-4** (Frobenius units), 1.64e-3 after ||W||^2. Note: this is 19x the strip tail, so tau = 1e-9 (not the strip) now limits the certified d0^2 bound unless S_true >> 1e-3.
- Certified form: S00_F := sup_(x,psi) ||d0^2 L_psi Z00|| <= ||W||^2 (sum_k k0^2 ||Zhat_k^DFT||_F + 4.0e-4) + 8.67e-5, same for d1^2 by exact swap symmetry.

**4. FULL fft2 (running, NOT yet a claim).** a94_fft_full.py (59 orbit-closed row bands of width ~24, 1770 band pairs A <= B, Hermitian mirror for A < B, orbit reps only) is running serially and checkpoints Q(k) per band in /tmp/ym35/a94/qck.npz (pass 1, the 6.3 GB band transpose of all 5929 factors, took 13 s; ~1 s per band pair, ~30 min total). When it finishes, a94_summary.py + a94_audit_md.py produce the global Parseval check, sum_k k0^2 ||Zhat_k||_F and the certified S00_F; these go in Addendum 94b. **No global sup / S00_F value is claimed in this addendum.**

### Next (A94b / A95)
(a) Finish the full fft2 (resumes from qck.npz), run a94_summary.py and a94_audit_md.py, append as A94b. (b) Exact sup_psi ||L_psi(Zhat_k)|| on the significant coefficients only (|k|_1 <= ~48, ~1.2e3 k before the 8x Sym94 reduction), built by direct low-rank DFT sums over the 5929 factors, replacing the crude ||W||^2 ||.||_F step on the head; Frobenius route only for the remainder. (c) Lower tau (rank +2..4 per point) if the 4.0e-4 truncation term binds. (d) 72-orbit non-b00 sweep (~4.5 h); arb re-run of the A90 binding boxes.

## Addendum 94b (2026-12-12): FULL orbit-reduced chunked 304x304 fft2 of Z00 on T^2 (Parseval 2.823e-15); certified global b00 Frobenius-route d0^2 bound S00_F <= 22.36 [U(1)-false]

Scripts / data: computations/p2opp_tail_s4_2026_12_10/a18/{a94_sym.py, a94_fft_pilot.py, a94_fft_full.py, a94_summary.py, a94_audit_md.py} + JSON {a94_sym.json, a94_fft_pilot.json, a94_fft_full.json, a94_summary.json}; scratch /tmp/ym35/a94 (row-band transposes of the A87-A93 factors, Q checkpoint, Pk.npy; not committed). All jobs strictly serial under run18.sh (1 GiB AS, 1 thread, nice 19). Peak RSS (KiB) / MemAvailable min-max (MiB): sym 377496 / 11611-11890; pilot 550136 / 11912-11912; full 673932 / 10282-11900. All U(1)-false; float64 (rigorous* (float)), not arb; ||W||^2 = 4.1114 caveat (A64).

**1. Matrix-level symmetry (algebra proved; check rigorous* (float), U(1)-false).** Lemma Sym94: A_(f q) = W_f A_q W_f^T (A56 signed permutations, b00 -> b00) and q0+q1 even for all 85 harmonics (A77) give T(f x) = W_f T(x) W_f^T and T(x+(pi,pi)) = T(x); Z00 is a spectral function of T, so **Z00(f x + s(pi,pi)) = W_f Z00(x) W_f^T for all 16 elements: a real orthogonal congruence, with NO transpose and NO complex conjugation.** Direct dense check at x = (0.73, 0.41) (85-image reference evaluator, full eigh): all 16 elements max|Z(gx) - W Z W^T| / max|Z| <= 8.436e-16, Frobenius rel <= 1.273e-15, | ||Z(gx)||_F - ||Z(x)||_F | <= 5.995e-15, T-spectra agree to 2.442e-15. Negative controls: the transpose / conjugate variants fail at 0.4001 relative. Consequences (proved): Zhat_(f k)[pl a, pl b] = sg_a sg_b Zhat_k[a,b], Zhat_k = 0 for k0+k1 odd, ||Zhat_(fk)||_F = ||Zhat_k||_F, and every unitarily invariant functional (||.||_F, ||.||_op, M00 = ||W||^2 ||Z00||_F) is invariant; the exact sup_psi ||L_psi(.)|| needs the A70/A73 W_X sign rule and is NOT used here. Grid level: the 16 images of the 5929 Delta_2D grid points cover all 92416/92416 torus points (max multiplicity 8). Index orbits of the 8 permutations on b00: 256 (sizes {'1': 16, '4': 117, '8': 123}).

**2. Pilot (rigorous* (float)).** Orbit-closed principal sub-block A (n = 17, the orbits of the largest Perron entries), full torus rebuilt from the stored rank-r factors by Sym94: every torus point filled, multiply-hit boundary points agree to 3.609e-16; Parseval rel 7.971e-16; odd-(k0+k1) energy exactly 0.0; orbit-rep reduction (Lemma O: sum over an entry-orbit of |Zhat_k[e]|^2 = (1/|Stab|) sum_g |Zhat_(g^-1 k)[e0]|^2, proved) reproduces the direct P(k) to 1.118e-15; 1.577 ms per 304x304 fft2.

**3. FULL chunked fft2 of Z00 on T^2 (rigorous* (float)).** 59 orbit-closed row bands (width ~24), all band pairs A <= B (Hermiticity |Zhat_k[b,a]| = |Zhat_(-k)[a,b]| for A < B), 142683 entry-orbit representatives fft2'd (vs 2.15M entries direct), wall 1392 s (fft 361.1 s). **Parseval: spatial (1/N^2) sum_torus ||Z||_F^2 = 0.511238036350936 vs spectral sum_k ||Zhat_k||_F^2 = 0.511238036350935, rel 2.823e-15.** Odd-(k0+k1) energy rel 0; k0<->k1 symmetry of P(k) to 2.416e-17. Decay max_(|k|_1 = r) ||Zhat_k||_F: 0: 0.5359, 2: 0.2163, 4: 0.05183, 6: 0.008526, 8: 0.001291, 12: 7.156e-05, 16: 4.941e-06, 24: 3.115e-08, 32: 2.151e-10, 48: 9.973e-13, 64: 6.395e-13, 96: 3.588e-13, 128: 2.585e-13, 152: 2.288e-13, 200: 1.735e-13, 300: 1.696e-13; float floor for |k|_1 >= 64: 6.395e-13. Sums: sum_k ||Zhat_k||_F = 2.237, **sum_k k0^2 ||Zhat_k||_F = 5.439** (= k1^2 sum 5.439), sum |k0 k1| ||Zhat_k||_F = 3.545; the |k|_1 >= 64 float floor contributes only 5.814e-05 to the k0^2 sum. Top coefficients: [0, 0]: 0.5359, [-1, -1]: 0.2163, [1, 1]: 0.2163, [1, -1]: 0.2163, [-1, 1]: 0.2163, [0, 2]: 0.0747.

**4. Certified global b00 bound (Lemma T94 proved; four_N tail proved; DFT sums rigorous* (float)).** Lemma T94: with ||e(x_j)||_F <= tau = 1e-09 (A89 Lemma S), sup||I_N e||_F <= Lambda^2 tau and sup||d0^2 I_N e||_F <= K^2 Lambda^2 tau (Bernstein, K = 152; Lambda_304 = 4.162, numeric sample max + 1e-3). Strip tail (eta = 0.20, M00 = 306.34, N = 304): d0^2: 8.668e-05; sup: 6.966e-09. Truncation: d0^2 0.0004002, sup 1.732e-08 (Frobenius units).
- **S00_F := sup_(x in T^2, psi) ||d0^2 L_psi Z00|| <= ||W||^2 (sum k0^2 ||Zhat_k||_F + K^2 Lambda^2 tau) + tail = 22.36** (same for d1^2 by exact swap symmetry). Sanity: sup ||W||^2 ||Z00||_F <= 9.199 (real-axis value 4.1114 x 0.715 = 2.94).
- Against the A74-A76 budget: the local exact-L_psi curvature was S = 1.5309e-3 (dm macro-cube); the Frobenius-route global S00_F is 1.461e+04 x larger, so chord_sub = h^2 S/4 <= 4e-7 would need h_sub <= 0.0002675 (A76 design: 0.023-0.032). **Honest reading: the global b00 Fourier data are now complete and certified, but the crude ||L_psi Y|| <= ||W||^2 ||Y||_F step is far from the exact-L_psi scale (factor 1.461e+04 above A74's local S); the in-band coefficients reach the float floor by |k|_1 ~ 48-64, so only ~10^3 coefficients matter and exact L_psi on those is the next lever.** Not yet: exact L_psi on in-band coefficients, non-b00 blocks, arb.

### Next (A95)
(a) Exact sup_psi ||L_psi(Zhat_k)|| on the significant coefficients (|k|_1 <= 48, ~1.2e3 k, reduced 8x by Sym94 + conjugation): build Zhat_k[:, :] for those k only by direct low-rank DFT sums over the 5929 factors (chunked by row bands as here), apply the A71/A74 L_psi pipeline, and replace the Frobenius route; use the Frobenius bound only for the |k|_1 > 48 remainder. (b) Same fft2 for the two (+-1,+-1) orbit blocks (m = 1260). (c) Checkpointed 72-orbit non-b00 sweep over the remaining 262 leaves (~4.5 h). (d) arb re-run of the binding A90 boxes.

## Addendum 95 (2026-12-12) - exact sup_psi L_psi on the b00 Fourier modes: certified global S00 = 0.02921 [U(1)-false, rigorous* (float64, not arb); A64 ||W||^2 = 4.1114 caveat applies]

Scripts: a18/a95_{lib,common,bands,fft_reps,probe,probe2,reorg,test,val2,sweep,final}.py; data: a18/a95_sweep_t1.jsonl (167 mode records), a18/a95_final.json, a18/a95_test.json, a18/a95_val2.json.
- **Per-mode bound (proved, given the float64 inputs):** write Zhat_k = Zh + i Za (Zh, Za Hermitian); the (k,-k) pair gives 2 Re(e^{i th} Zhat_k) = 2(cos th Zh - sin th Za). G(psi) = PV(H(psi)) is a degree-4 trigonometric polynomial in psi (9-point sampling), so by operator Cauchy-Schwarz c_k := sqrt||C0h^2 + C0a^2|| + sum_{m=1..4} sqrt||A_h^2 + B_h^2 + A_a^2 + B_a^2|| >= sup_{th,psi} ||cos th G_h(psi) - sin th G_a(psi)||; cF_k is the same with Frobenius norms (cF >= c_op). Operator norms via eigsh on the sum-of-squares operator (matrix-free, streaming from disk; residuals <= 1.5e-14). Validation (a95_val2.json): PV vs compress/expand 2.0e-15 rel, psi reconstruction <= 1.1e-15 rel; (a95_test.json): Hermiticity <= 2.6e-12, Parseval <= 1.6e-13, direct DFT entry <= 7e-10 (k = (12,8)), tiny modes only.
- **Sweep (numeric execution, all finished cleanly):** 167 records (105 with exact c_op, 62 Frobenius-only cF), covering all 153 D4-orbit representatives of the 1089 modes with |k|_1 <= 32 (0 missing, 0 NaN/Inf, op <= cF for every record). Exact c_op on |k|_1 <= 24, cF on 26 <= |k|_1 <= 32. Orbit invariance of c_k checked on two full 8-member D4 orbits ((4,2) and (3,1)): agree to <= 1e-15 relative (e.g. c_op = 2.31667129e-05 in all 8 members of the (4,2) orbit, 8.84009493e-05 in all 8 of the (3,1) orbit). Exact c_op / cF ranges over 0.090-0.160, i.e. exact L_psi gains 6-11x over the Frobenius step on every mode.
- **Assembly (a95_final.py, ./run18.sh: peak RSS 356 KiB for the assembly itself, MemAvailable 11.9 GiB; sweep ran at ~300-520 MiB RSS, 10-11 GiB free):**
  - head (exact c_op, |k|_1 <= 24; cF on 26..32): S00_head = 0.0272252 (S11 identical by swap symmetry; S01_head = 0.0193394). Head partial sums converge: |k|_1 <= 8: 0.025521; <= 16: 0.027178; <= 24: 0.027219; <= 32: 0.027225. The cF shell 26..32 contributes only 6.3e-6.
  - remainder |k|_1 > 32 (Frobenius, ||W||^2 = 4.1114): 2.561e-4.
  - rank-truncation (Lemma T94, 4.002e-4 x ||W||^2): 1.645e-3. This term is NOT tightened here; it is the 2nd-largest piece (5.6%).
  - strip tail (eta = 0.20, M00 = 306.34, N = 304): 8.668e-5.
  - **S00_cert = sup_(x,psi) ||d0^2 L_psi Z00|| <= 0.029213** (rigorous* (float64)); shares: head 93.2%, truncation 5.6%, remainder 0.88%, strip 0.30%. S11_cert = 0.029213, S01_cert = 0.019611, sup||L_psi Z00||_cert = 0.013150 (vs Frobenius route 9.199).
  - Dominant modes: (1,1) orbit c = 1.542e-3 (cF 9.885e-3), (2,0) 3.307e-4, (2,2) 3.245e-4, (3,1) 8.84e-5.
- **Against previous bounds:** 765x below the A94 Frobenius-route 22.36, but **19.08x ABOVE the A74 local exact-L_psi S = 1.5309e-3 (dm macro-cube)**: the global bound is not as small as the local one. Chord budget chord_sub = h^2 S/4 <= 4e-7 now requires **h_sub <= 0.00740** (was 2.675e-4 under A94); the A76-A80 design values h_sub = 0.023 / 0.032 give 3.86e-6 / 7.48e-6, i.e. 9.7x / 18.7x over budget. So the A76-A80 chord terms are NOT yet covered by a global-S00 argument at their current h_sub; either refine h_sub by ~3.1-4.3x, or tighten S00 (the truncation term and the (1,1) mode are the levers).
- **Not done / caveats:** float64 (not arb); U(1)-false; ||W||^2 = 4.1114 (A64) still enters the remainder and truncation terms; non-b00 blocks and the two (+-1,+-1) orbit blocks (m = 1260) not covered; D4 orbit invariance of c_k checked numerically on two orbits only (the other orbits are taken by symmetry, Sym94).

### Next (A96)
(a) Tighten S00: replace the ||W||^2 Frobenius truncation step (1.645e-3) by a rank-r operator bound, and move the cF shell/remainder to exact c_op for |k|_1 <= 32 (cheap, ~5e-6 only), to bring S00 toward ~0.027 and test the chord budget at h_sub = 0.0074. (b) Decide whether the chord budget should use the global S00 (0.0292) or a per-leaf local bound (A74 style, 1.5e-3, 19x smaller): per-leaf local exact-L_psi would restore h_sub ~ 0.023-0.032. (c) Same fft2 + exact-L_psi pass for the (+-1,+-1) m = 1260 blocks. (d) Checkpointed 72-orbit non-b00 leaf sweep (262 leaves, ~4.5 h); arb re-run of binding boxes (#212, #268, A86 5_1).

## Addendum 96 (2026-12-12, YM Bot): coherent (phase-preserving) b00 curvature on Δ_2D, tile Lipschitz bound, C_F reduction; no new T(x) evaluations  [U(1)-false; rigorous* (float) unless marked proved / numeric]
Scripts (a18/): a96_arith.py, a96_acc.py, a96_eval.py, a96_common.py, a96_tile.py, a96_cf.py, a96_zfro.py (+ a96_*.json). Scratch /tmp/ym35/a96. All jobs serial under run18.sh (1 GiB AS), peak RSS 745 MiB (a96_cf), MemAvailable >= 10.6 GiB. The A64 ‖W‖² = 4.1114 caveat is inherited wherever ‖W‖² is used.
1. **C_F (what is and is not shown).** (proved) W W* = diag(d) (A46), hence for T_ψ(Y) = PV(W Y W*): T T* = PV ∘ M_{d⊗d} ∘ PV, so ‖T_ψ‖²_{F→F} = λ_max(PV M_{d(ψ)} PV) on the 55³ = 166,375-dim PV-compressed space. The A64 constant ‖W‖² = 4.1114 drops PV. (numeric, NOT proved) power iteration on T*T from a random start converges to ‖T_ψ‖_{F→F} = 0.054230 (ψ = 0) and 0.054249 (ψ = π/2), i.e. 75.8x below ‖W‖²; all 167 A95 records satisfy cF/‖Ẑ_k‖_F in [0.0284, 0.0457] <= 0.0543 and c_op/‖Ẑ_k‖_F in [0.00317, 0.00713]. A rigorous sup_ψ certificate for C_F is NOT done (needs a certified upper bound on λ_max of the 166k-dim operator, uniform in ψ via the degree-<=4 trig structure). Conditional on C_F = 0.0543: trunc 1.645e-3 -> 2.17e-5, rem(>32) 2.56e-4 -> 3.4e-6, strip 8.7e-5 -> 1.1e-6 (M00 already contains ‖W‖²), uniform rest 2.036e-3 -> 7.36e-5 (a96_tile.json). Proved value stays 2.036e-3, dominated 81% by the T94 term. (The F->op alternating-maximisation number in a96_cf.json, 0.0049, is a heuristic and is below the observed c_op ratio 0.00713; ignore it.)
2. **Coherent H00(x) = ∂0² Z00^{<=16}(x) = -Σ_{|k|_1<=16} k0² e^{ik·x} Ẑ_k** at 12 points (half-plane modes + h.c., entry check against the stored Cholesky factors at the 7 grid points: rel max entry error 4e-8 (I1) .. 2.4e-5 (V_π0), 3.3e-7 (dm); the 5 swapped points are exact W-congruent images, not separately checked). Exact c_op (ψ-Fourier degree 4, Lanczos), Hermitian H so Za = 0: V_00 2.859e-3, V_π0 4.820e-3, I1 (∂0²) 6.334e-3 / (∂1² = swap) 8.691e-3, E0 4.769e-3 / 7.542e-3, Ea 9.265e-3, dm 5.396e-3, mid (95,19) 5.555e-3 / 1.0108e-2. A95's mode-wise sum was 0.027178, so phase cancellation (Hypothesis A) is real: 2.7x (mid) to 9.5x (V_00) smaller; spatial variation (Hypothesis B) is also real: 3.5x across Δ_2D, max probe 1.0108e-2 at mid (a cF scan of Δ_2D has not been run, so the true spatial max is not certified).
3. **Cross-check vs A74 FAILS (not an independent confirmation).** At p_c = (π/4 + 0.02, π/4 + 0.02): c_op(H00) = 5.391e-3 (exact p_c), 5.262e-3 at p1 (38,38), 5.529e-3 at (40,40); ‖H00(p_c)‖_F = 0.6498 against A74's ‖∂0²Z‖_F = 2‖Ẑ_20‖_F/r² = 0.7596; A74's ∂0² exact part is 1.139e-3 (2E_20/r² = 1.05e-3). Moreover the stored A87/A95 factors give ‖Z00(dm-grid)‖_F = 0.7150 (tr 0.7111) against A74's ‖Zc‖_F = 0.7908. The A87 grid object and the A74 centre object are therefore NOT the same Z00 to ~10% in value and ~5x in c_op(∂0²). Reconciling them (one single-point T(x) diagnostic at dm, entrywise Z compare) is the top priority; until then the A95/A96 numbers describe the A87-grid Z00 only.
4. **Tile bound (proved lemma; numbers rigorous* (float), grid Z00).** sup_{|x−x_B|_∞ <= r} sup_ψ ‖L_ψ(∂a∂b Z00)‖ <= c_op(H(x_B)) + r (S3_d0 + S3_d1) + shell(16,32] + rem(>32) + trunc + strip with S3_d0 = Σ_{|k|_1<=16} |k0|³ c_k = 0.07911, S3_d1 = Σ k0²|k1| c_k = 0.04241 (lip 0.1215 per unit r), shell 4.73e-5, rem 2.561e-4, trunc 1.645e-3, strip 8.67e-5 (uniform rest 2.0355e-3). Chord (h²/4) S with r = h/2: **max h_sub for chord <= 4e-7: V_00 0.0165, V_π0 0.0144, dm 0.0139, E0 0.0124, I1 0.0118, Ea 0.0115, mid 0.0112** (conditional on C_F = 0.0543: 0.0197 / 0.0165 / 0.0158 / 0.0138 / 0.0129 / 0.0126 / 0.0121). At A76-A80 sizes the chord is 0.83e-6..1.8e-6 (h = 0.023) and 1.75e-6..3.6e-6 (h = 0.032), i.e. 2-9x over budget. **Verdict: the budget does NOT close at h_sub = 0.023-0.032 without new T(x) data on the A87-grid Z00**; even a zero head leaves a proved floor h <= 0.0280 from the trunc term alone (0.147 with C_F). Binding items: coherent head (3-10e-3), Lipschitz term (1.4e-3 at h = 0.023), trunc (1.6e-3).
5. Recommended A97: (a) reconcile A74 vs grid Z00 at dm (single T evaluation, entrywise); (b) certify C_F = sup_ψ sqrt(λ_max(PV M_d PV)) rigorously; (c) cF scan of coherent H00 over Δ_2D to bound the spatial max; (d) coherent ∂³ (c_op of Σ k0³ …) instead of Σ|k|³c_k to shrink the Lipschitz term.


## Addendum 97 (2026-12-12, YM Bot): A74-vs-A87-grid Z00 discrepancy at dm FULLY EXPLAINED (all-block Z vs b00 block only; no bug); C_F certified: sup_psi ||T_psi||_{F->F} <= 0.09567 (43x below ||W||^2 = 4.1114); uniform rest floor 2.036e-3 -> 9.36e-5  [U(1)-false; rigorous* (float64) unless marked proved / numeric]
Scripts (a18/): a97_zall.py, a97_cop.py, a97_cf.py, a97_tile.py (+ a97_zall.json, a97_cop.json, a97_cf.json, a97_tile.json). Scratch /tmp/ym35/a97. All jobs serial under run18.sh (1 GiB AS, 1 thread, nice 19). Peak RSS: a97_cf 508 MiB, a97_zall 319 MiB, a97_cop 438 MiB, a97_tile ~0; MemAvailable 11.6-12.0 GiB throughout.

**1. Resolution of the A74 vs A87-grid mismatch at dm = p_c = (pi/4 + 0.02, pi/4 + 0.02): NOT a bug or convention error -- the two objects are different matrices.** A74 (a74_cauchy2d_fast.py) defines Z blockwise over ALL 145 blocks: Zc = -T_b^7/l0^7 for every b != b00 (l0 = top eigenvalue of the b00 block at the same x) and (1+c)P - T^7/l0^7 on b00, and its printed '||Zc||_F' (center_dft_check.Zc_F = 0.79083), the DFT Frobenius table fro[a,b] (so ||d0^2 Z||_F = 2||Zhat_20||_F/r^2 = 0.759613) and the exact L_psi (H = sum over blocks of scatter(va Z_b va^+), then PV) all refer to the FULL Z. A87-A96 use Z00 = the b00 block only (m = 1468). Same definition of Z on b00 in both (c = 0.715, power 7, Perron P = v0 v0^+, same T; 1/2 factors and k = 6 vs 7 are not involved; dm exact vs grid point (39,39) differs by 6.5e-4 in x: 0.715010138 at exact dm vs 0.715010113 at the grid point).
Exact-point diagnostic (a97_zall.py, 7-point stencil h = 0.01 along x0 for d0^2; error ~h^6): at EXACT p_c, b00 only vs all blocks:
- ||Z00||_F = 0.715010138341696 (b00), ||Z||_F(all 145 blocks) = **0.790830643960645** vs A74 0.7908306439606405 (rel 5.6e-15); b00 vs A87 low-rank grid value 0.71501011 (grid offset). Largest non-b00 contributors: blocks (-1,1) 0.2294, (-1,-1) 0.0653, (-2,2) 0.0115 (the (+-1,+-1) blocks are the m = 1260 blocks).
- ||d0^2 Z||_F: all blocks **0.7596133498075** vs A74 0.7596133498169 (rel 1.2e-11 = stencil error); b00 only 0.6497533 vs A96 H00 0.6498 (A96's <=16-mode coherent sum, rel 1e-4).
- Exact L_psi c_op of d0^2 Z (A95 psi-Fourier pipeline, same code for all three): **all blocks 1.04674153e-3 vs A74 exact_part(d=0) 1.04674153e-3 (rel 1.5e-10)**; b00 only **5.39116789e-3** vs A96 5.391e-3 (1.6e-4); rest-only (144 blocks) 4.99376e-3. So c_op(all) = 1.047e-3 << c_op(b00) = 5.391e-3 ~ c_op(rest) = 4.994e-3: the non-b00 blocks interfere DESTRUCTIVELY with b00 inside L_psi (5.15x at dm). cF (Frobenius route) all 6.94e-3 vs b00 2.566e-2.
- The '~5x off' quoted in A96 (1.139e-3 vs 5.396e-3) is this 5.15x; A74's own d = 0 value in a74_cauchy2d_dm.json is exact_part 1.04674e-3 (bounds['0.0']; the 1.139e-3 quoted in A96 is a different A74 entry, not needed), and the exact reproduction here is 1.04674153e-3.
- **Consequences for A94-A96 (proved by the exact decomposition, numbers rigorous* float):** every A94-A96 quantity is a statement about the b00 block alone: S00 (A95, 0.029213), the coherent H00 c_op list, the tile bound/h_sub. They are NOT bounds on the full sup_psi ||d0^2 L_psi Z|| (A74/A76-A80 object): sup of the sum != sum of sups, and at dm the full value is 5.15x smaller, but the other 144 blocks (esp. (+-1,+-1)) cannot be dropped and their Fourier data (A98+) are needed to bound the full object. The A95 '19.1x above A74' comparison therefore mixes objects; at dm the factor decomposes as (b00 vs all-blocks) 5.15x x (global-sup vs local center, phase/spatial) ~3.7x.

**2. C_F certified (PROVED reduction, majorants proved, eigenvalues rigorous* (float64)).** Correction to the Goal-2 brief: PV is a FIXED projector (Pi1 (x) Pi1 (x) Pi1, rank 55^3); only d depends on psi: d_r(psi) = sum_{i: RO_i = r} |va_i(psi)|^2 with va_i = ph_{S0_i}(psi) kh_i, W W^* = R D D^* R^T = diag(d) (each column of R has ONE entry, so diagonal even though RO is not injective: 1328 of 2744 rows hit). A(psi) = PV M_{d(psi)xd(psi)} PV, ||T_psi||^2_{F->F} = lambda_max(A(psi)). d_r(psi) is a trig polynomial of degree 4 containing only the harmonics k = 0, 2, 4 (FFT of a 4096-point grid: odd-k coefficients <= 1.7e-17, k = 2: 0.112, k = 4: 0.102 vs k = 0: 1.2), i.e. pi-periodic and even in psi (not exploited since the majorant is sup_psi). Also max_r sup_psi d_r = 1.41117 (grid + Bernstein factor 1.0031), so ||W_b00||^2 <= 1.4112 already (A64's 4.1114 is the all-block W and is 2.9x loose for b00 alone).
- (i) psi-uniform majorant (proved): d_r(psi) <= D_r := sup_psi d_r (4096-grid max x 1/(1 - h deg/2) Bernstein, x(1+1e-12)); M_{d(psi)} <= M_D Loewner => A(psi) <= PV M_D PV for ALL psi. No psi-grid Weyl lemma is needed (the Weyl route would need Lipschitz constant ~ ||M'|| ~ 4 ||d|| |dpsi| and a grid ~1e6 points; the monotone majorant avoids it at the cost of sup-per-row, whose loss is tiny: power iteration lambda_max(PV M_D PV) = 3.250e-3 (sqrt 0.05701) vs 2.951e-3 (psi = 0, sqrt 0.05432) vs 2.940e-3 (psi = pi/2, sqrt 0.05422)).
- (ii) tensor majorant (proved): D[i1,i2,i3] <= f1[i1] f2[i2] f3[i3] (L-BFGS-optimised in the log domain with the last step enforcing feasibility exactly: f1 f2 f3 >= D at every supported index) => M_D <= (x)_a diag(f_a[i] f_a[j]) and PV = (x)_a Pi1 => lambda_max(PV M_D PV) <= prod_a lambda_max(Pi1 diag(f_a f_a^T) Pi1) with three 55 x 55 dense eigenproblems: lambdas 0.209185, 0.209176, 0.209182, product 9.1531e-3. **C_F <= sqrt(9.1531e-3 (1 + 1e-10)) = 0.095672 (rigorous* (float64))**: 43.0x below ||W||^2 = 4.1114 (and 14.7x below 1.4112); 1.68x above the numeric lambda_max of PV M_D PV (0.05701), so the rank-1-in-3-links majorant costs 1.68x. (A96's '75.8x' compared against 4.1114; against b00's own 1.4112 it is 26x.)
- Updated uniform rest (shell(16,32] exact, unchanged 4.73e-5; trunc T94 4.002e-4 x C_F = 3.83e-5; rem(>32) 2.561e-4 x C_F/||W||^2 = 5.96e-6; strip 8.668e-5 x C_F/||W||^2 = 2.02e-6 [M00 carries a single ||W||^2 factor, A86]): **9.359e-5 (was 2.0355e-3; 21.8x)**; floor h <= 0.1308 (was 0.0280). A95 mode-wise global S00 (b00 only): 0.029213 -> 0.027271 (head 0.027225 unchanged; the remainder terms were 1.99e-3 -> 4.6e-5).
- Tile h_sub (chord <= 4e-7, coherent b00 head c_op + Lipschitz 0.1215 r + new rest): V_00 0.0164 -> **0.01964**, V_pi0 0.01439 -> 0.01645, dm 0.01390 -> 0.01575, E0 0.01244 -> 0.01374, I1 0.01182 -> 0.01293, Ea 0.01155 -> 0.01257, mid 0.01117 -> **0.01210** (b00-only; A76-A80's 0.023 / 0.032 still give chord 0.58e-6..1.5e-6 / 1.25e-6..3.1e-6, i.e. 1.4-8x over 4e-7). The head and the Lipschitz term are now the binding terms (rest is 0.9% of S), so the lever is the full-block coherent head (non-b00 blocks cancel 5x at dm), not further C_F work.
- Caveats: C_F is rigorous* (float64: 55 x 55 dense eigh, margins 1e-10, no arb); D uses a 4096-point sup + Bernstein margin (degree 4 verified numerically by FFT, not symbolically); applies to L_psi on b00 for arbitrary complex Y (any F->F step in the A94-A95 remainder/truncation/strip terms); the A64 4.1114 caveat is removed for those b00 terms but remains for any all-block W step.

### Next (A98)
(a) Full-object bound: the A76-A80 chord needs sup ||d0^2 L_psi Z|| of the FULL Z; build the non-b00 coherent picture: (+-1,+-1) blocks (m = 1260, 0.2294 + 0.0653 at dm in ||Z||_F, dominant) first -- fft2 of those four blocks reusing the A94-A95 pipeline (or direct all-block coherent probes at the 12 Delta_2D points via the a97_zall/a97_cop path, ~7 min per probe), then the cancellation-aware bound c_op(H_all(x_B)) + Lipschitz. (b) Per-leaf all-block local bound (A74-style, 1.05e-3 at dm) gives h_sub ~ 0.023-0.032 at dm; check it at I1, E0, mid where b00 c_op was 6-10e-3. (c) Tighten the tensor majorant (1.68x) with a 2-term majorant; cheap but only worth ~0.4x on a 0.9% term.


## Addendum 98 (2026-12-12, YM Bot): the dm destructive interference is carried by the FOUR (±1,±1) blocks alone; certified all-block C_F (W_all) = 0.2796 (14.7x below ‖W‖² = 4.1114, A64 caveat reduced); all-block c_op(∂0² Z_all) at V_π0 / I1 / mid  [U(1)-false; rigorous* (float64) unless marked proved / numeric]
Scripts (a18/): a98_shell.py, a98_zall.py, a98_cf.py (+ a98_shell_{dm,Vpi0,I1,mid}.json, a98_zall_{Vpi0,I1,mid}.json, a98_cf.json). Scratch /tmp/ym35/a98 (Y_b.npy for the three new points), A97 Y_b reused for dm. All jobs serial under run18.sh (1 GiB AS, 1 thread, nice 19); peak RSS <= 507 MiB over all jobs (a98_shell 498-507 MiB, a98_cf 427 MiB, a98_zall <= 311 MiB); MemAvailable 11.0-11.9 GiB (5.5-6.1 GiB during the Vpi0/I1/mid probe stages, other jobs on the box), never below 5.5 GiB. E0 NOT probed (elapsed-time rule: 3 probes already ~36 min).
**1. Block-shell decomposition at dm = p_c (exact psi-Fourier c_op of L_psi(∂0² Z) summed over the listed blocks; same code as a97_cop.py; the 145-block index set is the parity lattice b0+b1 even, |b|_inf <= 8; shells by |b|_inf have 1, 4, 8, 12, 16, 20, 24, 28, 32 blocks; (±1,0),(0,±1) are NOT blocks):**
| blocks | n | c_op | cF | c_op / all |
|---|---|---|---|---|
| b00 | 1 | 5.3912e-3 | 2.566e-2 | 5.15 |
| b00 + (±1,±1) (the four m = 1260 blocks) | 5 | **1.0990e-3** | 7.450e-3 | 1.050 |
| + |b|_inf <= 2 (8 blocks, m <= 1172) | 13 | 1.04687e-3 | 6.941e-3 | 1.0001 |
| + |b|_inf <= 3 | 25 | 1.046742e-3 | 6.93705e-3 | 1.0000001 |
| |b|_inf <= 4 / 6 / 8 (all 145) | 41 / 85 / 145 | 1.0467415e-3 | 6.937048e-3 | 1 |
Single (±1,±1) blocks added to b00: (-1,-1) and (1,1) 5.367e-3 (barely cancel; cF 2.42e-2; alone ‖G‖_F(psi=0) 9.2e-4), (-1,1) and (1,-1) 3.119e-3 (cF 1.79e-2; alone 6.27e-3). Pairs: {(-1,1),(1,-1)} 2.469e-3, {(-1,-1),(1,1)} 5.349e-3, mixed pairs 3.075e-3. So the 5.15x cancellation needs ALL FOUR (±1,±1) blocks (each pair of the anti-diagonal blocks (-1,1),(1,-1) does 2.2x, the diagonal pair almost nothing, all four 4.9x); the |b|_inf = 2 shell contributes the last 5.0%, |b|_inf = 3 the last 1.2e-4 relative, |b|_inf >= 4 only 7.5e-11 absolute. **b00 + the four (±1,±1) blocks (5 of 145, 4 of them m = 1260) reproduce the full c_op to 5%, the 13-block |b|_inf <= 2 set to 1e-4.** (Higher shells are numerically irrelevant at dm: block ‖Z_b‖_F <= 1e-7 beyond |b|_inf = 3.)
**2. Certified C_F for the full W (rigorous* (float64), same ψ-uniform diagonal + 3-link tensor majorant as A97; PROVED reduction WW* = diag(d_S) for any block set S since each column of every R_b has one entry; for block-stacked Y the bound is on λ_max(PV M_{d_S x d_S} PV)):** C_F(b00) <= 0.09567 (reproduces A97: sup d 1.4112), C_F(rest, 144 blocks) <= 0.27959 (sup d 3.1210; 14.7x below ‖W‖²), **C_F(all 145) <= 0.27962 (sup_psi max_r d = 4.1241 with the Bernstein margin 1.0031, grid max 4.111428885 = A64's ‖W‖² = 4.1114 exactly; ratio 14.70x below ‖W‖² = 4.1114 as the F->F constant)**. (Numeric lower bounds: power iteration 0.2796 all, 0.2722 rest, 0.05686 b00, i.e. the all-block majorant is within 1.0003x of the numeric λ_max of PV M_D PV.) Use: any F->F step on the non-b00 blocks or the all-block rank/strip/tail terms can use 0.2796 instead of ‖W‖² = 4.1114 (14.7x), b00-only steps 0.0957 (43x). NOT done: re-deriving the A94-A95 truncation/strip/remainder terms for the all-block Z (these are b00-only objects).
**Harmonic content of d_r(psi) justified from the definition (proved structurally, numerically verified):** fastphi.phis = [1, sqrt2 D^{1/2}_{ab}(q) (4 entries), sqrt3 (ISO^T (D^{1/2} (x) D^{1/2}) ISO)_{ab}(q) (9 entries)]; each entry is a homogeneous polynomial of degree t = 0, 1, 2 in q (checked: q -> 2q scales entry s by 2^{t_s} with t = [0,1,1,1,1,2,...,2], max deviation 0.0). On q = (sin psi, 0, cos psi, 0) a homogeneous degree-t polynomial lies in span{e^{ijpsi}: j = -t, -t+2, ..., t}, so g_s := |phi_s|² lies in span{1, cos 2psi, sin 2psi, cos 4psi, sin 4psi}; every d_r = Σ_s Cmat[r,s] g_s (Cmat[r,s] = Σ_{i: RO_i = r, SS_i = s} kh_i², all blocks). The 5-coefficient fit of g_s reproduces 200 random psi to 2.2e-15. So "degree 4, harmonics 0, 2, 4 only" is exact (no 4096-pt FFT needed); the 4096-point grid max + Bernstein factor 1/(1 - h deg/2) remains the sup (not symbolic, but the 5-coefficient form could be maximised exactly per row).
**3. All-block probes of c_op(L_psi(∂0² Z_all)) (a98_zall.py exact stencil h = 0.01 + a98_shell.py; b00 values reproduce A96 coherent H00: V_π0 4.820e-3, I1 6.334e-3, mid 5.555e-3, dm 5.396e-3 to <= 1e-3):**
| point | ‖Z_all‖_F | b00 c_op | b00+(±1,±1) | all 145 | b00/all | ‖∂0²Z_all‖_F | head-only h (chord 4e-7) | h with b00 Lipschitz 0.1215r + rest 9.4e-5 (numeric proxy) |
|---|---|---|---|---|---|---|---|---|
| dm (π/4+0.02)² | 0.7908 | 5.391e-3 | 1.099e-3 | 1.0467e-3 | 5.15 | 0.7596 | 0.0391 | 0.0246 |
| V(π,0) | 0.7232 | 4.827e-3 | 3.722e-3 | 3.641e-3 | 1.33 | 1.920 | 0.0210 | 0.0182 |
| I1 (π/2,π/4) | 0.8185 | 6.334e-3 | 7.79e-4 | 9.16e-4 | 6.92 | 0.7752 | 0.0418 | 0.0251 |
| mid (95,19) | 0.7827 | 5.555e-3 | 9.96e-4 | 9.61e-4 | 5.78 | 0.7759 | 0.0408 | 0.0250 |
(E0 not run; ∂1² at mid not run.) At I1 and mid the 5-block sum is slightly BELOW the all-block value (7.79e-4 vs 9.16e-4), i.e. the |b|_inf >= 2 blocks add a little back; at V(π,0) the (±1,±1) blocks barely cancel b00 (1.33x) and ‖∂0² Z_all‖_F = 1.92 (2.5x larger than at dm), so V(π,0) is now the binding probe: c_op 3.64e-3 gives head-only h = 0.0210 (< A76-A80's 0.023) and 0.0182 once a Lipschitz/rest proxy is included. The h columns are NOT certified: they use only the center c_op of ∂0² (not ∂1², ∂0∂1), and the Lipschitz proxy is the b00-only constant, not an all-block one. Like-for-like (∂0² center only, same Lipschitz proxy, b00 vs all): h 0.0158 -> 0.0246 (dm), 0.0148 -> 0.0251 (I1), 0.0156 -> 0.0250 (mid), 0.0164 -> 0.0182 (V(π,0)), i.e. 1.6-1.7x away from V(π,0), 1.1x at V(π,0). (A97's tabulated b00 h_sub 0.0121-0.0196 took the larger of ∂0²/∂1², e.g. I1 ∂1² b00 8.69e-3, so its numbers are lower than the ∂0²-only b00 column here.)
**Verdict:** the all-block coherent head closes A76-A80's 0.023-0.032 only away from V(π,0) (head-only 0.039-0.042 at dm, I1, mid, so 0.023 is met even with the Lipschitz proxy, 0.032 is not: proxy h = 0.025); near V(π,0) (and other points where the (±1,±1) blocks do not cancel b00) the head c_op 3.6e-3 limits h <= 0.021. These are center values, not a tile bound.
### Next (A99)
(a) ∂0²/∂1²/∂0∂1 all-block c_op at V(π,0) and its neighbors E0, Ea, V_00 (E0 and V_00 not probed) with the 5-block set (b00 + four m = 1260 blocks: ~4x cheaper than 145 blocks); (b) all-block Lipschitz (third-derivative) constant from the 5-block Fourier path, with C_F(all) = 0.2796 for the rest terms; (c) if V(π,0) remains 3.6e-3, use a tighter local tile near V(π,0) (h ~ 0.015) rather than a global 0.023-0.032.

## Addendum 99 (2026-12-12, YM Bot): full 2D Hessian (∂0², ∂1², ∂0∂1) of the 5-block model b00 + (±1,±1) at 7 Δ_2D probes; 140-block remainder bound; the four (±1,±1) blocks form ONE D4 orbit; adaptive-rank N = 304 benchmark for (1,1)  [U(1)-false; rigorous* (float64) unless marked proved / numeric]
Scripts (a18/): a99_common.py, a99_y.py, a99_cop.py (only5 mode of a98_shell.py), a99_rest.py, a99_sym.py, a99_pair.py, a99_bench.py (+ a99_y_{dm,Vpi0,I1,mid,E0,Ea,V00}.json, a99_cop_<probe>_{Y0,Y1,Y01}.json, a99_rest.json, a99_sym.json, a99_pair.json, a99_bench.json). Scratch /tmp/ym35/a99/<probe>/{Y0,Y1,Y01}/Y_<b>.npy. All jobs serial under run18.sh (1 GiB AS, 1 thread, nice 19). Peak RSS over all A99 jobs 542 MiB (a99_sym; a99_cop <= 508 MiB, a99_y <= 367 MiB, a99_pair 324 MiB, a99_rest 102 MiB); MemAvailable 11.0-12.1 GiB at job ends, minimum sampled 3.6 GiB (other jobs on the box), never below 3.5 GiB.
**1. 5-block Hessian (a99_y.py: Z_5 = Z_b00 + Σ_{b∈(±1,±1)} Z_b, same definitions as A97/A98 zall, 7-point stencil h = 0.01; Y0 = ∂0²Z_5, Y1 = ∂1²Z_5, Y01 = ∂0∂1Z_5 = ((∂0+∂1)² − ∂0² − ∂1²)/2; exact psi-Fourier c_op of L_psi(Y) over the 5 blocks, A95 pipeline):** the recomputed Y0 agrees with the A97/A98 Y_b to max-abs 0.0 at dm, V(π,0), I1, mid (all 5 blocks), and the dm/V(π,0)/I1/mid ∂0² 5-block c_op values are A98's. At the axis/diagonal-symmetric probes dm (t0 = t1), V(π,0), Ea, V_00 the ∂1² c_op equals the ∂0² c_op to <= 7e-14 relative although the block matrices Y0 and Y1 differ (rel. diff 0.24-1.0), consistent with the swap symmetry.
| probe | x | ℓ0 | c_op ∂0² | c_op ∂1² | c_op ∂0∂1 | max over Hessian | ‖Y0‖_F / ‖Y1‖_F / ‖Y01‖_F (5 blocks) |
|---|---|---|---|---|---|---|---|
| dm (π/4+0.02)² | (0.8054, 0.8054) | 2.9636 | 1.0990e-3 | 1.0990e-3 | 1.4962e-3 | 1.496e-3 | 0.7592 / 0.7592 / 0.6723 |
| V(π,0) | (π, 0) | 1.4250 | 3.7218e-3 | 3.7218e-3 | 2.0350e-3 | 3.722e-3 | 1.9194 / 1.9194 / 1.5742 |
| I1 (π/2, π/4) | (1.5708, 0.7854) | 2.5673 | 7.7857e-4 | 1.3163e-3 | 9.9928e-4 | 1.316e-3 | 0.7746 / 1.0475 / 0.6182 |
| mid (95,19) | (1.9635, 0.3927) | 2.1663 | 9.9613e-4 | 2.9801e-3 | 1.5359e-3 | 2.980e-3 | 0.7756 / 1.4475 / 0.7429 |
| E0 | (3π/4, 0) | 1.7740 | 1.7003e-3 | **5.7158e-3** | 2.1112e-3 | **5.716e-3** | 0.9865 / 1.7944 / 0.9495 |
| Ea | (3π/4, π/4) | 2.0541 | 1.8994e-3 | 1.8994e-3 | 1.5726e-3 | 1.899e-3 | 1.1423 / 1.1423 / 0.6745 |
| V_00 | (0, 0) | 3.3965 | 8.3829e-4 | 8.3829e-4 | 7.7185e-4 | 8.383e-4 | 0.5532 / 0.5532 / 0.7443 |
Findings: (i) the full Hessian does NOT change the binding corner among the probes away from E0: the largest Hessian entry at dm, I1, mid, Ea, V_00 is 1.3e-3 to 3.0e-3 (mid ∂1² 2.98e-3); at V(π,0) the ∂0²/∂1² value 3.72e-3 stays the largest. (ii) **E0 = (3π/4, 0), a neighbour of V(π,0) on the t1 = 0 edge, has c_op(∂1²Z_5) = 5.716e-3, 1.54x the V(π,0) value 3.72e-3**, so E0, not V(π,0), is the largest 5-block Hessian value among the 7 probes; E0's ∂0² is only 1.70e-3. This is a 5-block center value (the |b|_inf >= 2 remainder is bounded in item 2 only for ∂0² at dm, V(π,0), I1, mid); it means any tile bound near the t1 = 0 edge must use ∂1², and the A98 suggestion of a local tile h ~ 0.015 near V(π,0) must be checked at E0 as well. No tile bound is claimed here.
**2. 140-block remainder (a99_rest.py; ∂0² only, from the A97/A98 all-block Y_b scratch; bound c_op(L_psi Y_rest) <= C_F,rest · ‖Y_rest‖_F with C_F,rest = 0.27959 from A98, psi-uniform; rigorous* float64):**
| probe | ‖Y_rest140‖_F | |b|_inf = 2 shell (8 blocks) | |b|_inf >= 3 (132 blocks) | C_F bound rest140 | C_F bound |b|_inf >= 3 | 5-block c_op ∂0² |
|---|---|---|---|---|---|---|
| dm | 0.024770 | 0.024767 | 3.722e-4 | 6.925e-3 | 1.041e-4 | 1.099e-3 |
| V(π,0) | 0.038143 | 0.038140 | 4.042e-4 | 1.066e-2 | 1.130e-4 | 3.722e-3 |
| I1 | 0.029165 | 0.029162 | 4.443e-4 | 8.154e-3 | 1.242e-4 | 7.786e-4 |
| mid | 0.023217 | 0.023215 | 3.301e-4 | 6.491e-3 | 9.230e-5 | 9.961e-4 |
The |b|_inf >= 3 tail is negligible (<= 1.24e-4, about 3-16% of the 5-block ∂0² c_op); the |b|_inf = 2 shell (8 blocks) carries essentially all of ‖Y_rest‖_F and its C_F bound (6.5e-3 to 1.07e-2) is 2-10x the 5-block value, so the F-route bound on the remainder is NOT sharp enough: A98 showed directly that the 13-block |b|_inf <= 2 set differs from all 145 by only 1e-4 relative at dm. Closing the remainder needs the coherent 13-block (5 + |b|_inf = 2) computation, not the F-route bound. E0, Ea, V_00 have no all-block Y scratch, so no remainder bound there yet.
**3. Symmetry of the four (±1,±1) blocks (a99_sym.py, a99_pair.py):** algebra (proved, from the construction of the A56/A62 block maps): A_{gq}[b'] = P_g A_q[g^{-1}b'] P_g^T with P_g a signed permutation, hence T_{b'}(f_g x) = P_g T_{src}(x) P_g^T for all x; T_b(x + (π,π)) = T_b(x) (all harmonics have q0 + q1 even); T_b(−x) = T_b(x)^T = conj T_b(x); and since ℓ0(x) (top eigenvalue of T_b00) is D4-invariant, the same identities hold for Z_b = −T_b^7/ℓ0^7. Numeric checks at x = (0.73, 0.41) (rigorous* float64): D4 identity + (π,π) shift on the corner blocks, worst relative defect 4.69e-16; T_b(−x) vs T_b^T 1.05e-16, vs conj T_b 0.0; Hermiticity defect <= 5.6e-17; Z-level D4 identity worst relative defect 2.83e-15, |Δℓ0| <= 8.9e-16. **Orbit structure (exact, from the block permutation table): D4 acts transitively on {(1,1), (−1,−1), (1,−1), (−1,1)}, so all four (±1,±1) blocks lie in ONE orbit**; the stabilizer of (1,1) has order 2 (identity and the coordinate swap (e1,e2) -> (e2,e1)). On the N = 304 torus (92,416 points) the (1,1) block has 23,256 orbits under its stabilizer + (π,π) translation, and 11,705 with x -> −x also included (vs 5,929 points in Δ_2D for b00). Central pairing b <-> −b: the orientation used in a99_sym.py (T_{−b} vs P T_b^T P^T) gave relative defect 0.997, an orientation bookkeeping error in that check only; the corrected check a99_pair.py verifies **T_b(x) = P T_{−b}(x)^T P^T** with (−b, pl, sg) = BM[gc][b]: relative defect 3.71e-17 for (1,1) <-> (−1,−1) and 2.84e-17 for (1,−1) <-> (−1,1), Z-level 1.18e-15 and 8.88e-16, confirming A88.
**4. Adaptive-rank N = 304 benchmark for Z_(1,1) (a99_bench.py, 10 Δ_2D grid points, m = 1260; numeric timing):** per point mean 3.64 s (b00 ℓ0 1.68-3.67 s, T_(1,1) 0.30-1.62 s, eigh 0.68-0.96 s); spectral Z vs direct T^7 max-abs <= 2.3e-16; adaptive rank for Frobenius tail <= 1e-9: mean 24.4, max 35 (at V(π,0)); operator-tail rank 18-34; actual truncation error 7.8e-10 to 9.4e-10; ρ/ℓ0 = 0.526-0.757. Rank-r factor storage mean 492 kB/point. Estimates: **5,929 Δ_2D points ~ 6.0 h and 2.92 GB; 11,705 stabilizer-reduced torus orbits ~ 11.7 h and 5.68 GB** (the four blocks are one orbit, so one block's data plus the D4 transport gives all four). Peak RSS 463 MiB.
### Next (A100)
(a) coherent 13-block (|b|_inf <= 2) Hessian at E0 and its neighbours to decide whether E0's ∂1² 5.7e-3 is the binding value, and a local tile near E0/V(π,0); (b) remainder for ∂1², ∂0∂1 and at E0, Ea, V_00; (c) the (1,1) N = 304 Fourier pass on the 11,705-orbit (or 5,929-point) domain, estimated 6-12 h, checkpointed.

## Addendum 100 (2026-12-12, YM Bot): coherent 13-block (|b|_inf <= 2) full 2D Hessian (d0^2, d1^2, d0d1) at 7 Delta_2D probes; certified 132-block (|b|_inf >= 3) tail for all three Hessian components at E0, V(pi,0), dm, Ea, V_00; D4 orbit structure of the 8-block |b|_inf = 2 shell; streaming N = 304 FFT / disk feasibility  [U(1)-false; rigorous* (float64) unless marked proved / numeric]

Scripts (a18/): a100_probe.py, a100_sym.py, a100_y.py, a100_cop.py (+ a100_sym.json, a100_y_{E0,Vpi0,dm,edge_pi2,edge_7pi8,Ea,V00}.json, a100_cop_<probe>_{Y0,Y1,Y01}.json for the same 7 probes). Scratch /tmp/ym35/a100/<probe>/{Y0,Y1,Y01}/ (the 5-block Y_b are symlinks to the A99 scratch; the |b|_inf = 2 Y_b files were removed after each c_op pass to save disk). All jobs serial under run18.sh (1 GiB AS, 1 thread, nice 19), zero overlap. The A100 chains (a100_chain2.sh) computed a100_y for Ea and V_00 but no c_op; after they exited, Ea and V_00 Y were recomputed (identical rest132 numbers) and a100_cop run for both. Peak RSS over all A100 jobs 525,484 KiB = 513 MiB (a100_cop_edge_pi2; a100_sym 503 MiB, a100_y <= 352 MiB); MemAvailable at job ends 6.7-12.0 GiB, minimum sampled 6.0 GiB. All jobs exit 0.

**1. D4 orbit structure of the |b|_inf = 2 shell (a100_sym.py).** Shell census (exact, from the block keys): |b|_inf = 0,1,2,...,8 has 1, 4, 8, 12, 16, 20, 24, 28, 32 blocks; **1 + 4 + 8 + 132 = 145** (census_ok true). The 8 shell-2 blocks split into **two D4 orbits of size 4** (exact, from the block permutation table BM; |orbit| x |stab| = 8 for both):
- diagonal orbit {(+-2, +-2)} (all sign combinations), m = 942; stabilizer of (-2,-2) order 2: identity and the swap (e1,e2) -> (e2,e1);
- axis orbit {(2,0), (-2,0), (0,2), (0,-2)}, m = 1172; stabilizer of (-2,0) order 2: identity and (e1,e2) -> (e1,-e2).
Central pairing b <-> -b (proved, A88/A99) maps each orbit to itself: (-2,-2)<->(2,2), (-2,2)<->(2,-2), (-2,0)<->(2,0), (0,-2)<->(0,2). So one representative per orbit, transported by D4 and the pairing, gives all 8 blocks.
On the N = 304 torus (92,416 points) each shell-2 orbit representative has 23,256 orbits under its stabilizer + (pi,pi) translation and **11,705** with x -> -x included, the same counts as the (1,1) block in A99.
Numeric checks at x = (0.73, 0.41) (rigorous* float64): D4 identity T_{b'}(f_g x) = P_g T_src(x) P_g^T worst relative defect 2.01e-16; Z-level 2.66e-15 (|dl0| <= 8.9e-16); T_b(x+(pi,pi)) = T_b(x) 2.15e-16; T_b(-x) = T_b^T 1.15e-16; central pairing at T level 6.26e-17, Z level 1.34e-15; Hermiticity <= ~1e-16. Hessian-level pairing (Y0, Y1, Y01) on the A99 corner blocks at E0: 1.92e-11; direct vs paired (-2,0) shell-2 Hessian at E0: 1.03e-11 (Y0), 5.79e-12 (Y1), 1.26e-11 (Y01) relative, at the finite-difference round-off level.

**2. Coherent 13-block Hessian (a100_y.py + a100_cop.py; 7-pt stencil h = 0.01 as A99; exact psi-Fourier c_op of L_psi(Y) over the coherent sum of the 13 blocks b00 + (+-1,+-1) + {|b|_inf = 2}; rigorous* float64).** 5-block values are A99's (recomputed 5-block rows at edge_pi2, edge_7pi8, Ea, V_00 agree with A99 where A99 has them, e.g. Ea 1.899425e-3, V_00 8.382940e-4).
| probe | x | 5-blk d0^2 | 13-blk d0^2 | 5-blk d1^2 | 13-blk d1^2 | 5-blk d0d1 | 13-blk d0d1 | max 13-blk |
|---|---|---|---|---|---|---|---|---|
| V_00 | (0, 0) | 8.3829e-4 | 7.1989e-4 | 8.3829e-4 | 7.1989e-4 | 7.7185e-4 | 5.6525e-4 | 7.199e-4 |
| dm | (0.8054, 0.8054) | 1.0990e-3 | 1.0469e-3 | 1.0990e-3 | 1.0469e-3 | 1.4962e-3 | 1.4560e-3 | 1.456e-3 |
| (pi/2, 0) | (1.5708, 0) | 8.6253e-4 | 7.6009e-4 | 3.7779e-3 | 3.8202e-3 | 1.1967e-3 | 1.0583e-3 | 3.820e-3 |
| Ea | (3pi/4, pi/4) | 1.8994e-3 | 1.8911e-3 | 1.8994e-3 | 1.8911e-3 | 1.5726e-3 | 1.6789e-3 | 1.891e-3 |
| E0 | (3pi/4, 0) | 1.7003e-3 | 1.5988e-3 | **5.7158e-3** | **5.7409e-3** | 2.1112e-3 | 2.1365e-3 | **5.741e-3** |
| (7pi/8, 0) | (2.7489, 0) | 3.4456e-3 | 3.3790e-3 | 5.3741e-3 | 5.3172e-3 | 2.2901e-3 | 2.3449e-3 | 5.317e-3 |
| V(pi,0) | (pi, 0) | 3.7218e-3 | 3.6418e-3 | 3.7218e-3 | 3.6418e-3 | 2.0350e-3 | 1.8916e-3 | 3.642e-3 |
Findings: (i) adding the |b|_inf = 2 shell coherently changes the 5-block Hessian by at most ~27% (V_00 d0d1, 7.72e-4 -> 5.65e-4) and by <= 7% on the large edge values; the shell mostly lowers the value, but raises E0 d1^2 (+0.4%), E0 d0d1 (+1.2%), (pi/2,0) d1^2 (+1.1%), (7pi/8,0) d0d1 (+2.4%), Ea d0d1 (+6.8%). (ii) **E0 d1^2 stays the largest 13-block Hessian value among the 7 probes, 5.741e-3**, followed by (7pi/8,0) d1^2 5.317e-3, (pi/2,0) d1^2 3.820e-3 and V(pi,0) 3.642e-3. (iii) At dm the 13-block d0^2 value 1.04687e-3 reproduces A98's 13-block value (1.0001x the all-145 value 1.0467e-3). (iv) d1^2 = d0^2 to <= 1e-13 relative at the symmetric probes dm, V(pi,0), Ea, V_00. No tile bound is claimed.

**3. Certified 132-block tail |b|_inf >= 3 (a100_y.py; c_op(L_psi Y_rest132) <= C_F,rest ||Y_rest132||_F, C_F,rest = 0.27959 from A98, psi-uniform; rigorous* float64).** One block per central pair computed; partner counted with equal Frobenius norm.
| probe | ||Y_ge3||_F d0^2 | bound d0^2 | ||Y_ge3||_F d1^2 | bound d1^2 | ||Y_ge3||_F d0d1 | bound d0d1 | 13-blk max | all-145 enclosure of the max (13-blk -/+ bound) |
|---|---|---|---|---|---|---|---|---|
| E0 | 2.516e-4 | 7.033e-5 | 7.756e-4 | **2.169e-4** | 3.348e-4 | 9.359e-5 | 5.7409e-3 (d1^2) | [5.524e-3, 5.958e-3] |
| V(pi,0) | 4.042e-4 | 1.130e-4 | 4.042e-4 | 1.130e-4 | 3.821e-4 | 1.068e-4 | 3.6418e-3 | [3.529e-3, 3.755e-3] |
| dm | 3.722e-4 | 1.041e-4 | 3.722e-4 | 1.041e-4 | 3.646e-4 | 1.019e-4 | 1.4560e-3 (d0d1) | [1.354e-3, 1.558e-3] |
| Ea | 5.315e-4 | 1.486e-4 | 5.315e-4 | 1.486e-4 | 3.489e-4 | 9.755e-5 | 1.8911e-3 | [1.743e-3, 2.040e-3] |
| V_00 | 2.132e-4 | 5.961e-5 | 2.132e-4 | 5.961e-5 | 3.369e-4 | 9.421e-5 | 7.1989e-4 | [6.603e-4, 7.795e-4] |
The d0^2 tails at dm (1.041e-4) and V(pi,0) (1.130e-4) reproduce A99 exactly. Shell breakdown: the |b|_inf = 3 shell carries essentially all of the tail (e.g. E0 d1^2: 7.756e-4 of 7.756e-4; |b|_inf = 4 shell ~1e-6, |b|_inf >= 5 <= 2e-9). All tails are 1-16% of the corresponding 13-block value, except where the 13-block value is small (V_00 d0d1: 17%). **The all-block Hessian maximum at E0 (d1^2) lies in [5.524e-3, 5.958e-3]; its lower end exceeds the V(pi,0) upper end 3.755e-3, so E0, not V(pi,0), is certified (rigorous* float64, modulo the FD stencil) as the larger of the two.** (7pi/8,0) and (pi/2,0) have 13-block values but no rest132 data (NORM = 0 in that chain step); (7pi/8,0) d1^2 = 5.317e-3 could in principle approach E0 within a ~2e-4 tail, so its tail should be computed before declaring E0 globally binding. For reference the |b|_inf = 2 shell Frobenius norms ||Y_shell2||_F are E0 2.00e-2 / 6.10e-2 / 2.34e-2 (d0^2 / d1^2 / d0d1), so a C_F bound on the shell (5.6e-3 / 1.71e-2 / 6.5e-3 at E0) is 3-10x the 13-block value: only the coherent computation is sharp.

**4. Streaming N = 304 FFT feasibility and disk (numeric; df/du at 17:35 PT).** /tmp: 128 GB, 6.13 GB free (96% used); /workspace: 2.7 GB free. /tmp/ym35 holds 124.5 GB, largest grid16 19 GB, grid8 12 GB, a61 6.8 GB, a67 6.2 GB, a94 6.0 GB, a54 5.1 GB, a95 4.7 GB; the certified b00 factors (/tmp/ym35/a87/four, 4.2 GB) are still present. Streaming dense in-band DFT coefficients is not feasible: (2K+1)^2 dense 1260^2 matrices at 25.4 MB each give 2.06 GB at K = 4 and 11.2 GB at K = 10 (cf. A89: 15 GB at K = 10 for b00), and each coefficient needs every grid point. The adaptive-rank factor route (A99 benchmark: 3.64 s/pt, rank <= 35, 492 kB/pt mean for (1,1)): **(1,1) on the 5,929-point Delta_2D domain ~ 2.92 GB, ~6.0 h: fits in 6.13 GB with ~3.2 GB margin**; on 11,705 stabilizer-reduced torus orbits ~ 5.68 GB: does NOT fit safely. |b|_inf = 2: the two orbit representatives (m = 1172 axis, m = 942 diagonal) need roughly 2.7 GB and 2.2 GB on 5,929 points (scaling 16 (m+1) r with rank ~ A99's 24), i.e. ~4.9 GB together, which does not fit alongside the (1,1) factors; feasible only one representative at a time, with factors deleted after its chunked fft2. The A94 full fft2 used 6.0 GB of scratch (row-band files), so the chunked fft2 scratch must be sized/streamed before starting.

**Resources.** Serial, run18.sh; peak RSS 513 MiB; MemAvailable 6.0-12.0 GiB sampled (currently ~12.0 GiB).

### Next (A101)
(a) rest132 for all three Hessian components at (7pi/8, 0) and (pi/2, 0), to certify whether E0 d1^2 is the binding all-block Hessian value on the t1 = 0 edge; (b) a local tile bound near E0 using d1^2 ~ 5.7-6.0e-3 plus a third-derivative Lipschitz constant; (c) checkpointed (1,1) N = 304 adaptive-rank pass on the 5,929-point Delta_2D domain (~6 h, ~2.9 GB), only after confirming /tmp headroom.

## Addendum 101 (2026-12-12) -- L_psi psi-independent subspace compression (null result), certified 132-block tails at (7pi/8,0) and (pi/2,0), third-derivative scale at E0  [U(1)-false throughout]

**1. Exact psi-independent compression of L_psi: rank r_W = m (NO compression); proved + verified to 1.5e-16 (a101_w.py, a101_w.json).** L_psi(Y)[g,g'] = va_g(psi)^T Y_{gg'} conj(va_g'(psi)), where g runs over the groups of block columns sharing the same 'rest' index ro (R = group-sum matrix) and va_j = kh_j phi_{s_j}(q(psi)), q = (sin psi, 0, cos psi, 0). The 14-slot matrix phi_s(psi) (24 psi x 14 slots) has numerical rank exactly 5 (singular values 9.80, 8.49, 8.49, 6.93, 6.93, then <= 1.7e-15), i.e. the psi-span is {1, cos psi, sin psi, cos 2psi, sin 2psi} (**proved**: degree <= 2 homogeneity). Hence va_g(psi) lies in a psi-independent subspace of dimension rank <= min(|g|, 5), and Q = blockdiag(Q_g), Ytilde_{gg'} = Q_g^T Y_{gg'} conj(Q_g'), L_psi = Wt(psi) Ytilde Wt(psi)^H is an exact identity (**proved**). But **every group has at most 2 columns**: over all 145 blocks the 35,672 groups are 32,928 of size 1 (rank 1) and 2,744 of size 2 (rank 2, full), so r_W = sum_g rank_g = m_b for every block; sum over all 145 blocks r_W = sum m_b = 38,416 (b00: m = r_W = 1468, 1328 groups; each (+-1,+-1) corner: m = r_W = 1260, 1149 groups). **There is no rank compression: Q is a (permuted) unitary and the compressed matrix Ytilde has the same size as Y.** Verification (rigorous* float64) at 32 offset psi values, direct L_psi(Y) vs Wt Ytilde Wt^H on the five blocks b00, (+-1,+-1): max relative error 1.5e-16 to 2.2e-16 (max abs 1.7e-18 to 7e-18 on the real dm d0^2 Y of A97, 2.5e-16 to 4.5e-16 on random complex Y of norm ~1800). Savings for the N = 304 2D FFT: **none** (dense Ytilde = m^2 x 16 B = 25.4 MB per (1,1) grid point = 148 GB for 5,929 points or 297 GB for 11,705 orbits, identical to Z); the A99 adaptive-rank factors (rank <= 35, 2.92 GB / 5,929 pts) are unchanged (Q^T U has the same size as U), and the |b|_inf = 2 orbits keep m = 1172 and 942. The only reduction is on the output side (1149 of 1260 rows are occupied groups for a corner block, 1328 of 1468 for b00: 8.8% / 9.5% fewer rows of H), which does not shrink the Y/Z storage. Conclusion: the psi-dependence of L_psi is rank 5 in psi but entrywise (diagonal scaling), not a low-rank column subspace; the exact reductions available remain Sym94 (D4 / 16-fold / b <-> -b) and the adaptive factor rank <= 35.

**2. Certified 132-block (|b|_inf >= 3) tails and all-145 intervals (rigorous* float64; a101_y.py, a101_y_edge_*.json, a101_final.json).** Same FD (h = 0.01, 7-pt) and C_F,rest = 0.27959 as A100. ||Y_rest132||_F (|b|_inf >= 3): (7pi/8, 0): d0^2 3.064e-4, d1^2 5.750e-4, d0d1 3.964e-4; (pi/2, 0): 2.205e-4, 6.856e-4, 2.931e-4 (E0, A100: 2.516e-4, 7.756e-4, 3.348e-4); shells |b|_inf = 4 are <= 1.9e-6 and |b|_inf >= 5 < 2e-9. Interval table for c_op(all 145) = 13-block c_op +- C_F,rest ||Y_rest132||_F:

| point | component | 13-block c_op | +- tail | all-145 interval |
|---|---|---|---|---|
| E0 = (3pi/4,0) | d0^2 | 1.5988e-3 | 7.03e-5 | [1.5285e-3, 1.6691e-3] |
| E0 | d1^2 | 5.7409e-3 | 2.169e-4 | [5.5240e-3, 5.9577e-3] |
| E0 | d0d1 | 2.1365e-3 | 9.36e-5 | [2.0429e-3, 2.2301e-3] |
| (7pi/8,0) | d0^2 | 3.3790e-3 | 8.57e-5 | [3.2933e-3, 3.4646e-3] |
| (7pi/8,0) | d1^2 | 5.3172e-3 | 1.608e-4 | [5.1565e-3, 5.4780e-3] |
| (7pi/8,0) | d0d1 | 2.3449e-3 | 1.108e-4 | [2.2341e-3, 2.4558e-3] |
| (pi/2,0) | d0^2 | 7.601e-4 | 6.17e-5 | [6.984e-4, 8.218e-4] |
| (pi/2,0) | d1^2 | 3.8202e-3 | 1.917e-4 | [3.6285e-3, 4.0119e-3] |
| (pi/2,0) | d0d1 | 1.0583e-3 | 8.20e-5 | [9.764e-4, 1.1403e-3] |

**Result (rigorous* float64): E0 d1^2 is strictly the largest all-145 Hessian component on the t1 = 0 probes (3pi/4 vs 7pi/8 vs pi/2): its lower end 5.5240e-3 exceeds the upper end of every component at (7pi/8,0) (max 5.4780e-3, margin 4.60e-5) and at (pi/2,0) (max 4.0119e-3, margin 1.51e-3).** This holds only on the probed points (not a sup over Delta_2D).

**3. Third-derivative scale at E0 (numeric: central FD h = 0.05, O(h^2); 5-block model b00 + (+-1,+-1) only, NOT all-145; a101_d3.py, a101_cop_E0_D*.json).** ||D||_F of the 5-block third derivatives: d0^3 2.079, d0^2 d1 1.954, d0 d1^2 2.123, d1^3 6.971 (b00 alone at h vs 2h differs by 2.1%, 1.6%, 1.8%, 4.9%, so FD error ~0.5-1.6%). Exact psi-Fourier c_op (A95 pipeline): **c_op(d0^3 Z5) = 3.930e-3, c_op(d0^2 d1 Z5) = 2.903e-3, c_op(d0 d1^2 Z5) = 4.637e-3, c_op(d1^3 Z5) = 1.3414e-2** (c_op/||.||_F = 1.5e-3 to 2.2e-3, i.e. 0.19% -- the same ~0.2% interference-suppressed ratio as the Hessian). Tile radius from the A97 form h^2/4 (c_H(u) + L3(u) h/2) <= 4e-7 with c_H(u) = u0^2 c(d0^2) + 2u0u1 c(d0d1) + u1^2 c(d1^2) at the all-145 upper ends above and L3(u) = triangle sum of the four c_op: along d0 (theta = 0) h = 0.0304, along d1 (90 deg) 0.0162, **worst direction theta = 65 deg: h = 0.01509** (c_H 6.90e-3, L3 1.65e-2; the L3 term is only 1.8% of the budget, h with L3 = 0 is 0.01523); crude all-sum-norm bound h = 0.0114; A97 E0 tile (b00 certified C_F, proved Lipschitz) was 0.01374. The tile is curvature-limited (h ~ 2 sqrt(4e-7/c_H)); the third derivative is not the constraint, but a rigorous Lipschitz needs the 8-block |b|_inf = 2 and 132-block parts of the third derivative (not measured; the Hessian tail was 3.8% of the 13-block c_op), so the h values are **numeric** for the third-derivative input and **rigorous* (float64)** only for c_H.

**Resources.** Serial, run18.sh; peak RSS 441 MiB (a101_w), 183-212 MiB (edge tails), 516 MiB (a101_d3, the overall peak), 465 MiB (a101_cop); MemAvailable 11.6-12.0 GiB throughout; wall ~29 s + 2 x ~90 s + 105 s + 116 s ~ 8.5 min. Scratch /tmp/ym35/a101.

### Next (A102)
(a) The compression route is closed (r_W = m); keep the A99 adaptive-rank (1,1) streaming plan (2.92 GB / ~6 h on the 5,929 Delta_2D points, only one |b|_inf = 2 orbit at a time). (b) Measure the 13-block (8 more blocks) third derivative at E0 and the 132-block third-derivative Frobenius tail (C_F,rest times ||D_rest||_F) to turn the numeric tile h = 0.0151 into rigorous* (float64). (c) Coarse 5-block Hessian lattice over Delta_2D (c_op ~ 30-60 s/pt) to locate the true sup of d1^2 (E0 is the max only among the t1 = 0 probes) and design a Lipschitz cover with L3 ~ 1.3e-2 (d1^3).


## Addendum 102 (2026-12-12) -- all-145 third derivatives at E0 and all-145 tile, 5-block Hessian scan: E0 is NOT the sup (interior (3pi/4,pi/8) is larger), /tmp audit  [U(1)-false throughout]

**1. All-145 third-derivative operator bounds at E0 = (3pi/4, 0) (rigorous* (float64) at the FD level; central FD h = 0.05, O(h^2); a102_d3.py, a102_cop.py, a102_d3.json, a102_cop_E0_D*_B13.json).** Coherent 13-block (|b|_inf <= 2) exact psi-Fourier c_op (A95 pipeline) and the 132-block (|b|_inf >= 3, 66 pairs) Frobenius tail times C_F,rest = 0.27959:

| derivative | 5-block c_op (A101) | 13-block c_op | 13/5 | ||D_rest132||_F | C_F,rest ||.||_F | all-145 interval |
|---|---|---|---|---|---|---|
| d0^3 | 3.930e-3 | 5.843e-3 | 1.49 | 5.771e-4 | 1.614e-4 | [5.682e-3, 6.004e-3] |
| d0^2 d1 | 2.903e-3 | 5.830e-3 | 2.01 | 7.372e-4 | 2.061e-4 | [5.623e-3, 6.036e-3] |
| d0 d1^2 | 4.637e-3 | 5.260e-3 | 1.13 | 8.658e-4 | 2.421e-4 | [5.018e-3, 5.502e-3] |
| d1^3 | 1.3414e-2 | 2.6016e-2 | 1.94 | 2.469e-3 | 6.902e-4 | [2.5325e-2, 2.6706e-2] |

The |b|_inf = 2 shell matters for third derivatives (13-block is 1.1-2.0x the 5-block, unlike the Hessian where it shifted c_op by <= 7%); the 132-block tail bound is <= 4.6% of the 13-block value (2.7-4.6%). ||D||_F (13 blocks): 2.079, 1.955, 2.124, 6.973 (5-block: 2.079, 1.954, 2.123, 6.971, i.e. the shell is ||.||_F-negligible but c_op-visible).
**FD-error check on d1^3 (h = 0.05 vs 2h = 0.10, shared nodes (0,+-2h) plus 2 extra nodes; Richardson D_R = (4 D_h - D_2h)/3 applied to all 13 blocks and the tail):** c_op(13-block): h 2.6016e-2, 2h 2.4684e-2, Richardson 2.6460e-2 -> h-level value is 1.7% below Richardson (2h is 5.1% below h; Richardson-minus-h estimate 4.4e-4); tail C_F,rest||.||_F: h 6.902e-4, 2h 6.535e-4, R 7.025e-4. All-145 d1^3 interval: h [2.5325e-2, 2.6706e-2], Richardson [2.5757e-2, 2.7162e-2]. d0^3, d0^2 d1, d0 d1^2 were checked at h only (b00 h-vs-2h, A101: 1.6-2.1% at 2h => <~0.7% at h); not Richardson-checked here.

**2. All-145 local tile at E0 (h^2/4 (c_H(u) + L3(u) h/2) <= 4e-7; c_H = A101 all-145 upper bounds 1.669e-3 / 5.958e-3 / 2.230e-3 for d0^2 / d1^2 / d0d1; L3(u) = u0^3 D000 + 3 u0^2 u1 D001 + 3 u0 u1^2 D011 + u1^3 D111 with the all-145 UPPER ends above; u = (cos th, sin th), th = 0..90 deg step 5).** Worst direction th = 65 deg: **h = 0.014993** (c_H = 6.900e-3, L3 = 2.899e-2; third-derivative share of the tile bracket 3.1%; h with L3 = 0 is 0.015228). With the Richardson d1^3 + |R-h| margin: h = 0.014988. A101's numeric 5-block value reproduces as h = 0.015092 (reported 0.0151); crude sum-norm version (L3 = D000 + 3 D001 + 3 D011 + D111): all-145 h = 0.011328. Per-direction h (h-level, th = 0,15,30,45,60,75,90): 0.03015, 0.02237, 0.01820, 0.01602, 0.01509, 0.01511, 0.01610. **So the tile radius is controlled by the Hessian (c_H); the all-145 third derivatives cost only 0.65% in h (0.0151 -> 0.0150). Label: rigorous* (float64) at the FD-operator level for the local tile at E0 only (the Hessian c_H is itself an A101 rigorous* interval at E0; this is NOT a global cover).**

**3. Coarse 5-block (b00 + (+-1,+-1)) Hessian scan over Delta_2D (numeric: 9-pt central FD h = 0.02, O(h^2); validated at E0 against A99's 7-pt h = 0.01: ||Y||_F relative differences d0^2 -2.7e-5, d1^2 -5.3e-4, d0d1 -7.0e-4; a102_hess.py, a102_hess_*.json, a102_cop_*_B5.json).** Sorted peak table of max(d0^2, d1^2, d0d1) (5-block c_op; 13-block in parentheses where measured, A100):

| rank | point (t0, t1) | 5-block max | argmax | d0^2 | d1^2 | d0d1 | source |
|---|---|---|---|---|---|---|---|
| 1 | (3pi/4, pi/8) | **6.790e-3** | d1^2 | 3.989e-3 | 6.790e-3 | 2.416e-3 | A102 |
| 2 | (7pi/8, pi/16) | 6.723e-3 | d1^2 | 5.760e-3 | 6.723e-3 | 3.052e-3 | A102 |
| 3 | (13pi/16, 0) | 6.102e-3 | d1^2 | 3.928e-3 | 6.102e-3 | 2.774e-3 | A102 |
| 4 | (11pi/16, 0) | 5.855e-3 | d1^2 | 2.566e-3 | 5.855e-3 | 2.948e-3 | A102 |
| 5 | E0 = (3pi/4, 0) | 5.716e-3 (13-block 5.741e-3) | d1^2 | 1.700e-3 | 5.716e-3 | 2.111e-3 | A99/A100 |
| 6 | (5pi/8, 0) | 5.454e-3 | d1^2 | 2.250e-3 | 5.454e-3 | 3.049e-3 | A102 |
| 7 | (7pi/8, 0) | 5.374e-3 (5.317e-3) | d1^2 | 3.446e-3 | 5.374e-3 | 2.290e-3 | A100 |
| 8 | (5pi/8, pi/4) | 4.360e-3 | d1^2 | 3.226e-3 | 4.360e-3 | 2.115e-3 | A102 |
| 9 | (pi/2, 0) | 3.778e-3 (3.820e-3) | d1^2 | 8.63e-4 | 3.778e-3 | 1.197e-3 | A100 |
| 10 | V(pi,0) | 3.722e-3 (3.642e-3) | d1^2 | -- | 3.722e-3 | 2.035e-3 | A99 |
| 11 | (pi/4, 0) | 3.125e-3 | d0d1 | 1.848e-3 | 2.609e-3 | 3.125e-3 | A102 |
| 12 | (pi/4, pi/4) | 3.028e-3 | d0^2 (= d1^2 to 3e-6) | 3.028e-3 | 3.025e-3 | 2.536e-3 | A102 |
| 13 | mid = (5pi/8, pi/8) | 2.980e-3 | d1^2 | -- | 2.980e-3 | 1.536e-3 | A99 |
| 14 | Ea = (3pi/4, pi/4) | 1.899e-3 (1.891e-3) | d0^2 = d1^2 | 1.899e-3 | 1.899e-3 | 1.573e-3 | A99 |
| 15 | dm = (0.8054, 0.8054) | 1.496e-3 (1.456e-3) | d0d1 | -- | 1.099e-3 | 1.496e-3 | A99 |
| 16 | I1 = (pi/2, pi/4) | 1.316e-3 | d1^2 | -- | 1.316e-3 | 9.99e-4 | A99 |
| 17 | V_00 = (0,0) | 8.38e-4 (7.20e-4) | d0^2 = d1^2 | 8.38e-4 | 8.38e-4 | 7.72e-4 | A99 |

(dm is the A100 point p_c = (0.8054, 0.8054) not (pi/2, pi/2).) **Findings (numeric, 5-block):** (i) **E0 is NOT the global sup of the Hessian**: the two off-edge probes (3pi/4, pi/8) and (7pi/8, pi/16) give d1^2 = 6.790e-3 and 6.723e-3, i.e. +18.8% and +17.6% above E0 (5.716e-3); the sup over Delta_2D is at least 6.790e-3 (5-block) and lies in the interior band t0 in ~[3pi/4, 7pi/8], t1 in ~[0, pi/8+]. A101's "E0 binding" holds only among the t1 = 0 probes (as stated there) and the A101 E0 tile is a LOCAL tile; a global cover needs c_H ~ 7e-3 or larger near that band (all-145 plausibly ~ +4%: the all-145/5-block ratio at E0 is 5.958e-3/5.716e-3 = 1.042). (ii) The t1 = 0 profile is NOT unimodal at pi/16-pi/8 resolution (3.78 -> 5.45 -> 5.86 -> 5.72 -> 6.10 -> 5.37 -> 3.72 e-3 at 1/2, 5/8, 11/16, 3/4, 13/16, 7/8, 1 times pi): the peak along the edge is ragged (sub-pi/16 structure; likely c_op/eigenvalue-branch kinks); the 1D edge maximum so far is (13pi/16, 0) = 6.102e-3, not E0. (iii) d1^2 dominates d0^2 and d0d1 at every probe with t0 >= pi/2 and t1 < pi/4; the two components cross on the t0 = t1 diagonal ((pi/4,pi/4): d0^2 = d1^2 to 3e-6 as required by symmetry; Ea likewise to 1e-14). (iv) (pi/4, 0): d0d1 (3.125e-3) is the largest component.

**4. /tmp/ym35 disk audit (read-only; du -sh, df -h).** /tmp is one filesystem /dev/vdc (128G, 122-124G used, **5.8G free** after clean-up of A102 scratch; 4.3G free at the A102 peak while 1.7 GB of Y files were live); /workspace is /dev/vdb 125G, 116G used, 2.7G free. /tmp/ym35 totals ~118 GiB (134 subdirectories; everything else in /tmp is 81 MB). Top 20: grid16 19G, grid8 12G, a61 6.8G, a67 6.2G, a94 6.0G, a54 5.1G, a95 4.7G, a55 4.6G, a87 4.2G (a87/four = 4.2 GiB = the certified b00 N = 304 grid, KEPT), a68 3.5G, a76 3.4G, a47 3.0G, a46 3.0G, a99 2.7G, a79 2.1G, a62 1.7G, a43 1.7G, p3 1.6G, p2 1.5G, a70 1.5G. Nothing was deleted; only this run's own scratch /tmp/ym35/a102/{E0,E0v,<scan tags>}/Y_*.npy and B_*.tmp files were removed. **Candidate reclaim (needs approval, not done):** a99 (2.7G; Y_*.npy of the A99 5-block Hessians, referenced by the A100/A101 scripts only via symlink targets that A101/A102 no longer read), grid16 + grid8 (31G; old scans), a94/a95/a54/a55/a61/a67/a68/a76/a46/a47 (~37G of intermediate matrices). Scripts still referencing dirs: a87 (25 refs), a97 (16), a99 (10), a94 (9), a95 (8), a98 (7), a88 (7), a70 (5, the k_p11 data DATA25 default of every common module -- DO NOT delete a70). Pre-launch for the (1,1) N = 304 pass (2.92 GB adaptive-rank on Delta_2D, or 5.68 GB 11,705-orbit torus): free is 5.8G, so the 2.92 GB variant fits but the 5.68 GB one does not unless ~10 GB is reclaimed first.

**Resources.** Serial, run18.sh (ulimit -v 1 GiB, 1 thread, nice 19). Peak RSS 510 MiB overall (a102_d3 ~ 450-520 MiB, cop13 <= 510 MiB, Hessian scan 351-500 MiB); MemAvailable 10.7-12.0 GiB throughout. Wall: a102_d3 2.6 min + 6 x c_op(13-block) 5.8 min + E0v 1.0 min + 8 scan points x ~2.2 min = ~32 min total.

### Next (A103)
(a) Refine the Hessian sup in the interior band t0 in [5pi/8, 7pi/8], t1 in [0, pi/4] (e.g. 8-12 points around (3pi/4, pi/8), (13pi/16, pi/16), (13pi/16, pi/8), (7pi/8, pi/8), (3pi/4, 3pi/16)) with the 5-block model (~2.2 min/pt), then certify the all-145 interval (13-block c_op + C_F,rest ||Y_rest132||_F, ~10 min/pt) at the winner; (b) take the sup c_H from (a) in place of the E0 value in the tile and recompute a global tile radius (h should drop by a factor ~sqrt(5.96/6.8) ~ 0.94 or more); (c) only then the checkpointed (1,1) N = 304 pass, after reclaiming disk.

---

## Addendum 103 (2026-12-12 PT) -- interior peak-band zoom (6 new 5-block Hessian probes, 23 probes total) and all-145 interval at the 5-block winner p* = (13pi/16, pi/16): the 5-block ranking does NOT carry over to the 13-/145-block model [U(1)-false]

All items U(1)-false. Labels: 5-block c_op = numeric (FD h = 0.02, 9-point; Frobenius norms agree with the h = 0.01 7-point stencil to 0.1% at p*: F5 1.27589/1.84156/1.00398 vs 1.27601/1.84247/1.00459); 13-block c_op and the 132-block tail = rigorous* (float64) (FD h = 0.01 7-point stencil, C_F,rest = 0.27959); tile numeric in L3.

**1. Six interior probes (5-block model b00 + (+-1,+-1), max over d0^2, d1^2, d0d1; numeric).**
| probe (t0, t1) | d0^2 | d1^2 | d0d1 | max |
|---|---|---|---|---|
| 1 (13pi/16, pi/16) | 4.613e-3 | 7.071e-3 | 2.713e-3 | 7.071e-3 |
| 2 (13pi/16, pi/8) | 5.179e-3 | 6.831e-3 | 2.492e-3 | 6.831e-3 |
| 3 (7pi/8, pi/8) [anti-diag] | 6.545e-3 | 6.534e-3 | 2.731e-3 | 6.545e-3 |
| 4 (3pi/4, 3pi/16) | 4.213e-3 | 5.486e-3 | 2.228e-3 | 5.486e-3 |
| 5 (13pi/16, 3pi/16) [anti-diag] | 5.437e-3 | 5.425e-3 | 2.307e-3 | 5.437e-3 |
| 6 (11pi/16, pi/8) | 3.262e-3 | 6.533e-3 | 2.408e-3 | 6.533e-3 |
(At the anti-diagonal points 3 and 5 the Frobenius norms of d0^2 Z and d1^2 Z agree to 1e-13 as symmetry requires; the c_op values differ by 0.18% (point 3) and 0.22% (point 5), i.e. that is the numerical noise level of the c_op pipeline at these points.)

**2. Ranking of all 23 probes (5-block max, numeric).** (13pi/16, pi/16) 7.071e-3 [winner p*]; (13pi/16, pi/8) 6.831e-3; (3pi/4, pi/8) 6.790e-3; (7pi/8, pi/16) 6.723e-3; (7pi/8, pi/8) 6.545e-3; (11pi/16, pi/8) 6.533e-3; (13pi/16, 0) 6.102e-3; (11pi/16, 0) 5.855e-3; E0 = (3pi/4, 0) 5.716e-3; (3pi/4, 3pi/16) 5.486e-3; (5pi/8, 0) 5.454e-3; (13pi/16, 3pi/16) 5.437e-3; (7pi/8, 0) 5.374e-3; (5pi/8, pi/4) 4.360e-3; (pi/2, 0) 3.778e-3; V(pi,0) 3.722e-3; (pi/4, 0) 3.125e-3; (pi/4, pi/4) 3.028e-3; mid 2.980e-3; Ea 1.899e-3; dm 1.496e-3; I1 1.316e-3; V_00 8.383e-4. The 5-block surface is a ridge of height 6.5-7.1e-3 on t0 in [11pi/16, 7pi/8], t1 in [pi/16, pi/8]; it decays to 5.4-5.5e-3 by t1 = 3pi/16. Probes 1 and 2 are both above the A102 values, so p* is a grid maximum, not a proved continuous supremum (grid spacing pi/16).

**3. All-145 interval at p* = (13pi/16, pi/16) (rigorous* float64; coherent 13-block c_op +- C_F,rest ||Y_rest132||_F).**
| component | c_op 13-block | ||Y_{|b|inf>=3}||_F | tail = 0.27959 x F | all-145 interval |
|---|---|---|---|---|
| d0^2 | 2.2912e-3 | 2.9356e-4 | 8.208e-5 | [2.2091e-3, 2.3732e-3] |
| d1^2 | 5.4336e-3 | 6.1997e-4 | 1.7334e-4 | [5.2602e-3, 5.6069e-3] |
| d0d1 | 2.4997e-3 | 3.8305e-4 | 1.0710e-4 | [2.3926e-3, 2.6068e-3] |
132-block tail by shell (Frobenius, d1^2): |b|inf=3 6.20e-4, 4 2.0e-6, 5 1.5e-9, 6 1.8e-13, 7 2.0e-18, 8 6.4e-25 (so |b|inf = 3 carries all of it). The block Frobenius norms F13 are 1.27623 / 1.84305 / 1.00498 (d0^2, d1^2, d0d1) vs F5 1.27601 / 1.84247 / 1.00459, i.e. the shell-2 blocks add only 0.03-0.05% in Frobenius norm yet change c_op drastically.

**4. KEY FINDING: shell-2 (|b|inf = 2) interferes destructively with the 5-block value at p*, and E0 stays the all-145 candidate.** At p* the 5-block d1^2 is 7.071e-3 but the coherent 13-block value is 5.434e-3 (a 23% drop; certified all-145 hi 5.607e-3 < 7.071e-3). At E0 (A100/A101) the same 5- to 13-block step is +0.4% (5.716e-3 -> 5.741e-3, all-145 [5.524e-3, 5.958e-3]). Hence the 5-block ranking of Section 2 is NOT the all-145 ranking: the all-145 d1^2 interval at p* [5.260e-3, 5.607e-3] and at E0 [5.524e-3, 5.958e-3] overlap, the E0 hi is 3.5e-4 above the p* hi and the p* hi is below the E0 midpoint (5.741e-3), so p* is NOT shown to exceed E0 and the best certified all-145 supremum candidate remains E0 (hi 5.958e-3). The 5-block model is therefore a good predictor of the 145-block Hessian on the t1 = 0 edge (A100/A101: <= 7% shell-2 effect) but not in the interior t1 >= pi/16 (shell-2 correction -23% at p*).

**5. Tile radius at p* (numeric in L3).** h^2/4 (c_H + L3 h/2) <= 4e-7 with c_H(theta) = u0^2 d0^2_hi + u1^2 d1^2_hi + 2 u0u1 d0d1_hi from Section 3 and L3 = the A102 all-145 third-derivative upper bounds AT E0 (D000 6.004e-3, D001 6.036e-3, D011 5.502e-3, D111 2.671e-2; NOT re-measured at p*): worst direction theta = 60 deg, c_H = 7.056e-3, L3 = 2.821e-2, **h = 0.014840** (L3 = 0 would give 0.015058; third-derivative share 2.9%; crude sum-norm bound 0.010863). For comparison A102 E0 all-145 tile h = 0.01499, so the interior tile is only 1.0% smaller (the larger d0d1 raises c_H at theta = 60 deg although the d1^2 interval is lower). L3 at p* is an open assumption.

**Resources.** Serial run18.sh (ulimit -v 1 GiB, 1 thread, nice 19). Peak RSS 512 MiB overall (a103_y_pstar 345 MiB, 13-block c_op 461-486 MiB, 5-block probes <= 504 MiB); MemAvailable 11.7-11.9 GiB at the job ends (lowest sample 3.3 GiB while another process on the box held page cache). Wall: 6 x (Hessian + 3 c_op) = 17.7 min (probe 4 slowest, 3.3 min, Hessian 195 s), a103_y_pstar 4.6 min, 3 x c_op(13-block) 3.2 min = ~26 min. The box restarted after the chain finished (/tmp/ym35 cleared, incl. a87/four and a70 scratch: not deleted by this run); all A103 JSON outputs were intact in the worktree.

### Next (A104)
(a) The 5-block surrogate fails inside the band, so run the coherent 13-block (+ 132-block tail) at the other high 5-block points before using any of them: (3pi/4, pi/8) [6.790e-3], (13pi/16, pi/8) [6.831e-3], (7pi/8, pi/16) [6.723e-3] and (13pi/16, 0) [6.102e-3] (~5 min/pt each, serial) to decide whether the all-145 sup is E0 or an interior point; (b) re-measure L3 (the third-derivative c_op) at the winner instead of borrowing E0's; (c) /tmp was wiped by the restart: re-check that the a87/four (certified b00 N = 304 grid) and a70 (k_p11 DATA25) data are restorable before the (1,1) N = 304 pass.

---

## Addendum 104 (2026-12-12 PT) -- all-145 Hessian intervals at four more probes (13-block c_op +- C_F,rest tail): E0 stays the d1^2 supremum candidate, but the worst-directional c_H is larger at (7pi/8, pi/16); all-145 third derivatives and tile radius there; cache-loss audit and rebuild [U(1)-false]

All items U(1)-false. Labels: all-145 intervals = rigorous* (float64) (coherent 13-block c_op, FD h = 0.01 7-point stencil, plus C_F,rest = 0.27959 times the Frobenius norm of the 132 blocks |b|inf >= 3); third derivatives = rigorous* (float64) at FD level (h = 0.05, with a 2h / Richardson check), numeric in the h -> 0 limit; tile = numeric in L3.

**1. All-145 Hessian intervals at the four probes (rigorous* (float64)).** Component c_op values are for d0^2, d1^2, d0d1; 5-block = A102/A103 numeric.
| probe (t0, t1) | 5-block max | d0^2 all-145 | d1^2 all-145 | d0d1 all-145 | worst-directional c_H (hi) |
|---|---|---|---|---|---|
| r2 (13pi/16, pi/8) | 6.831e-3 | [2.2229e-3, 2.4278e-3] | [2.9606e-3, 3.2377e-3] | [2.3210e-3, 2.5414e-3] | 5.406e-3 @ 50 deg |
| r3 (3pi/4, pi/8) | 6.790e-3 | [1.6852e-3, 1.8876e-3] | [2.8321e-3, 3.1500e-3] | [1.7814e-3, 1.9813e-3] | 4.598e-3 @ 54 deg |
| r4 (7pi/8, pi/16) | 6.723e-3 | [3.3843e-3, 3.5726e-3] | [5.1682e-3, 5.4572e-3] | [2.6457e-3, 2.8736e-3] | **7.539e-3 @ 54 deg** |
| r5 (13pi/16, 0) | 6.102e-3 | [2.2205e-3, 2.3684e-3] | [5.5240e-3, 5.9118e-3] | [2.2813e-3, 2.4902e-3] | 7.196e-3 @ 63 deg |
Underlying numbers (13-block c_op / F_{|b|inf>=3} / tail = 0.27959 F): r2 d0^2 2.3253e-3 / 3.665e-4 / 1.025e-4, d1^2 3.0992e-3 / 4.954e-4 / 1.385e-4, d0d1 2.4312e-3 / 3.942e-4 / 1.102e-4; r3 d0^2 1.7864e-3 / 3.621e-4 / 1.012e-4, d1^2 2.9911e-3 / 5.684e-4 / 1.589e-4, d0d1 1.8813e-3 / 3.575e-4 / 9.996e-5; r4 d0^2 3.4784e-3 / 3.366e-4 / 9.412e-5, d1^2 5.3127e-3 / 5.168e-4 / 1.445e-4, d0d1 2.7597e-3 / 4.075e-4 / 1.139e-4; r5 d0^2 2.2945e-3 / 2.645e-4 / 7.395e-5, d1^2 5.7179e-3 / 6.935e-4 / 1.939e-4, d0d1 2.3857e-3 / 3.736e-4 / 1.045e-4. The tail is carried entirely by the |b|inf = 3 shell (|b|inf = 4: 1.7e-6 to 2.2e-6 in d1^2; |b|inf >= 5 < 1.6e-9) at every probe.
Shell-2 destroys the 5-block value much more in the interior: 5-block -> 13-block d1^2 is 6.831e-3 -> 3.099e-3 (-55%) at r2, 6.790e-3 -> 2.991e-3 (-56%) at r3, 6.723e-3 -> 5.313e-3 (-21%) at r4, 6.102e-3 -> 5.718e-3 (-6%) at r5 (A103: -23% at p*, A100: +0.4% at E0).

**2. 8-point all-145 ranking (A100-A104, rigorous* (float64)); d1^2 hi, d1^2 interval, worst-directional c_H (hi).**
| rank | point | d1^2 all-145 | c_H worst |
|---|---|---|---|
| 1 | E0 (3pi/4, 0) | [5.5240e-3, 5.9577e-3] | 6.907e-3 @ 67 deg |
| 2 | r5 (13pi/16, 0) | [5.5240e-3, 5.9118e-3] | 7.196e-3 @ 63 deg |
| 3 | p* (13pi/16, pi/16) | [5.2602e-3, 5.6069e-3] | 7.058e-3 @ 61 deg |
| 4 | (7pi/8, 0) | [5.1565e-3, 5.4780e-3] | 7.125e-3 @ 56 deg |
| 5 | r4 (7pi/8, pi/16) | [5.1682e-3, 5.4572e-3] | **7.539e-3 @ 54 deg** |
| 6 | (pi/2, 0) | [3.6285e-3, 4.0119e-3] | 4.377e-3 @ 72 deg |
| 7 | r2 (13pi/16, pi/8) | [2.9606e-3, 3.2377e-3] | 5.406e-3 @ 50 deg |
| 8 | r3 (3pi/4, pi/8) | [2.8321e-3, 3.1500e-3] | 4.598e-3 @ 54 deg |
(V(pi,0) hi <= 3.755e-3 and dm, Ea, V_00 lower, from A100.) **No probe strictly beats E0 in all-145 d1^2**: E0 has the largest hi (5.9577e-3, 4.6e-5 above r5) and, for the lower endpoint, r5's 5.523973e-3 is 3.0e-8 BELOW E0's 5.524004e-3 (a coincidence to 5 digits, from different c13 and tail: 5.7179e-3 - 1.939e-4 vs 5.7409e-3 - 2.169e-4), so d1^2 on the t1 = 0 edge is flat between 3pi/4 and 13pi/16 at the 4e-5 level and a certified strict ordering E0 > r5 is NOT obtained (r5 hi < E0 hi, but E0 lo is not above r5 hi). **By the worst-directional c_H, r4 is the new leader**: 7.539e-3 vs E0 6.907e-3 (+9.1%), because its d0^2 (3.4e-3-3.6e-3) and d0d1 are both larger. Hence the tile-limiting point is not the d1^2 peak.

**3. Third-derivative scale and tile at r4 = (7pi/8, pi/16) (rigorous* (float64) FD-level; numeric in L3).** All-145 D upper = 13-block c_op + 0.27959 ||d^3 Z_{|b|inf>=3}||_F, FD h = 0.05, same recipe as A102:
| component | 13-block c_op | tail | all-145 hi | A102 E0 all-145 hi | ratio r4/E0 |
|---|---|---|---|---|---|
| D000 = d0^3 | 1.1659e-2 | 3.613e-4 | 1.2020e-2 | 6.004e-3 | 2.00 |
| D001 = d0^2 d1 | 8.727e-3 | 2.339e-4 | 8.961e-3 | 6.036e-3 | 1.48 |
| D011 = d0 d1^2 | 7.192e-3 | 2.807e-4 | 7.473e-3 | 5.502e-3 | 1.36 |
| D111 = d1^3 | 2.0724e-2 | 5.398e-4 | 2.1264e-2 | 2.671e-2 | 0.80 |
D111 FD check: h-level 2.0724e-2, 2h 1.9999e-2, Richardson 2.0971e-2 (Richardson vs h 1.18%, 2h vs h 3.5%). L3(theta) is the triangle-inequality sum of the four D's. Tile rule h^2/4 (c_H + L3 h/2) <= 4e-7 with c_H the all-145 Hessian upper bounds of Section 1: worst direction theta = 54 deg, c_H = 7.539e-3, L3 = 2.984e-2, **h = 0.014365** (L3 = 0 would give 0.014568; third-derivative share 2.76%; Richardson D111 gives 0.014364). Comparison tile radii (same rule, E0 L3 borrowed): E0 0.014984, p* 0.014837, r5 0.014697, r4 0.014385 (own L3: 0.014365, so borrowing E0's L3 changes the radius by only 0.14%). The binding tile in this addendum is therefore r4 with **h = 0.014365**, 4.1% below A102's 0.01499 (the E0 value); the 3rd-derivative term stays a ~3% correction, so the Hessian (c_H) still controls h.

**4. Cache-loss audit (read-only) and rebuild.** The box restart wiped /tmp (incl. /tmp/ym35/a87/four, a70, a61/Aq2d, a56/p11). Searched the whole box ("find / -xdev" for k_p11*, four, a70, a70p11*; and /workspace, /cursor/stores/store-99fbbf54-84af-4e08-8946-b3bf4aaf3131 (empty, 0 bytes)): **no copy of a87/four or a70/k_p11 exists anywhere** (only the committed JSONs/scripts); the worktree data18/ (7.4 GB, uncommitted) survived. Every A99+ script (a99_common, a95_common) defaults to DATA25 = /tmp/ym35/a70/k_p11 and a62_common reads /tmp/ym35/a61/Aq2d, so the Hessian pipeline could not run until these were rebuilt. **Rebuilt (same commands as chain56b.sh / chain70a.sh / a61_harm.py, serial run18.sh, same code)**: (i) /tmp/ym35/a56/p11 texb22 (A18DATA, TA = -pi/4, TB = 0): 54 s; (ii) /tmp/ym35/a70/k_p11 build25.py 0.715: 117 s, **bit-identical** to the committed build25_a70p11.json (lam0, tau, G_fro_max, K_leak_rel and all 9 nk values equal exactly); (iii) /tmp/ym35/a61/Aq2d via a61_harm.py (SVD = 0, GRID = 0): 64 s, 6.95 GB, rep (1,1) total Frobenius norm 2.2632004074651 vs committed 2.263200407470162 (relative 2e-12). The tracked a61_harm.json and build25_a70p11.json that those scripts overwrite were restored with git checkout (no committed file changed). **NOT rebuilt (not needed by A104): /tmp/ym35/a87/four = the certified b00 N = 304 Delta_2D Fourier grid** (4.2 GiB, 5929 points, rank-128 factors, 1.10 s/pt): rebuild = a87_four_pilot.py with the a88-a93_four_run.py batch drivers (checkpointed JSONL, resumable) = **about 1.83 h serial**, then a94_fft_full.py (qck.npz) for the fft2; needs ~4.2 GiB of /tmp (114 GB free now). Durable-cache note: /workspace has only 2.7 GB free (98% full), so /workspace/ym35_persist cannot hold Aq2d (6.95 GB) or a87/four (4.2 GiB) without first freeing >= 12 GB there; the smaller k_p11 (518 MB) could be persisted. No /workspace/ym35_persist directory was created and none of the scripts' /tmp paths were changed in this addendum.

**Resources.** Serial run18.sh (ulimit -v 1 GiB, 1 thread, nice 19). Peak RSS 594 MiB overall (the k_p11 build25 rebuild; a61_harm rebuild 583 MiB; a104_y 352-356 MiB; 13-block c_op <= 464 MiB; a104_d3 365 MiB); MemAvailable 10.7-13.0 GiB at job ends (lowest sample 10.4 GiB). Wall: rebuild 4.0 min; four probes 28.2 min (y ~4.2-4.6 min + 3 x c_op(13-block) ~2.7 min each); d3 at r4 3.4 min + 6 x c_op 5.2 min = 8.6 min; ~41 min total (the rebuild and the r4 third-derivative step were added to the planned ~25 min).

### Next (A105)
(a) The 8-point certified ranking has two different leaders (E0 for d1^2, r4 (7pi/8, pi/16) for the worst directional c_H); refine around r4 in the t0 in [3pi/4, 15pi/16], t1 in [0, pi/8] band: 13-block + tail at (7pi/8, pi/32), (15pi/16, pi/16), (7pi/8, 3pi/32), (13pi/16, pi/32) and at (15pi/16, 0) (about 7.5 min each) to locate the true sup of the directional c_H; (b) re-measure L3 at the new leader only if its c_H exceeds 7.539e-3 by more than 1%, otherwise adopt h = 0.01436 as the global tile (U(1)-false, numeric in L3); (c) with the tile fixed, rebuild a87/four (1.83 h, resumable) before the (1,1) N = 304 pass, or decide to stream it.

---

## Addendum 105 (2026-12-12 PT) -- all-145 Hessian intervals at the five pi/32 neighbours of r4 = (7pi/8, pi/16): r4 stays the worst-directional c_H leader; s4 = (13pi/16, pi/32) becomes the new d1^2 upper-bound leader; global tile h = 0.01435 (L3 componentwise max of E0, r4) [U(1)-false]

All items U(1)-false. Labels: all-145 intervals = rigorous* (float64) (coherent 13-block c_op, FD h = 0.01 7-point stencil, plus C_F,rest = 0.27959 times the Frobenius norm of the 132 blocks |b|inf >= 3); tile = numeric in L3 (L3 not re-measured in this addendum; borrowed as the componentwise max of the all-145 third-derivative upper bounds measured at E0 (A102) and r4 (A104): D000 1.2020e-2, D001 8.961e-3, D011 7.473e-3, D111 2.671e-2). Scripts (a18/): a105_y.py, a105_cop.py, a105_final.py (+ a105_y_s[1-5].json, a105_cop_s[1-5]_{Y0,Y1,Y01}_B13.json, a105_final.json). The five probe sets were computed serially before this entry; none was rerun for the analysis.

**1. All-145 Hessian intervals at the five neighbours (rigorous* (float64)).**
| probe (t0, t1) | d0^2 all-145 | d1^2 all-145 | d0d1 all-145 | worst-directional c_H (hi) |
|---|---|---|---|---|
| s1 (7pi/8, pi/32) | [3.3552e-3, 3.5309e-3] | [5.3854e-3, 5.6982e-3] | [2.4725e-3, 2.6961e-3] | 7.5203e-3 @ 56 deg |
| s2 (15pi/16, pi/16) | [4.7002e-3, 4.9342e-3] | [4.7002e-3, 4.9342e-3] | [2.3606e-3, 2.5855e-3] | 7.5197e-3 @ 45 deg |
| s3 (7pi/8, 3pi/32) | [3.3229e-3, 3.5298e-3] | [4.3299e-3, 4.5875e-3] | [2.7128e-3, 2.9443e-3] | 7.0500e-3 @ 50 deg |
| s4 (13pi/16, pi/32) | [2.2125e-3, 2.3646e-3] | [5.6605e-3, 6.0370e-3] | [2.3679e-3, 2.5783e-3] | 7.3660e-3 @ 63 deg |
| s5 (15pi/16, 0) | [3.9660e-3, 4.1755e-3] | [4.3692e-3, 4.6248e-3] | [2.0794e-3, 2.2982e-3] | 6.7092e-3 @ 48 deg |
Underlying numbers (13-block c_op / F_{|b|inf>=3} / tail = 0.27959 F): s1 d0^2 3.4431e-3 / 3.143e-4 / 8.788e-5, d1^2 5.5418e-3 / 5.594e-4 / 1.564e-4, d0d1 2.5843e-3 / 3.998e-4 / 1.118e-4; s2 d0^2 4.8172e-3 / 4.184e-4 / 1.170e-4, d1^2 4.8172e-3 / 4.184e-4 / 1.170e-4, d0d1 2.4731e-3 / 4.022e-4 / 1.125e-4; s3 d0^2 3.4263e-3 / 3.700e-4 / 1.034e-4, d1^2 4.4587e-3 / 4.607e-4 / 1.288e-4, d0d1 2.8285e-3 / 4.140e-4 / 1.158e-4; s4 d0^2 2.2885e-3 / 2.720e-4 / 7.605e-5, d1^2 5.8487e-3 / 6.733e-4 / 1.882e-4, d0d1 2.4731e-3 / 3.763e-4 / 1.052e-4; s5 d0^2 4.0707e-3 / 3.747e-4 / 1.048e-4, d1^2 4.4970e-3 / 4.572e-4 / 1.278e-4, d0d1 2.1888e-3 / 3.913e-4 / 1.094e-4. As before the tail is carried by the |b|inf = 3 shell (|b|inf = 4: 0.9e-6 to 2.2e-6; |b|inf >= 5 <= 1.6e-9) at every probe. s2 lies on the anti-diagonal edge t0 + t1 = pi and has d0^2 = d1^2 (13-block c_op equal to 1.5e-11 relative), consistent with the anti-diagonal symmetry noted in A103; worst direction there theta = 45 deg, as expected.

**2. Merged 13-point all-145 landscape (A100-A105; rigorous* (float64) intervals), ranked by worst-directional c_H (hi).**
| rank | point | d1^2 all-145 | worst c_H (hi) | vs r4 | tile h (global L3) |
|---|---|---|---|---|---|
| 1 | r4 (7pi/8, pi/16) | [5.1682e-3, 5.4572e-3] | **7.5391e-3 @ 54 deg** | 0 | **0.014346** |
| 2 | s1 (7pi/8, pi/32) | [5.3854e-3, 5.6982e-3] | 7.5203e-3 @ 56 deg | -0.25% | 0.014362 |
| 3 | s2 (15pi/16, pi/16) | [4.7002e-3, 4.9342e-3] | 7.5197e-3 @ 45 deg | -0.26% | 0.014374 |
| 4 | s4 (13pi/16, pi/32) | **[5.6605e-3, 6.0370e-3]** | 7.3660e-3 @ 63 deg | -2.30% | 0.014504 |
| 5 | r5 (13pi/16, 0) | [5.5240e-3, 5.9118e-3] | 7.1961e-3 @ 63 deg | -4.55% | 0.014666 |
| 6 | (7pi/8, 0) | [5.1565e-3, 5.4780e-3] | 7.1254e-3 @ 56 deg | -5.49% | 0.014736 |
| 7 | p* (13pi/16, pi/16) | [5.2602e-3, 5.6069e-3] | 7.0576e-3 @ 61 deg | -6.39% | 0.014802 |
| 8 | s3 (7pi/8, 3pi/32) | [4.3299e-3, 4.5875e-3] | 7.0500e-3 @ 50 deg | -6.49% | 0.014817 |
| 9 | E0 (3pi/4, 0) | [5.5240e-3, 5.9577e-3] | 6.9072e-3 @ 67 deg | -8.38% | 0.014957 |
| 10 | s5 (15pi/16, 0) | [4.3692e-3, 4.6248e-3] | 6.7092e-3 @ 48 deg | -11.01% | 0.015172 |
| 11 | r2 (13pi/16, pi/8) | [2.9606e-3, 3.2377e-3] | 5.4059e-3 @ 50 deg | -28.30% | 0.016790 |
| 12 | r3 (3pi/4, pi/8) | [2.8321e-3, 3.1500e-3] | 4.5982e-3 @ 54 deg | -39.01% | 0.018081 |
| 13 | (pi/2, 0) | [3.6285e-3, 4.0119e-3] | 4.3775e-3 @ 72 deg | -41.94% | 0.018502 |
(A100 V(pi,0), dm, Ea, V_00 are lower; V(pi,0) hi <= 3.755e-3.) Findings:
(i) **r4 = (7pi/8, pi/16) stays the worst-directional c_H leader** (7.5391e-3). Its nearest neighbours s1 (7.5203e-3) and s2 (7.5197e-3) are 0.25-0.26% below it, so the c_H surface is a flat plateau of width ~pi/32 around r4, but no probe exceeds r4. The pre-set L3 trigger (a new probe exceeding 7.5391e-3 by more than 1%, i.e. > 7.6145e-3) was NOT met, so no third-derivative re-measurement was run.
(ii) **New d1^2 upper-bound leader: s4 = (13pi/16, pi/32)**, d1^2 in [5.6605e-3, 6.0370e-3], whose hi is 7.9e-5 (1.3%) above E0's hi 5.9577e-3 and whose lo 5.6605e-3 is above E0's lo 5.5240e-3. However s4's lo is NOT above E0's hi, so **s4 > E0 in d1^2 is not strictly certified**; the two intervals overlap on [5.6605e-3, 5.9577e-3]. s4 sits between r5 (13pi/16, 0) and p* (13pi/16, pi/16), so the all-145 d1^2 ridge runs along t0 ~ 13pi/16 at small t1 ~ pi/32, not on the t1 = 0 edge.
(iii) Directional vs axial: the points with the largest c_H (r4, s1, s2) are not the points with the largest d1^2 (s4, E0, r5), because c_H mixes in d0^2 and d0d1.

**3. Tile radius (numeric in L3).** Tile rule h^2/4 (c_H(theta) + L3(theta) h/2) <= 4e-7, worst over theta on a 1-degree grid, with the global L3 above. The tightest tile over the 13-point landscape is still at r4: **h = 0.014346** (theta 54 deg, third-derivative share 3.0%), followed by s1 0.014362 and s2 0.014374. For comparison, A104's r4 value with r4's own L3 is 0.014365 (Richardson 0.014364); the 0.13% difference is only the more conservative global L3 (E0's D111 2.671e-2 > r4's 2.126e-2). Adopted global tile radius from the sampled landscape: **h = 0.01435** (numeric in L3; sampled points only, not a proved continuous supremum, and L3 is measured only at E0 and r4).

**Resources.** Serial run18.sh (ulimit -v 1 GiB, 1 thread, nice 19), all 20 probe jobs exit 0, chain 20:00:23-20:53:03 PT (52.7 min). Peak RSS 476,252 KiB = 465 MiB (a105_cop_s1_Y0; a105_y 336-356 MiB). MemAvailable at job ends 5.3-13.0 GiB; lowest periodic sample 4.0 GiB (during a105_y_s4; other processes on the machine fluctuated). a105_final.py: 2 s, peak RSS < 1 MiB.

### Next (A106)
(a) s4 = (13pi/16, pi/32) is the new d1^2 hi leader but overlaps E0; certify the all-145 Hessian at the pi/64 neighbours of s4, e.g. (13pi/16, pi/64), (13pi/16, 3pi/64), (25pi/32, pi/32), (27pi/32, pi/32), to locate the all-145 d1^2 maximum, and check whether a tighter tail (the C_F,rest bound is 3-4% of the 13-block value) or a coherent |b|inf = 3 evaluation could separate s4 from E0; (b) since s1 and s2 are within 0.3% of r4 in c_H, measure L3 directly at s1 (or s2) only if a bound argument cannot show the borrowed L3 is safe there; otherwise keep h = 0.01435; (c) then rebuild a87/four (1.83 h, resumable) before the (1,1) N = 304 pass.

---

## Addendum 106 (2026-12-12 PT) -- coherent 25-block (|b|inf <= 3) all-145 Hessian at the three ridge leaders r4, s1, s2: the |b|inf = 3 Frobenius tail was ~100x loose; c_H(hi) drops 3.0-3.1%, tile h = 0.01456-0.01459, still 0.2-0.4% BELOW r_304 = sqrt(2) pi / 304 = 0.014615 [U(1)-false]

All items U(1)-false. Labels: shell census / orbit structure = proved (exact table lookup); Hessian intervals = rigorous* (float64) (coherent 25-block c_op, 7-pt FD h = 0.01 as A99-A105, exact psi-Fourier c_op, plus C_F,rest = 0.27959 times the Frobenius norm of the 120 blocks |b|inf >= 4); tile and N_min = numeric in L3 (same global L3 as A105: componentwise max of the all-145 third-derivative upper bounds at E0 (A102) and r4 (A104), D000 1.2020e-2, D001 8.961e-3, D011 7.473e-3, D111 2.671e-2; not re-measured). Scripts (a18/): a106_sym.py (+ a106_sym.json), a106_y.py, a106_cop.py, a106_final.py (+ a106_y_{r4,s1,s2}.json, a106_cop_{r4,s1,s2}_{Y0,Y1,Y01}_B25.json, a106_final.json). Scratch /tmp/ym35/a106 (Y_b files deleted after each probe).

**1. |b|inf = 3 shell (a106_sym.py; proved).** Census (exact, from the 145-block key table): |b|inf = 0,1,...,8 has 1, 4, 8, 12, 16, 20, 24, 28, 32 blocks; 1 + 4 + 8 + 12 = **25** blocks with |b|inf <= 3 and **120** with |b|inf >= 4 (145 total). The 12 shell-3 blocks form **two D4 orbits**: the diagonal orbit {(+-3, +-3)}, size 4, m = 512, stabilizer order 2; and the mixed orbit {(+-3, +-1), (+-1, +-3)}, size 8, m = 796, stabilizer order 1 (orbit x stabilizer = 8 in both). Central pairing b <-> -b closes on the shell (12 blocks = 6 pairs, pair_ok for all 12); representatives computed: (1,-3), (1,3), (3,-3), (3,-1), (3,1), (3,3). Sizes: sum m over shell 3 = 8,416, over |b|inf >= 4 = 15,036, over all 145 = 38,416 (A101). Per-pair Y-pairing is the A88/A99 proved identity used since A99 (not re-verified for shell 3 beyond the file pairing and norms below).
**Tail bound for |b|inf >= 4 (proved reduction).** c_op(L_psi Y) <= C_F,rest ||Y||_F with C_F,rest = 0.27959 (A98, psi-uniform) holds for every Y supported on the 132 blocks |b|inf >= 3, hence by restriction (set the shell-3 components to 0) for every Y supported on the 120 blocks |b|inf >= 4; no new constant is needed. Numerical regression test of the constant on shell 3: |c_op(25-block) - c_op(13-block)| <= C_F,rest ||Y_shell3||_F must hold, and it does at all 9 (probe, component) pairs (table in section 2: the actual shell-3 shifts are 0.15-1.6% of the bound).

**2. Coherent 25-block all-145 intervals (rigorous* (float64)).** c25 = c_op of the coherent sum over 25 blocks; tail = 0.27959 ||Y_{|b|inf>=4}||_F with the per-shell norms of A104/A105 (shells 4..8; ||Y_shell3||_F reproduced bit-for-bit by the new a106_y pass, and the 13-block c_op reproduces A104/A105 to 0.0 relative).
| probe | comp | c13 (A104/5) | c25 | shell-3 shift c25 - c13 | C_F,rest ||Y3||_F (A105 tail) | tail (|b|inf >= 4) | all-145 interval | A105 hi |
|---|---|---|---|---|---|---|---|---|
| r4 (7pi/8, pi/16) | d0^2 | 3.47844e-3 | 3.47802e-3 | -4.30e-7 | 9.41e-5 | 3.05e-7 | [3.47771e-3, 3.47832e-3] | 3.57256e-3 |
| | d1^2 | 5.31274e-3 | 5.31316e-3 | +4.18e-7 | 1.445e-4 | 4.63e-7 | [5.31270e-3, 5.31363e-3] | 5.45724e-3 |
| | d0d1 | 2.75968e-3 | 2.76146e-3 | +1.78e-6 | 1.139e-4 | 3.62e-7 | [2.76110e-3, 2.76182e-3] | 2.87362e-3 |
| s1 (7pi/8, pi/32) | d0^2 | 3.44306e-3 | 3.44271e-3 | -3.43e-7 | 8.79e-5 | 2.83e-7 | [3.44243e-3, 3.44300e-3] | 3.53093e-3 |
| | d1^2 | 5.54184e-3 | 5.54222e-3 | +3.76e-7 | 1.564e-4 | 5.02e-7 | [5.54172e-3, 5.54272e-3] | 5.69825e-3 |
| | d0d1 | 2.58426e-3 | 2.58558e-3 | +1.32e-6 | 1.118e-4 | 3.54e-7 | [2.58523e-3, 2.58594e-3] | 2.69605e-3 |
| s2 (15pi/16, pi/16) | d0^2 = d1^2 | 4.81717e-3 | 4.81735e-3 | +1.75e-7 | 1.170e-4 | 3.72e-7 | [4.81697e-3, 4.81772e-3] | 4.93416e-3 |
| | d0d1 | 2.47308e-3 | 2.47442e-3 | +1.34e-6 | 1.124e-4 | 3.50e-7 | [2.47407e-3, 2.47477e-3] | 2.58553e-3 |
The coherent |b|inf = 3 shell moves each Hessian component by only 1.8e-7 to 1.8e-6 (0.01-0.07% of the 13-block value) although the shell has Frobenius norm 3.1e-4 to 5.6e-4 per component: it is 0.15-1.6% of what C_F,rest ||Y3||_F allows, i.e. the Frobenius route was 60-650x loose on this shell, as the shell-2 interference of A100/A103 foreshadowed. Block norms ||Y_b||_F (d0^2/d1^2/d0d1) at r4 for the six shell-3 representatives: (1,-3) 1.20e-4/2.04e-4/7.00e-5, (1,3) 9.05e-5/9.45e-5/9.40e-5, (3,-3) 9.74e-5/1.75e-4/2.18e-4, (3,-1) 1.18e-4/1.40e-4/7.75e-5, (3,1) 9.20e-5/1.01e-4/9.47e-5, (3,3) 4.52e-5/1.50e-4/8.35e-5. The interval width is now 6e-7 to 1.0e-6 (A105: 1.8e-4 to 3.1e-4), so the remaining uncertainty is the FD stencil / float level, not the tail.

**3. Worst-directional c_H(hi) and tile (numeric in L3).** Rule h^2/4 (c_H(theta) + L3(theta) h/2) <= 4e-7, worst theta (1-degree grid), global L3 as above.
| probe | c_H (hi) A106 | worst theta | A105 c_H | change | tile h A106 | tile h A105 | h with L3 = 0 | third-derivative share | h / r_304 |
|---|---|---|---|---|---|---|---|---|---|
| r4 | **7.3062e-3** | 54 deg | 7.5391e-3 | -3.09% | **0.014563** | 0.014346 | 0.014798 | 3.2% | 0.9964 |
| s1 | 7.2838e-3 | 56 deg | 7.5203e-3 | -3.14% | 0.014583 | 0.014362 | 0.014821 | 3.2% | 0.9978 |
| s2 | 7.2925e-3 | 45 deg | 7.5197e-3 | -3.02% | 0.014587 | 0.014374 | 0.014814 | 3.0% | 0.9981 |
**N = 304 test.** r_304 = sqrt(2) pi / 304 = **0.014615** (exact: 0.0146155). **h >= r_304 is NOT achieved at any of the three ridge leaders**: r4 is 0.36% short, s1 0.22%, s2 0.19%. Required for h = r_304 at theta = 54 deg: c_H(hi) <= 7.2519e-3 with this L3, versus r4 7.3062e-3 (+0.75% over). The smallest uniform N with sqrt(2) pi / N <= h is 305.08 -> **N = 306** at r4, 304.66 -> 305 at s1, 304.58 -> 305 at s2. Even with L3 = 0 the r4 radius would be 0.014798 (N_min 300.3 -> 301), so the third-derivative term accounts for 1.6% of the radius and cannot by itself be blamed or removed; with r4's own measured L3 (A104, 0.0298 vs 0.0327 here) the radius would rise by roughly 0.1%, not enough to reach r_304.
**Merged landscape (13 probes), tile h ranked (smallest first):** s4 (13pi/16, pi/32) 0.014504 [A105 13-block + tail, c_H(hi) 7.3660e-3 @ 63 deg], r4 0.014563, s1 0.014583, s2 0.014587, r5 (13pi/16, 0) 0.014666, (7pi/8, 0) 0.014736, p* 0.014802, s3 0.014817, E0 0.014957, s5 0.015172, r2 0.016790, r3 0.018081, (pi/2, 0) 0.018502. **The tightest radius over the sampled landscape is now s4 (0.014504, still with the loose 132-block tail), so the A105 value 0.01435 improves to at most 0.014504 and N_min over the landscape is 306.3 -> 307 as it stands.** The points r5, (7pi/8, 0), p*, s3, E0, s5 and s4 still carry the loose Frobenius tail; since the same tightening (~-3% in c_H, +1.5% in h) applies to all of them, r5 (0.014666 -> ~0.0149) and s4 (0.014504 -> ~0.0147) would then clear r_304 and r4/s1/s2 become the binding set at 0.014563-0.014587; this is an expectation (numeric), not a certified statement, until the 25-block pass is run there.

**Conclusion (numeric / rigorous* as labelled above).** Moving the |b|inf = 3 shell into the coherent sum removes the 3-4% tail uncertainty entirely (width 1e-6), lowers c_H(hi) by 3.0-3.1% and raises the tile radius by 1.5% (0.014346 -> 0.014563 at r4), but the ridge radius is still **0.19-0.36% below r_304**, so a uniform N = 304 does NOT cover the ridge under this rule; N = 306 (r4) is the minimal uniform grid at the ridge leaders, N = 307 over the present landscape (s4 loose). Caveat: the identification of the tile radius h with the N-grid corner radius r_N = sqrt(2) pi / N is the one used in the brief for this addendum, not re-derived here; the margin to r_304 is small enough that any change in the L3 convention or in the 4e-7 budget would flip it.

**Resources.** Serial run18.sh (ulimit -v 1 GiB, 1 thread, nice 19); all 14 jobs exit 0 (a106_sym, 3 x a106_y, 9 x a106_cop B25, a106_final). Peak RSS 469,228 KiB = 458 MiB (a106_cop_s2_Y0); a106_y 355 MiB; a106_sym 1.0 MiB; a106_final 3.3 MiB. MemAvailable at job ends 7.7-11.0 GiB (lowest sample 7.7 GiB). /workspace free 2.74 GB throughout (all scratch under /tmp/ym35/a106, /tmp 114 GB free). Wall: chain 20:58:43-21:27:00 PT = 28.3 min (y 3.7 / 6.6 / 3.8 min; 3 x c_op(25-block) ~1.5 min each per probe).

### Next (A107)
(a) Run the same coherent 25-block pass at the still-loose binding points s4 (13pi/16, pi/32), r5 (13pi/16, 0), (7pi/8, 0), p*, s3, E0 (~7 min each, ~45 min): this converts the whole landscape to width-1e-6 intervals and fixes the true tightest h (expected 0.0145-0.0146); (b) since the ridge sits 0.2-0.4% below r_304, refine the ridge by a local c_H scan at pi/64 spacing around r4/s1/s2 (e.g. (7pi/8, 3pi/64), (29pi/32, 3pi/64), (27pi/32, pi/16)), measure L3 directly at s1 (its own L3, ~9 min), and decide between uniform N = 306-307 and a locally refined sub-grid near the ridge (t1 <= pi/8) with N = 304 elsewhere; (c) re-derive/confirm the tile-rule-to-grid correspondence (h versus sqrt(2) pi / N) and the 4e-7 budget, since the margin is 0.2-0.4%; (d) then rebuild a87/four (1.83 h) for the (1,1) N pass at the chosen N.

---

## Addendum 107 (2026-12-12 PT) -- coherent 25-block Hessian at s4 and E0: s4 STRICTLY beats E0 in all-145 d1^2; exact L_inf square-tile Taylor bound: N = 304 clears none of r4, s1, s2, s4, E0 (total 1.59-1.99x the 4e-7 budget, N_min(L_inf) = 383-428), and A106's N_min = 306/307 was off by sqrt(2) [U(1)-false]

All items U(1)-false. Labels: Hessian intervals = rigorous* (float64) (coherent 25-block c_op, 7-pt FD h = 0.01, exact psi-Fourier c_op, plus C_F,rest = 0.27959 times the Frobenius norm of the 120 blocks |b|inf >= 4, per-shell norms from a105_y_s4.json / a100_y_E0.json); L_inf geometry and the Q_inf / C_inf formulas = proved (elementary); N_min and totals = numeric in L3 (global L3 as A105/A106: componentwise max of the all-145 D upper bounds at E0 (A102) and r4 (A104): D000 1.2020e-2, D001 8.961e-3, D011 7.473e-3, D111 2.671e-2; E0's own L3 also shown). Scripts (a18/): a107_y.py, a107_cop.py (= a106_y.py / a106_cop.py with a107 scratch/output names), a107_final.py, a107_budget.py (+ a107_y_{s4,E0}.json, a107_cop_{s4,E0}_{Y0,Y1,Y01}_B25.json, a107_final.json, a107_budget.json). Scratch /tmp/ym35/a107 (Y_b files deleted per probe).

**1. Coherent 25-block all-145 intervals at s4 = (13pi/16, pi/32) and E0 = (3pi/4, 0) (rigorous* (float64)).** The 13-block c_op reproduces A105 / A100 to the digits printed; the recomputed shell-3 Frobenius norms equal the stored ones.
| probe | comp | c13 | c25 | shell-3 shift | C_F,rest ||Y3||_F (shift share) | tail (|b|inf >= 4) | all-145 interval | A105 / A100 interval |
|---|---|---|---|---|---|---|---|---|
| s4 | d0^2 | 2.288523e-3 | 2.287868e-3 | -6.55e-7 | 7.605e-5 (0.86%) | 2.58e-7 | [2.287610e-3, 2.288126e-3] | [2.21247e-3, 2.36457e-3] |
| | d1^2 | 5.848718e-3 | 5.849595e-3 | +8.77e-7 | 1.883e-4 (0.47%) | 6.02e-7 | **[5.848993e-3, 5.850197e-3]** | [5.66046e-3, 6.03697e-3] |
| | d0d1 | 2.473100e-3 | 2.474324e-3 | +1.22e-6 | 1.052e-4 (1.16%) | 3.45e-7 | [2.473980e-3, 2.474669e-3] | [2.36788e-3, 2.57832e-3] |
| E0 | d0^2 | 1.598803e-3 | 1.598049e-3 | -7.54e-7 | 7.033e-5 (1.07%) | 2.39e-7 | [1.597810e-3, 1.598288e-3] | [1.52847e-3, 1.66914e-3] |
| | d1^2 | 5.740867e-3 | 5.741633e-3 | +7.66e-7 | 2.169e-4 (0.35%) | 6.96e-7 | **[5.740937e-3, 5.742329e-3]** | [5.52400e-3, 5.95773e-3] |
| | d0d1 | 2.136467e-3 | 2.137069e-3 | +6.02e-7 | 9.359e-5 (0.64%) | 3.17e-7 | [2.136752e-3, 2.137386e-3] | [2.04287e-3, 2.23006e-3] |
(i) **s4 strictly beats E0 in all-145 d1^2**: lo(s4) 5.848993e-3 > hi(E0) 5.742329e-3, a gap of 1.067e-4 (s4 is +1.9% above E0), so the A105 overlap is resolved in favour of s4 (rigorous* (float64)). Ranking of d1^2 (hi) among the five 25-block points: s4 5.8502e-3 > E0 5.7423e-3 > s1 5.5427e-3 > r4 5.3136e-3 > s2 4.8177e-3. The all-145 d1^2 supremum over the sampled points is therefore at least 5.8502e-3 (s4); the d1^2 ridge sits at t0 ~ 13pi/16, t1 ~ pi/32, not on the t1 = 0 edge. (ii) The shell-3 behaviour of A106 repeats: coherent shifts 6e-7 to 1.2e-6, 0.35-1.2% of C_F,rest ||Y3||_F, widths 5e-7 to 1.4e-6. (iii) Worst-directional c_H(hi): s4 7.1181e-3 @ 63 deg (A105 loose-tail 7.3660e-3), E0 6.6472e-3 @ 67 deg (A105 6.9072e-3).

**2. Exact L_inf square tile (proved geometry; exact evaluation at the sampled points).** For a uniform N x N grid on [0, 2pi)^2 (spacing 2pi/N) every point has |d0|, |d1| <= Delta = pi/N from a grid point. For componentwise upper bounds H00, H11, H01 >= 0 the quadratic form attains its max over [-Delta, Delta]^2 at a corner: Q_inf = (Delta^2/2)(H00 + 2 H01 + H11) = (r^2/2) c_H(45 deg), r = sqrt(2) Delta; cubic C_inf = (Delta^3/6)(D000 + 3 D001 + 3 D011 + D111); budget 4e-7. At N = 304: Delta = pi/304 = 0.0103341, r_304 = sqrt(2) pi / 304 = 0.0146155, grid spacing 2pi/304 = 0.0206682.
| point | H00 / H11 / H01 (hi) | Q_inf(pi/304) | C_inf | Q + C | x budget | Delta_max (Q+C = 4e-7) | N_min = ceil(pi/Delta_max) | disk Taylor at r_304 (c_H worst theta) | L_inf / disk |
|---|---|---|---|---|---|---|---|---|---|
| s4 | 2.2881e-3 / 5.8502e-3 / 2.4747e-3 | 6.989e-7 | 1.619e-8 | 7.150e-7 | 1.79 | 0.007751 | **406** (405.30) | 7.774e-7 | 0.920 |
| E0 | 1.5983e-3 / 5.7423e-3 / 2.1374e-3 | 6.202e-7 | 1.619e-8 (own L3 1.238e-8) | 6.364e-7 (own 6.326e-7) | 1.59 | 0.008214 (own 0.008234) | **383** (382.46; own 382) | 7.269e-7 | 0.876 |
| r4 | 3.4783e-3 / 5.3136e-3 / 2.7618e-3 | 7.644e-7 | 1.619e-8 (own 1.519e-8) | 7.806e-7 | 1.95 | 0.007419 | **424** (423.43) | 7.973e-7 | 0.979 |
| s1 | 3.4430e-3 / 5.5427e-3 / 2.5859e-3 | 7.560e-7 | 1.619e-8 | 7.722e-7 | 1.93 | 0.007460 | **422** (421.14) | 7.950e-7 | 0.971 |
| s2 | 4.8177e-3 / 4.8177e-3 / 2.4744e-3 | 7.788e-7 | 1.619e-8 | 7.950e-7 | 1.99 | 0.007352 | **428** (427.31) | 7.950e-7 | 1.000 |
(Disk Taylor = (1/2) r^2 c_H(theta*) + L3(theta*) r^3/6 on the circumscribed disk r = r_304.) **The L_inf tile does save over the circumscribed disk, by 0-12.4% in Q + C (E0 12.4%, s4 8.0%, r4 2.1%, s1 2.9%, s2 0%: s2 is exactly at theta = 45 deg), but N = 304 is nowhere near enough: the total Taylor remainder is 1.59x (E0) to 1.99x (s2) the 4e-7 budget.** The cubic term is only 2.3% of the total.
**Why this contradicts A106's N_min = 306:** the identity Q_inf = (r^2/2) c_H(45 deg) is exactly **2.000x** the old disk rule (r^2/4) c_H(45 deg) at r = r_304 (checked at all five points). The old rule h^2/4 (c_H + L3 h/2) <= 4e-7 is the A70 / A75 / A97 chord lemma, in which h is the SIDE of an axis-parallel sub-square whose corner values are the data (A97: "Chord (h^2/4) S with r = h/2"), so for a grid of spacing 2pi/N the requirement is h_rule >= 2pi/N, i.e. N >= 2pi/h_rule, NOT h_rule >= sqrt(2)pi/N (the latter treats h as the cell's circumradius = spacing/sqrt(2), which is sqrt(2) too lenient). Convention table (global L3):
| point | h_rule (A106 rule, worst theta) | N_min = sqrt(2) pi/h (A106 mapping, superseded) | N_min = 2pi/h (chord lemma, h = cell side) | N_min, L_inf Taylor (this addendum) |
|---|---|---|---|---|
| s4 | 0.014743 @ 63 deg | 302 (301.36) | 427 (426.19) | 406 |
| E0 | 0.015232 @ 67 deg (own L3 0.015261) | 292 (291.69) | 413 (412.51; own 412) | 383 |
| r4 | 0.014563 @ 54 deg | 306 (305.08) | 432 (431.45) | 424 |
| s1 | 0.014583 @ 56 deg | 305 (304.66) | 431 (430.86) | 422 |
| s2 | 0.014587 @ 46 deg | 305 (304.58) | 431 (430.74) | 428 |
Under the A106 mapping, s4 (0.014743, +0.9% over r_304) and E0 (0.015232, +4.2%) clear N = 304 while r4, s1, s2 do not (A106); under the two consistent conventions (chord lemma with side = grid spacing; exact L_inf Taylor) the five points need N = 383-432, about sqrt(2) x A106's. The remaining difference between the chord-lemma N (413-432) and the L_inf N (383-428) is 0.7-7.2% and comes from using c_H at the worst theta (chord rule) rather than at the corner direction 45 deg (L_inf). Caveat: Q_inf (a Taylor remainder with the gradient term assumed handled elsewhere) is the form requested for this addendum; the project's certified route is the corner-value chord lemma, which does not need a gradient bound. Also N = 304 elsewhere in the audit is the b00 Fourier sampling grid (A87-A95, set by the e^{-eta N/2} tail), a separate object from a tile-cover grid.

**3. Which budget is actually available (read from the audit / existing JSONs).** The 4e-7 chord budget is an A97 design value (56.8% of the certified edge minimum): the Edge Theorem (A53, rigorous* (float64)) gives lambda_min >= **7.041e-7** on the whole t1 = 0 line (binding interval I_12 = [3pi/4, 13pi/16], so E0 = (3pi/4, 0) lies at its left endpoint; per-point values at E0 are not stored separately), leaving 3.04e-7 for EIG, 2 eta_2D, the tail shift and rounding (not itemised). For the interior probes r4, s1, s2, s4 the audit and the JSONs contain NO certified pointwise corner lambda_min (A75 notes that fiber LBs ~1e-6 are assumed, not verified, away from the p1 region), so the true available budget there is unknown, not bounded below by 4e-7. Sensitivity of N_min (L_inf, a107_budget.py, numeric): budget 5e-7 -> s4 363, E0 343, r4 380, s1 378, s2 383; budget 7.041e-7 (the full edge minimum, no margin left for anything) -> s4 307, E0 290, r4 320, s1 319, s2 323. Even spending the entire 7.041e-7 N = 304 would not clear r4 / s1 / s2 / s4 (N_min 307-323); only E0 (290) would.

**Resources.** Serial run18.sh (ulimit -v 1 GiB, 1 thread, nice 19); all 10 jobs exit 0 (2 x a107_y, 6 x a107_cop B25, a107_final, a107_budget). Peak RSS 466,168 KiB = 455 MiB (a107_cop_s4_Y01); a107_y 355 MiB; a107_final 0.55 MiB; a107_budget 0.77 MiB. MemAvailable at job ends 7.4-12.0 GiB (lowest sample 7.4 GiB). /workspace free 2.73 GB unchanged; scratch under /tmp/ym35/a107. Wall: chain 21:32:49-21:51:09 PT = 18.3 min (y 4.0 / 5.6 min; c_op 1.4-1.7 min x 3 per probe).

### Next (A108)
(a) Settle the budget: itemise the 4e-7 / 7.041e-7 split (EIG, 2 eta_2D, tail shift, rounding) and get certified pointwise corner lambda_min at s4, r4 (and E0) from the A53 pipeline, since the whole N_min (290-432) scales as sqrt(1/budget); (b) go adaptive: the d1^2 / c_H ridge is confined to t0 in ~[3pi/4, 15pi/16], t1 <= pi/16, while E0, s5 and the far field allow h = 0.015-0.0185 (N 340-420 in chord units); price a ridge-refined cover (uniform N ~ 340-350 away from the ridge, N ~ 430 on a band t1 <= pi/8) against uniform N = 430; (c) run the 25-block pass at the still-loose points r5 (13pi/16, 0), (7pi/8, 0), p*, s3, s5 (~7 min each) and measure s4's own L3 (s4 is now the d1^2 leader, ~9 min), to close the landscape; (d) only then rebuild a87/four (1.83 h) for the (1,1) pass, if the tile-cover grid and the b00 Fourier grid (N = 304) are to be kept separate.

---

## Addendum 108 (2026-12-12 PT) -- itemised budget: the edge certificate 7.041e-7 is node 2.467e-6 minus 1.5023e-6 (E_PP) minus 2.08e-7 (PQ term) minus 4.9e-8 (0.98 back-off) minus 3.0e-9 (2 eta); the 4e-7 chord target is NOT derived anywhere; only E0 has a recorded pointwise lambda_min (2.4672e-6); interior points have none; adaptive vs uniform pricing [U(1)-false]

All items U(1)-false. Labels: arithmetic identities on committed JSON = proved (exact to double precision); lambda_min node values and edge-interval surpluses = rigorous* (float64) as recorded in A41-A53 (full LAPACK eigvalsh / Schur-chord, no interval enclosure); tile sides, N and corner counts = numeric (scenario budgets, global L3 as A105-A107); the 2D Schur row = conjectural. Script (a18/): a108_final.py (+ a108_final.json); pure arithmetic on pc49_c1[0-2].json, pc53_c1[3-5].json, schur44_g16.json, prep43/44.json, a107_final.json; no matrix computation and no new certified lambda_min was produced in this addendum (see section 2).

**1. Itemised budget (exact numbers from the committed JSON / audit; nothing invented).**
(a) The 7.041e-7 = unconditional surplus of I_12 = [3pi/4, 13pi/16] on t1 = 0 (A52, pc49_c12.json; c8 = (pi/16)^2/8 = 4.819143e-3). Chain, in absolute value and as a fraction of the E0 node value:
| step | value | fraction of node |
|---|---|---|
| node lambda_min(G' + L) at E0 = (3pi/4, 0), psi = pi/2, full eigvalsh n = 2744 (node41_k6, A41; psi-independent on t1 = 0 by Theorem J) | **2.4671821187e-6** | 100% |
| back-off f = 0.98 in the Schur step (m = 0.98 x node) | -4.934364e-8 | 2.00% |
| = m | 2.4178384763e-6 | 98.00% |
| 2 eta_j (A48 PSD transfer) | -2.974522e-9 | 0.12% |
| E_PP = c8 x sup_PP, sup_PP = 3.117370e-4 = exact 2.952622e-4 + Frobenius 1.267014e-7 + alias 4.298442e-7 + Cauchy tail 1.591821e-5 (x c8: 1.4229107e-6 + 6.106e-10 + 2.0715e-9 + 7.6712e-8) | -1.5023049e-6 | 60.89% |
| PQ term = E_PQ^2 / (Lambda - m - E_QQ) = (2.317035e-6)^2 / 2.575109e-5 (E_QQ 9.325744e-6, Lambda 3.749467e-5) | -2.084824e-7 | 8.45% |
| **= surplus** | **7.040766e-7** | 28.54% |
The identity m - 2 eta - E_PP - PQ term - surplus = 0.0 holds exactly in double precision, so there is **no unitemised residual** in the edge certificate; also no rounding/EIG term is subtracted there (rigorous* = unenclosed LAPACK; the audit lists residual checks of order 1e-16 but never subtracts them on the edge). Unconditional edge surpluses (rigorous* (float64)), I_10..I_15 = [j pi/16, (j+1) pi/16]: 1.7077e-6, 9.8623e-7, **7.0408e-7**, 1.4442e-6, 1.3442e-6, 2.5008e-6 (j = 13-15 from the half-disc pc53 runs); node lambda_min at t0 = j pi/16, j = 10..16: 3.48858e-6, 3.09060e-6, **2.46718e-6** (E0), 3.32678e-6 (13pi/16), 3.69905e-6 (7pi/8), 5.07963e-6 (15pi/16), 5.73113e-6 (pi). The plain Weyl chord would give E_Weyl = 8.979423e-6 (surplus -6.512e-6, FAIL); the Schur-decoupled chord (A43, proved) shrinks the chord by 5.792x (A44 conditional value; 5.25x with the unconditional E_Schur), which is why the 1D edge closes at width pi/16 = 0.196.
(b) The 4e-7 is NOT part of that chain. In the audit it appears only as the A75 design target "Chord target 4e-7" (a model: 'the item 1 design numbers are a model, not a bound') and in A97-A107 as the chord budget; no itemised derivation exists. The 2D certificate (A70/A71 bilinear lemma) is lambda_min >= min_corner fibre LB - EIG - 2 eta_2D - chord_2D with the only itemised overheads **EIG = 4e-15** and **2 eta_2D = 3.533e-9** (A64, ||W||^2 = 4.1114 caveat; 3.5e-9 is 0.35% of 1e-6), so a corner LB of 1e-6 could pay a chord of up to 9.96e-7, not 4e-7. Quoted corner LBs (rigorous* (float64), all near (pi/4, pi/4), A71-A75): p1 1.6557e-6, e = e' 1.4894e-6, de 1.4429e-6, dm 1.353e-6, m 9.991e-7; certified examples: 1.4429e-6 - 6.124e-7 - 3.53e-9 - 4e-15 = **8.270e-7** (A75 macro-cube, S = 1.5309e-3, h = 0.04), A71 cube 8.6965e-7. 4e-7 is therefore 56.8% of 7.041e-7, 40% of an assumed 1e-6, 27.7% of 1.4429e-6, 16.2% of E0's node value; the remainder is simply unallocated margin.

**2. Pointwise lambda_min at E0, s4, r4, s1, s2: what exists, what does not.** The quantity is lambda_min(G'_smooth(t, psi) + L_psi(t)) for a multiplier witness L(t) in V-perp found by ADMM (A41/A60-A73), certified by a full 2744-dim eigvalsh (nodes) and a psi fibre (2D corners). **E0 = (3pi/4, 0): recorded, certified value 2.4671821187e-6** (node41_k6 recheck.lmin_full, prep43/44; rigorous* (float64)); the witness and G' files for it lived in /tmp/ym35 and were wiped by the 6:52 PM restart, so it was NOT recomputed here. **s4, r4, s1, s2: no certified pointwise lambda_min exists** in the audit or the JSONs, and I did not produce one: it needs (i) the 2D G'(t) at each point, (ii) a new ADMM witness (A75's own estimate is ~10 min per corner: k-direction + 7-node ADMM + R = 16 fibre, and warm starts from p1 failed at V(pi,0) after 110 s), and (iii) the transfer reach of an existing witness is only ~0.02-0.045 (A68/A73; pure reuse at V(pi,0) reached >= 0.0335 and < 0.0447) while the nearest edge nodes are pi/32 = 0.098 (s4, s1) and pi/16 = 0.196 (r4, s2) away. Running that serially under the 1 GiB cap does not fit this addendum, and a number without a witness would be invented, so none is reported. The same-t0 edge node values are given below ONLY as proxies, not as bounds at the interior points: s4 (13pi/16, 0) 3.32678e-6; r4, s1 (7pi/8, 0) 3.69905e-6; s2 (15pi/16, 0) 5.07963e-6. (The corner LBs actually certified in the interior near (pi/4, pi/4) are 1.0-1.7e-6, i.e. below the edge node at t0 = pi/4 (2.93e-6, node k = 2), so the t1 = 0 line is not a reliable guide to the interior.)

**3. Cell side and N versus budget (numeric; global L3; c_H = all-145 upper bounds of A106/A107).** Chord lemma: (s^2/4)(c_H(theta) + L3(theta) s/2) <= B, s = cell SIDE, N = 2pi/s (worst theta in brackets); L_inf Taylor: Q_inf + C_inf = B, Delta, N = pi/Delta. B = corner LB - EIG - 2 eta (4e-15 + 3.533e-9; for the E0 node 2 eta_j = 2.975e-9). N_chord / N_inf:
| point (theta*) | B = 4e-7 | B = 7.041e-7 (edge residual) | B = 9.965e-7 (corner LB 1e-6, ASSUMED) | B = 1.4394e-6 (de corner LB) | B = 2.4642e-6 (E0 node) | edge-node proxy B |
|---|---|---|---|---|---|---|
| E0 (67) | 412.5 / 382.5 (s = 0.01523, Delta = 0.008214) | 312.7 / 289.2 | 264.0 / 243.7 | 220.8 / 203.4 | **170.4 / 156.3** (s = 0.03687, Delta = 0.020095): the only certified-budget case | same |
| s4 (63) | 426.2 / 405.3 | 322.9 / 306.3 | 272.5 / 258.0 | 227.9 / 215.3 | 175.7 / 165.3 | 3.3238e-6: 152.2 / 142.8 |
| r4 (55) | 431.5 / 423.4 | 326.8 / 319.9 | 275.8 / 269.4 | 230.6 / 224.7 | 177.7 / 172.4 | 3.6961e-6: 146.3 / 141.4 |
| s1 (56) | 430.9 / 421.1 | 326.4 / 318.2 | 275.4 / 268.0 | 230.3 / 223.5 | 177.5 / 171.5 | 3.6961e-6: 146.1 / 140.6 |
| s2 (46) | 430.7 / 427.3 | 326.2 / 322.8 | 275.2 / 271.9 | 230.1 / 226.7 | 177.3 / 174.0 | 5.0767e-6: 125.3 / 122.1 |
N scales as B^(-1/2) (4e-7 -> 2.4642e-6 is 6.2x in B, 2.5x in N). At E0 the actual certified node budget would allow N_chord = 171 instead of 413 at the 4e-7 design value. Caveat: the 2D chord lemma needs LBs at ALL FOUR corners of every cell, and the corners of an E0-centred cell have t1 > 0, where nothing is certified; the E0 line shows what the edge value buys, not a 2D certificate. Spending the whole budget leaves lambda_min -> 0+; keeping a 50% margin doubles the corner counts below.

**4. Uniform vs adaptive 2D cover on Delta_2D = {0 <= t1 <= t0, t0 + t1 <= pi} (area pi^2/4 = 2.4674; exact lattice counts, numeric).** Uniform: spacing pi/M (N = 2M, M multiple of 8), M from the ridge side s_R (r4's H, worst of the five, used over the whole band). Adaptive: ridge band t1 <= pi/8 (area 7 pi^2/64 = 1.0795 = 43.75% of Delta_2D) at s_R, the rest (area 9 pi^2/64) at s_C from a far-field c_H ASSUMPTION c_far (measured all-145 values: 4.3775e-3 at (pi/2, 0) and 5.4059e-3 at r2 (13pi/16, pi/8); 3.0e-3 is a hypothesis; the interface row is counted in both zones). Corners:
| budget B | N_uniform | corners uniform | adaptive N_R / N_C, corners (c_far 3.0e-3) | adaptive (c_far 4.3775e-3) | adaptive (c_far 5.4059e-3) |
|---|---|---|---|---|---|
| 4e-7 | 432 | 11,881 | 432 / 288: 8,345 (0.70) | 432 / 352: 9,809 (0.83) | 432 / 384: 10,649 (0.90) |
| 7.041e-7 | 336 | 7,225 | 336 / 224: 5,105 (0.71) | 336 / 272: 5,960 (0.82) | 336 / 288: 6,281 (0.87) |
| 9.965e-7 | 288 | 5,329 | 288 / 192: 3,782 (0.71) | 288 / 224: 4,262 (0.80) | 288 / 256: 4,814 (0.90) |
| 1.4394e-6 | 240 | 3,721 | 240 / 160: 2,657 (0.71) | 240 / 192: 3,065 (0.82) | 240 / 208: 3,296 (0.89) |
| 2.4642e-6 | 192 | 2,401 | 192 / 128: 1,730 (0.72) | 192 / 144: 1,889 (0.79) | 192 / 160: 2,066 (0.86) |
At A75's cost estimate of ~10 min per corner this is ~400 h (2,401 corners) to ~1,980 h (11,881) of serial corner work, before any 25-block Hessian or Cauchy-FFT S; adaptive refinement by the band t1 <= pi/8 saves only 10-30% because the band is 44% of the area and c_H is still 4.4-5.4e-3 just outside it. **Conjectural lever:** the 1D edge shows the Schur-decoupled chord is 5.79x tighter than the plain chord; a 2D Schur chord is not proved here, but if it carried over (c_H / 5.79, same L3 scaling) the corner counts would be 3,249 / 2,446 (B = 4e-7, uniform / adaptive), 1,369 / 1,124 (9.965e-7) and 841 / 656 (2.4642e-6), N = 224 / 144 / 112. Ridge zoning is also coarse: the band uses r4's c_H over all of t1 <= pi/8; the all-145 values fall to 5.4e-3 at r2, 4.6e-3 at r3 and 4.4e-3 at (pi/2, 0), so a core strip (t0 in [3pi/4, 15pi/16], t1 <= pi/16) would give a further saving that is not priced here.

**Resources.** a108_final.py ran under run18.sh (ulimit -v 1 GiB, 1 thread, nice 19), exit 0, ~1 s, peak RSS 576 KiB, MemAvailable 10.9 GiB at job end; no heavy job was run. /workspace free unchanged (2.73 GB); no scratch written.

### Next (A109)
(a) The only decisive missing datum is a certified corner/pointwise lambda_min at the ridge: rebuild the E0 / (13pi/16, 0) edge node witnesses (A41 node ADMM ~4 min each plus G' rebuild) and walk a chain of warm-started witnesses to (13pi/16, pi/64), (13pi/16, pi/32) = s4 and (7pi/8, pi/32) = s1 within the 0.0335 reach per hop, with a psi fibre at each (A75: ~10 min per corner); this turns the 'assumed 1e-6' scenario into numbers. (b) Test whether a 2D Schur-decoupled chord exists: measure ||P d^2 G' P||, ||P d^2 G' Q||, ||Q d^2 G' Q|| at E0 (P = the low spectral subspace of the node matrix, rank ~1705 at I_12) in BOTH directions d0^2 and d1^2 and the mixed term; the 1D shrink is 5.79x, and the d1^2 direction (5.7e-3, 3.6x d0^2) is what drives the 2D cell size. (c) Replace the c_far scenarios by 25-block Hessians at 6-8 far-field points ((5pi/8, pi/4), (pi/2, pi/4), (pi/2, pi/2), (3pi/4, pi/4), (7pi/8, pi/8), (pi, 0)) (about 7 min each) and re-zone. (d) a87/four rebuild only after the tile-cover grid is settled.


## Addendum 109 (2026-12-12): E0 = (3π/4, 0) G' rebuilt bit-identically, a fresh node witness gives λ_min = 7.398e-7 > 0 (not A41's 2.467e-6); 2D Schur-decoupled Hessian blocks at E0 in the full 2744-dim G' model: the d₁² direction decouples (‖P d₁² P‖ = 0.073 ‖d₁²‖), worst-direction 2D Schur cell side 0.0741 vs Weyl 0.0222 (3.34× side, 11.1× area, conjectural); but E0's own witness reaches only t₁ ≈ 0.023 off the edge (λ_min(t₁ = π/16) = −9.58e-6), because G' is odd in t₁ at first order [U(1)-false]

Model throughout: full K-real G'(ψ = π/2) of mkG40 (S = 2, c0 = 0.715, n = 2744). There is no block truncation; this is the same matrix as the A41/A44 edge certificates. Scripts: a109_node.py (a copy of node41.py; only the G path, warm start and output name differ) and a109_schur.py. Results: a109_node.json, a109_schur.json, build25_a109_{c,xp,xm,yp,ym,dp,q16}.json. Scratch is /tmp/ym35/a109 (G_*.bin, node/L.bin), not committed.

**1. Rebuild at E0.** All items U(1)-false.
- G'(E0) was rebuilt with texb22 → build25 (c = 0.715) → mkG40. build25_a109_c.json matches the committed build25_g8k6.json exactly in lam0, tau, m_modes, G_fro_max = 0.008020608922070111, nk and K_leak_rel, and max|G| = 1.6850342720434758e-4 equals the A40 value. [rigorous* (float64) reproduction]
- The A41 witness cannot be bit-reproduced: its warm start (/tmp/ym35/a40p4/Lbest*, from the A38→A39→A40 joint chain) was lost in the /tmp wipe. a109_node.py scanned the 26 surviving V⊥ witnesses on disk plus L = 0 as warm starts. The best was data27/kch0/L33_ch0_M0.bin at λ_min = −2.147e-5; the A41 warm start had been at −5.91e-6. A 420 s single-node ascent (K = 48, pool 24) then reached:
  - **λ_min(G'_E0 + L) = 7.398382e-7 > 0** by full eigvalsh (low5: 7.398e-7, 7.560e-7, 7.627e-7, 7.633e-7, 7.636e-7).
  - ‖P_V L‖_F = 1.35e-18, ‖L‖_op = 8.42e-3. [rigorous* (float64)]
- This is 0.30× A41's 2.4671821e-6. With the A41 budget (240 s from a better start) the old value is not reached. Everything below uses this weaker witness, so m = f·7.398e-7.
- Single node, P = span{w < Lc}: A ≥ m P + Λ Q holds exactly with Λ = w_r.
  - Lc = 5e-5: rank 1810, Λ = 5.002e-5, Λ − m(0.98) = 4.93e-5.
  - Lc = 2e-4: rank 2492, Λ = 2.008e-4.
  - Lc = 1e-3: rank 2726, Λ = 1.023e-3.
  - A44's I_12 rank was 1705 at Lc = 5e-5, from A_mid of the interval. [rigorous* (float64)]

**2. Schur-decoupled Hessian blocks at E0.** [numeric: finite-difference stand-ins for G''(E0)]
- Stencil step h = 0.02:
  - d₀² and d₁² are central differences, O(h²).
  - d₀d₁ = (G(h,h) − G(h,0) − G(0,h) + G)/h², a forward difference, O(h).
- Operator norms (eigsh/svds, k = 1):

| Lc | block | d₀² | d₁² | d₀d₁ |
|---|---|---|---|---|
| 5e-5 | ‖PHP‖ | 2.980e-4 | 3.701e-4 | 2.363e-4 |
| 5e-5 | ‖PHQ‖ | 2.639e-4 | 8.405e-4 | 3.362e-4 |
| 5e-5 | ‖QHQ‖ | 1.120e-3 | 4.941e-3 | 2.022e-3 |
| 5e-5 | ‖H‖ (Weyl) | 1.150e-3 | 5.038e-3 | 2.060e-3 |
| 2e-4 | PP / PQ / QQ | 7.72e-4 / 4.71e-4 / 1.110e-3 | 6.68e-4 / 9.30e-4 / 4.916e-3 | 5.96e-4 / 4.26e-4 / 2.008e-3 |
| 1e-3 | PP / PQ / QQ | 1.004e-3 / 5.35e-4 / 8.67e-4 | 2.916e-3 / 1.788e-3 / 4.284e-3 | 1.136e-3 / 7.99e-4 / 1.689e-3 |

- **Cross-check of d₀² against A44.** Use the 1D cell π/16 with c8 = (π/16)²/8.
  - At Lc = 5e-5: E_Weyl = 5.544e-6 and E_Schur = 1.473e-6, so the shrink is **3.76×**. A44 reported 5.79×.
  - The two figures are not the same quantity. A44 used the interval A_mid with rank 1705, π/16 node-difference stand-ins and m = 0.98 × 2.467e-6; here it is the local h = 0.02 Hessian with the node's own P and a 3.3× smaller m.
  - Agreement is to the right order. It is not an exact reproduction.
  - With this m, the 1D π/16 interval is not certified: surplus −7.5e-7. [numeric]
  - The d₁² full norm 5.038e-3 lies just below the A107 certified all-145 interval [5.524e-3, 5.958e-3] at E0; that interval came from a different (FFT-certified) pipeline. [numeric cross-check]
- **Directional scan.** H(θ) = cos²θ d₀² + 2 cosθ sinθ d₀d₁ + sin²θ d₁² over θ = 0°, 4°, …, 176°.
  - Worst θ = 68° for ‖H‖ = 5.886e-3, and for PQ and QQ.
  - Lc = 5e-5: max_θ ‖PHP‖ = 4.97e-4 (at 56°), max ‖PHQ‖ = 9.68e-4, max ‖QHQ‖ = 5.773e-3. So **‖PHP‖/‖H‖ = 0.0845**: the low P block sees only 8.5% of the worst-direction curvature.
  - Lc = 2e-4: 1.147e-3 / 1.075e-3 / 5.743e-3.
  - Lc = 1e-3: 3.345e-3 / 2.128e-3 / 4.967e-3.
- **2D cell side.** Chord convention of A108: E_XY = (s²/4) max_θ‖X H(θ) Y‖, L3 ignored. Weyl: (s²/4) max‖H‖ = m. Schur: m = E_PP + E_PQ²/(Λ − m − E_QQ).
  - At f = 0.98 (m = 7.250e-7):
    - Lc = 5e-5: **s_Weyl = 0.02220 (N = 283.1) and s_Schur = 0.07409 (N = 84.8); side ratio 3.34×, area ratio 11.1×.**
    - Lc = 2e-4: s_Schur = 0.0502 (2.26×).
    - Lc = 1e-3: s_Schur = 0.0294 (1.33×).
  - Direction-matched θ (worst over θ of the same-θ blocks) gives 0.07424, so pairing blocks by direction gains nothing.
  - Both sides scale as √m. With A41's 2.467e-6 they would be about 1.83× larger.
  - Ratio independent of f in [0.9, 0.98]: 3.34–3.35×.
  - **Conjectural**: only the 1D Schur-Complement Decoupled Chord Theorem is proved (A43). A 2D (bilinear-cell) version also needs every cell corner to satisfy A_x ≥ m P + Λ Q with a common P (see 3).

**3. Transfer off t₁ = 0 with E0's own witness.** λ_min(G'(3π/4, t₁) + L_E0) by eigh at ψ = π/2 only; off the edge Thm J does not apply, so this is not ψ-uniform. [rigorous* (float64) pointwise at ψ = π/2; numeric as to reach]

| t₁ | λ_min |
|---|---|
| −0.02 | 4.585e-7 |
| 0 | 7.398e-7 |
| +0.02 | 1.527e-7 |
| π/16 | **−9.577e-6** |

- G' is **not even in t₁** at E0: ‖G(0,h) − G(0,−h)‖_F / ‖G(0,h) − G‖_F = 1.973, and ‖∂₁G'‖_op ≈ 9.58e-4.
- Quadratic fit through the three small-t₁ points: λ_min ≈ 7.40e-7 − 7.6e-6 t₁ − 1.09e-3 t₁². This gives a zero at **t₁ ≈ +0.023** (≈ 0.93·π/128) and about −0.030 on the other side.
- So E0's own witness does **not** reach π/64 = 0.049, π/32 or π/16. The point π/32 was not built, for time.
- The λ_min curvature of −2.2e-3 is far larger than ‖P d₁² P‖ = 3.7e-4. It is driven by the first-order PQ coupling through ∂₁G' across the small gap. In practice the 2D cover needs its own witnesses at off-edge corners: under the decoupled lemma the cell size is set by curvature (above), while witness reach is the separate constraint. With a single witness, the reach is ~0.023 ≈ s_Weyl.

**Resources.** All jobs ran serially under run18.sh (ulimit -v 1 GiB, 1 thread, nice 19).
- 8 G' rebuilds took about 2.6 min each, the node ascent 420 s plus re-check, and a109_schur.py 43 s (run twice; the second run added q16).
- Peak RSS was 657 MiB (the node ascent). MemAvailable stayed between 10.4 and 12.0 GiB.
- /workspace free stayed at 2.73 GB; all scratch went to /tmp/ym35/a109, with build dirs deleted after each mkG40.
- (π/32 skipped; the q32 build was never started.)

### Next (A110)
(a) Restore a strong E0 witness: continue the a109_node ascent from /tmp/ym35/a109/node/L.bin for about 600 s (target ≥ 2.4e-6). Every Schur side above scales as √m.
(b) Work out and prove (or refute) a 2D Schur-decoupled chord lemma on a square cell with corner witnesses and a common P. Then test it on the cell [3π/4, 3π/4 + s] × [0, s] with s = 0.0245 (π/128), using corner witnesses warm-started from E0 (λ_min(0.02) = 1.5e-7 already positive). Check the common-P condition at the corners.
(c) Use (b) to price the t₁ ≤ π/8 band: there, witness reach (~0.023 per hop) rather than curvature (s_Schur ≈ 0.074) sets the corner count.


## Addendum 110 (2026-12-12): 2D Bilinear Schur-Decoupled Chord Lemma (proved; it has no ∂₀∂₁ term), and a live test on the cell [3π/4, 3π/4 + π/64] × [0, π/64] [U(1)-false]

### 1. The 2D Bilinear Schur-Decoupled Chord Lemma [proved, U(1)-false]

**Setting.** Let C = [t₀, t₀ + s] × [t₁, t₁ + s], with t(u, v) = (t₀ + s u, t₁ + s v) for (u, v) ∈ [0, 1]². Let F(u, v) = G'(t(u, v)) be a real-symmetric, C² matrix function on C. We have four corner witnesses L_ab (a, b ∈ {0, 1}). The corner matrices A_ab = G'(t_ab) + L_ab satisfy

  A_ab ≥ m P + Λ Q,

for one common orthogonal projector P, with Q = I − P and Λ > m > 0. The bilinear weights are w₀₀ = (1−u)(1−v), w₁₀ = u(1−v), w₀₁ = (1−u)v and w₁₁ = uv. Set L(u, v) = Σ w_ab L_ab and A(u, v) = F(u, v) + L(u, v). For X, Y ∈ {P, Q} define

  E_XY = (s²/8) (sup_C ‖X ∂₀²G' Y‖ + sup_C ‖X ∂₁²G' Y‖).

**Claim.** If Λ − m − E_QQ > 0, then on all of C

  A(u, v) ≥ μ I, where μ = m − E_PP − E_PQ² / (Λ − m − E_QQ).

**Proof.**
(i) *Interpolation split.* Let I_u (I_v) be linear interpolation in u (v) between the values at u = 0, 1 (v = 0, 1). The tensor interpolant is I = I_u I_v, with I[F](u, v) = Σ w_ab F_ab. L is bilinear, so I[L] = L. Hence

  A = I[F] + L + R = Σ w_ab A_ab + R, where R = F − I[F].

The weights satisfy w_ab ≥ 0 and Σ w_ab = 1, so Σ w_ab A_ab ≥ m P + Λ Q.

(ii) *Error decomposition.* R = (F − I_u F) + I_u (F − I_v F). This is an identity, because I_u I_v = I.

(iii) *1D Peano kernel.* For a C² function g on [0, 1], with values in symmetric matrices,

  g(u) − (1−u) g(0) − u g(1) = −∫₀¹ k(u, τ) g''(τ) dτ.

Here k(u, τ) = τ(1−u) for τ ≤ u and u(1−τ) for τ ≥ u. So k ≥ 0 and ∫₀¹ k(u, τ) dτ = u(1−u)/2 ≤ 1/8.

For any fixed contractions X, Y ∈ {P, Q}, X(·)Y passes through the integral. This gives

  ‖X (g − I g) Y‖ ≤ (1/8) sup ‖X g'' Y‖.

(iv) *First term.* At fixed v, apply (iii) with g(u) = F(u, v), so g'' = s² ∂₀²G'. Then ‖X (F − I_u F) Y‖ ≤ (s²/8) sup_C ‖X ∂₀²G' Y‖.

(v) *Second term.* I_u (F − I_v F)(u, v) = (1−u) e(0, v) + u e(1, v), where e(a, ·) = F(a, ·) − I_v F(a, ·) is the 1D interpolation error along the edge u = a, which lies in C. Applying (iii) in v (with g'' = s² ∂₁²G') gives ‖X e(a, v) Y‖ ≤ (s²/8) sup_C ‖X ∂₁²G' Y‖. A convex combination does not increase this bound.

(vi) *Block bounds.* Together, (iv) and (v) give ‖X R Y‖ ≤ E_XY. No ∂₀∂₁ term appears: the mixed derivative never enters (ii)–(v). Equivalently, I reproduces uv exactly.

(vii) *Block lower bound.* P R P and Q R Q are Hermitian, so P R P ≥ −E_PP P and Q R Q ≥ −E_QQ Q. Write Z = P R Q, with ‖Z‖ ≤ E_PQ. Then

  A − μ I ≥ (m − E_PP − μ) P + (Λ − E_QQ − μ) Q + Z + Z*.

Set α = m − E_PP − μ = E_PQ² / (Λ − m − E_QQ) ≥ 0 and β = Λ − E_QQ − μ = (Λ − m − E_QQ) + α ≥ Λ − m − E_QQ > 0.

The operator [[α, Z], [Z*, β]] is PSD when β > 0 and α β ≥ ‖Z‖². This holds, because α β ≥ α (Λ − m − E_QQ) = E_PQ² ≥ ‖Z‖². ∎

**Remarks.**
- With P = I the lemma reduces to the bilinear Weyl chord: A ≥ m − (s²/8)(sup ‖∂₀²G'‖ + sup ‖∂₁²G'‖).
- A109 used (s²/4) max_θ ‖H(θ)‖. The bilinear constant is never larger, since (s²/8)(‖H₀₀‖ + ‖H₁₁‖) ≤ (s²/8)(2 max_θ ‖H(θ)‖).
- Off t₁ = 0, G' depends on ψ (Thm J only covers the edge). Every number below is for ψ = π/2 only; it is not a ψ-uniform certificate.

### 2. E0 witness strengthened [rigorous* (float64), U(1)-false]
- a110_node.py is a copy of a109_node.py; the only change is the scratch directory (env NODEDIR).
- The ascent continued from the A109 witness for 540 s: **λ_min(G'_E0 + L) = 1.2441e-6** by full eigvalsh, up from 7.398e-7, with 33 accepted steps and ‖P_V L‖_F = 1.5e-18.
- That is short of the 2.0e-6–2.4e-6 target (0.50× A41).
- Saved at /tmp/ym35/a110/n00/L.bin. a110_node_00.json.

### 3. Live 2D Bilinear Schur cell test, C = [3π/4, 3π/4 + π/64] × [0, π/64] (s = π/64 = 0.04909), ψ = π/2 only [U(1)-false]
**Corners** [rigorous* (float64)]
- G' was rebuilt at the 3 new corners (build25_a110_{10,01,11}.json).
- Corner witnesses were warm-started from the E0 witness. Full-eigvalsh λ_min:

| corner | start → final λ_min | ascent |
|---|---|---|
| 00 = E0 | 1.2441e-6 | — |
| 10 = (3π/4 + s, 0) | −1.167e-6 → **4.584e-7** | 144 s |
| 01 = (3π/4, s) | −7.56e-7 → **5.886e-7** | 146 s |
| 11 = (3π/4 + s, s) | −2.802e-6 → 7.54e-8 → **5.458e-7** | 148 s + 230 s (first pass in a110_node_11a.json / a110_cell_a.json) |

**Common P and the corner LMI** [rigorous* (float64)]
- P = span{w < 5e-5} of Ā = ¼ Σ A_ab has rank 1779; λ_min(Ā) = 7.571e-7.
- With m = 0.95 × min λ_min = 4.3552e-7, the exact Schur-complement Λ_ab are 4.759e-5 (00), 5.123e-5 (10), 4.830e-5 (01) and a smaller value at 11. Λ = m + 0.999 min(Λ_ab − m) = **4.7462e-5**.
- The LMI A_ab − m P − Λ Q ≥ 0 was **re-verified in the original basis by full eigvalsh at all 4 corners**. The minimum eigenvalues are 3.45e-8, 1.92e-8, 1.49e-7 and 7.12e-8, all > 0.

**Curvature** [numeric stand-ins]
- The stand-ins are the A109 finite-difference Hessians at E0 (h = 0.02), taken in the common P. A sup over C is not measured, and the cell-wide sup is not bounded.
  - ‖P∂₀²P‖ = 2.759e-4, ‖P∂₀²Q‖ = 2.525e-4, ‖Q∂₀²Q‖ = 1.1195e-3, ‖∂₀²‖ = 1.1504e-3.
  - ‖P∂₁²P‖ = 3.654e-4, ‖P∂₁²Q‖ = 8.445e-4, ‖Q∂₁²Q‖ = 4.9388e-3, ‖∂₁²‖ = 5.0378e-3.
- With s²/8 = 3.012e-4: **E_PP = 1.931e-7, E_PQ = 3.304e-7, E_QQ = 1.825e-6**, and Weyl E = 1.864e-6.

**Result.** [the corners and the lemma are rigorous* / proved; the curvature is numeric]
- **2D Bilinear Schur surplus = m − E_PP − E_PQ²/(Λ − m − E_QQ) = 4.355e-7 − 1.931e-7 − 2.4e-9 = +2.400e-7 > 0.**
- Bilinear Weyl on the same cell: **−1.428e-6 (fails)**.
- So the cell is certified at ψ = π/2, conditional only on the curvature stand-ins. It needs a corner minimum of about 2.1e-7, versus about 1.96e-6 for Weyl: a 9.5× smaller requirement.
- Other settings:
  - f = 0.8 and 0.9 give +1.71e-7 and +2.17e-7.
  - Lc = 2e-4 gives +2.19e-8.
  - Lc = 1e-3 fails, because E_PP grows to 1.18e-6.
- **s_Schur** (largest side with surplus ≥ 0 at these m, Λ and blocks) = **0.07267, N_Schur = 2π/s = 86.5**. s_Weyl (bilinear) = 0.02373, N = 264.8. Ratio 3.06× in side, 9.4× in area.
- **Corner counts on Δ_2D:**
  - spacing π/M has Σ_{j ≤ M/2} (M − 2j + 1) corners;
  - at s_Schur that is M = 44, **529 corners**;
  - at s = π/64, 1089 corners;
  - versus 2,401–11,881 for the A108 Weyl covers.
  - This is a model count: it assumes every cell keeps (m, Λ) of this size with corner witnesses of about 4e-7. Only this one cell is tested.
- Off t₁ = 0, everything is at ψ = π/2 only; a ψ fibre is still needed.

**Resources.** All jobs ran serially under run18.sh (1 GiB, 1 thread, nice 19).
- Peak RSS was 657 MiB (node ascents); a110_cell.py peaked at 425 MiB and took 36 s.
- MemAvailable stayed between 7.2 and 11.9 GiB.
- /workspace free stayed at 2.73 GB; scratch is in /tmp/ym35/a110, and build dirs were deleted.

### Next (A111)
(a) Turn the curvature into a certificate: bound sup over C of ‖(∂₀²G')_B‖ and ‖(∂₁²G')_B‖ in the common P. Use the Cauchy/FFT pipeline, or second differences at the cell centre and corners plus an L3 margin. The surplus of 2.4e-7 allows the stand-ins to be off by about 2.2× in E_PP.
(b) Add the ψ fibre at the off-edge corners.
(c) Walk the cell to the next 2–3 neighbours along t₀ and t₁ at s = π/64 (about 3 × 150 s of corner ascent each plus 3 G' builds). This tests whether (m, Λ) of about 4e-7 / 4.7e-5 persists, before trusting the 529–1089 corner count.


## Addendum 111 (2026-12-12): second 2D Bilinear Schur cell C₂ = [3π/4, 3π/4 + π/64] × [π/64, π/32] also has positive surplus (+9.16e-8, 4 corner LMIs verified); curvature cross-check moves E_PP on C₁ by only +4.3% (headroom 2.13×); the ψ = π/2 witness at (3π/4, π/64) FAILS off ψ = π/2 (λ_min = −8.2e-6 already at ψ = π/2 ± π/16, −1.79e-4 worst), so off-edge corners need ψ-dependent witnesses [U(1)-false]

Model: full K-real G' (n = 2744, S = 2, c0 = 0.715). Lemma: the A110 2D Bilinear Schur-Decoupled Chord Lemma [proved]. Scripts: a111_cell.py (CELL = 1, 2) and a111_psi.py. Witness driver: a110_node.py, unchanged. Results: a111_node_{02,12}.json, a111_cell{1,2}.json, a111_psi.json, build25_a111_{02,12,20,01}.json. Scratch is /tmp/ym35/a111.

**1. Cell C₂ = [3π/4, 3π/4 + π/64] × [π/64, π/32], at ψ = π/2** [U(1)-false]
- G' was built at (3π/4, π/32) and (3π/4 + π/64, π/32). Each witness was warm-started from the A110 corner directly below and run for 270 s.
- Corner λ_min by full eigvalsh [rigorous* (float64)]:

| corner | λ_min | source |
|---|---|---|
| (3π/4, π/64) | 5.886e-7 | A110 |
| (3π/4 + π/64, π/64) | 5.458e-7 | A110 |
| (3π/4, π/32) | −1.662e-6 → **5.289e-7** | new |
| (3π/4 + π/64, π/32) | −1.661e-6 → **3.030e-7** | new |

- Common P: the bottom part (w < 5e-5) of the corner average has rank 1772; λ_min(Ā) = 5.500e-7.
- With m = 0.95 × 3.030e-7 = 2.878e-7, Λ = 4.607e-5 (set by the (s, 2s) corner).
- **A_ab − m P − Λ Q ≥ 0 was re-verified by full eigvalsh at all 4 corners**, with minimum eigenvalues 2.89e-7, 2.55e-7, 2.38e-7 and 1.2e-10 (the tight one is the corner that sets Λ). [rigorous* (float64)]
- Curvature: the maximum over the wider stand-in set below [numeric]. E_PP = 1.935e-7, E_PQ = 3.422e-7, E_QQ = 1.863e-6.
- **2D Bilinear Schur surplus = +9.16e-8 > 0** (+9.93e-8 with the E0-only stand-ins).
- Bilinear Weyl on the same cell: −1.616e-6.
- The cell needs a corner minimum of about 1.96e-7/0.95; it has 3.03e-7, so 1.47× headroom. s_Schur = 0.0593, against s = π/64 = 0.0491.
- At Lc = 2e-4 every variant fails.
- So both stacked cells C₁ ∪ C₂ = [3π/4, 3π/4 + π/64] × [0, π/32] pass at ψ = π/2. This is conditional on the curvature stand-ins.

**2. Curvature cross-check on C₁** [numeric]
- Stand-ins, all in C₁'s common P (rank 1779):
  - E0 central differences, h = 0.02;
  - step-π/64 second differences: ∂₀² at (3π/4 + π/64, 0), using a new build at (3π/4 + π/32, 0), and ∂₁² at (3π/4, π/64) and (3π/4 + π/64, π/64).
- A step-s second difference is a triangular average of ∂² over a 2s window centred inside or on C₁. It is not a sup bound.
- ‖P∂₀²P‖: 2.759e-4 (E0) → 3.034e-4 (at (s, 0)), +10.0%. ‖P∂₀²Q‖: 2.524e-4 → 2.820e-4. ‖Q∂₀²Q‖: 1.1195e-3 → 1.2521e-3. ‖∂₀²‖: 1.1504e-3 → 1.2842e-3, +11.6%.
- ‖P∂₁²P‖: 3.654e-4 (E0) → 3.342e-4 (at (0, s)) and 3.308e-4 (at (s, s)), −9%. ‖P∂₁²Q‖: 8.44e-4 → 7.45e-4 / 7.25e-4. ‖Q∂₁²Q‖: 4.939e-3 → 4.509e-3 / 4.488e-3.
- On C₁, max-over-stand-ins against A110's E0 estimate: **E_PP 2.014e-7 vs 1.931e-7, ratio 1.043**; E_PQ 3.393e-7 (1.027×); E_QQ 1.865e-6 (1.022×).
- Surplus +2.315e-7 (A110: +2.400e-7). It needs m ≥ 2.040e-7 and has m = 4.355e-7: **2.13× headroom**, consistent with A110's 2.2×.
- The curvature is flat across the cell to about ±10% per component, well inside the headroom. A certified sup (Cauchy/FFT) is still open.

**3. ψ-fibre check at (3π/4, π/64)** [rigorous* (float64) per sample; numeric as a scan]
- Protocol context:
  - On t₁ = 0, G' does not depend on ψ (Thm J), so the A41–A52 edge certificates needed only ψ = π/2.
  - Off the edge, the project's fibre certificates (A72–A75: cube Q × [0, π/2]) use ψ-dependent witnesses L_ψ with a Cauchy/FFT remainder.
  - The test here is the minimal one: does the single ψ = π/2 witness carry across ψ?
- Setup: build25 was rerun at (3π/4, π/64), keeping the Fourier data. G'(ψ) = sym Σ_k w_k(ψ) C_k, with harmonics m ≤ 4 and m = 5..8 aliasing ≤ 9.7e-18. Gp(π/2) matches the A110 G_01.bin exactly (max|Δ| = 0).
- λ_min(G'(ψ_j) + L_{π/2}) on ψ_j = jπ/16, j = 0..31:
  - positive only at ψ = π/2 (5.886e-7);
  - ψ = 7π/16 and 9π/16: −8.18e-6 / −8.20e-6;
  - 3π/8 and 5π/8: −1.91e-5 / −1.98e-5;
  - ψ = 0: −9.05e-5;
  - worst at ψ = 23π/16: **−1.787e-4** (confirmed by full eigvalsh);
  - 31 of 32 samples are negative.
- The fall is about linear in |ψ − π/2|, roughly −8.3e-6 per π/16, because ∂_ψ G' ≠ 0 off the edge.
- **So the t₁ > 0 witnesses do not carry across ψ.** Each off-edge corner needs a ψ-dependent witness L_ab(ψ), for example a low Fourier series in ψ, as in A72–A75.
- The 2D Bilinear Schur lemma extends to the 3D (t₀, t₁, ψ) cell, with a trilinear interpolant and a third Peano term (s_ψ²/8) sup‖(∂_ψ² G')_B‖. That extension is not proved here.
- A rough estimate: the fixed witness loses about 8e-6 per π/16 in ψ, more than 10× the corner λ_min. So the ψ cell side would have to be far below π/16, unless witnesses are fit per ψ node.

**Resources.** All jobs ran serially under run18.sh (1 GiB, 1 thread, nice 19).
- 5 G' builds at about 2.6 min each; 2 corner ascents of 270 s; a111_cell 35 s × 2 (peak 336 MiB); a111_psi 60 s (peak 325 MiB).
- Overall peak RSS was 657 MiB (the ascents). MemAvailable stayed between 7.3 and 12.0 GiB.
- /workspace free stayed at 2.73 GB; scratch is in /tmp/ym35/a111, with build dirs deleted (k01 deleted after the ψ scan).

### Next (A112)
(a) ψ-dependent corner witnesses: at (3π/4, π/64), fit L(ψ) at ψ nodes π/2 ± kπ/32 (warm-started from L_{π/2}, about 150 s each). Measure ‖P ∂_ψ² G' P‖ in the common P, to price a trilinear (t₀, t₁, ψ) Schur cell; prove the 3D lemma first (same Peano argument, three terms).
(b) A certified sup of the P/Q curvature blocks on C₁ and C₂ (Cauchy/FFT, as in A73/A74).
(c) Continue the ψ = π/2 column to [π/32, 3π/64] only after (a) shows the ψ cost is affordable.

## Addendum 112 (2026-12-12/13): 3D Trilinear Schur-Decoupled Chord Lemma; exact ψ-structure at (3π/4, π/64); gauge-transported ψ-frame; first live ψ-chord [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a112_psi.py, a112_gauge.py, a112_chord.py (+ JSON a112_psi.json, a112_gauge.json, a112_node_*.json, a112_chord.json, build25_a112_01/02.json). Scratch /tmp/ym35/a112 (binaries not committed). Box runs serial via run18.sh (1 GiB AS cap, 1 thread, nice 19).

### 1. 3D Trilinear Schur-Decoupled Chord Lemma — proved, U(1)-false

**Setting.** Box X = [t₀, t₀+s₀] × [t₁, t₁+s₁] × [ψ, ψ+s_ψ], coordinates rescaled to (u, v, w) ∈ [0,1]³, φ₀(z) = 1 − z, φ₁(z) = z. G′ : X → Sym(n) is C² (here real-analytic; in ψ an exact trigonometric polynomial, §2). Eight corner witnesses L_abc ∈ V⊥ (a, b, c ∈ {0,1}) with one common orthogonal projector P, Q = I − P, and
A_abc = G′_abc + L_abc ⪰ m P + Λ Q,  Λ > m > 0.
Put L(x) = Σ φ_a(u) φ_b(v) φ_c(w) L_abc (in V⊥, a linear subspace) and, for B ∈ {PP, PQ, QQ}, M_B = P M P, P M Q, Q M Q.

**Claim.** For every x ∈ X, ‖(G′(x) − T G′(x))_B‖ ≤ E_B := (s₀²/8) sup_X ‖(∂₀² G′)_B‖ + (s₁²/8) sup_X ‖(∂₁² G′)_B‖ + (s_ψ²/8) sup_X ‖(∂_ψ² G′)_B‖, where T is trilinear interpolation at the corners; hence, if Λ − m > E_QQ,
G′(x) + L(x) ⪰ (m − E_PP − E_PQ² / (Λ − m − E_QQ)) I.

**Proof.**
1. T = T₀ T₁ T_ψ, where T_i is 1D linear interpolation in coordinate i acting on matrix-valued functions; the T_i commute, each is a convex combination of point evaluations (φ ≥ 0, φ₀ + φ₁ = 1), so ‖(T_i h)_B(x)‖ ≤ sup ‖h_B‖, and T_i commutes with ∂_j² for j ≠ i and with the (linear, x-independent) block maps M ↦ M_B.
2. Telescoping: I − T₀T₁T_ψ = (I − T₀) + T₀(I − T₁) + T₀T₁(I − T_ψ).
3. 1D Peano kernel: for g ∈ C²([a, a+s]; Sym(n)), g(z) − (T g)(z) = −∫ K(z, y) g″(y) dy with K ≥ 0 and ∫ K(z, y) dy = (z − a)(a + s − z)/2 ≤ s²/8. Applying the block map under the integral: ‖(g − T g)_B(z)‖ ≤ (s²/8) sup ‖(g″)_B‖.
4. Combine 1–3: ‖((I − T₀)G′)_B‖ ≤ (s₀²/8) sup‖(∂₀²G′)_B‖; ‖(T₀(I − T₁)G′)_B‖ ≤ sup‖((I − T₁)G′)_B‖ ≤ (s₁²/8) sup‖(∂₁²G′)_B‖; likewise the ψ term. This is E_B.
5. Why no first or mixed derivatives appear: T reproduces every function in span{1, u, v, w, uv, uw, vw, uvw} exactly. So the affine part (all three first derivatives) and every mixed monomial (∂₀∂₁, ∂₀∂_ψ, ∂₁∂_ψ, and ∂₀∂₁∂_ψ) are annihilated by I − T; only the pure second derivatives survive, through the Peano kernels of step 3. The witnesses L_abc never enter E_B (L is trilinear, so (I − T)L = 0): the corners are fully decoupled, as in A41 and A110.
6. G′ + L = T(G′ + L) + (I − T)G′ = Σ φφφ A_abc + R with Σ φφφ A_abc ⪰ mP + ΛQ (convex combination) and ‖R_B‖ ≤ E_B. For y = p + q (p = Py, q = Qy): ⟨y, (mP + ΛQ + R) y⟩ ≥ (m − E_PP)|p|² − 2E_PQ|p||q| + (Λ − E_QQ)|q|². With μ = m − E_PP − δ and δ = E_PQ²/(Λ − m − E_QQ), the 2×2 form minus μ I has diagonal entries δ ≥ 0 and Λ − E_QQ − μ ≥ Λ − m − E_QQ > 0, and determinant ≥ δ(Λ − m − E_QQ) − E_PQ² = 0. So the form is ⪰ μ|y|². ∎

**Specialisations.**
- s₀ = s₁ = 0: 1D ψ-chord. Two witnesses L(ψ), L(ψ + s_ψ) with common P give E_B = (s_ψ²/8) sup‖(∂_ψ² G′)_B‖. This is the A41 decoupled chord made Schur-aware.
- s_ψ = 0 recovers the A110 2D bilinear lemma. With s₁ = s_ψ = 0 we get the 1D t₀-chord.
- **Gauge-transported version (proved, from Theorem J's structure; U(1)-false):** let U′(δ) be the real orthogonal K-real form of U(δ) = (f ↦ f(e^{jδ}g))^{⊗3}. Then [U′, P_V] = 0, so U′ maps V⊥ to itself, and U′ does not depend on (t₀, t₁). Apply the lemma to G̃(t₀, t₁, ψ) = U′(ψ − π/2) G′ U′(ψ − π/2)ᵀ with trilinear L̃. The multiplier L(x) = U′(ψ − π/2)ᵀ L̃(x) U′(ψ − π/2) ∈ V⊥ satisfies λ_min(G′ + L) = λ_min(G̃ + L̃), so the same bound holds with ∂² G̃ in place of ∂² G′. At t₁ ≡ 0 (mod π), Theorem J gives ∂_ψ G̃ ≡ 0. The ψ-curvature that has to be paid for is then only the part that the gauge does not remove.
- **Pricing of 3D covers.** A tensor grid with N₀ × N₁ × N_ψ cells needs (N₀+1)(N₁+1)(N_ψ+1) corner witnesses (on a periodic ψ-circle, N_ψ instead of N_ψ+1). A cell closes iff m − E_PP − E_PQ²/(Λ − m − E_QQ) > 0 with E_B summed over the three directions. Each direction therefore costs only its P-compressed curvature (E_PP, and E_PQ² damped by Λ − m), not its Weyl norm.

### 2. Exact ψ-structure of G′(3π/4, π/64, ψ) (a112_psi.py → a112_psi.json; fresh builds build25_a112_01/02.json) [U(1)-false]

- **Rebuild consistency.** G′(π/2) from the fresh build matches A110 G_01.bin exactly (max|Δ| = 0.0), and the same holds for A111 G_02 at (3π/4, π/32).
- **Harmonic spectrum: a degree-4 trigonometric polynomial, exact to float precision (numeric, structural).** G′(ψ) = C₀ + Σ_{m≤4}(cos mψ C_m^c + sin mψ C_m^s). The build's aliasing check at m = 5..8 is ≤ 1e-17 (Frobenius) and off-grid reconstruction is 2.0e-15 relative. Operator norms: ‖C₀‖ = 6.53e-4. For m = 1..4, cos terms are 6.67e-4, 1.64e-4, 2.10e-5, 1.21e-6 and sin terms are 6.35e-4, 1.60e-4, 2.09e-5, 1.20e-6 (ratios ≈ 4.1, 7.8, 17.4). There is no m ≥ 5 content to remove.
- **ψ-symmetries.** All checks are at ψ₀ ∈ {0.37, 1.234}.
  - **ψ ↦ ψ + π: exact conjugation, proved + numeric.** G′(ψ + π) = U′(π) G′(ψ) U′(π)ᵀ with defect 8.7e-19 (max-abs). U′(π) is the Theorem-J gauge operator at h = e^{jπ} = −1. It is not diagonal (largest off-diagonal entry 0.42), and G′(ψ+π) ≠ G′(ψ) (difference 9.1e-5). Proof: the Theorem J argument goes through for every t₁ because h = −1 is central, so it commutes with the t₁ insertion (step 4 of A28 needs only [h, e^{i t₁ X}] = 0). The fundamental ψ-domain is therefore **[0, π)**, i.e. one circle of length π.
  - **ψ ↦ −ψ and ψ ↦ π − ψ: spectral equality only, conjectural symmetry.** Spectra agree to 1.5–2.3e-14 relative, which is a necessary condition for a conjugation. No U was identified, so I am not claiming this symmetry. If it holds, the domain would shrink to [π/2, π].
  - **ψ ↦ ψ + π/2 and ψ ↦ π/2 − ψ: no symmetry (rigorous* float64).** The spectra differ by 4.6–4.9e-5 (3.2–3.5% relative), which rules out every unitary, orthogonal or signed-permutation conjugation for these maps.
- **Untransported ψ-derivatives (exact differentiation of the polynomial; norms by Lanczos), in the P/Q basis of A01 = G_01 + L01 (P rank 1798 at Lc = 5e-5).**
  - ‖∂_ψ² G′‖ at ψ = 0, π/4, π/2, 3π/4, π, 3π/2: 1.491e-3, 1.459e-3, **1.425e-3**, 1.459e-3, 1.491e-3, 1.425e-3.
  - ‖P ∂_ψ² G′ P‖ at the same points: 4.78e-4, 3.76e-4, **1.61e-4**, 3.40e-4, 4.81e-4, 1.12e-3. At π/2, ‖P∂²P‖/‖∂²‖ = 0.113 (8.8× compression), with PQ 2.44e-4 and QQ 1.40e-3. The compression is local: at 3π/2 the P of ψ = π/2 sees 1.12e-3.
  - ‖∂_ψ G′(π/2)‖ = 8.44e-4 (PP 9.5e-5).
  - Global Cauchy–Schwarz majorants (rigorous* float64): sup_ψ‖∂_ψ²G′‖ ≤ 2.128e-3, PP ≤ 1.369e-3, PQ ≤ 8.73e-4, QQ ≤ 2.071e-3.
  - **t₁-scaling: O(1).** At (3π/4, π/32), ‖∂_ψ²G′(π/2)‖ = 1.374e-3 (PP 1.54e-4), essentially unchanged. The raw ψ-curvature is the Theorem-J gauge orbit, not a t₁-effect.
- **Untransported 1D ψ-chord prediction (global majorant, at the A01 witness): fails at useful steps (numeric).** s_Schur = 0.052–0.057 vs s_Weyl = 0.042–0.046. At s = π/16 the surplus is −6.5e-6; only π/64 closes (+1.2e-7). Together with A111's fixed-witness scan (−8.2e-6 at ±π/16), this rules out the untransported route as practical.

### 3. Gauge-transported ψ-frame (a112_gauge.py → a112_gauge.json) [U(1)-false]

- **Construction checks (numeric).** U′(δ) = Qᵀ (u ⊗ u ⊗ u) Q with u = fit of f ↦ f(e^{jδ}g):
  - fit error ≤ 7.1e-15; imaginary part of u ≤ 1.4e-15; K-mixing block ≤ 8.2e-16; orthogonality defect ≤ 8.2e-15.
  - Full-matrix Theorem-J defect at t₁ = 0 (data27/kc00): ‖G̃(ψ) − G′(π/2)‖ ≤ 9.9e-19 (6.4e-15 relative) at two ψ.
- **Transported curvature at (3π/4, π/64) (FD, numeric; the steps π/64 and π/32 agree to 0.2%).**
  - ‖∂_ψ² G̃(π/2)‖ = 1.84e-4, which is **7.7× below** the untransported 1.425e-3.
  - **‖P ∂_ψ² G̃ P‖ = 1.27e-5**, i.e. **112× below** the untransported full norm and 14.5× below the transported full norm. PQ 4.0e-5, QQ 1.78e-4.
  - At π/2 ± π/32: PP 1.26e-5 / 1.29e-5.
  - ‖∂_ψ G̃(π/2)‖ = 7.7e-5 (vs 8.44e-4 untransported).
- **t₁-scaling: O(t₁) (numeric).** At (3π/4, π/32): ‖∂_ψ²G̃‖ = 3.58e-4 (ratio 1.94 vs π/64), PP 2.50e-5 (ratio 1.97), ‖∂_ψG̃‖ = 1.51e-4 (ratio 1.96). This is linear in t₁, as expected since Theorem J makes G̃ exactly ψ-constant at t₁ = 0.
- **The single A110 witness L01, transported, i.e. L(ψ) = U′(ψ−π/2)ᵀ L01 U′(ψ−π/2) (rigorous* float64 per point; numeric as a scan).** λ_min(G′(ψ) + L(ψ)) at π/2 + δ:
  - δ = ±π/64: 5.72e-7 / 5.79e-7
  - δ = ±π/32: 5.15e-7 / 5.38e-7
  - δ = ±π/16: 2.82e-7 / 3.43e-7
  - δ = ±π/8: −1.27e-7 / −4.8e-8
  - δ = ±π/4: −4.58e-7 / −4.70e-7
  - δ = ±π/2: +6.59e-8 (both)
  - δ = π: 5.886e-7 (= the δ = 0 value, consistent with the exact U′(π) symmetry)

  Compare A111's untransported −8.2e-6 at ±π/16 and −1.79e-4 worst. At (3π/4, π/32), the transported L02 gives 3.71e-7 / 3.97e-7 at ±π/64 and 1.00e-7 / 1.77e-7 at ±π/32.

### 4. First live 1D ψ-chords at (3π/4, π/64): [π/2 − π/16, π/2] and [π/2, π/2 + π/16] — closed (a112_chord.py → a112_chord_p/m.json; a112_node_p/m.json) [U(1)-false]

- **Step choice.** s_ψ = π/16, the largest of {π/16, π/32, π/64} where the transported L01 is already ≥ −1.5e-6 at both endpoints; it is in fact positive there.
- **Endpoint witnesses (rigorous* float64, full eigvalsh).** Each was warm-started from L01 in the transported frame and run through 180 s of the A41 ascent.
  - λ_min(G̃(π/2 + π/16) + L̃₊) = **9.476e-7**
  - λ_min(G̃(π/2 − π/16) + L̃₋) = **1.0427e-6**
  - ‖P_V L̃‖_F ≤ 1.6e-18 for both, so L̃ ∈ V⊥, and therefore so is the transported L(ψ).
  - Center corner: L01 at 5.886e-7.
  - Peak RSS 657 MiB per ascent.
- **Common P and corner LMIs (rigorous* float64).**
  - P has rank 1800 (+ interval) and 1798 (− interval) at Lc = 5e-5.
  - m = 0.95 × 5.886e-7 = 5.591e-7; Λ = 4.987e-5 / 4.994e-5 (exact Schur complement).
  - Full eigvalsh of A_j − mP − ΛQ: min eigenvalues 2.60e-8 and 4.76e-8 (+), 2.45e-8 and 4.82e-8 (−). All are > 0.
- **Curvature stand-ins (numeric).** FD ∂_ψ²G̃ at π/2 with step π/16 (a triangular average over the whole cell pair) and with step π/64, both projected into each cell's P. Then E_PP = 6.13e-8, E_PQ = 1.92e-7, E_QQ = 8.56e-7, E_full = 8.88e-7.
- **1D Schur surplus = +4.970e-7 on both intervals** (+4.09e-7 at f = 0.8), whereas **ψ-Weyl fails at −3.29e-7**.
  - s_Schur = 0.561 (≈ π/5.6) vs s_Weyl = 0.156.
  - That is 3.6× in step; it is ~10× over the untransported Schur step 0.055.
  - With Lc = 2e-4, the surplus is +3.2e-7 and s_Schur = 0.30.
- **Status.** The interval [π/2 − π/16, π/2 + π/16] at (3π/4, π/64) is closed, conditional on the curvature stand-ins. It is a rigorous* float64 corner LMI plus numeric curvature, not a continuum certificate.
- **Upgrade path.** In the transported frame G̃ is again a trigonometric polynomial in ψ: the U′ entries have frequency ≤ 6 per side and G′ has degree 4, so the degree is ≤ 16. That means sup‖(∂_ψ²G̃)_B‖ can be made rigorous through a Cauchy–Schwarz majorant over its harmonics, exactly as in §2.
- **N_ψ.** The fundamental domain is [0, π) (proved, §2). At s = π/16 that is 16 cells per (t₀, t₁) point (8 if the conjectural ψ ↦ π − ψ symmetry is found). At the measured s_Schur ≈ 0.56 it would be ⌈π/0.56⌉ = 6, but that is conjectural: the curvature was measured only near π/2, and the transported L01 dips to −4.7e-7 at π/4, so the off-π/2 corners need their own ascents.
- **Combined 3D (t₀, t₁, ψ) budget (conjectural).** Take 529 (t₀, t₁) corners at s = 0.0727 (A110) times N_ψ. With ∂_ψ²G̃ = O(t₁) we get s_ψ ∝ t₁^{−1/2}, giving about 6 ψ-cells near t₁ = π/64, about 9 at π/32, and about 30–35 at t₁ ~ π/2 if the scaling stays linear. That is ~10⁴ corner witnesses in total. The untransported route would need ≥ 60 ψ-cells everywhere (s ≤ 0.055).

| Item | Status | Tag |
|---|---|---|
| 3D Trilinear Schur-Decoupled Chord Lemma (no first or mixed derivatives; E_B = Σ s_i²/8 sup‖(∂_i²G′)_B‖); gauge-transported corollary | proved | U(1)-false |
| G′(ψ) at (3π/4, π/64) is a degree-4 trig polynomial (alias ≤ 1e-17) | numeric (structural) | U(1)-false |
| G′(ψ+π) = U′(π)G′(ψ)U′(π)ᵀ for all t₁ (defect 8.7e-19); fundamental ψ-domain [0, π) | proved (central-gauge argument) + numeric | U(1)-false |
| ψ ↦ −ψ, π − ψ: equal spectra (2e-14 rel), U not found | conjectural | U(1)-false |
| ψ ↦ ψ ± π/2: spectra differ 3.3% ⇒ no conjugation symmetry | rigorous* (float64) | U(1)-false |
| Untransported ‖∂_ψ²G′(π/2)‖ = 1.425e-3 (PP 1.61e-4, 8.8×), O(1) in t₁; global majorant 2.13e-3 | rigorous* (float64) majorant / numeric | U(1)-false |
| Transported ‖∂_ψ²G̃(π/2)‖ = 1.84e-4, PP 1.27e-5 (112× below untransported); both O(t₁) | numeric (FD) | U(1)-false |
| ψ-chords [π/2 ∓ π/16, π/2] at (3π/4, π/64): endpoint λ_min 9.48e-7 / 1.04e-6; LMIs > 0; Schur surplus +4.97e-7 vs Weyl −3.29e-7 | rigorous* (float64) corners + numeric curvature | U(1)-false |
| s_Schur,ψ ≈ 0.56, N_ψ ≈ 6 on [0, π) near t₁ = π/64; 3D budget ~10⁴ corners | conjectural | U(1)-false |

**Peak RSS / memory.** builds 556–560 MiB, a112_psi 311 MiB, a112_gauge 508 MiB (first attempt hit the 1 GiB AS cap from a matrix cache; rerun streamed Gt to /tmp), ascents 657 MiB, chords 318–334 MiB. MemAvailable stayed at 10.8–11.9 GiB throughout. Strictly serial.

**Recommendation for Addendum 113.**
1. Make the ψ-curvature rigorous in the transported frame. Fourier-fit G̃(ψ) (degree ≤ 16, 33 samples, alias check at 17–20), take block Cauchy–Schwarz majorants of ∂_ψ²G̃ in each cell's P, and re-close the two π/16 chords with rigorous* float64 curvature.
2. Try to identify the U for ψ ↦ −ψ (candidates: the A28 R1 (j-conjugation) / K combined with the t₁-reflection). That would halve N_ψ.
3. Close the first genuine 3D trilinear cell [3π/4, +π/64] × [0, π/64] × [π/2, π/2 + π/16]. It reuses the 4 A110 corners at ψ = π/2 (t₁ = 0 corners are ψ-transported exactly by Thm J). It needs 2 new transported corners at (3π/4 + π/64, π/64, π/2 + π/16) and (3π/4, π/64, ·) (the latter is already built: L̃₊). Then add ∂₀²G̃ and ∂₁²G̃ in the transported frame.
4. Extend the ψ-chain at (3π/4, π/64) around [0, π) in steps of π/8–π/16 with fresh transported ascents, especially near π/4, where the transported L01 is at −4.7e-7.


## Addendum 113 (2026-12-13): first 3D (t₀, t₁, ψ) cell B₁ closed; exact Fourier ψ-structure of the transported frame with rigorous* ψ-curvature majorants; explicit ψ ↦ π − ψ conjugation found [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a113_prep.py, a113_cell.py (MODE = cell | chordp), a113_sym.py (+ JSON a113_prep.json, a113_cell.json, a113_chordp.json, a113_sym.json, a113_node_11p.json, build25_a113_10/11/21.json). Scratch /tmp/ym35/a113 (binaries not committed). All runs serial via run18.sh (1 GiB AS cap, 1 thread, nice 19).

### 1. Theorem-J exactness and corner reuse (a113_prep.json) [U(1)-false]
- Fresh builds: k10 = (3π/4 + π/64, 0), k11 = (3π/4 + π/64, π/64), k21 = (3π/4 + π/32, π/64). Each reproduces the A110 matrix at ψ = π/2 exactly: max|Δ| = 0.0 vs G_10 and vs G_11. Recomputing Gt01(π/2 + π/16) also matches A112 exactly (0.0).
- **Thm J at t₁ = 0, t₀ = 3π/4 + π/64 (numeric, full matrix).** ‖G̃(π/2 + δ) − G′(π/2)‖_max = 1.08e-18 (6.3e-15 rel) at δ = π/16 and 8.1e-19 (4.7e-15 rel) at δ = π/3. At t₀ = 3π/4 I did not rebuild; Theorem J is proved for every t₀ (A28), and A112 checked it numerically at data27/kc00. So the two t₁ = 0 corners at ψ = π/2 + π/16 reuse the ψ = π/2 matrices and witnesses (L00 at 1.2441e-6, L10 at 4.584e-7).
- **The one new corner (3π/4 + π/64, π/64, π/2 + π/16).** The witness warm-started from L11 in the transported frame begins at λ_min = −3.95e-8 and reaches λ_min = **6.822e-7** after a 160 s ascent (rigorous* float64, full eigvalsh). ‖P_V L‖_F = 1.6e-18. Peak RSS 656 MiB.

### 2. Exact Fourier structure of the transported family at (3π/4, π/64) (a113_prep.json) [U(1)-false]
- **Period π (proved + numeric).** U′(π)G′(ψ)U′(π)ᵀ = G′(ψ + π) (A112), and U′(2π) = I because e^{j2π} = 1 and the group law holds. Together these give G̃(ψ + π) = G̃(ψ). Direct check: 5.8e-19 max-abs at ψ = π/2 + 0.3.
- **DFT on 32 equispaced samples per period (numeric, structural).** Write G̃(π/2 + δ) = A₀ + Σ_k (A_k cos 2kδ + B_k sin 2kδ).
  - Frobenius norms of (A_k, B_k) for k = 0..6: 8.0e-3, 3.2e-4, 2.98e-6, 2.32e-8, 2.24e-10, 1.27e-12, 3.1e-15.
  - k ≥ 7: ≤ 5.2e-18 (float floor). Alias tail over k = 9..16: 1.0e-17. Off-grid reconstruction at δ = 0.123: 2.8e-15 relative.
  - So G̃ is a trigonometric polynomial of degree 12 in ψ (A112's bound was ≤ 16), and its harmonics fall off by about 100× per step.
- **Block-norm inequality (proved).** For symmetric C, S and any linear block map M ↦ M_B:
  ‖(C cos θ + S sin θ)_B‖ ≤ |cos θ| ‖C_B‖ + |sin θ| ‖S_B‖ ≤ √(‖C_B‖² + ‖S_B‖²).
  The first step is the triangle inequality. The second is Cauchy–Schwarz in ℝ² with cos² θ + sin² θ = 1. If |τ| ≤ h and 2kh ≤ π/2, then |cos 2kτ| ≤ 1 and |sin 2kτ| ≤ sin 2kh.
- **Resulting majorants (all rigorous* float64 on the fibre, modulo Lanczos norm convergence).** Here ∂_ψ² G̃ = −Σ (2k)² (A_k cos 2kδ + B_k sin 2kδ).
  - Global: sup_ψ ‖(∂_ψ² G̃)_B‖ ≤ Σ (2k)² √(‖(A_k)_B‖² + ‖(B_k)_B‖²).
  - Interval-localized on [δc − h, δc + h]: apply the same bound to the rotated coefficients, i.e. Σ (2k)² min(√(a′² + b′²), a′ + b′ sin(min(2kh, π/2))).
  - Taylor: ‖(∂_ψ² G̃(δc))_B‖ + h Σ (2k)³ √(a² + b²).
  - The script uses the minimum of the three.
- **Values on δ ∈ [0, π/16] (B₁'s common P, rank 1779 at Lc = 5e-5).**

| Block | Global CS | Local rotated | Taylor | Value at centre |
|---|---|---|---|---|
| full | 2.506e-4 | **2.258e-4** | 2.346e-4 | 1.839e-4 |
| PP | 2.253e-5 | **1.682e-5** | 1.720e-5 | 1.255e-5 |
| PQ | 5.217e-5 | **4.790e-5** | 5.047e-5 | 3.986e-5 |
| QQ | 2.439e-4 | **2.182e-4** | 2.265e-4 | 1.771e-4 |

  The cruder triangle-sum global bound is 3.53e-4 (full) and 3.14e-5 (PP). In the chord P (rank 1800) the values are almost the same: PP 1.709e-5, PQ 4.884e-5, QQ 2.179e-4. The rigorous PP majorant is only 1.3× the A112 FD value (1.27e-5).

### 3. Re-evaluated A112 ψ-chord [π/2, π/2 + π/16] at (3π/4, π/64) with rigorous ψ-curvature (a113_chordp.json) [U(1)-false]
- Corners: L01 at 5.886e-7 and L̃₊ at 9.476e-7. Common P rank 1800, m = 5.591e-7, Λ = 4.987e-5.
- Corner LMIs (full eigvalsh): 2.60e-8 and 4.76e-8, both > 0.
- E_PP = 8.23e-8, E_PQ = 2.35e-7, E_QQ = 1.05e-6.
- **Schur surplus = +4.756e-7** (A112 had +4.97e-7 with numeric curvature) versus **Weyl −5.29e-7**.
- s_ψ threshold = 0.4885. With the ψ-curvature doubled the surplus is still +3.90e-7.
- **Status:** rigorous* (float64), corner LMIs plus a Fourier majorant, on this fibre and interval.
- The mirror chord [π/2 − π/16, π/2] was not re-run this time. §5 maps it onto the + chord once [U_−, P_V] = 0 is checked (A114).

### 4. FIRST 3D cell B₁ = [3π/4, 3π/4 + π/64] × [0, π/64] × [π/2, π/2 + π/16] — closed (a113_cell.json) [U(1)-false]
- **Corners.** 8 corners, 6 distinct; the t₁ = 0 pairs are identical by Thm J. Their λ_min values (rigorous* float64) are:

| Corner | λ_min |
|---|---|
| 000 | 1.2441e-6 |
| 100 | 4.584e-7 |
| 010 | 5.886e-7 |
| 011 | 9.476e-7 |
| 110 | 5.458e-7 |
| 111 | 6.822e-7 |

- **Common P.** Rank 1779 at Lc = 5e-5, taken from the 8-corner-weighted average. m = 0.95 × 4.584e-7 = 4.355e-7, Λ = 4.748e-5 (exact Schur complements).
- **Corner LMIs** A_c − mP − ΛQ, min eigenvalues by full eigvalsh, all > 0 (rigorous* float64):

| Corner | Min eigenvalue |
|---|---|
| 000 | 3.54e-8 |
| 100 | 1.84e-8 |
| 010 | 1.48e-7 |
| 011 | 4.85e-7 |
| 110 | 6.93e-8 |
| 111 | 2.23e-7 |

- **t₀ / t₁ curvature (numeric stand-ins, transported frame, step π/64).** Six second differences; I took the max over them per block.
  - ∂₀² at t₁ = 0, and at t₁ = π/64 for ψ = π/2 and π/2 + π/16: PP 3.03–3.24e-4, full 1.28–1.32e-3.
  - ∂₁² at t₀ = 3π/4 for both ψ, and at t₀ = 3π/4 + π/64 for ψ = π/2: PP 3.31–3.36e-4, PQ 7.3–7.5e-4, full 4.56–4.60e-3.
  - All of these move by less than 1% between ψ = π/2 and π/2 + π/16.
- **ψ curvature.** I used the §2 rigorous* fibre majorant at t₁ = π/64. Over the rest of the cell it is a numeric stand-in: it is exactly 0 at t₁ = 0 (Thm J), A112 measured it as O(t₁), and its t₀-variation is unmeasured. I therefore also report the case where it is doubled.
- **Errors.** E_PP = 2.80e-7, E_PQ = 5.48e-7, E_QQ = 2.81e-6, E_full = 2.87e-6.
- **3D Trilinear Schur surplus at s_ψ = π/16 = +1.489e-7** (1.52× headroom), versus **3D trilinear Weyl −2.438e-6**.
  - With the ψ-curvature doubled: +6.06e-8.
  - At f = 0.8: +8.0e-8.
  - Predicted for s_ψ = π/32: +2.13e-7.
  - **s_ψ threshold = 0.321** (≈ π/9.8). It is 0.227 with ψ-curvature doubled. So s_ψ = π/16 closes B₁ outright.
- **Status.** Closed, with rigorous* float64 corner LMIs, a rigorous* float64 ψ-majorant on the t₁ = π/64 fibre, and numeric t₀/t₁ stand-ins. It is not a continuum certificate.
- **Error budget.** In this cell the binding error is the t₁-direction (E_PQ from ∂₁², PQ 7.5e-4), not ψ. The ψ-term is ≈ 5.3e-7 of E_full's 2.87e-6.

### 5. ψ ↦ π − ψ (equivalently ψ ↦ −ψ): explicit conjugation found (a113_sym.json) [U(1)-false]
- **Geometry.** The pinned link is q(ψ) = sin ψ + j cos ψ, so q(π − ψ) = q(ψ)⁻¹ = i q(ψ) i⁻¹ = Ad_i q(ψ), and q(−ψ) = −Ad_i q(ψ).
- **Search (numeric).** Candidates: 64 link maps q ↦ ±a q^{±1} b with a, b ∈ {1, i, j, k}, three-factor tensor products, 6 permutations, with and without complex conjugation.
  - Stage 1: 1536 tests. Stage 2: 8192 mixed-factor tests.
  - **Best:** U_− = (Ad_i)^{⊗3}, i.e. f ↦ f(i⁻¹ g i) on each free link, with identity permutation and no conjugation. It realizes ψ ↦ π − ψ with relative probe defect **7.5e-15** at ψ₀ = π/3, 1.1 and 2.3, at the generic off-edge point (3π/4, π/64).
  - (−Ad_i)^{⊗3} realizes ψ ↦ −ψ (8.0e-15). The Ad_k variants work with complex conjugation.
  - The identity gives defects 0.95 and 0.62. Every other candidate is ≥ 0.31.
- **Why it should hold for all (t₀, t₁, ψ) (proof sketch, conjectural until the last check is done).**
  - Ad_i is a Haar-preserving automorphism of SU(2) and fixes i.
  - In the A28 construction, the t₀/t₁ twists are inserted along the i-generator, so they are invariant under Ad_i.
  - Applying Ad_i to every link maps the ψ-integrand to the (π − ψ)-integrand.
  - [Ad_u ⊗ Ad_u, Pi1] = 0 holds for every u by A28's argument for the gauge maps, so [U_−, P_V] = 0 should follow.
  - **Still to check in A114:** K-reality of U_−, explicit [U_−, P_V] = 0, and a full-matrix verification at several (t₀, t₁).
- **Consequence once it is checked.** Combined with ψ ↦ ψ + π (A112), the fundamental ψ-domain shrinks from [0, π) to **[π/2, π]** (equivalently [0, π/2]), a quarter of the circle. Each ψ-chord at π/2 − δ is then the U_−-image of the chord at π/2 + δ, so the mirror chords (and A112's chordm) come for free.

| Item | Status | Tag |
|---|---|---|
| Thm J exact at t₀ = 3π/4 + π/64 (≤ 6.3e-15 rel); builds reproduce A110 corners exactly | numeric | U(1)-false |
| New corner (3π/4+π/64, π/64, π/2+π/16): λ_min 6.822e-7 | rigorous* (float64) | U(1)-false |
| G̃ period π (defect 5.8e-19); degree-12 trig polynomial, alias tail 1.0e-17 | proved (period) + numeric (structural) | U(1)-false |
| ‖C cos θ + S sin θ‖_B ≤ ‖C_B‖ \|cos θ\| + ‖S_B‖ \|sin θ\| ≤ √(‖C_B‖² + ‖S_B‖²) | proved | U(1)-false |
| ψ-curvature majorants on [π/2, π/2+π/16]: full 2.26e-4, PP 1.68e-5, PQ 4.79e-5, QQ 2.18e-4 | rigorous* (float64; Lanczos norms) on fibre (3π/4, π/64) | U(1)-false |
| ψ-chord [π/2, π/2+π/16]: Schur +4.756e-7 vs Weyl −5.29e-7, LMIs > 0 | rigorous* (float64) on fibre | U(1)-false |
| 3D cell B₁: 6 corner LMIs > 0 (min 1.84e-8); Trilinear Schur +1.489e-7 vs Weyl −2.44e-6; s_ψ* = 0.321 | rigorous* corners/ψ-fibre + numeric t₀/t₁ stand-ins | U(1)-false |
| U_− = (Ad_i)^{⊗3}: G′(π − ψ) = U_− G′(ψ) U_−* (probe defect 7.5e-15) | numeric (proof sketch) / conjectural for all (t₀, t₁) | U(1)-false |
| Fundamental ψ-domain [π/2, π] | conjectural (pending [U_−, P_V], K-reality) | U(1)-false |

**Peak RSS / memory.**
- Runs: texb/build ≈ 550–570 MiB; a113_prep 447 MiB (its first attempt failed at the FFT stage because 50 memmaps exceeded the 1 GiB address-space cap, so I rewrote the FFT to use chunked file I/O); node 656 MiB; cell 433 MiB; sym 598 MiB; chord 433 MiB.
- MemAvailable stayed at 10.7–12.0 GiB. All runs were strictly serial.

**Recommendation for Addendum 114.**
1. Promote U_− to proved: check its K-real form, [U_−, P_V] = 0, and a full-matrix defect at (3π/4, π/32), (3π/4 + π/64, π/64) and data27 points. Then cut ψ to [π/2, π].
2. Fourier-majorize ∂_ψ²G̃ at t₁ = π/64, t₀ = 3π/4 + π/64 (the k11 build is cached) and at t₁ = π/32, to replace the ψ-stand-in over the cell's t₀ range and test O(t₁).
3. Make the t₀/t₁ curvature rigorous the same way. In t₀, t₁ the entries are not trig polynomials, so use a third-difference/Taylor bound, or interval arb on the 2×2-twist kernel. The t₁-direction (∂₁² PQ ≈ 7.5e-4) is now the binding budget.
4. Grow the ψ-chain on [π/2, π] at (3π/4, π/64) with s_ψ = π/8–π/10 (threshold 0.32–0.49), and add the B₁ neighbours [π/2 + π/16, π/2 + π/8] and t₁ ∈ [π/64, π/32].


---

## Addendum 114 (2026-12-13, 00:33–01:15 PT): U₋ = (Ad_i)^{⊗3} proved (fundamental ψ-domain [π/2, π] for every (t₀, t₁)); the whole ψ-circle closed at (3π/4, π/64); t₀-flatness of the ψ-curvature majorant [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a114_{lib,sym,gt,chord,f11,maj}.py, with JSON summaries a114_*.json. Scratch is /tmp/ym35/a114, and no binaries are committed. Every run went through run18.sh (1 GiB address-space cap, 1 thread, nice 19) and was strictly serial.

### 1. Theorem R (ψ ↦ π − ψ reflection). Proved, with full-matrix rigorous* (float64) verification [U(1)-false: uses the SU(2) element i and its torus]
**Statement.** Let U₋ = (Ad_i)^{⊗3} act on the three free links by f ↦ f(i g i⁻¹), and let M₋ be its K-real form. Then for every twist (t₀, t₁) ∈ ℝ² and every ψ:
  (a) M₋ is real orthogonal, symmetric and involutive (M₋² = I, because Ad_{i²} = Ad_{−1} = id). It commutes with K and with P_V = Π1^{⊗3}, so it maps V⊥ onto itself.
  (b) G′(t₀, t₁, π − ψ) = M₋ G′(t₀, t₁, ψ) M₋ᵀ.
  (c) M₋ U′(δ) = U′(−δ) M₋, so in the gauge-transported frame G̃(t₀, t₁, π/2 − d) = M₋ G̃(t₀, t₁, π/2 + d) M₋ᵀ. In other words Ũ₋ = U₋, with no extra gauge factor and no sign.

**Proof.**
- *Pinned link.* q(ψ) = sin ψ + j cos ψ. Since i j i⁻¹ = −j, Ad_i q(ψ) = sin ψ − j cos ψ = sin(π − ψ) + j cos(π − ψ) = q(π − ψ).
- *Ad_i is an automorphism of SU(2) that preserves Haar measure.* So substituting z ↦ Ad_i z on all three free links leaves the integration measure unchanged.
- *Base plaquettes.* These are class functions (character series) of z_a z_b⁻¹, and Ad_i(z_a z_b⁻¹) = Ad_i z_a (Ad_i z_b)⁻¹, so they are Ad_i-invariant. The truncation Π and K_h depend only on spin and weight labels. Ad_i preserves every spin-t space and acts on the weight basis Y^t_{ab} by e^{iπ/2(2a−t)} e^{−iπ/2(2b−t)} = (−1)^{a−b}. That is a real signed diagonal, so Π and K_h commute with Ad_i.
- *Twists.* By Theorem M (A25), the twist is multiplication by the torus elements e^{i t₀}, e^{i t₁}, which commute with i. So Ad_i(e^{i t₀} z e^{i t₁}) = e^{i t₀} Ad_i(z) e^{i t₁}, and f_tw(t₀, t₁) commutes with (Ad_i)^{⊗}.
- *Conclusion for (b).* The transfer operator T_ex(t₀, t₁) commutes with Ad_i on every link. The Gram G(ψ) is built from T's spectral data and from evaluation of the link-0 features at q(ψ). Hence G(π − ψ) = U₋ G(ψ) U₋*, which gives (b) after passing to the K-real form.
- *Reality and K.* On the 14 per-link features (spin 0, ½, 1), u₋ is the real signed diagonal (−1)^{a−b}, so it is orthogonal and involutive. K = g1 ∘ conj, and g1 sends (a, b) ↦ (t − a, t − b), which preserves (−1)^{a−b}, so [u₋, K] = 0. Therefore the K off-blocks of Qᵀ u₋^{⊗3} Q vanish and M₋ is real.
- *P_V.* Π1 is the orthogonal projector onto the span of per-link products φ_aφ_b. That span is invariant under any automorphism-induced map, since (φ_a∘σ)(φ_b∘σ) = (φ_aφ_b)∘σ. An orthogonal map that leaves a subspace invariant commutes with its orthogonal projector, so [u₋⊗u₋, Π1] = 0 and [M₋, P_V] = 0.
- *(c).* Ad_i(e^{jδ} g) = e^{−jδ} Ad_i(g). Then G̃(π/2 − d) = U′(−d) G′(π/2 − d) U′(−d)ᵀ = U′(−d) M₋ G′(π/2 + d) M₋ᵀ U′(−d)ᵀ = M₋ U′(d) G′(π/2 + d) U′(d)ᵀ M₋ᵀ = M₋ G̃(π/2 + d) M₋ᵀ. ∎

**Corollary (proved).** Let f(d) = G̃(π/2 + d). It has period π (A113) and satisfies f(−d) = M₋ f(d) M₋ᵀ. So f(π/2 + x) = f(x − π/2) = M₋ f(π/2 − x) M₋ᵀ. With λ_min unchanged, and witnesses carried along as M₋ L̃ M₋ᵀ ∈ V⊥, positivity on d ∈ [0, π/2] (ψ ∈ [π/2, π]) implies positivity on the whole circle. Together with ψ + π, this cuts the fundamental ψ-domain by 4× for **every** (t₀, t₁).

**Full-matrix verification (a114_sym.json, rigorous* float64).**
- **u₋ (14 × 14).** It is diag(+1, +1, −1, −1, +1, +1, −1, +1, −1, +1, −1, +1, −1, +1): off-diagonal 1.0e-15, imaginary part 1.2e-15, fit error 6.6e-15, ‖u₋ᵀu₋ − I‖_max = ‖u₋² − I‖_max = 4.7e-15.
- **M₋ (K-real, 2744²).** K off-block leakage 2.8e-16 before zeroing. ‖M₋ᵀM₋ − I‖_max 7.2e-15, ‖M₋² − I‖_max 7.3e-15, ‖M₋ − M₋ᵀ‖_max 1.5e-15. M₋ is not diagonal in the Q basis (off-diagonal up to 0.47).
- **Defect ‖G′(π − ψ) − M₋G′(ψ)M₋ᵀ‖_F / ‖G′‖_F at ψ ∈ {π/3, 1.1}.**
  - (3π/4, π/64): 5.22e-15 and 5.28e-15
  - (3π/4 + π/64, π/64): 5.58e-15 and 5.64e-15
  - (3π/4, π/32): 5.31e-15 and 5.36e-15
  - (3π/4 + π/32, π/64): 5.32e-15 and 5.38e-15
  - (3π/4 + π/64, 0): 5.53e-15 and 5.59e-15
  - For contrast, ‖G′(π − ψ) − G′(ψ)‖_F / ‖G′‖_F ≥ 0.53. Every defect is below 1e-13, and since the Frobenius norm bounds the spectral norm, the spectral defect is too.
- **Intertwining.** ‖M₋U′(δ) − U′(−δ)M₋‖_max is 1.4e-15 at δ = 0.3 and 2.4e-15 at δ = 1.1.
- **Transported frame.** At (3π/4, π/64), ‖G̃(π/2 − d) − M₋G̃(π/2 + d)M₋ᵀ‖_F / ‖G̃‖_F is 9.7e-15 at d = 0.3 and 8.3e-15 at d = 0.7 (max-abs 1.5e-18).
- **[M₋, P_V].** ‖P_V(M₋XM₋ᵀ) − M₋P_V(X)M₋ᵀ‖_F / ‖P_V X‖_F is 4.6e-15 for two random symmetric K-real X. For the A110 witness, ‖P_V L‖_F = 1.5e-18 and ‖P_V(M₋LM₋ᵀ)‖_F = 1.2e-17 (‖L‖_F = 1.29e-2).

### 2. The whole ψ-circle at (3π/4, π/64), closed with four π/8 chords on [π/2, π] (rigorous* float64; ψ-norms by Lanczos) [U(1)-false]
- **Corners.** G̃(π/2 + d) at d = jπ/16, j = 2, 4, 6, 8, built from k01 (a114_gt.json). The d = π/16 rebuild matches A112 to 0.0 max-abs.
- **Witnesses.** Each was warm-started from the previous endpoint, starting from A112's np at d = π/16, with a 170 s ascent each (a114_node_j.json). λ_min of G̃ + L, re-checked by full eigvalsh:

| ψ | d | warm start λ_min | final λ_min (rigorous* float64) | ‖P_V L‖_F |
|---|---|---|---|---|
| π/2 | 0 | (A110 n01) | 5.886e-7 | — |
| 5π/8 | π/8 | 5.850e-7 | **1.206e-6** | 1.6e-18 |
| 3π/4 | π/4 | 3.848e-7 | **1.660e-6** | 1.6e-18 |
| 7π/8 | 3π/8 | 1.007e-6 | **2.128e-6** | 1.6e-18 |
| π | π/2 | 1.019e-6 | **2.449e-6** | 1.7e-18 |

- **Chords (a114_chord_j.json).** Width s_ψ = π/8. The ψ-curvature majorant is the exact Fourier majorant localized to each interval. The block split is P = span{w < 5e-5} of the corner average, at m = 0.95 · min corner λ_min. Both endpoint LMIs A_c − mP − ΛQ ≥ 0 were re-verified by full eigvalsh.

| interval (ψ) | rank P | M_PP / M_PQ / M_QQ / M_full (Lanczos) | Schur surplus | bilinear Weyl | s_ψ threshold | LMI min eig (a, b) |
|---|---|---|---|---|---|---|
| I₁ [π/2, 5π/8] | 1802 | 2.05e-5 / 5.26e-5 / 2.44e-4 / 2.51e-4 | **+1.416e-7** | −4.27e-6 | 0.450 | 2.1e-8, 4.5e-8 |
| I₂ [5π/8, 3π/4] | 1810 | 2.51e-5 / 5.23e-5 / 2.39e-4 / 2.48e-4 | **+6.380e-7** | −3.63e-6 | 0.572 | 5.3e-8, 4.3e-8 |
| I₃ [3π/4, 7π/8] | 1820 | 2.55e-5 / 4.66e-5 / 2.42e-4 / 2.48e-4 | **+1.066e-6** | −3.20e-6 | 0.661 | 7.6e-8, 4.5e-8 |
| I₄ [7π/8, π] | 1825 | 2.41e-5 / 5.09e-5 / 2.44e-4 / 2.51e-4 | **+1.535e-6** | −2.81e-6 | 0.738 | 5.8e-8, 4.4e-8 |

- **No bisection needed.** All four intervals are positive. The tightest is I₁: the width threshold there is 0.450 against a width of 0.393, a 1.15× margin, and it is bound by the weak ψ = π/2 corner (A110 n01, 5.9e-7). Re-climbing n01 would widen that margin.
- **Where A112's dips went.** The −1.3e-7 dip at ±π/8 and the −4.7e-7 dip at ±π/4 came from the single transported witness. They are gone, because each node gets its own witness.
- **Exactness of the Fourier input (proved).** G̃ has period π and trig degree ≤ 16 in d (G′ has degree 4; U′(d) has degree ≤ 6 on spin ≤ 1 features, applied on both sides). So the 32-sample DFT is exact up to rounding. The alias tail is 1.0e-17 at k01 and 1.03e-17 at k11.
- **Honest caveat.** The block operator norms entering M_B are Lanczos estimates (eigsh/svds, tol 1e-10). The Frobenius upper bound, which needs no convergence assumption, is too loose to close: the surplus with Frobenius-only majorants is −6.8e-6 to −5.8e-6. The chord certificates are therefore rigorous* (float64) **modulo Lanczos norm convergence**.
- **Conclusion (rigorous* float64 modulo Lanczos).** By the 1D Schur-decoupled chord lemma, G̃(3π/4, π/64, ψ) + L̃(ψ) > 0 on ψ ∈ [π/2, π], with L̃ piecewise linear in ψ and in V⊥.
  - Theorem R (with L̃ ↦ M₋L̃M₋ᵀ) extends this to [0, π/2].
  - Period π extends it to [π, 2π).
  - Undoing the gauge, L(ψ) = U′(ψ − π/2)ᵀ L̃(ψ) U′(ψ − π/2) ∈ V⊥, so **G′(3π/4, π/64, ψ) + L(ψ) > 0 for all ψ ∈ [0, 2π)**. This is the first off-edge point whose entire ψ-fibre is closed, using 5 witnesses.

### 3. How the ψ-curvature majorant varies with t₀ (a114_f11.json, a114_maj.json; rigorous* float64 modulo Lanczos) [U(1)-false]
- **Fourier coefficients at k11.** I computed the exact Fourier coefficients at k11 = (3π/4 + π/64, π/64): alias tail 1.03e-17, off-grid reconstruction 2.8e-15 relative. The harmonics decay fast: ‖A_k, B_k‖_F = 3.4e-4, 3.2e-6, 2.4e-8, 3.4e-10 for k = 1–4.
- **Comparison in B₁'s basis.** In B₁'s own P/Q basis (rebuilt, rank 1779, identical to A113) and on ψ ∈ [π/2, π/2 + π/16], the two t₀ values compare as follows (PP / PQ / QQ / full):
  - t₀ = 3π/4: 1.682e-5 / 4.790e-5 / 2.182e-4 / 2.258e-4. This reproduces A113 exactly.
  - t₀ = 3π/4 + π/64: 1.853e-5 / 4.958e-5 / 2.312e-4 / 2.388e-4.
  - Ratios: ×1.10 / ×1.035 / ×1.06 / ×1.057. The whole-circle CS majorants change by ×1.04–1.07.
- **Reading.** The ψ-curvature is flat in t₀ to about 10% over one π/64 step. A rigorous t₀-uniform ψ-majorant on B₁ can take max(F01, F11) × (1 + O(s)), and B₁'s ψ-term (≈ 5.3e-7 of E_full) grows by at most ~6%. B₁'s surplus stays positive (+1.49e-7 − ~3e-8).

| Item | Status | Tag |
|---|---|---|
| Theorem R: G′(t₀,t₁,π−ψ) = M₋G′(t₀,t₁,ψ)M₋ᵀ for all (t₀,t₁,ψ); M₋ real orthogonal involution, [M₋,K] = [M₋,P_V] = 0; transported Ũ₋ = U₋ | proved + rigorous* (float64) full-matrix (defects ≤ 9.7e-15) | U(1)-false |
| Fundamental ψ-domain [π/2, π] for every (t₀, t₁) | proved (Theorem R + A112/A113 period π) | U(1)-false |
| Witnesses at ψ = 5π/8, 3π/4, 7π/8, π on (3π/4, π/64): λ_min 1.206e-6, 1.660e-6, 2.128e-6, 2.449e-6 | rigorous* (float64) | U(1)-false |
| Four π/8 ψ-chords on [π/2, π]: Schur +1.42e-7, +6.38e-7, +1.07e-6, +1.54e-6 (Weyl all < −2.8e-6); LMIs verified | rigorous* (float64), Lanczos norms | U(1)-false |
| G′(3π/4, π/64, ψ) + L(ψ) > 0 for all ψ ∈ [0, 2π) | rigorous* (float64) modulo Lanczos norm convergence | U(1)-false |
| Frobenius-only majorants fail to close the chords (−6.8e-6) | rigorous* (negative result) | U(1)-false |
| ψ-majorant t₀-variation over π/64: ×1.035–1.10 per block | rigorous* (float64; Lanczos) | U(1)-false |

**Peak RSS / memory.**
- Peak RSS per run: sym 619 MiB; gt 389 MiB; node 656 MiB each (box-wide peak 656 MiB); chord 443–444 MiB; f11 393 MiB; maj 436 MiB.
- MemAvailable stayed at 10.8–12.0 GiB. All runs were strictly serial on my computer.

**Recommendation for Addendum 115.**
1. Remove the Lanczos caveat: certify the dominant block norms (M_QQ, M_PQ, whose top-k ≤ 4 harmonics carry more than 99% of the weight) with a power-iteration upper bound, e.g. ‖X‖ ≤ (tr X^{2p})^{1/2p} for p = 4–8 via chunked matmuls, or a Gershgorin/Schur-test bound in the E-basis.
2. Use Theorem R in 3D. Extend B₁'s ψ-range to the whole of [π/2, π] at t₁ ∈ [0, π/64] × t₀ ∈ [3π/4, 3π/4 + π/64]. That takes 3 more ψ-layers (π/8 each, threshold ≥ 0.45 on the fibre) and needs witnesses at (3π/4 + π/64, π/64, ψ = 5π/8 … π) warm-started from this addendum's chain. With max(F01, F11) as the t₀-uniform ψ-majorant, this is the first full 3D slab.
3. Re-climb the weak ψ = π/2 corner (n01, 5.9e-7, well below its neighbours' 1.2e-6) to widen I₁'s 1.15× margin.
4. The t₁-direction (∂₁² PQ ≈ 7.5e-4) is still the binding budget. Make it rigorous with a third-difference or interval bound before growing t₁ beyond π/64.


---

## Addendum 115 (2026-12-13, 01:30 PT): Cholesky-certified psi-curvature norms; FIRST FULL 3D SLAB [3pi/4, 3pi/4 + pi/64] x [0, pi/64] x [0, 2pi) closed by 5 stacked trilinear Schur cells  [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a115_cell.py (MODE chord | cell), a115_gt.py; witness climbs with a110_node.py (unchanged). JSON: a115_chord_{2,4,6,8}.json, a115_cell_{01,12,24,46,68}.json, a115_node_10s.json, a115_node_11_{2,4,6,8}.json, a115_gt{,21,02}.json. Scratch (not committed): /tmp/ym35/a115/. All jobs strictly serial under run18.sh (1 GiB cap, 1 thread, nice 19); peak RSS 656 MiB (climbs), <= 503 MiB (cells/chords); box MemAvailable 7.6-12.0 GiB throughout. psi = pi/2 + j pi/16 below.

### 1. Cholesky SPD norm certificates (removes the A113/A114 Lanczos caveat)  [U(1)-false]
- **Lemma (proved).** For symmetric M: ||M||_2 <= mu iff mu I - M >= 0 and mu I + M >= 0; a successful Cholesky factorisation of each certifies it. For rectangular B (p x q): ||B||_2 <= mu iff mu^2 I - B^T B >= 0 on the smaller side (Gram matrix <= 965 x 965 here). Float64 Cholesky backward error is O(dim eps ||M||) ~ 6e-13 relative, far below the 1e-3 margin -> **rigorous* (float64)**. Lanczos (eigsh/svds) is used only to guess mu = (1 + 1e-3) mu_est; on a failed factorisation mu is raised x1.01; Frobenius (an exact upper bound) is the fallback, never needed. Each block norm used = min(Frobenius, certified mu).
- psi-majorant (proved, as A113): on [dc - h, dc + h], M_B <= sum_k (2k)^2 min(hypot(a'_k, b'_k), a'_k + b'_k sin(min(2kh, pi/2))) with the dc-rotated exact Fourier coefficients (A'_k, B'_k) of Gt. Only the local-rotated form is used, so only the 16 rotated coefficient matrices per block need certifying.
- Statistics: 80-81 Cholesky certificates per chord, 160-162 per cell; 0-4 x1.01 raises; **0 Frobenius fallbacks**; certified mu / Lanczos estimate <= 1.0212.
- **Re-certified A114 psi-chords at (3pi/4, pi/64)** (rigorous* (float64) corners, LMI re-verified by full eigvalsh; psi-curvature now rigorous* with NO Lanczos caveat):

| chord | corner lmin | rank P | M_PP / M_PQ / M_QQ (cert) | Schur surplus | A114 (Lanczos) | LMI min eig |
|---|---|---|---|---|---|---|
| [pi/2, 5pi/8] | 5.886e-7, 1.206e-6 | 1802 | 2.048e-5 / 5.263e-5 / 2.491e-4 | **+1.412e-7** | +1.416e-7 | 2.11e-8 |
| [5pi/8, 3pi/4] | 1.206e-6, 1.660e-6 | 1810 | 2.514e-5 / 5.231e-5 / 2.396e-4 | **+6.374e-7** | +6.380e-7 | 4.35e-8 |
| [3pi/4, 7pi/8] | 1.660e-6, 2.128e-6 | 1820 | 2.553e-5 / 4.661e-5 / 2.421e-4 | **+1.066e-6** | +1.066e-6 | 4.48e-8 |
| [7pi/8, pi] | 2.128e-6, 2.449e-6 | 1825 | 2.410e-5 / 5.095e-5 / 2.504e-4 | **+1.535e-6** | +1.535e-6 | 4.39e-8 |

  With Theorem R (psi -> pi - psi, proved A114) and period pi (proved A112/A113) the **whole psi-circle at (3pi/4, pi/64) is closed without Lanczos** (rigorous* (float64)).

### 2. New corners (rigorous* (float64), full-eigvalsh recheck)  [U(1)-false]
- Strengthened t1 = 0 corner (3pi/4 + pi/64, 0) (psi-independent by Thm J): lmin **4.584e-7 -> 7.999e-7** (300 s warm ascent from A110 n10). This corner bounds m in every cell of the slab.
- (3pi/4 + pi/64, pi/64) at psi = 5pi/8, 3pi/4, 7pi/8, pi (Gt from a113/k11; the pi/16 rebuild matches A113 Gt11 exactly, max-abs 0.0): lmin **9.620e-7, 1.381e-6, 1.785e-6, 2.063e-6** (170 s each, chained warm start; the A114 (3pi/4, pi/64) witnesses were also candidates).
- Gt at (3pi/4 + pi/32, pi/64) (a113/k21) and (3pi/4, pi/32) (a112/k02) for psi = 5pi/8..pi, used only for the numeric t0/t1 stand-ins.

### 3. Five stacked 3D trilinear Schur cells  [U(1)-false]
Cell = [3pi/4, 3pi/4 + pi/64] x [0, pi/64] x [psi_a, psi_b]; 6 distinct corners (weights 2,2,1,1,1,1); common P = span{w < 5e-5} of the weighted average; m = 0.95 min lmin; Lambda = exact Schur complement per corner; LMI A_c - m P - Lambda Q >= 0 re-verified at all 6 corners by full eigvalsh. psi-curvature = max of the Cholesky-certified majorants on the two t1 = pi/64 edges (F01 at t0 = 3pi/4, F11 at t0 = 3pi/4 + pi/64; zero on t1 = 0 by Thm J); t0/t1 curvature = second-difference stand-ins with step pi/64 at both psi endpoints (max taken).

| cell (psi) | rank P | m | Lambda | E_PP / E_PQ / E_QQ | **surplus** | min LMI eig |
|---|---|---|---|---|---|---|
| [pi/2, 9pi/16] (B1 re-certified) | 1779 | 5.185e-7 | 4.591e-5 | 2.88e-7 / 5.56e-7 / 2.87e-6 | **+2.230e-7** (A113: +1.49e-7) | 2.6e-10 |
| [9pi/16, 5pi/8] | 1781 | 6.481e-7 | 4.747e-5 | 2.88e-7 / 5.60e-7 / 2.87e-6 | **+3.527e-7** | 1.04e-8 |
| [5pi/8, 3pi/4] | 1785 | 7.599e-7 | 4.742e-5 | 6.86e-7 / 1.36e-6 / 6.71e-6 | **+2.73e-8** | 2.78e-8 |
| [3pi/4, 7pi/8] | 1790 | 7.599e-7 | 4.709e-5 | 6.94e-7 / 1.28e-6 / 6.83e-6 | **+2.49e-8** | 1.31e-8 |
| [7pi/8, pi] | 1793 | 7.599e-7 | 4.628e-5 | 6.79e-7 / 1.38e-6 / 7.05e-6 | **+3.07e-8** | 2.2e-10 |

- All five cells positive, so **[3pi/4, 3pi/4 + pi/64] x [0, pi/64] x [pi/2, pi] is closed**. With Theorem R (pi - psi) and period pi (psi + pi), both proved, this gives the **FIRST FULL 3D SLAB [3pi/4, 3pi/4 + pi/64] x [0, pi/64] x [0, 2pi)**.
- Status (honest): corners and LMIs are **rigorous* (float64)**. The psi-curvature on the t1 = pi/64 edges is **rigorous* (float64)** (Cholesky). The interpolation of the psi-curvature into interior t1 and the t0/t1 curvature (E ~ 2.3e-7 PP of the PP budget in the pi/8 cells) are **numeric**. The full-width pi/8 cells are tight (surplus 3-4% of m) and bound by the t1 = 0 corner (3pi/4 + pi/64, 0) (m = 0.95 x 7.999e-7). Layer 1 was split at 9pi/16 using the existing corners, with no new climbs. Two LMI minima (2.6e-10, 2.2e-10) are positive but small; they still sit far above the float64 eigvalsh error (~6e-13 ||A||).
- Numeric stand-ins (PP/PQ/QQ, cell [5pi/8, 3pi/4]): d00 <= 3.27e-4 / 3.05e-4 / 1.28e-3; d11 <= 3.53e-4 / 8.17e-4 / 4.77e-3 (d11 at t0 + pi/64 available only at psi = pi/2). **d11 QQ dominates E_QQ**.

### 4. Recommendation for Addendum 116
1. **Make the binding t1 curvature rigorous.** G'(t0, t1, psi) is a trigonometric polynomial in t1 too (the same build25 structure as psi). Build an exact t1-Fourier (or Chebyshev with a certified tail) expansion on [0, pi/64] at the two t0 edges and certify d_t1^2 blocks by the A115 Cholesky lemma. Do the same for t0 (period 2pi structure, Thm J edge). This removes the last numeric inputs of the slab.
2. Raise headroom in the pi/8 cells by climbing (3pi/4 + pi/64, 0) further (it went 4.58e-7 -> 8.0e-7 in 300 s; ~1.2e-6 like E0 would give ~1.6x surplus). Alternatively, split at odd j (3 + 3 new climbs).
3. Then march the slab in t0 ([3pi/4 + pi/64, 3pi/4 + pi/32], reusing the t0 = 3pi/4 + pi/64 face: 5 new t1 = pi/64 corners + 1 t1 = 0 corner).


## Addendum 116 (2026-12-13 PT) -- strengthened (3pi/4+pi/64, 0) witness widens the 3D-slab layers 3-5 margins ~2.6x; t0/t1 curvature at ALL FOUR corners of C1 (psi = pi/2) with Cholesky-certified block norms; sup over C1 still NUMERIC (G' is not a finite trig polynomial in the twist) [U(1)-false throughout]

**0. Structural finding (proved by inspection of the code path, U(1)-false).** The A102-A107 "25-block / 120-block" decomposition is a block-key decomposition (KM.BLK keys b) of the kernel-mode operator Z, whose Hessians were 7-pt FD stencils at single points (compressed R1^3 basis); it contains NO exact (t0, t1)-Fourier coefficients of G'. The twist enters build25/texb22 through Kern(..., cut = 1e-7) (kernel eigen-cut + tau), so G'(t0, t1, pi/2) is not a finite trig polynomial in (t0, t1) (unlike psi: degree 4 in G', 12 in G~). A sup bound over a cell therefore needs an a-priori higher-derivative bound; the A102 all-145 third-derivative operator norms (e.g. ||d1^3|| <= 2.67e-2 at E0) used as full-norm Lipschitz constants give a curvature variation ~8e-4 over half a cell, >2x the PP block itself, so they cannot close C1. The requested "zero numeric input" C1 is NOT achieved in A116; what is rigorous* is listed below.

**1. Witness n10t at (3pi/4 + pi/64, 0) (a110_node.py, 300 s, warm A115 n10s 7.999e-7): lambda_min = 8.4913e-07 (full eigvalsh, rigorous* (float64)); ||P_V L||_F = 1.7e-18; ||L||_op = 8.416e-03; 19 accepted steps.** Smaller gain than hoped (+6.2%), but it lifts m on every layer where this corner was the binding minimum.

**2. The five stacked 3D slab cells re-evaluated with n10t (a115_cell.py unchanged, N10 = n10t; a116_cell_*.json; corner LMIs re-verified by full eigvalsh, rigorous* (float64); psi-curvature Cholesky-certified majorants; t0/t1 curvature NUMERIC stand-ins as A115).**

| layer psi | rank P | m | Lambda | Schur surplus A116 | A115 | headroom m/(m-surplus) | min LMI eig | Frobenius fallbacks |
|---|---|---|---|---|---|---|---|---|
| [1.5708, 1.7671] | 1779 | 5.1847e-07 | 4.5931e-05 | **+2.2305e-07** | +2.2305e-07 | 1.755 | 2.58e-10 | 0 |
| [1.7671, 1.9635] | 1781 | 6.4808e-07 | 4.7472e-05 | **+3.5270e-07** | +3.5270e-07 | 2.194 | 1.05e-08 | 0 |
| [1.9635, 2.3562] | 1785 | 8.0667e-07 | 4.7409e-05 | **+7.3990e-08** | +2.7293e-08 | 1.101 | 1.92e-08 | 0 |
| [2.3562, 2.7489] | 1790 | 8.0667e-07 | 4.7084e-05 | **+7.1589e-08** | +2.4879e-08 | 1.097 | 7.10e-09 | 0 |
| [2.7489, 3.1416] | 1793 | 8.0667e-07 | 4.5214e-05 | **+7.6020e-08** | +3.0734e-08 | 1.104 | 2.07e-10 | 0 |

Layers 1-2 are unchanged (their binding corner is (3pi/4 + pi/64, pi/64; psi), not n10t). Layers 3-5 (binding corner was n10s) gain x2.5-2.9 in surplus; their margin moves from ~3-4% to ~10% of m. The whole slab [3pi/4, +pi/64] x [0, pi/64] x [0, 2pi) stays closed (t0/t1 curvature numeric).

**3. C1 = [3pi/4, 3pi/4 + pi/64] x [0, pi/64] at psi = pi/2 with t0/t1 curvature sampled at all four corners (a116_c1.py; 4 new builds G(3pi/4 - pi/64, 0), G(3pi/4 - pi/64, pi/64), G(3pi/4, -pi/64), G(3pi/4 + pi/64, -pi/64); centred second differences step pi/64; every PP/PQ/QQ norm Cholesky-certified (A115 lemma), rigorous* (float64) for the FD matrices).** corner lmin 00 1.2441e-06, 10 8.4913e-07, 01 5.8856e-07, 11 5.4576e-07; common P rank 1779.

| sample | d0^2 PP | PQ | QQ | d1^2 PP | PQ | QQ |
|---|---|---|---|---|---|---|
| corner 00 | 2.762e-04 | 2.529e-04 | 1.122e-03 | 3.646e-04 | 8.430e-04 | 4.929e-03 |
| corner 10 | 3.036e-04 | 2.823e-04 | 1.253e-03 | 3.644e-04 | 8.251e-04 | 4.930e-03 |
| corner 01 | 2.936e-04 | 2.726e-04 | 1.169e-03 | 3.345e-04 | 7.463e-04 | 4.514e-03 |
| corner 11 | 3.236e-04 | 3.058e-04 | 1.301e-03 | 3.311e-04 | 7.260e-04 | 4.492e-03 |

Adjacent-corner differences (certified): d00|00-10: PP 2.87e-05; d00|01-11: PP 3.13e-05; d00|00-01: PP 1.98e-05; d00|10-11: PP 2.25e-05; d11|00-10: PP 1.48e-05; d11|01-11: PP 1.67e-05; d11|00-01: PP 4.70e-05; d11|10-11: PP 4.98e-05.

- corner max, f = 0.9: m = 4.9118e-07, Lambda = 4.7437e-05, E = PP 2.073e-07 / PQ 3.460e-07 / QQ 1.877e-06, **surplus +2.8122e-07** (headroom 2.339).
- corner max, f = 0.95: m = 5.1847e-07, Lambda = 4.6144e-05, E = PP 2.073e-07 / PQ 3.460e-07 / QQ 1.877e-06, **surplus +3.0842e-07** (headroom 2.468).
- corner max + 1/2 adjacent diff, f = 0.9: m = 4.9118e-07, Lambda = 4.7437e-05, E = PP 2.195e-07 / PQ 3.718e-07 / QQ 2.003e-06, **surplus +2.6858e-07** (headroom 2.207).
- corner max + 1/2 adjacent diff, f = 0.95: m = 5.1847e-07, Lambda = 4.6144e-05, E = PP 2.195e-07 / PQ 3.718e-07 / QQ 2.003e-06, **surplus +2.9578e-07** (headroom 2.328).
- LMI A_c - m P - Lambda Q >= 0 re-verified by full eigvalsh at all 4 corners: min eig 4.97e-07, 3.22e-07, 6.70e-08, 2.57e-10 (rigorous* (float64)).

Status: corner LMIs and every curvature block norm are rigorous* (float64); the passage from 4 corner FD samples to sup over C1 (and the O(s^2) FD truncation) is NUMERIC. C1 is closed with all-four-corner certified curvature samples, not yet with zero numeric inputs.

**4. psi-variation of transported t0/t1 curvature on [pi/2, pi] (a116_psivar.py; NUMERIC FD, block norms Cholesky-certified in each psi's 4-corner P/Q basis).**

| psi | rank | d1^2 PP | PQ | QQ | d0^2 PP | PQ | QQ |
|---|---|---|---|---|---|---|---|
| 1.5708 | 1781 | 3.352e-04 | 7.443e-04 | 4.514e-03 | 3.268e-04 | 3.078e-04 | 1.301e-03 |
| 1.9635 | 1783 | 3.396e-04 | 7.571e-04 | 4.572e-03 | 3.272e-04 | 3.051e-04 | 1.280e-03 |
| 2.3562 | 1786 | 3.541e-04 | 8.147e-04 | 4.777e-03 | 3.179e-04 | 2.920e-04 | 1.246e-03 |
| 2.7489 | 1789 | 3.780e-04 | 8.749e-04 | 5.066e-03 | 3.065e-04 | 2.770e-04 | 1.215e-03 |
| 3.1416 | 1790 | 3.889e-04 | 9.053e-04 | 5.203e-03 | 2.994e-04 | 2.685e-04 | 1.201e-03 |

max/min over psi relative to psi = pi/2: d11 x1.16; d11 x1.22; d11 x1.15; d00 x1.00; d00 x1.00; d00 x1.00.

**5. Recommendation for A117.** (i) A rigorous sup over C1 needs an a-priori P/Q-block bound on d^3/d^4 G' in the twist: derive it from the kernel side (Kato/Davis-Kahan perturbation of the eigen-cut projector with the explicit spectral gap at cut = 1e-7, or replace the hard cut by a smooth spectral filter so that G' becomes analytic with explicit Cauchy bounds on a complex tube - the A77 complex-strip machinery). (ii) Until then, halve the cell (s = pi/128) using the existing FD corner samples to cut the curvature term 4x. (iii) Climb n10t further / climb the binding layer-1-2 corners (3pi/4 + pi/64, pi/64; psi) to widen layers 1-2.



## Addendum 117 (2026-12-13 PT) -- 3D slab layers 1-5 re-closed with TRUE psi-matched d1^2 at BOTH t0 edges (all five still close); the hard kernel eigen-cut cut = 1e-7 has NO spectral gap and the kept rank CHANGES inside C1, so G'(t0, t1) is only piecewise-analytic in the twist: the Kato/Cauchy route needs a smooth spectral filter first [U(1)-false throughout]

**1. New psi-cache k12 = (3pi/4 + pi/64, pi/32)** (texb22 + build25, 163 kept modes; scratch only). Transported G~12(psi) assembled at psi = pi/2 + j pi/16, j = 0, 1, 2, 4, 6, 8 (a117_gt.py); j = 0 agrees with A111's G_12.bin to 8.7e-19 (max |G| 1.69e-4).

**2. Slab layers re-checked with psi-matched d1^2 at t0 = 3pi/4 AND t0 = 3pi/4 + pi/64** (a117_cell.py = a115_cell.py with d11|t0=s,psi_j = (G'(3pi/4+pi/64, 0) + G~(3pi/4+pi/64, pi/32; psi_j) - 2 G~(3pi/4+pi/64, pi/64; psi_j)) / s^2 at both psi endpoints of each layer; E uses the max over both t0 edges and both psi endpoints; every stand-in block norm now Cholesky-certified (A115 lemma, 0 Frobenius fallbacks); corners and LMIs rigorous* (float64) as before; t0/t1 curvature still NUMERIC (FD stand-ins)).

| layer psi | rank | m | Lambda | surplus A117 (psi-matched, both edges) | same script, A116 d11 model | s_psi/2 what-if | s_1/2 what-if | min LMI eig |
|---|---|---|---|---|---|---|---|---|
| [pi/2, 9pi/16] | 1779 | 5.1847e-07 | 4.5931e-05 | **+2.2285e-07** | +2.2285e-07 | +2.94e-07 | +3.03e-07 | 2.58e-10 |
| [9pi/16, 5pi/8] | 1781 | 6.4808e-07 | 4.7472e-05 | **+3.5231e-07** | +3.5249e-07 | +4.23e-07 | +4.33e-07 | 1.05e-08 |
| [5pi/8, 3pi/4] | 1785 | 8.0667e-07 | 4.7409e-05 | **+7.2447e-08** | +7.3760e-08 | +4.72e-07 | +1.66e-07 | 1.92e-08 |
| [3pi/4, 7pi/8] | 1790 | 8.0667e-07 | 4.7084e-05 | **+7.0334e-08** | +7.1354e-08 | +4.66e-07 | +1.69e-07 | 7.10e-09 |
| [7pi/8, pi] | 1793 | 8.0667e-07 | 4.5214e-05 | **+7.5072e-08** | +7.5776e-08 | +4.66e-07 | +1.79e-07 | 2.07e-10 |

- **Honest verdict: all five layers STILL CLOSE** with psi-matched d1^2 on both t0 edges; layers 3-5 lose only 1.0-1.8% of their surplus (margin ~9% of m). No layer turns negative, so no split is needed. The what-if columns keep m and Lambda fixed; realizing them needs new corner climbs (odd j, or t1 = pi/128).
- psi-matched d1^2 at t0 = 3pi/4 + pi/64 (PP / PQ / QQ): j=0 3.310e-4 / 7.262e-4 / 4.492e-3; j=2 3.39e-4 / 7.45e-4 / 4.59e-3; j=4 3.58e-4 / 8.12e-4 / 4.83e-3; j=6 3.81e-4 / 8.69e-4 / 5.10e-3; j=8 **3.917e-4 / 8.906e-4 / 5.224e-3**. These are within -2.5%..+1.1% of the t0 = 3pi/4 values at the same psi. The A116 model (t0 + pi/64 only at psi = pi/2) underestimated d11 QQ at psi = pi by 14%, but the binding max was already the t0 = 3pi/4 row at matched psi (QQ 5.203e-3 vs 5.224e-3), so the surplus barely moves.
- In layers 3-5 the psi-curvature term dominates E. Halving s_psi gives about 6x the surplus; halving s_1 gives about 2.3x.

**3. Exact spectrum around the hard cut (a117_gap.py; famsdp/kern.Kern keeps a mode iff |s| >= cut s0 with s = lam^7, lam = eigenvalue of the ex-model T-block; re-run at cut 1e-10 to see both sides; texb22 per point; NUMERIC float64 eigh).** Code path: build25.py line 29, Kern(..., cut=1e-7) -> kern.py line 32, keep = |s| >= cut * s0; tau = (cut + 1e-8) NORM2 is a constant diagonal shift (not twist-dependent).

| point (t0, t1) | kept rank | lam_+ = min kept ratio | lam_- = max dropped ratio | log10(lam_+/lam_-) | # ratios in [1e-8, 1e-6) |
|---|---|---|---|---|---|
| (3pi/4, 0) | 163 | 1.0411e-07 | 9.9760e-08 (pair, keys (+-2,0)) | 0.0186 | 185 |
| (3pi/4+pi/64, 0) | **165** | 1.0451e-07 | 8.7829e-08 | 0.0755 | 187 |
| (3pi/4, pi/64) | 163 | 1.0046e-07 | 9.8075e-08 | 0.0104 | 181 |
| (3pi/4+pi/64, pi/64) | **161** | 1.0369e-07 | 9.8429e-08 | 0.0226 | 185 |
| (3pi/4-pi/32, 0) | 161 | 1.0226e-07 | 8.2579e-08 | 0.0928 | 166 |

- **Question A: no.** The kept rank is NOT constant on C1 (163, 165, 163, 161 at the four corners; m_modes in the build25 jsons agree). Along t1 = 0 the pair (+-2,0) moves from 9.976e-8 (dropped) at 3pi/4 to 1.155e-7 (kept) at 3pi/4 + pi/64, so it crosses the cut inside C1. Between (3pi/4+pi/64, 0) and (3pi/4+pi/64, pi/64) four modes leave.
- **Question B: no usable gap.** The kernel spectrum is quasi-continuous through the cut: about 180-190 ratios per two decades around 1e-7, i.e. a mean log10 spacing of ~0.01. The relative gap around 1e-7 is only 1.024-1.19x at the corners and closes along the edges. Kato-Riesz analyticity of the hard-cut G' therefore FAILS on any polydisk containing C1. G'(t0, t1) is piecewise analytic with jump discontinuities on the crossing curves, and its true second derivative contains delta terms there, so neither a finite-sample FD envelope nor a Cauchy bound is valid across a crossing without an extra jump term. This is the precise mechanism behind A116's "G' is not a trig polynomial in the twist."
- **Size of the jumps (NUMERIC).** Adding or dropping mode k changes the pre-P_V G by exactly -x_k x_k^* (mode_tensor columns are sqrt(|s|/s0)-weighted), and P_V and the K-real change of basis are contractions/isometries, so ||jump of G'|| <= ||x_k||^2. At psi = pi/2, for all modes with ratio in [5e-8, 2e-7] at the 5 points, ||x_k||^2 <= 2.06e-8, and ||x_k||^2 / ratio ~ 0.03-0.2. The (+-2,0) pair crossing inside C1 has ||x||^2 = 1.39e-8 each, so its jump is at most 2.8e-8 (~5% of m = 5.18e-7, ~9% of the C1 surplus +2.96e-7). A crossing therefore cannot flip C1 by itself, but every cell must account for it.

**4. Even-Symmetrized Cauchy Curvature Lemma (proved).** Let F be holomorphic on a neighbourhood of the closed disk |z - z*| <= R with values in symmetric matrices, let B be a fixed block compression (X -> P X P, P X Q or Q X Q with fixed P, Q), and let H(u) = F(z* + u) - F(z*) - u F'(z*). (i) For |u| <= delta < R: (F'')_B(z* + u) = (2/2 pi i) oint_{|zeta|=R} H_B(zeta) / (zeta - u)^3 d zeta, because the affine part integrates to 0 against (zeta - u)^-3. Hence ||(F'')_B(z* + u)|| <= 2R sup_{|zeta|=R} ||H_B(zeta)|| / (R - delta)^3. (ii) At the centre, H''(0) = (1/2 pi i) oint (H(zeta) + H(-zeta)) / zeta^3 d zeta, so ||(F'')_B(z*)|| <= sup_{|zeta|=R} ||(F(z* + zeta) + F(z* - zeta) - 2F(z*))_B|| / R^2. On the real axis this integrand is exactly the second difference FD2(R). The Cauchy bound at the centre is therefore FD2(R) maximized over the complex circle, and its tightness is the ratio of the complex-circle maximum to the real value. (iii) Taylor version: ||a_n||_B <= M_R / R^n gives sup_{|u|<=delta} ||F''_B|| <= sum n(n-1) M_R delta^(n-2) / R^n = 2 M_R / (R^2 (1 - delta/R)^3), the same bound as (i). The lemma needs F holomorphic on the whole disk. By section 3 the hard-cut G' is not, so the lemma applies only after the cut is replaced by a smooth (entire) spectral filter, or to the smooth part of a piecewise decomposition with the jumps of section 3 added separately.

**5. Real-axis tightness of the Cauchy route on C1 (a117_cauchy.py; centre c = (3pi/4, 0); new builds G'(3pi/4 - pi/32, 0), G'(3pi/4, -pi/32); C1 common P/Q basis rank as A116; block norms Cholesky-certified for the FD matrices; NUMERIC as a statement about the sup).**

| direction | FD2(pi/64) PP / PQ / QQ | FD2(pi/32) PP / PQ / QQ | ratio 2s/s | Richardson PP / QQ | 4th-derivative scale PP / QQ |
|---|---|---|---|---|---|
| d0^2 | 2.762e-4 / 2.529e-4 / 1.122e-3 | 2.769e-4 / 2.537e-4 / 1.126e-3 | 1.002-1.004 | 2.760e-4 / 1.120e-3 | 1.26e-3 / 1.08e-2 |
| d1^2 | 3.646e-4 / 8.430e-4 / 4.929e-3 | 3.609e-4 / 8.347e-4 / 4.879e-3 | 0.990 | 3.659e-4 / 4.946e-3 | 6.35e-3 / 8.46e-2 |

- The curvature is extremely flat in r (+-1% between pi/64 and pi/32), even though a mode pair crosses the cut on the t0 segment. The jump there (<= 2.8e-8) is ~2% of s^2 ||d0^2||_PP, consistent with section 3. The FD truncation is negligible: s^2/12 times the 4th-derivative scale is <= 1.3e-6 relative to the PP block.
- C1 surplus (A116 m = 5.1847e-07, Lambda = 4.6144e-05) with E built from: FD2(pi/64) **+3.230e-07**; FD2(pi/32) +3.239e-07; Richardson +3.226e-07; Cauchy real-axis proxy (R/(R-delta))^3 FD2(R) with R = pi/32, delta = pi/128 (centre of C1) **+4.85e-08** (barely); R = pi/32, delta = pi/64 (corner centre) **-1.239e-06**; R = pi/64, delta = pi/128 **-1.250e-06**. The proxy uses real points only, so it is a lower estimate of the true Cauchy bound, and it needs a disk free of crossings, which section 3 rules out for the hard cut. A cell-centred Cauchy bound needs R >= ~4 delta, i.e. analyticity on a disk of radius >= pi/32 around each cell centre. The r = pi/16 probes were not run in A117 (time budget).

**6. Recommendation for Addendum 118 (concrete).**
1. **Replace the hard cut by a smooth filter.** Use s -> s * phi(|s|/(cut s0)) with an entire or Gevrey filter phi (e.g. phi(x) = (1 + erf(a log x))/2, or a polynomial-in-T smooth step), and keep the tau tail bound valid by a filter-weighted tail. Then G' is real-analytic in (t0, t1) with Kato-free Cauchy bounds: the filter is applied to T(theta), whose analytic continuation to |Im theta| <= R comes from the A77 complex-strip machinery. Cost: one rebuild of the 4 C1 corners plus a complex-shift build (theta + i R) to measure M_R directly (complex texb22). Section 5 shows R >= pi/32 suffices at the cell centre.
2. **Cheaper interim (rigorous* path without analyticity):** use a piecewise decomposition G' = G'_smooth + sum over crossing modes of +-x_k x_k^*. The jump norms ||x_k||^2 <= 2.1e-8 are computable at every crossing, and crossing curves can be located by a 1D ratio scan, since the kernel eigenvalues are smooth in theta. Add the jump norms to E_PP and E_QQ, and bound the smooth part's d^4 by FD (scale above) as a NUMERIC stopgap.
3. Keep marching the slab: with psi-matched d1^2 the layers 3-5 bottleneck is the psi-curvature term, so the next slab in t0 should use s_psi = pi/16 on [5pi/8, pi] (3 extra psi-corners per t1 = pi/64 face), which gives about 6x the surplus.


---

## Addendum 118 (2026-12-13, ~03:10 PT): the hard cut is removable. G'_poly = polynomial in T_b(t) is a holomorphic lower bound; corner LMIs carry over; first complex-twist probe [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a118_spec.py, a118_cx.py; summaries a118_spec_{00,10,01,11}.json, a118_cx.json. Scratch: /tmp/ym35/a118 (D'_ab, not committed). Strictly serial run18 jobs (1 GiB cap, 1 thread, nice 19). Peak RSS 540 MiB for spec, 546 MiB for cx (the first cx attempt with 3 blocks hit the cap and exited cleanly; rerun on the Perron block only). MemAvailable stayed 10.6-11.9 GiB.

**1. What cut = 1e-7 actually does (proved from the code).** build25.py line 29 calls Kern([(t0,t1)]*7, cut=1e-7) and then mode_tensor(K, 1.0). kern.Kern (static ex model, kern.py l.28-33) diagonalises each Hermitian charge block T_b(t) = ex_block(key, t) (texb22: T_ex = Kh^1/2 sym(M_ex(t)) Kh^1/2), sets s = lam^7, and keeps mode k iff |s_k| >= cut s0. common.mode_tensor gives column sqrt(|s_k|/s0) Kh v_k weight -1, with the Perron column Kh v_0 weight +c. build25.Gk then subtracts the scalar tail tau/n I before P_V, with tau = (cut + 1e-8) NORM2 = 3.1431e-5 (NORM2 = 285.74). So
G'_hard(t) = P_V[c x0x0^* - sum_{k kept} |r_k| x_k x_k^* - (tau/n) I] in the K-real basis, where r_k = lam_k^7/s0 and x_k = Phi_psi(Kh v_k sqrt|r_k|).
- **Verdict: Case B in form, Case A in substance.** The cut is an eigen-cut on the matrices T_b(t), so a fixed index set S of modes is not well defined across C1: eigenvectors cross, the rank runs 163/165/163/161, and A117 found no gap. Freezing indices is therefore not holomorphic. But every mode term is a rank-one NSD term whose weight is a spectral function of T_b, so a spectral-calculus filter fixes the problem exactly. Because T_b turns out to be PSD (section 2), the filter can be the identity polynomial lam^7:
  **G'_poly(t) := P_V[c Phi Kh P0 Kh Phi^* - Phi Kh T_b(t)^7 (1 - P0) Kh Phi^* / s0(t) - (tau/n) I]** (block-diagonal over b; P0 is the Perron Riesz projector of T_00 and s0 = lam0^7).
  The twist enters M_ex only through phases exp(i t0 (2a-t)) exp(i t1 (2b-t)) with t <= 6 (mgap.pair). So every entry of T_b(t) := Kh^1/2 (M(t) + M(conj t)^*)/2 Kh^1/2 is a trigonometric polynomial, entire in (t0, t1), and T^7 is entire. Only P0 and 1/s0 need the Perron eigenvalue to stay isolated (Kato-Riesz). **G'_poly is holomorphic on any complex polydisk where lam0 stays isolated (proved).** There are no crossings and no hard indicator.
- **Validity (proved, given the per-point sign condition).** Pre-P_V, G'_true - G'_poly = (tau/n) I - 2 sum_{lam_k<0} |r_k| x_k x_k^*. If T_b(t) >= 0 this is (tau/n) I. So G'_poly <= G'_true holds under exactly the same P_V tail step as the existing hard-cut bound, and is no weaker than it. More generally the condition is that every negative mode has |r_k| < cut/2.

**2. Corners of C1 (psi = pi/2), exact all-mode spectra (rigorous* (float64) eigh/eigvalsh).**

| corner | kept (>= cut, non-Perron) | dropped (all > 0) | negative modes | lam_min(T) | lam1 (non-Perron, all blocks) | lam0 | lam_min(D') | lam_max(D') | N' = 2 sum_neg |
|---|---|---|---|---|---|---|---|---|---|
| (3pi/4, 0) | 162 | 38253 | **0** | n/r | n/r | 1.7753 | -8.010e-10 | +1.58e-10 | 0 |
| (3pi/4+pi/64, 0) | 164 | 38251 | **0** | n/r | n/r | (s0 json) | -7.738e-10 | +1.63e-10 | 0 |
| (3pi/4, pi/64) | 162 | 38253 | **0** | 2.508e-5 | 1.3147 | 1.7753 | -9.087e-10 | +1.63e-10 | 0 |
| (3pi/4+pi/64, pi/64) | 160 | 38255 | **0** | 2.496e-5 | 1.2830 | 1.7384 | **-1.269e-9** | +1.96e-10 | 0 |

(n/r: the lam_min recorder was added after the first two corners ran. The negative-mode count of 0 there is exact.) D' := G'_poly - G'_hard = P_V[-sum_{dropped} r_k x_k x_k^*] in the K-real basis (K-leak ~1e-23). Its small positive part shows that P_V is a linear projection on matrix space, not a congruence; the A117 'contraction' wording should be read in Frobenius norm. **||G'_poly - G'_hard|| <= 1.27e-9 at all four corners**, about 22x below A117's per-mode jump bound 2.8e-8, because all ~38,250 sub-cut modes enter with their true tiny weights instead of jumping. All 38,415 non-Perron eigenvalues are positive at every corner, so the validity condition of section 1 holds at the corners with the full tail margin tau/n = 1.145e-8.

**3. Corner LMIs and C1 surplus for G'_poly (rigorous* (float64) at the corners; curvature envelope numeric as in A116).** A_ab is affine in G' (A = G' + sym(L)), so A^poly_ab = A_ab + D'_ab. With delta := max_ab(-lam_min D'_ab) = 1.269e-9, the A116 corner LMIs A_ab - mP - Lambda Q >= 0 (verified margins 4.97e-7, 3.22e-7, 6.70e-8, 2.57e-10) give A^poly_ab - (m - delta)P - (Lambda - delta)Q >= 0 by Weyl (proved). The Schur surplus depends only on m and Lambda - m, so it drops by exactly delta: **C1 surplus for G'_poly = 2.958e-7 - 1.27e-9 = +2.945e-7** (A116 envelope model). The same A110/A116 witnesses apply with no re-climb. FD-curvature changes from D' are at most ~1e-9 (numeric). The nominal LMI at corner 11 (2.6e-10) alone would not survive delta; the (m - delta) shift is what makes it rigorous.

**4. First complex-twist probe (a118_cx.py; Perron block (0,0), 1468 x 1468; centre (3pi/4, 0); t0 -> t0 + i eta; numeric float64).**

| eta | ||T(t) - T(c)||_2 | rel. | top |eig| T(t) (Perron, next two) | ||T^7(t) - T^7(c)|| / s0 | ||T^7(t)|| / s0 | non-Hermiticity |
|---|---|---|---|---|---|---|
| pi/64 | 0.05914 | 3.33% | 1.77377, 0.81486, 0.53402 | 0.1528 | 1.00031 | 0.118 |
| pi/32 | 0.11853 | 6.68% | 1.77305, 0.81478, 0.53379 | 0.3051 | 1.00126 | 0.237 |

- ||dT/dt0|| is about 1.21 and the response is linear in eta. The in-block Perron gap is 1.774 - 0.815 = 0.96, so by Kato-Riesz (perturbation < gap/2) P0 and s0 stay holomorphic for |Im t0| <~ 0.39 (about 2 pi/16). **R = pi/16 is inside the analyticity polydisk for the Perron block (numeric).** The T^7 change is first order (0.153 to 0.305). H(zeta) removes that linear term, so the remaining sup ||H|| is O(R^2); it is not yet measured on G'.
- Interior sign condition (numeric): lam_min(T_b) >= 2.5e-5 at the corners, and keeping all negative modes below cut/2 only needs lam_min(T_b(t)) > -(cut s0/2)^{1/7} = -0.161. With ||dT|| ~ 1.21 and distance <= pi/64*sqrt2 = 0.069 from a corner, the drift is <= 0.084 < 0.161. This was checked only on the Perron block; the other 144 blocks are needed for a full statement.

**5. Cauchy route with G'_poly: what R closes C1 (projection: numeric/conjectural, nothing new proved here).** Polydisk centre (3pi/4 + pi/128, pi/128), delta = pi/128 per coordinate. Cauchy factor kappa = (R/(R-delta))^3, times A117 FD2(pi/64) (E_PP 1.930e-7, E_PQ 3.30e-7, E_QQ 1.823e-6):
- R = pi/32: kappa = 2.370, surplus +4.9e-8 (A117 proxy; barely). R = pi/16: kappa = 1.493, surplus **+2.25e-7**. R = pi/8: kappa = 1.214, surplus +2.80e-7 (but outside the measured analyticity margin).
- Closing needs kappa <~ 2.6, i.e. R >~ 3.6 delta = 0.088 (about 0.9 pi/32), if sup_{|zeta|=R} ||H||_B is about the real proxy (R^2/2)||FD2||. The 4th-order term is about 1.4 R^2 relative (A117 d4 scale), about 5% at R = pi/16.
- **Circle discretization (for A119).** G'_poly(t0 + R e^{i theta}) has entries that are trig polynomials of degree <= 6 x 7 = 42 per T-factor product, divided by the analytic s0. Sampling theta on N >= 2(42 + margin) points plus a Bernstein bound on the 2-torus gives a rigorous sup. Alternatively, apply the A115 Cholesky norm certificate at each node and bound between nodes via ||d_theta H|| <= R sup ||d H||.

**6. Recommendation for Addendum 119.**
1. Assemble the complex G'_poly(t) for **all 145 blocks** on the 2-torus |z0 - c0| = |z1 - c1| = pi/16 around the C1 centre. Use T(t) = Kh^1/2 (M(t) + M(conj t)^*)/2 Kh^1/2 (two texb22 passes per node, about 1 min each), T^7 by repeated products per block, P0 and s0 from the Perron block, then Phi, P_V and the K-real basis applied complex-linearly. Start with 8 + 8 axis nodes and Cholesky-certify sup ||H||_B; then the torus, with the Bernstein discretization bound above. Target: C1 closed with zero numeric curvature inputs (surplus about +2.2e-7 at R = pi/16).
2. Make the sign condition rigorous on C1: record lam_min over all blocks at the corners and bound ||dT_b|| per block (trig-poly coefficients times frequency <= 6), so that lam_min(T_b(t)) > -0.161 on C1. A cheap upgrade: prove T_ex >= 0 structurally (M_ex = compression of a product of positive pair kernels), which would remove the condition altogether.
3. Optionally drop the tail tau entirely when T_b >= 0: then G'_true = G'_poly + (tau/n)P_V(I) exactly, which gains about 1.1e-8 at every LMI.


## Addendum 119 (2026-12-13, ~03:25 PT): the twist is a charge-graded Fourier sum. Exact Perron-block Fourier norms; sign condition rigorous* on all of C1 for the Perron block; T_b >= 0 NOT structural; certified analyticity radius only ~pi/64 (the Cauchy route still needs a sharper isolation certificate) [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a119_norms.py, a119_perron.py, a119_sub.py; summaries a119_norms.json, a119_perron.json, a119_sub.json. Scratch: /tmp/ym35/a119. Strictly serial run18 jobs (1 GiB cap, 1 thread, nice 19). Peak RSS was 632 MiB (norms), 858 MiB (perron; a first attempt that stored all 41 M_k hit the cap and exited cleanly, and the rerun streams the +-k pairs), and 344 MiB (sub). MemAvailable stayed 11.9-12.0 GiB.

**1. Twist structure (proved from the code; reconstruction check rigorous* (float64)).** In mgap.pair the twist enters only the (3,0) plaquette, through e^{i t0 (2a-tt)} e^{i t1 (2b-tt)} on the term c_tt kron(Y_ab, Y_ab^T), with 0 <= a, b <= tt <= T = 6. So Ptw(t) = sum_k e^{i k.t} Ptw_k with k = (2a-tt, 2b-tt): |k_j| <= 6, k0 = k1 mod 2, and **85 frequencies**. The reconstruction error against the texb22 Ptw is 2.3e-16. The other three pair operators do not depend on t. Hence M_b(t) = R01 R12 R23 Rtw(t), and
T_b(t) = sum_k e^{i k.t} T_{b,k},  T_{b,k} = Kh^1/2 (M_{b,k} + M_{b,-k}^*)/2 Kh^1/2,  T_{b,-k} = T_{b,k}^*.
- Every entry of T_b is a trig polynomial of degree <= 6 in each of t0 and t1. T_b^7 has degree <= 42 in each. Answers to the A119 structural questions:
  - 1/s0(z) is a single global scalar factor on every non-Perron term, from the Perron block's eigenvalue.
  - The Riesz projector P0 enters only block b = (0,0) (the Perron block, size 1468).
  - G'_poly is therefore (P_V, K-real, linear) o [c Phi Kh P0 Kh Phi^* - sum_b Phi Kh T_b^7 (1 - delta_{b,00} P0) Kh Phi^* / s0] - tau/n P_V(I). (proved)

**2. Is T_b(t) >= 0 structural? Verdict: NO structural proof. The sign condition is certified instead (Perron block, all of C1).**
- Without the intermediate spin cut-offs, M_ex would be the compression P (f01 f12 f23 f_tw) P of a product of commuting multiplication operators. That is PSD when each f >= 0, and the twisted f stays a translate of f.
- texb22/mgap, however, truncates each shared link to spin <= S' (D = 55) between the factors: M_ex = P f01 Pi f12 Pi f23 Pi f_tw P (the D-truncation on links 3 and 0 between f_tw and f23/f01). The truncations do not commute with the multiplication operators, so M_ex is not of the form B^* C B with C >= 0. **No Gram or reflection-positive structure is available from the code, so T_b >= 0 is NOT proved.** The numeric lam_min(T_00) is about 2.50e-5 > 0 at 9 points of C1 and at the A118 corners. This is consistent with PSD up to truncation error, but it is not a proof, and tau cannot be dropped yet.
- **Crude product bound fails (rigorous* but useless).** ||T(t) - T(t*)|| <= khmax^2 ||P01|| ||P12|| ||P23|| sum_k ||Ptw_k|| |e^{ik.w} - 1|. The norms are C = 26.82 (pair norms 3.107, 2.938, 2.938; khmax = 1), which gives a cell drift bound of 9.38, about 58x the needed 0.161. Norm submultiplicativity loses about 15x against ||T|| = 1.76.
- **Exact per-block Fourier norms (a119_perron.py; Perron block (0,0); rigorous* (float64) 2-norms).** M_{00,k} was assembled exactly for the 41 k with ||Ptw_k|| >= 1e-3. The remaining 44 frequencies are bounded by the crude C ||Ptw_k|| (rigorous* tail). Dominant norms: ||T_{(0,0)}|| = 1.976, ||T_{(+-1,+-1)}|| = 0.655, ||T_{(+-2,+-2)}|| = 0.110, ||T_{(+-2,0)}|| = ||T_{(0,+-2)}|| = 0.067, ||T_{(+-3,+-3)}|| = 0.0082, ||T_{(+-3,+-1)}|| = 0.0049. sum_k |k0| ||T_k|| = 3.96 (big part).
- **Sign condition on C1, Perron block (a119_sub.py; rigorous* (float64)).** C1 was split into 3x3 sub-cells of side pi/192. At each centre T_00 was assembled exactly and lam_min taken by eigvalsh: all nine values lie in [2.4975e-5, 2.5061e-5]. Weyl plus the Fourier drift bound (sum_k (|k0|+|k1|) (pi/384) ||T_k|| + tail = 0.0730) give **lam_min(T_00(t)) >= -0.0730 > -0.161 on all of C1** (psi-independent). So the A118 validity condition "every negative mode has |r_k| < cut/2" holds on C1 for the Perron block. A single centre is not enough: the bound from the centre is 0.219.
- Also from the sub-cells: lam0 >= 1.7431 and lam1 <= 0.8116, so after the 0.073 drift **the Perron eigenvalue of T_00 is isolated on the real cell C1 with gap >= 0.785 (rigorous* (float64))**.
- **Still open (A120): the other 144 blocks.** Their sign condition needs the same exact-Fourier-norm pass per block, at about 85 s for the 1468-block. All 145 blocks are estimated at well under one hour of serial run18.

**3. Certified complex analyticity radius (rigorous* (float64)): only R_iso ~ 0.999 pi/64. This is below what the Cauchy route needs.**
- Bauer-Fike for the Hermitian T_00(t*) gives the following: if ||T_00(t*+w) - T_00(t*)|| < gap/2 = 0.4754 (gap = 0.9508 at the centre), then P0 and s0 are holomorphic.
- The Fourier triangle bound sum_k (e^{(|k0|+|k1|)R} - 1) ||T_k|| (+ crude tail; the tail alone is 0.061 at pi/64) is below gap/2 only for **R < 0.04904 = 0.9991 pi/64**. Its values are eps(pi/32) = 1.04, eps(pi/16) = 2.55, eps(pi/8) = 9.04.
- A118 measured the true ||T(t* + i eta) - T(t*)|| as about 1.21 eta, which is 0.24 at pi/16. The triangle bound is roughly 10x loose because it ignores the +-k cancellation and the alignment of the T_k.
- With R = pi/64 and delta = pi/128 the Cauchy factor is (R/(R - delta))^3 = 8, but A118 sec. 5 needs a factor of at most ~2.6 (R >~ 0.088). **So the A119 goal, C1 closed with zero numeric curvature inputs, is NOT reached in this addendum.** The C1 status stays as in A118: surplus +2.945e-7 with the curvature sup numeric (A116 envelope).
- The streaming complex 145-block G'_poly evaluator and the torus Cauchy/DFT pass were not run. The assembly cost measured here is useful for planning them: one exact T_00(z) costs about 3.3 s (texb22 exec + Perron block), and one M_{00,k} costs about 1.9 s.

**4. Route correction for the curvature step (proved lemma; recorded for A120).** With the Fourier structure there is a tighter alternative to the Even-Symmetrized Cauchy lemma. Expand F(t* + z) = sum_n a_n z0^{n0} z1^{n1} on a polydisc of radius R (with R > delta). Then sup_{[-delta,delta]^2} ||d0^2 F||_B <= sum_n n0 (n0-1) ||a_{n,B}|| delta^{n0+n1-2}, where the a_n are taken from an N x N torus DFT. The aliasing error is ||a_n - a~_n|| R^{|n|} <= M(R'') sum_{j>=1} (R/R'')^{|n|+jN} for any R'' at which F is holomorphic, and a CRUDE bound M(R'') suffices because it is multiplied by rho^N. This removes the separate Lipschitz/Bernstein mesh term. It needs, rigorously, only Perron isolation on the R''-polydisc plus the crude a-priori ||F|| bound: (lam_max + eps)^7 / (lam0 - eps)^7 times the linear-map norm. It is still gated by the isolation radius in sec. 3.

**5. Recommendation for Addendum 120.**
1. **Sharpen the Perron isolation certificate on the complex polydisc** (pseudospectral / resolvent route): cover |w_j| <= R (target R = 3pi/64 to pi/16) by sub-polydiscs of radius r. At each sub-centre z_j assemble T_00(z_j) exactly (about 3.3 s), certify sigma_min(zeta - T_00(z_j)) on the circle |zeta - lam0(t*)| = gap/2 (Cholesky on (zeta - T)^*(zeta - T) - sigma^2 at sampled zeta, plus a zeta-Lipschitz term), and add the per-sub-polydisc Fourier drift eps(r), which is small for r ~ pi/256. This replaces the 10x-loose global triangle bound by exact local data.
2. Run the exact Fourier-norm pass on all 145 blocks, which closes the C1 sign condition for every block (rigorous*).
3. Then run the streaming complex G'_poly evaluator on an N x N torus with the Taylor-coefficient bound of sec. 4.


## Addendum 120 (2026-12-13, ~03:55 PT): Perron isolation for the complex Perron block is certified rigorous* at R = pi/16 along each coordinate, in the one-variable (Cauchy-lemma) geometry. The polydisc, R'', the 145-block sign pass and the complex G'_poly DFT are NOT done, so C1 is not yet closed with zero numeric curvature [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a120_tk.py and a120_iso.py; summaries a120_tk.json, a120_iso_d0_pi16.json, a120_iso_d1_pi16.json. Scratch (Fourier matrices, 1.5 GB) is in /tmp/ym35/a120/Tk and is not committed. Every job ran strictly serially under run18 (1 GiB cap, 1 thread, nice 19). Peak RSS was 804 MiB (tk) and about 187 MiB (iso). MemAvailable stayed 11.2-12.3 GiB.

**1. Exact Fourier representation of the Perron block, with no crude tail (rigorous* (float64)).** All 85 coefficients T_k of T_00(z) = sum_k e^(ik.z) T_k were assembled exactly from texb22 (43 are stored, using T_-k = T_k^*). The reconstruction error at t* is ||sum_k e^(ik.t*) T_k - T_00(t*)||_2 = 4.2e-16. Other values: sum_k ||T_k|| = 5.3817, sum_k |k_j| ||T_k|| = 3.9583 (j = 0, 1). The A119 crude tail (C ||Ptw_k|| for 44 frequencies, 0.061 at pi/64) is gone, and every drift bound below uses the exact norms of all 85 frequencies.

**2. Numerical-range / block-triangular isolation certificate (proved lemma + rigorous* (float64) evaluation).**
- Setup at a sub-cell centre z_c. Let A = T_00(z_c), let v be its right Perron vector (power iteration), and set Q = 1 - vv^*, a00 = v^*Av, f = QAv, g = QA^*v, and lq = lam_max(Q Herm(A) Q).
- In the basis (v, Q), A = A_tri + f v^* with A_tri block upper triangular. spec(A_QQ) lies in W(A_QQ), which lies in {Re <= lq}.
- For Re zeta = c in (lq, Re a00): ||(zeta - A_tri)^-1|| <= 1/al + 1/be + ||g||/(al be), where al = Re a00 - c and be = c - lq. This holds uniformly on the whole line, so no zeta sampling is needed.
- Local Fourier drift on the sub-cell: eps = sum_k ||T_k|| e^(-k_j Im z_c) (e^(|k_j| r + |k_o| h) - 1).
- If ||f|| + eps < 1/bound, then no eigenvalue of T_00(z) lies on Re zeta = c anywhere on the sub-cell.
- At the real centre exactly one eigenvalue lies to the right of the line (lam0 = 1.756 against lam1 = 0.805). The half-planes are nested and agree on overlaps, and the region is connected. So the Riesz projector P0(z) (contour: the line closed by a rectangle outside ||A||) and s0(z) = lam0(z)^7 with Re lam0 > c >= 1.166 are **holomorphic, and s0 does not vanish, on the whole region (proved, given the cover)**.
- Conjugate symmetry T(conj z_j, t_o real) = T(z_j, t_o)^* halves the cover to Im z_j >= 0.
- Unlike the A119 Bauer-Fike bound, this certificate uses the fact that the first-order complex perturbation is anti-Hermitian. That perturbation moves W(A_QQ) only vertically, and the Hermitian part changes only at second order in Im z.

**3. Result at R = pi/16 (rigorous* (float64)). The region is the one the A117 Even-Symmetrized Cauchy lemma needs for d_j^2:** z_j ranges over the stadium {x + w : x in C1-range_j, |w| <= pi/16} and the other coordinate is real in its C1-range. Initial squares have side pi/128 (disc radius pi/(128 sqrt 2)) and there is a single real cell of half-width pi/128 in the other coordinate.
- direction 0: 128 initial cells, 130 evaluated (1 refined 2x2), certified=True, min margin 5.020e-04, min Re a00 1.6091, max lq 0.8928, line c >= 1.1664, max eps 0.1764, max ||f|| 3.5e-15, max ||g|| 0.2635, peak RSS 187 MiB, 325 s
- direction 1: 128 initial cells, 164 evaluated (10 refined 2x2), certified=True, min margin 2.482e-03, min Re a00 1.7348, max lq 0.8230, line c >= 1.2766, max eps 0.1749, max ||f|| 3.9e-15, max ||g|| 0.3322, peak RSS 187 MiB, 379 s
- **So the certified one-variable analyticity radius goes from 0.999 pi/64 (A119) to pi/16 (x4) in both directions.** The margins are thin (min about 5e-4 in direction 0 and 2.5e-3 in direction 1, against an eps of at most 0.177). This is still positive, and float64 rounding is about 1e-13.
- What this does NOT give:
  - (i) The 2-polydisc |z0|, |z1| <= R. That is 4 real dimensions. At the r about 0.017 needed for eps < 0.18, it is about 10^5 cells, or about 3 days at 2.5 s per cell. The maximum-principle reduction (an analytic hypersurface V_zeta that meets the closed polydisc must meet its 3-dimensional boundary; proved) still leaves about 10^4 cells per face.
  - (ii) The outer radius R'' > R.
  - (iii) An a-priori bound M(R'') on ||G'_poly||.
- Recommendation: run the curvature step in the one-variable form, Even-Symmetrized Cauchy (A117), or a 1D Taylor DFT in z_j at fixed real t_o, which needs only this one-variable isolation. Do not use the 2D torus DFT.

**4. Not run in A120 (honest status).**
- Step 2: the sign certificate for the other 144 blocks (the Perron block is done, A119).
- Step 3: the streaming 145-block complex G'_poly evaluator and DFT. One real G' build costs minutes, so an N x N torus with N >= 8 is hours. A crude M(R'') through ||T_b||^7 also forces N >= ~40 unless sharper per-block norms are available, and those come from Step 2.
- **The C1 status is unchanged from A118: surplus +2.945e-7, corners rigorous*, curvature sup numeric.**

**5. Recommendation for A121.**
- (a) Run the per-block exact Fourier-norm pass for all 145 blocks. It gives the sign condition on C1 and, at the same time, the per-block sup ||T_b(z)|| on the R-stadium, which is the M bound.
- (b) Use the 1D Cauchy curvature: at each real t_o on a small mesh of the C1 range, sample G'_poly(PP, PQ, QQ) on the circle |z_j - t_j| = R with the 1D Taylor DFT plus the aliasing tail from (a). Add the t_o-Lipschitz term from the exact Fourier d_o bound. Plug the result into the A110 chord lemma with the A118 (m, Lambda) shifted by 1.27e-9.
- (c) If the margins need room, refine to side pi/256 (eps about 0.09, margin about 0.09).


## Addendum 121 (2026-12-13, ~04:30 PT): exact per-block Fourier pass over ALL 145 charge blocks. The sign condition lam_min(T_b) > -0.161 now holds on all of C1 for every block (rigorous*), and per-block stadium M-bounds at R = pi/16 are recorded. The streaming complex G'_poly 1D Cauchy/DFT curvature pass was NOT run, so C1 is not yet closed with zero numeric curvature inputs [U(1)-false]

Script: computations/p2opp_tail_s4_2026_12_10/a18/a121_blocks.py; summary a121_blocks.json. The Fourier coefficients of all 144 non-Perron blocks (about 19 GB raw complex128) are in /tmp/ym35/a121/Tk and are not committed. Every job ran strictly serially under run18 (1 GiB cap, 1 thread, nice 19). Peak RSS was 839 MiB. The first pass hit the 1 GiB virtual cap at the first m = 1172 block (9 sub-cell accumulators) and exited cleanly; it was resumed from blocks.jsonl with 2x2 sub-cells for m > 1000. MemAvailable stayed 10.9-11.7 GiB. Total wall time was about 30 min across the resumed passes (one 1260-block per pass after allocator creep near the cap).

**1. Method (proved lemma + rigorous* (float64) evaluation; U(1)-false).** T_b(z) = sum_k e^{ik.z} T_{b,k} over the same 85 frequencies for every block (A119 structure, proved). Each T_{b,k} = kh (M_k + M_{-k}^*)/2 kh was assembled exactly from texb22 Mex_block with Ptw replaced by its k-th Fourier component.
- 2-norms are bounded by nb_k = min(||T_k||_F, sqrt(||T_k||_1 ||T_k||_inf)). This is an upper bound and cheap at m = 1260. Exact SVDs for 43 x 144 blocks would cost about 1e13 flops. The Perron block uses the exact A120 2-norms.
- Sign condition per block: on a sub-cell of half-width h, |e^{ik.t} - e^{ik.t_c}| <= |k.(t - t_c)|. By Weyl, lam_min(T_b(t)) >= lam_min(T_b(t_c)) - h (S_0 + S_1), with S_j = sum_{85 k} |k_j| nb_k. T_b(t_c) is the exact Fourier sum, and eigvalsh is applied to it.
- Sub-cells: 3x3 (h = pi/384) for m <= 1000; 2x2 (h = pi/256) for the 8 blocks with m in {1172, 1260}; A119's 3x3 for the Perron block.
- Recon check: the Fourier sum at the C1 centre agrees with direct texb22 T_b(t*) to max 8.87e-16 (2-norm for m <= 1000, Frobenius above).

**2. Result: the sign condition holds on ALL of C1 for ALL 145 blocks (rigorous* (float64); U(1)-false).**
- all_sign_ok = True.
- The worst certified lower bound is -0.0988, in block (1, -1) (m = 1260, drift 0.0989, centre lam_min 5.96e-05). The threshold is -0.161.
- Across the non-Perron blocks, the centre lam_min values are all positive (min 3.17e-05). The largest drift is 0.0989. Largest-block lower bounds: (-2, 0) -0.0702, (0, -2) -0.0702, (0, 2) -0.0702, (2, 0) -0.0702, (-1, -1) -0.0988, (-1, 1) -0.0988, (1, -1) -0.0988, (1, 1) -0.0988, (0, 0) -0.0730.
- **Consequence (proved, given these rigorous* inputs):** every negative mode of every T_b(t), t in C1, has |r_k| < cut/2. By A118 sec. 1, **G'_poly <= G'_true holds on all of C1**, not just at the 4 corners. This closes A118 recommendation 2 and A120 step 2.

**3. Stadium M-bounds at R = pi/16 (rigorous* (float64); U(1)-false).** With z_j complex and the other coordinate o real, |e^{ik.z}| <= e^{|k_j| R}. So sup ||T_b(z)|| <= Mst_j = sum_k e^{|k_j|R} nb_k and sup ||d_o T_b(z)|| <= Dst_j = sum_k |k_o| e^{|k_j|R} nb_k.
- Over all blocks: max Mst_0 = 6.526, max Mst_1 = 6.526, max Dst_0 = 5.098, max Dst_1 = 5.098.
- Perron block: Mst = 6.276 / 6.276 (exact norms), against the real lam0 = 1.756.
- For the G'_poly a-priori bound: ||T_b^7|| / |s0| <= Mst^7 / c^7 with c >= 1.166 (A120 line). At the max this is (6.53/1.166)^7 = 1.72e+05. That is far too crude to serve as the aliasing constant of a short DFT (see sec. 5).

**4. Orbit structure (numeric observation, not used in any proof).** Grouping blocks by (m, sum_k nb_k), equal to 1e-9, gives 25 classes of sizes [1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]. This is consistent with the b -> -b / D4-type equivalences. Since it is unproved, all 145 blocks were computed explicitly and no orbit reduction enters the certificate.

**5. Not run in A121 (honest status), and the bottleneck.**
- Step 2 was not run: the streaming complex 145-block G'_poly evaluator, the 1D circle samples at R = pi/16, and the Cholesky-certified ||H_B||. The run budget went to the 145-block pass.
- **The C1 status is unchanged:** surplus +2.945e-7, corners rigorous*, curvature sup numeric.
- Two points are recorded for A122:
  - (a) The even-symmetrized circle values H_j(z) = (F(t*+z) + F(t*-z))/2 - F(t*) bound F'' only at the centre (A117 lemma (ii)). The sup over |u| <= delta needs lemma (i) or (iii), i.e. the odd coefficients too. So the N = 8 -> 3-evaluation reduction does not apply. Conjugate symmetry alone gives N/2 + 1 evaluations.
  - (b) The crude a-priori constants are too loose to control a geometric-DFT aliasing tail together with a spectator-coordinate Lipschitz term. With the sec. 3 bounds, sup ||d_o F|| is in the 1e3-1e4 range, against curvature of about 3e-4. A spectator Lipschitz mesh would need h_o ~ 1e-10.
  - The spectator dependence must therefore enter analytically: either a small complex disc in t_o (2-variable isolation with radius ~pi/64 in t_o only, about 1.6e3 A120-type cells per direction), or exact d_o-differentiated node values (d_o T from the stored Fourier coefficients) inside the same DFT.

**6. Recommendation for Addendum 122.**
1. Build a121_cauchy1d.py on the stored /tmp/ym35/a121/Tk coefficients. T_b(z) is then a cheap Fourier sum, so the cost per node is dominated by T^7 (sum m^3 = 2.8e10) and the E-projection (about 1-2 min).
2. Verify it against G_00 + D'_00 at (3pi/4, 0).
3. Sample N = 16-32 nodes per direction at the spectator midpoint, using conjugate symmetry. Take Taylor coefficients by DFT, and Cholesky-certify sum n(n-1) ||a_{n,B}|| delta^{n-2}.
4. Certify the small t_o-disc Perron isolation, so that the spectator enters through a 2-variable Taylor bound instead of a Lipschitz mesh.


## Addendum 122 (2026-12-13, ~04:55 PT): first live 145-block complex G'_poly Taylor DFT on |z_j - t_j*| = pi/16. The holomorphic evaluator reproduces the real build to 5e-17; the DFT coefficients decay geometrically (about 0.2-0.3 per order) down to the 1e-15 floor; the 1D midpoint-spectator curvature puts C1 at +3.060e-7 (2.45x headroom). The aliasing tail and the 2D spectator are not yet certified [U(1)-false]

Script: computations/p2opp_tail_s4_2026_12_10/a18/a122_dft1d.py (stages basis | pass1 | pass2 | dft); summary a122_dft1d.json. Inputs: the A120/A121 Fourier coefficients in /tmp/ym35/a120/Tk and /tmp/ym35/a121/Tk, read in place and not copied. Scratch (node sums A_i, projected node values H_i, E) is in /tmp/ym35/a122 and is not committed. All jobs ran strictly serially under run18 (1 GiB cap, 1 thread, nice 19). Peak RSS was 613 MiB (pass2), 532 MiB (dft) and 201 MiB (pass1). MemAvailable stayed at 11.4-12.0 GiB. Total wall time was about 11 min.

**1. Evaluator (construction proved; evaluation rigorous* (float64); U(1)-false).**
- T_b(z) = A_b(z) + A_b(conj z)^H - T_{b,0}^H, where A_b(z) = sum over the 43 stored half-frequencies of e^{ik.z} T_{b,k}. This uses T_{b,-k} = T_{b,k}^H (A119-A121). The expression is entire in z, since z -> A_b(conj z)^H is holomorphic.
- G'_poly(z) = sym U^H P_V[ S F(z) S^H - tau/n I ] U. Here U = Q diag(1, i), which is the complex-LINEAR form of the build25 K-real map, and S = Phi Kh has one nonzero per column (the psi = pi/2 contraction), so S F S^H is a scatter of cost m^2.
  - F_b = -T_b^7 / s0 for b != (0,0).
  - F_00 = (c + 1) P0 - T_00^7 / s0. This is the identity c P0 - T^7 (1 - P0)/s0 with T^7 P0 = lam0^7 P0.
  - P0 = v vl^H / (vl^H v) is the biorthogonal Riesz projector (left and right eigenvectors from zgeev), s0 = lam0(z)^7, c = 0.715, tau = (1e-7 + 1e-8) NORM2.
- Holomorphy is structural: there is no Hermitian v v^* and no |.| anywhere. The only non-polynomial input is the isolated Perron pair (A120).
- **Real-point self-check at (3pi/4, 0):** compared against G_00 (A110) + D'_00 (A118), ||diff||_2 = 5.0e-17 and max|diff| = 4.6e-18, against max|G| = 1.7e-4 (relative 2.7e-14). The imaginary part at the real point is 9.1e-20, the K-asymmetry is 2e-19, and lam0 = 1.77401 (= s0^{1/7}, 55.2965).
- **One complex node takes 22-24 s** (145 blocks, T^7, Perron zgeev, P_V, K-real map, E-projection). pass1 builds all 33 node sums A_i in one streaming read of the coefficients (17.7 GB), in 44-49 s.

**2. 1D complex-circle Taylor DFT, N = 16, R = pi/16, spectator at the C1 midpoint (rigorous* (float64) for the node values and the certified DFT-coefficient norms; U(1)-false).**
- The nodes are z_j = t_j* + R e^{2 pi i m/16}, with the other coordinate at t_o*, for m = 0..8. That is 9 evaluations per direction; m = 9..15 come from G(conj z) = conj G(z).
- Perron at all 19 nodes (numeric eig, consistent with the A120 certificate): min Re lam0 = 1.620, min distance to the rest of the spectrum 0.887, max |other eig| <= 0.89, eigen-residual <= 5.5e-15, and P0 idempotent and commuting with T to 1e-15.
- The DFT coefficients c_n = (1/N) sum_m G(z_m) e^{-2 pi i n m/N} have imaginary part <= 4.7e-19 for all n. This is a consistency check on conjugate symmetry and holomorphy.
- **Negative-mode note:** for a holomorphic F, c_{N-k} collects a_{N-k} R^{N-k} + a_{2N-k} R^{2N-k} + ...; a nonzero negative mode would add to the same slot. The direct holomorphy and aliasing diagnostic is therefore the size of the top slots: ||c_15||_QQ = 5.8e-15 (dir 0) and 2.0e-12 (dir 1), against ||c_0|| = 1.4e-3. Any anti-holomorphic or aliasing content is <= 2e-12 in absolute terms.
- PP/PQ/QQ operator norms of every c_n were certified by the A115 Cholesky SPD lemma: 160 factorizations, 0 raises, 0 Frobenius fallbacks, max mu/estimate 1.001.

**Certified ||c_n||_B = ||a_n||_B R^n**, with columns PP / PQ / QQ:

| n | dir 0 | dir 1 |
|---|---|---|
| 2 | 5.8e-6 / 5.3e-6 / 2.3e-5 | 6.8e-6 / 1.5e-5 / 9.2e-5 |
| 4 | 8.1e-8 / 1.2e-7 / 6.9e-7 | 3.7e-7 / 7.8e-7 / 5.0e-6 |
| 6 | 3.6e-9 / 3.3e-9 / 2.2e-8 | 1.8e-8 / 3.9e-8 / 2.5e-7 |
| 8 | 8.5e-11 / 1.3e-10 / 9.1e-10 | 1.0e-9 / 2.3e-9 / 1.4e-8 |
| 12 | 1.2e-13 / 1.8e-13 / 1.3e-12 | 6.7e-12 / 1.4e-11 / 6.2e-11 |
| 15 | 8e-16 / 1.1e-15 / 5.8e-15 | 1.6e-13 / 3.1e-13 / 2.0e-12 |

- The geometric decay is about 0.13-0.25 per order in dir 0 and about 0.3 in dir 1. This points to an analyticity radius of roughly 0.6-1.5 >> R (numeric reading). Dir 0 hits the float floor (about 1e-15) by n = 13. The a_n themselves stay about flat at 3e-5 to 1e-2: that is the floor divided by R^n and is harmless after the delta^{n-2} weighting.

**3. 1D curvature and C1 Schur surplus (midpoint-spectator; U(1)-false).**
- E_j^{(1D)} = sum_{n=2}^{15} n(n-1) ||a_{n,B}|| delta^{n-2}, with delta = pi/128:
  - dir 0: PP 3.140e-4, PQ 2.953e-4, QQ 1.291e-3.
  - dir 1: PP 3.778e-4, PQ 8.621e-4, QQ 5.105e-3.
  - Truncating at n <= 8 changes nothing to 4 digits.
- These were plugged into the A110 2D Bilinear Schur-Decoupled Chord Lemma, e_B = (pi/64)^2/8 (E_0 + E_1), with the A118-shifted m = 5.1720e-7 and Lambda = 4.61428e-5:
  - e = PP 2.084e-7, PQ 3.486e-7, QQ 1.926e-6.
  - **C1 surplus = +3.060e-7 (headroom 2.45x).** This is up from the A118 numeric-curvature +2.945e-7.
- **Status:**
  - The 1D slice coefficients are rigorous* (float64).
  - The curvature sup over C1 is still NOT certified, for two reasons. (i) The DFT aliasing tail sum_{l>=1} a_{n+lN} R^{n+lN} needs an M-bound on a larger circle; numerically it is <= 2e-12, but that is not proved. (ii) The sup over the spectator coordinate t_o in [t_o* - delta, t_o* + delta] is not covered by midpoint slices.
  - So C1 is **not yet closed with zero numeric inputs**. What changed is that the curvature is now measured from a holomorphic Taylor expansion, not from finite differences.

**4. Step 3 (R_o = pi/64 spectator-disc Perron isolation) was NOT run** in A122. The time went to the N = 16 pass. Pointers for A123:
- The 19 nodes show Perron isolation with a large margin: gap >= 0.887 and Re lam0 >= 1.62, against the A120 line threshold of about 1.166.
- At 22-24 s per node, a full 2D polydisc DFT (16 x 16 nodes per direction-pair, about 2 x 81 distinct nodes) costs about 1 h.

**5. Recommendation for Addendum 123.**
1. Certify the spectator disc: run the A120 vertical-line isolation with |Im z_o| <= pi/64 while z_j is in its pi/16 disc, using the stored Tk.
2. Run a 2-variable DFT on the torus |z_j - t_j*| = pi/16 x |z_o - t_o*| = pi/64, at 16 x 8 nodes with conjugate symmetry (about 65 nodes, about 25 min). The Cauchy factor (R_o/(R_o - delta))^k then absorbs the spectator sup.
3. Bound the aliasing tail with an a-priori M on a slightly larger polydisc (R'' = 1.2 R). Either (a) use the A121 stadium norms with the measured Perron margin replacing c^7, or (b) take M = max ||G(z)|| over a second, coarser node ring plus a Lipschitz/Bernstein bound.
4. Then C1 closes with zero numeric curvature inputs. With the current 2.45x headroom, the margin is ample.

## Addendum 123 (2026-12-13, ~05:20 PT): 2-variable Perron isolation is certified on the closed polydisc |z_j - t_j*| <= pi/32 (both coordinates complex) with only 16 real-centred cells (min margin 0.418), and a fully rigorous* a-priori bound M(pi/32) <= 7.54e4 on ||G'_poly||_B is in place. That M is too crude for a short 2D torus DFT (N = 26-28, about 340-394 nodes), so the 2D curvature pass was NOT run and C1 is still not closed with zero numeric curvature inputs [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a123_iso.py and a123_M.py; summaries a123_iso_rho32.json, a123_iso_rho24.json, a123_M_rho32.json, a123_M_rho24.json. Inputs read in place (not copied): /tmp/ym35/a120/Tk (Perron-block Fourier coefficients), a121_blocks.json, /tmp/ym35/a122/E.bin. All jobs ran strictly serially under run18 (1 GiB cap, 1 thread, nice 19). Peak RSS was 461 MiB (iso) and 261 MiB (M). MemAvailable stayed 10.4-11.9 GiB. Wall time was 178 s + 173 s (iso) and under 1 min (M).

**1. New isolation lemma: real-centred second-order Taylor cells (proved lemma + rigorous* (float64) evaluation; U(1)-false).**
- Cover the closed polydisc-box |Re w_j| <= rho, |Im w_j| <= rho (w = z - t*, which contains the polydisc |w_j| <= rho) by cells with REAL centres t_c on a 4 x 4 grid of half-width h = rho/4 in (Re w_0, Re w_1). Each cell carries the full imaginary range, so |z_j - t_cj| <= r = sqrt(h^2 + rho^2).
- At t_c: A = T_00(t_c) is Hermitian, with top eigenpair (lam0, v) and second eigenvalue lam1. Dj = d_j T(t_c) and Djl = d_j d_l T(t_c) are Hermitian, computed as exact sums over all 85 Fourier coefficients.
- Expansion: T(t_c + u) = A + sum u_j Dj + 1/2 sum u_j u_l Djl + R3, with ||R3|| <= e3 = sum_k ||T_k|| (e^{|k|_1 r} - 1 - |k|_1 r - (|k|_1 r)^2/2).
- **Key point:** Im(u_j) Dj is anti-Hermitian, so it drops out of Re of the (v, v) entry and of Re W(T_QQ). Only the real half-width h enters the diagonal shifts. The imaginary range enters only the off-diagonal coupling ||Q Dj v||, and that coupling enters squared.
- Define:
  - mu0' = lam0 - h sum|v^H Dj v| - s2 - e3
  - mu1' = lam1 + h sum ||Dj|| + s2 + e3
  - beta = r (||Q D0 v|| + ||Q D1 v||) + s2 + e3
  - s2 = r^2/2 (||D00|| + 2||D01|| + ||D11||)
- Lemma (Schur complement on Re zeta = (mu0' + mu1')/2): if g' = mu0' - mu1' > 2 beta, no eigenvalue crosses the line anywhere in the cell. The cell contains its Hermitian centre and is convex, so exactly one simple eigenvalue lies to the right of the line on the whole cell. On overlaps that eigenvalue is the unique max-Re eigenvalue, so lam0(z), P0(z) and s0 = lam0^7 are **holomorphic and s0 is non-vanishing on the whole closed polydisc (proved, given the cover)**. This is a full 4-real-dimensional cover, with no boundary or Hartogs reduction.
- By-products:
  - Re lam0 >= mu1' + X+, with X+ = (g' + sqrt(g'^2 - 4 beta^2))/2 (larger root, by continuity from the Hermitian centre).
  - ||P0|| <= (1 + (beta/X+)^2)/(1 - (beta/X+)^2), using the right/left eigenvector Q-components ||x||, ||y|| <= beta/X+.

**2. Results (rigorous* (float64); U(1)-false).**
- **rho = pi/32 (= 4 delta): certified = True** on 16 cells. Results: min margin g' - 2 beta = 0.418; max beta 0.193; e3 = 0.0117; s2 about 0.020; **Re lam0 >= 1.605; ||P0|| <= 1.136**; ||T_00(z)|| <= 2.073. Centre data: lam0 in [1.81, 1.82], lam1 about 0.83, ||D0|| = 1.23, ||D1|| = 0.96-0.98, ||Q D0 v|| = 0.71, ||Q D1 v|| = 0.89.
- **rho = pi/24: certified = True** on 16 cells, with min margin 0.157, Re lam0 >= 1.469 and ||P0|| <= 1.585.
- rho = pi/16 FAILS at h = rho/4: beta = 0.51 against g' = 0.49. A smaller h cannot fix this, because beta is dominated by r ||Q Dj v|| with r >= rho.
- **What this resolves:** this replaces A120's estimate of about 10^5 cells for the 2-polydisc with 16 cells, because the imaginary directions are absorbed analytically instead of being cell-covered.

**3. A-priori bound M(rho) (each step proved; numbers rigorous* (float64); U(1)-false).**
- The chain from G to M:
  - ||H_B|| <= ||G||_op, since E has orthonormal columns (checked to 8.3e-13).
  - G = sym(D^* Q^T PV(M) Q D) with D = diag(1, i) unitary and Q orthogonal (checked to 3.1e-15). So ||G||_op <= ||PV(M)||_op <= ||PV(M)||_F <= ||M||_F.
  - PV = Pi1 (x) Pi1 (x) Pi1 on leg pairs. Pi1 is symmetric (0.0) and idempotent (1.1e-16), so PV is a Frobenius-orthogonal projector. An op-norm contraction of PV is NOT claimed or used.
- The bound on M:
  - ||S F S^H||_F <= ||S||^2 ||F||_F, with ||S||^2 = max_row sum |y|^2 = **4.111** (one nonzero per column). Note that this is not small: the tiny ||c_0|| = 1.4e-3 comes from cancellation inside PV and the sym map, not from S.
  - ||F||_F^2 <= sum_b m_b ||F_b||^2.
  - ||F_b|| <= (||T_b(z)||/Re lam0)^7, and the Perron block adds (c + 1)||P0||.
  - ||T_b(z)|| <= ||T_b(centres)|| + (S0 + S1)(e^{12(rho + delta)} - 1)/12, with S_j from A121.
- **M(pi/32) = 7.54e4.** The largest contributors are blocks (+-1, -+1) and (+-1, +-1), with m = 1260, ||T_b|| <= 3.56 and ||F_b|| <= 263; sqrt(sum m F^2) = 1.83e4.
- **M(pi/24) = 1.46e6.** It is worse, because T^7 grows faster than q improves.
- The true size is ||G'(z)|| about 2e-3 on the A122 circles, so the crude chain loses about 4e7. The losses break down as:
  - (i) about 196x from the Frobenius step sqrt(sum m_b) = sqrt(38416);
  - (ii) about 40x from (3.56/2.07)^7 in the crude per-block Fourier drift, against the real-centred Taylor norm bound that sec. 1 gives for the Perron block (2.07);
  - (iii) ||S||^2 and the unexploited PV/sym cancellation, the remaining 1e4-1e5.

**4. 2D torus-DFT design (proved error formula; U(1)-false).**
- The bound: sup_{C1} ||d_0^2 H_B|| <= sum_{n in [0,N)^2, n0 >= 2} n0(n0-1) ||chat_n||_B R^{-|n|} delta^{|n|-2} + M Err(N).
- The error term: Err = [(1 - q^N)^{-2} - 1] sum_in n0(n0-1) x^{|n|}/delta^2 + sum_out n0(n0-1) x^{|n|}/delta^2, with q = R/rho and x = delta/rho. The formula for d_1^2 is symmetric.
- Tolerance: the PP budget is about 1e-5 in E (the A110 chord lemma tolerates about 1e-4 in E_PP and much more in PQ/QQ, since PQ enters squared over about 4.4e-5).
- **With M(pi/32) = 7.54e4 and R = delta: N = 26 gives err 4.0e-5, N = 28 gives 3.1e-6, N = 30 gives 2.4e-7. That is 340/394/452 distinct nodes with conjugate symmetry, or about 2.2-3.0 h at 23.5 s per node.** This does not fit a single run, so the 2D DFT was NOT run.
- Each factor of 10 removed from M saves about 1.7 orders of N at q = 1/4. With the two fixes in sec. 5 (M about 10-100), N is about 18-20, which is 164-202 nodes or about 65-80 min.

**5. Status and recommendation for Addendum 124.**
- **C1 status is unchanged:** surplus +3.060e-7 (A122 1D midpoint-spectator; 2.45x headroom) or +2.945e-7 (A118). Corners are rigorous* and the curvature sup is still numeric.
- New rigorous* inputs now in hand: 2-polydisc Perron holomorphy at rho = pi/32, Re lam0 >= 1.605, ||P0|| <= 1.136, and a finite M(pi/32).
- Next steps:
  - (a) **Op-norm contraction of PV:** decide whether Pi1 is a Haar twirl or a conditional expectation (completely positive and unital). If so, ||PV(X)||_op <= ||X||_op, which removes the 196x Frobenius loss (proof plus a cheap numerical check of Pi1's Kraus/CP structure).
  - (b) **Per-block real-centred Taylor norm bounds** ||T_b(z)|| <= ||T_b(t_c)|| + r sum||d_j T_b|| + s2 + e3, at least for the 8 blocks with m >= 1172 that dominate sqrt(sum m F^2). This is the same machinery as a123_iso, with Hermitian eigvalsh norms.
  - (c) Then rerun a123_M and launch the 2D torus DFT at R = delta inside rho = pi/32 with N from the design table (target err <= 1e-5), split into node passes of about 40 min, then Cholesky-certify the chat_n and plug into the A110 lemma with the A118-shifted (m, Lambda).
  - (d) Alternative to (c) if M stays large: replace the a-priori M by a two-ring bootstrap (a coarse DFT at R'' = pi/32 using M_crude at a slightly larger certified radius such as pi/28) to obtain a tight M(pi/32) from node data.

## Addendum 124 (2026-12-13, ~05:25 PT): Pi1 is NOT completely positive (Choi min eigenvalue -1.186), so the hoped-for op-norm contraction of PV is false as a structural claim; a proved Haagerup bound gives ||PV||_{op->op} <= 94.6 only. Per-block real-centred Taylor norms on the 20 dominant non-Perron blocks collapse the a-priori bound to M(pi/32) <= 1.27e3 (was 7.54e4, 59x) and M(pi/24) <= 3.27e3 (was 1.46e6, 447x). The best 2D torus DFT is now N = 20 at R = 1.25 delta inside rho = pi/24 (202 distinct nodes, about 79 min, err 9.7e-6). That is still more than one run, so the DFT was NOT run and C1 is unchanged [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a124_pv.py, a124_norm.py, a124_M.py; summaries a124_pv.json, a124_norm.json (copy of the per-block jsonl), a124_M.json. Inputs read in place: data18/basis.npz (Pi1), /tmp/ym35/a121/Tk (Fourier coefficients for the 144 non-Perron blocks, read-only), a121_blocks.json, a123_iso_rho{32,24}.json, a123_M_rho{32,24}.json. All jobs ran strictly serially under run18 (1 GiB cap, 1 thread, nice 19). Peak RSS was 2.5 MiB (pv), 278 MiB (norm) and 1.8 MiB (M). MemAvailable stayed 10.7-12.1 GiB. Wall time was under 1 min (pv), 95 s (norm) and under 1 min (M).

**1. Structure of Pi1 and PV (U(1)-false).**
- Pi1 (196 x 196, real symmetric, idempotent, rank 55) is the Hilbert-Schmidt orthogonal projector onto span{Y_m} in M_14. It is unital (Pi1(I) = I, error 2.2e-16), trace-preserving (2.2e-16) and Hermiticity-preserving (1.1e-15) (rigorous* (float64)).
- **It is NOT completely positive.** The Choi matrix J = sum E_ij (x) Pi1(E_ij) has 95 negative eigenvalues, the smallest -1.186 (rigorous* (float64); this is far above roundoff). So Pi1 is not a Haar twirl or a conditional expectation, and the claim ||PV(X)||_op <= ||X||_op does NOT follow. It is not claimed. This also explains A118's lambda_max(G'_poly - G'_hard) = +1.96e-10 > 0: PV need not map negative semidefinite drops to negative semidefinite ones.
- A sampled sup of ||Pi1(X)||_op / ||X||_op over 2000 random X was 0.847. That is numeric only, a lower estimate of the op->op norm.
- **Proved bound (Choi split + Haagerup):**
  - J = J+ - J- gives Pi1 = Phi+ - Phi- with Phi+ and Phi- both CP, and Phi+(I) - Phi-(I) = I.
  - Writing Pi1(X) = sum C_i X D_i^* with Kraus rows C = (A, B) and D = (A, -B) gives ||Pi1||_cb <= ||Phi+(I) + Phi-(I)|| = **4.556** (rigorous* (float64)), with ||Phi-(I)|| = 1.778.
  - PV = Pi1 (x) Pi1 (x) Pi1 factors as a composition of three maps of the form id (x) Pi1 (x) id. So **||PV||_{op->op} <= ||Pi1||_cb^3 = 94.6** (proved chain, rigorous* number). This is only 2.1x better than the Frobenius factor sqrt(38416) = 196. An optimal cb-norm SDP could be tighter; that has not been done.

**2. Per-block real-centred Taylor norm bounds (proved lemma + rigorous* (float64) evaluation; U(1)-false).**
- Setup: one cell centred at the real point t*, with h = rho, so |u_j| <= r = sqrt(2) rho on the polydisc-box. From the exact 85-term Fourier sums at t*, the bound is ||T_b(t* + u)|| <= ||A|| + r(||D0|| + ||D1||) + s2 + e3.
  - s2 = r^2/2 (||D00|| + 2||D01|| + ||D11||).
  - e3 = sum_k nb_k (e^{|k|_1 r} - 1 - |k|_1 r - (|k|_1 r)^2/2).
  - nb_k = min(Frobenius, sqrt(||.||_1 ||.||_inf)) >= ||T_k||_op.
  - All Hermitian norms come from eigvalsh. All 20 blocks have 85 coefficients (checked).
- Coverage: the 20 non-Perron blocks whose A123 crude bound gave F_b > 1 at pi/24. The other 124 blocks keep the A123 crude bound, which is at most 0.74 at pi/24 and at most 0.043 at pi/32. The Perron block keeps the a123_iso bound (2.073 at pi/32, 2.206 at pi/24).
- Results:
  - Blocks (+-1, -+1): ||A|| = 1.288 and ||T_b|| <= **1.586** at pi/32 (1.732 at pi/24), against the A123 crude 3.56. F_b <= 0.918 (was 263).
  - Blocks (+-1, +-1): 1.562 / 1.708.
  - Blocks (0, +-2) and (+-2, 0): <= 0.98 / 1.07.
  - Blocks (+-2, +-2): <= 0.98 / 1.07.
  - At pi/32: e3 <= 0.030 and s2 <= 0.029.
- **The Perron block now dominates everything:** F_00 <= (c + 1)||P0|| + (T00/L)^7 = 1.948 + 5.98 = 7.93 at pi/32, and 19.9 at pi/24.

**3. Tightened M (each chain step proved; numbers rigorous* (float64); U(1)-false).**
- Two chains are evaluated and the smaller is taken: (F) the A123 Frobenius chain and (O) the op chain with ||PV|| <= 94.6.
- **M(pi/32) <= 1.274e3** (F; O gives 3.08e3). sqrt(sum m F^2) = 310. The A123 value was 7.54e4.
- **M(pi/24) <= 3.267e3** (F; O gives 7.76e3). The A123 value was 1.46e6.

**4. 2D torus-DFT design with the new M (A123 error formula, proved; U(1)-false).**
- At rho = pi/24, R = delta to 1.25 delta, the error is 4.8e-3 at N = 16, 2.1e-4 at N = 18, **9.2e-6 to 9.7e-6 at N = 20 (202 nodes, about 79 min)**, and 3.9e-7 at N = 22 (244 nodes).
- At rho = pi/32 the target needs N = 24 (290 nodes).
- So rho = pi/24 is now the better ring, the reverse of A123.
- The tolerance target of about 1e-5 needs **202 distinct nodes**, which is above the roughly 90-node single-run budget. The DFT was NOT started in this addendum, because the node grid depends on the final (rho, R, N), and a further cut to M (sec. 5a) could lower N to 16-18 and invalidate an N = 20 grid. No node data exists yet.
- The two-ring bootstrap was not run either. Its payoff is now small, because M is already O(1e3) and the coarse ring itself needs M(pi/24)-controlled aliasing.

**5. Status and recommendation for Addendum 125.**
- **C1 is unchanged:** surplus +3.060e-7 (A122) or +2.945e-7 (A118). Corners are rigorous* and the curvature sup is still numeric.
- (a) **Cut the Perron-block term,** which is now 98% of sum m F^2. F_00 is T_00^7/s0 minus a multiple of the rank-one P0. Its Frobenius norm should therefore be bounded through the spectral split T^7/s0 = P0 + (Q-part)^7/lam0^7 (rank-one P0 enters Frobenius at op size), not through sqrt(1468) ||T_00/L||^7. The Q-part ratio is about lam1/lam0, roughly 0.46-0.6, so this could bring sqrt(sum m F^2) from 310 down to about 40-60 and M(pi/24) down to about 3e2. That would give N = 18 (164 nodes) or less.
- (b) Optionally, run the cb-norm SDP for Pi1 (14^2 Choi). It is only relevant if chain O becomes competitive.
- (c) Then fix (rho, R, N) and run the 2D DFT in resumable passes of about 40 min (node outputs under /tmp/ym35/a125/), Cholesky-certify chat_n, and close C1 through the A110 lemma with the A118-shifted (m, Lambda).



## Addendum 125 (2026-12-13, ~05:45 PT): the exact spectral split of the Perron block, F_00 = c P0 - (T Q)^7 / lam0^7, together with a proved contour bound on the Q-part, cuts the a-priori bound to M(pi/32) <= 292 (was 1.27e3) and M(pi/24) <= 1.06e3 (was 3.27e3). The 2D torus grid is locked at (rho, R, N) = (pi/24, pi/128, 18): 164 distinct nodes, certified aliasing + truncation error <= 7.2e-5 per direction. A resumable 2D node evaluator (a125_dft2d.py) reproduces A122 to 5.0e-17. Batch 1 = 24 of 164 nodes is done. C1 is unchanged until all nodes are in [U(1)-false]

Scripts: computations/p2opp_tail_s4_2026_12_10/a18/a125_M.py (stages lmin, M) and a125_dft2d.py (stages check, batch); summaries a125_lmin.json, a125_M.json, a125_dft2d_batch1.json. Inputs read in place: /tmp/ym35/a120/Tk and /tmp/ym35/a121/Tk (read-only), a120_tk.json, a121_blocks.json, a123_iso_rho{32,24}.json, a123_M_rho{32,24}.json, /tmp/ym35/a124/norm.jsonl, /tmp/ym35/a122/E.bin. All jobs ran strictly serially under run18 (1 GiB cap, 1 thread, nice 19). Peak RSS: lmin 199 MiB, M under 1 MiB, check 590 MiB, batch 1 600 MiB. MemAvailable stayed 8.1-11.9 GiB (the low end is page cache from staged A-files). Node data lives under /tmp/ym35/a125/nodes and is NOT committed.

**1. Exact spectral split of the Perron block (proved; U(1)-false).**
- Read off a122_dft1d.py: F_00(z) = (c + 1) P0(z) - T_00(z)^7 / s0(z), with s0 = lam0^7 and P0 the Riesz projector, so T P0 = P0 T = lam0 P0 and P0^2 = P0. Hence T^7 = lam0^7 P0 + (T Q)^7 with Q = 1 - P0, and
  **F_00 = c P0 - (T Q)^7 / lam0^7** (c = 0.715).
- Frobenius norms:
  - ||c P0||_F = c ||P0||_2, because P0 has rank one. No sqrt(1468) factor.
  - ||(TQ)^7||_F <= sqrt(1467) ||(TQ)^7||_2, because the rank is at most 1467.
- **Contour lemma (proved).** Take an A123 cell with real centre t_c, where A = T(t_c) is Hermitian with spectrum {lam0} u [lmin, lam1]. On the cell, ||T(z) - A|| <= eps = r(||D0|| + ||D1||) + s2 + e3, using the A123 Taylor data.
  - Let Gamma be the circle with centre (lmin + lam1)/2 and radius hw + eta, where hw = (lam1 - lmin)/2 and eps < eta <= (lam0 - lam1)/2.
  - Bauer-Fike (A is normal) puts spec T(z) within eps of spec A. So exactly one eigenvalue, A123's lam0(z), lies outside Gamma, and on Gamma ||(zeta - T)^-1|| <= 1/(eta - eps).
  - Then (TQ)^7 = (2 pi i)^-1 oint zeta^7 (zeta - T)^-1 dzeta, so ||(TQ)^7||_2 <= rad (|ctr| + rad)^7 / (eta - eps).
  - Finally |lam0(z)| >= Re lam0 >= L (A123). eta is optimised per cell.
- **Inputs (rigorous* (float64)).** lmin, lam1 and lam0 come from an exact eigvalsh of the 85-term Fourier sum at all 32 A123 centres (Hermiticity error <= 4e-17; lam0 matches A123 to 1e-9).
  - **lmin is about +2.5e-5 > 0 at every centre**, so T_00(t_c) is PSD on the whole real box.
  - lam1 lies in [0.763, 0.845] and lam0 in [1.684, 1.840].
- Cell results:
  - pi/32: eps <= 0.255, eta about 0.38-0.40, worst ||(TQ)^7||/L^7 <= 0.884.
  - pi/24: eps <= 0.366, worst ratio <= 3.63.
- The Perron-block Frobenius bound falls from 304 to **34.7** at pi/32, and from 764 to **140.2** at pi/24.

**2. Tightened M (each chain step proved; numbers rigorous* (float64); U(1)-false).**
- The A123/A124 Frobenius chain is used, with the A124 per-block Taylor norms for the other 144 blocks.
- **M(pi/32) <= 292.5** (A124: 1.27e3; 4.4x better), with sqrt(sum m F^2) = 71.1.
- **M(pi/24) <= 1.065e3** (A124: 3.27e3; 3.1x better), with sqrt(sum m F^2) = 258.9.
- The Perron block is no longer dominant. It is now on par with each of the four blocks (+-1, -+1) and (+-1, +-1), which contribute 32.6/29.4 at pi/32 and 112.8/102.0 at pi/24 (sqrt(m) times the op bound).
- So the next factor in M has to come from Frobenius (eigenvalue-spread) bounds on those four blocks, not from the Perron block.

**3. Locked 2D torus design (A123 error formula, proved; U(1)-false).**
- With the new M:
  - rho = pi/24, R = delta = pi/128, **N = 18**: err = 7.17e-5 per direction, 164 distinct nodes.
  - N = 20 at R = 1.25 delta: err 8.5e-6, 202 nodes.
  - rho = pi/32 needs N = 22-24.
- **Locked (rho, R, N) = (pi/24, pi/128, 18).** The error enters the A110 chord lemma as E_B += (s^2/8)(err_0 + err_1) <= 3.01e-4 x 1.43e-4 = **4.3e-8** in each of PP/PQ/QQ.
- Against the A122 1D curvature surplus +3.060e-7 (2.45x headroom), that leaves a projected margin of about +2.6e-7. This projection is numeric until the 2D Taylor coefficients are certified.

**4. Resumable 2D node evaluator a125_dft2d.py (rigorous* (float64) node outputs; U(1)-false).**
- node() is copied verbatim from a122_dft1d.py. Torus point p = m0 N + m1, with z_j = t_j* + R exp(2 pi i m_j / N).
- **Conjugate symmetry** F(conj z) = F(z)^* (Hermitian Fourier pairs): only the canonical points p <= conj(p) are evaluated, which gives N^2/2 + 2 = 164 nodes.
- **Disk constraint (new catch).** The pass1 A-files are 456 MB per torus point, so the full N = 18 grid (324 points, about 148 GB) cannot be staged at once. Each batch therefore stages only its nodes plus their conjugates, at about 40 s per 46 points. It writes H{p}r/H{p}i (60 MB each) and a nodes.jsonl manifest to /tmp/ym35/a125/nodes, then deletes its A-files. Resuming skips the nodes already in the manifest.
- **Check:** A122 node 2 (complex z0 on the pi/16 circle), re-evaluated through this code path, matches the A122 H2r/H2i to **5.0e-17 / 7.9e-18** (reference sizes 8.3e-4 / 1.3e-5). Wall time 23.2 s per node.
- **Batch 1 (canonical ranks 0-24, 24 nodes):** 24 nodes (p = 0-9 and 18-31) were evaluated in 789 s wall (mean 27.3 s per node). Across them: min Re lam0 = 1.7368, Perron gap >= 0.9413, max |other eigenvalue| <= 0.7961, eigen-residual <= 6.8e-15, P0 idempotence error <= 2.2e-15, [T, P0] error <= 8.2e-16, G asymmetry <= 2.2e-19 (all rigorous* (float64) node diagnostics). A-files were deleted after the batch. The manifest is in a125_dft2d_batch1.json.
- Resume command for Addendum 126: cd computations/p2opp_tail_s4_2026_12_10/a18 && ./run18.sh a125_b2 a125_dft2d.py batch 18 'math.pi/128' 24 164. That is about 140 nodes, roughly 77 (about 32.9 s per node including staging) min, and it can be split into passes. After it, the 2D DFT coefficients chat_n (N x N), their Cholesky-certified ||.||_B norms and the sec. 3 error term are to be plugged into the A110 lemma with the A118-shifted (m, Lambda).

**5. Status.**
- **C1 is unchanged:** +3.060e-7 (A122 1D midpoint) or +2.945e-7 (A118). Corners are rigorous* and the curvature sup is still numeric until the 164-node 2D DFT is complete and certified.
- New rigorous* inputs: M(pi/24) <= 1.065e3, M(pi/32) <= 292.5, and the PSD Perron-block centres.
