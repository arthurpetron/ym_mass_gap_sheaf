# P2opp: slice conjecture away from the slice, and the truncation tail (2026-12-02)

Follows `P2OPP-BIRKHOFF-SHARP-2026-12-01.md` (§7, §8.5, §9). Code and results: `computations/p2opp_slice_tail_2026_12_02/`.
Model as before: static twist, P2opp ring, PW s≤2, w = 0.779, B = K(MK)^7, h = Σ_{k≥1}|s_k/s0||u_k|²/|u0|² (+ dropped-mode tail).
**U(1) tags:** every statement below is U(1)-true (charge sectors, positivity, moment/SOS arguments contain nothing non-abelian),
except where the SU(2) moment basis (Y_{t,a,b}, t ≤ 4) is used: the *method* is generic, the *numbers* are SU(2)-specific.

## 0. Summary
| item | status |
|---|---|
| A1 Gram/moment reformulation of "h ≤ c on a set" (lemma) | proved (elementary) |
| A2 single-link moment relaxation is exact (9 test points, gap ≤ 8e-10) | numeric |
| A3 two-link moment relaxation is exact (3 test points, gap ≤ 1e-8) | numeric |
| A4 sup h over "two links on the slice, two links free" = slice max (all 6 pairs; families with one fixed + one circle link) | numeric (SCS) |
| A5 family certificate (one SDP, no grid) for {links 2,3 on slice, links 0,1 arbitrary}, centre twist | see §3 |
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
