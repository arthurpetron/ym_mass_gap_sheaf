/-
**Pinned half, pattern P4adj: arithmetic witness only.**

Pattern P4adj (four faces pinned, the complement two adjacent faces; one dynamic link,
per-step potential `D_θ(W) = f(W) f(b_θ W)`, kinetic kernel `K` at `w = 779/1000`).
The off-line certificate (`ladder_wt/scripts/pinned_half_2026_11_30/base/cert_p4`,
independent checker `check_p4.py`, "ALL CHECKS PASSED") certifies
`min ρ ≥ ρ* = 3903/250000`, hence the Birkhoff contraction
`τ(K D_θ K) ≤ (1-ρ*)/(1+ρ*)` for every class angle `θ ∈ [0,π]`, and
`η = τ² ≤ ((250000-3903)/(250000+3903))² ≤ 958/1000`.

This module formalises **only the final rational inequality** (`p4adj_eta`) and the
algebraic step "τ-bound ⇒ τ² ≤ 958/1000" (`p4adj_eta_of_tau`).  The cubature /
floating-point stage of the certificate (truncation tails, sup f, log-Lipschitz
constant, leaf cover of `[0,π] ×` half-sphere, float evaluation of the cross-ratio
bound at leaves) is **trusted and not formalised**; it is recorded as the named
hypothesis `P4adjTauBound_TRUSTED` (a `Prop`, not an axiom).

The exact-rational follow-up (coverage, L_k max, Lipschitz/truncation chain)
is in `PinnedHalfP4adjCert.lean`.  The float stage (cubature of G_8, the 5000
L_k values, the 20480 leaf minima) is a docs-only residual, script-checked by
`check_p4.py` and not formalised in Lean.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  Tag: U(1)-irrelevant (pure arithmetic).
-/

namespace YMGap.RG.PinnedHalfP4adj

/-- **Arithmetic witness**: `((1-ρ*)/(1+ρ*))² ≤ 958/1000` for `ρ* = 3903/250000`. -/
theorem p4adj_eta : 1000 * (250000 - 3903)^2 ≤ 958 * (250000 + 3903)^2 := by decide

/-- **Trusted stage (not formalised).**  For a parameter type `Θ` of class angles
`θ ∈ [0,π]` and the Birkhoff contraction coefficient `τ(K D_θ K)` of the P4adj two-step
kernel written as a nonnegative rational `num/den`, the certificate asserts
`τ(K D_θ K) ≤ (1-ρ*)/(1+ρ*) = (250000-3903)/(250000+3903)` for every `θ`
(equivalently: the certified minimal cross-ratio ratio satisfies `ρ ≥ 3903/250000`). -/
def P4adjTauBound_TRUSTED (Θ : Type) (tau : Θ → Nat × Nat) : Prop :=
  ∀ θ : Θ, 0 < (tau θ).2 ∧ (tau θ).1 * (250000 + 3903) ≤ (250000 - 3903) * (tau θ).2

theorem sq_le_sq_of_le {a b : Nat} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two]
  exact Nat.mul_le_mul h h

/-- From the trusted τ-bound: `η = τ² ≤ 958/1000` for every `θ`. -/
theorem p4adj_eta_of_tau {Θ : Type} {tau : Θ → Nat × Nat}
    (h : P4adjTauBound_TRUSTED Θ tau) (θ : Θ) :
    1000 * (tau θ).1 ^ 2 ≤ 958 * (tau θ).2 ^ 2 := by
  obtain ⟨_, hb⟩ := h θ
  have h2 : ((tau θ).1 * 253903) ^ 2 ≤ (246097 * (tau θ).2) ^ 2 := sq_le_sq_of_le hb
  rw [Nat.mul_pow, Nat.mul_pow] at h2
  have hB : 0 < 253903 ^ 2 := by decide
  apply Nat.le_of_mul_le_mul_left _ hB
  calc 253903 ^ 2 * (1000 * (tau θ).1 ^ 2)
      = 1000 * ((tau θ).1 ^ 2 * 253903 ^ 2) := by
        rw [Nat.mul_comm (253903 ^ 2), Nat.mul_assoc, Nat.mul_comm ((tau θ).1 ^ 2)]
    _ ≤ 1000 * (246097 ^ 2 * (tau θ).2 ^ 2) := Nat.mul_le_mul_left _ h2
    _ = (1000 * 246097 ^ 2) * (tau θ).2 ^ 2 := by rw [Nat.mul_assoc]
    _ ≤ (958 * 253903 ^ 2) * (tau θ).2 ^ 2 := Nat.mul_le_mul_right _ p4adj_eta
    _ = 253903 ^ 2 * (958 * (tau θ).2 ^ 2) := by
        rw [Nat.mul_comm 958, Nat.mul_assoc]

end YMGap.RG.PinnedHalfP4adj

#check @YMGap.RG.PinnedHalfP4adj.p4adj_eta
#check @YMGap.RG.PinnedHalfP4adj.P4adjTauBound_TRUSTED
#check @YMGap.RG.PinnedHalfP4adj.p4adj_eta_of_tau
#print axioms YMGap.RG.PinnedHalfP4adj.p4adj_eta
#print axioms YMGap.RG.PinnedHalfP4adj.sq_le_sq_of_le
#print axioms YMGap.RG.PinnedHalfP4adj.p4adj_eta_of_tau
