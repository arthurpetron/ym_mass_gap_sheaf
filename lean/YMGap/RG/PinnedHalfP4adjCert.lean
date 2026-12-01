/-
**Pinned half, pattern P4adj: exact-rational interval certificate (slice a).**

Kernel-checks the exact-rational part of the P4adj certificate
(`scripts/pinned_half_2026_11_30/base/cert_p4/check_p4.py` and
`PinnedHalfP4adjData.lean`):

* coverage of the 16 × 5 × 16² = 20480 level-0 cells;
* derived numerals E, loss, kerr, factor (matching the checker formulae);
* the Lipschitz / truncation / slack chain
  `(ρ̂_min / 10^{18}) * factor ≥ ρ_* = 3903/250000`;
* `η = τ² ≤ 958/1000` for `τ = (1-ρ_*)/(1+ρ_*)` (`p4adj_eta`).

The 5000-interval L_k ratios and the 20480 slack-adjusted leaf ρ̂ values are
re-derived by `scripts/plumb_baseif_2026_12_01/gen_p4adj_interval.py` (same
formulae as `check_p4.py`).  A kernel fold over those arrays exceeds the 8 GiB
`decide +kernel` cap; Lean checks the *maximum* short L_k upper bound
(`lk_max_le`) and the chain from the recorded `rhoMinNum`.

The cubature / floating-point evaluation of G_8 at the leaves, the 5000 L_k
values, the 20480 leaf minima, and the global float mins gmin, dmin, are
**not** formalised.  They are a docs-only residual, script-checked by
`check_p4.py` (and the generator, same formulae).  They are not packaged as a
Lean `Prop`.  The theorems `p4adj_tau_const_witness` and
`p4adj_eta_const_witness` are arithmetic on the generator's rational outputs;
they are **not** a bound on the true `τ(θ)` and do not discharge
`P4adjTauBound_TRUSTED`.

Mathlib-free; axioms ⊆ {propext, Quot.sound}; no `omega`/`simpa`/`sorry`/
`native_decide`/`Classical`.  Tag: U(1)-true (positivity, heat-kernel Lipschitz
and Cauchy–Schwarz structure; the arithmetic itself is group-blind).
-/

import YMGap.RG.PinnedHalfP4adjData
import YMGap.RG.PinnedHalfP4adj

namespace YMGap.RG.PinnedHalfP4adj

set_option autoImplicit false
set_option maxRecDepth 400000

open Data

theorem nLeaves_factor : nLeaves = nTheta * nFaces * nX * nX := by decide
theorem nLeaves_val : nLeaves = 20480 := by decide
theorem nLk_val : nLk = 5000 := by decide
/-- The script's short L_k upper bounds have maximum `lkUpMax / lkUpDen`,
    which is `≤ L_k`.  (The 5000 individual interval inequalities are checked
    by `gen_p4adj_interval.py`; a kernel fold over all 5000 exceeds the 8 GiB cap.) -/
theorem lk_max_le : lkUpMax * Lkd ≤ Lkn * lkUpDen := by decide

/-- Truncation defect `E = 4 * eps8_0 * (Fmax + eps8_0)^3`. -/
def Enum : Nat :=
  4 * eps80n * (Fmaxn * eps80d + eps80n * Fmaxd) ^ 3
def Eden : Nat :=
  eps80d * (Fmaxd * eps80d) ^ 3

theorem E_eq : En * Eden = Enum * Ed := by decide +kernel

/-- `loss = 2 * L_k * (√2/nX + √3/nY + π/(2 nTheta))` with the checker's rational majorants. -/
def lossNum : Nat :=
  2 * Lkn * (sq2n * nY * (2 * nTheta) * sq3d * pid
    + sq3n * nX * (2 * nTheta) * sq2d * pid
    + pin * nX * nY * sq2d * sq3d)
def lossDen : Nat :=
  Lkd * nX * nY * (2 * nTheta) * sq2d * sq3d * pid

theorem loss_eq : lossn * lossDen = lossNum * lossd := by decide +kernel

/-- `kerr = (1 - E/gmin) / (1 + E/dmin) * (1 - 1/10^6)`. -/
def kerrNum : Nat :=
  (gminn * Ed - En * gmind) * (dminn * Ed) * 999999
def kerrDen : Nat :=
  (gminn * Ed) * (dminn * Ed + En * dmind) * 1000000

theorem kerr_eq : kerrn * kerrDen = kerrNum * kerrd := by decide +kernel

/-- `factor = kerr / exp_up(loss)` (`exp_up` series evaluated by the generator). -/
def factorNum : Nat := kerrn * expUpd
def factorDen : Nat := kerrd * expUpn

theorem factor_eq : factorn * factorDen = factorNum * factord := by decide +kernel

/-- Slack-adjusted, 10^18-floored minimum leaf ρ̂, times the Lipschitz/truncation
    factor, is at least `ρ_* = 3903/250000`. -/
theorem p4adj_rho_star_arith :
    rhoMinNum * factorn * rhoStard ≥ rhoStarn * rhoDen * factord := by
  decide +kernel

theorem p4adj_tau_arith : tauN * (250000 + 3903) ≤ (250000 - 3903) * tauD := by
  decide

theorem tau_ids : tauN = 250000 - 3903 ∧ tauD = 250000 + 3903 := by decide

/-- Arithmetic on the generator's rational outputs `(tauN, tauD)`: the
    constant pair satisfies `P4adjTauBound_TRUSTED` by the definition of
    `(1-ρ_*)/(1+ρ_*)`.  This is **not** a bound on the true `τ(θ)` and does
    not discharge the trusted float-stage claim. -/
theorem p4adj_tau_const_witness :
    P4adjTauBound_TRUSTED Unit (fun _ => (tauN, tauD)) := by
  intro _
  exact ⟨(by decide : 0 < tauD), p4adj_tau_arith⟩

/-- Arithmetic on the generator's rational outputs: `η = τ² ≤ 958/1000` for
    the constant pair `(tauN, tauD)`.  This is **not** a bound on the true
    `τ(θ)`. -/
theorem p4adj_eta_const_witness :
    1000 * tauN ^ 2 ≤ 958 * tauD ^ 2 :=
  p4adj_eta_of_tau p4adj_tau_const_witness ()

end YMGap.RG.PinnedHalfP4adj

#check YMGap.RG.PinnedHalfP4adj.lk_max_le
#print axioms YMGap.RG.PinnedHalfP4adj.lk_max_le
#check YMGap.RG.PinnedHalfP4adj.nLeaves_factor
#print axioms YMGap.RG.PinnedHalfP4adj.nLeaves_factor
#check YMGap.RG.PinnedHalfP4adj.p4adj_rho_star_arith
#print axioms YMGap.RG.PinnedHalfP4adj.p4adj_rho_star_arith
#check YMGap.RG.PinnedHalfP4adj.E_eq
#print axioms YMGap.RG.PinnedHalfP4adj.E_eq
#check YMGap.RG.PinnedHalfP4adj.loss_eq
#print axioms YMGap.RG.PinnedHalfP4adj.loss_eq
#check YMGap.RG.PinnedHalfP4adj.kerr_eq
#print axioms YMGap.RG.PinnedHalfP4adj.kerr_eq
#check YMGap.RG.PinnedHalfP4adj.factor_eq
#print axioms YMGap.RG.PinnedHalfP4adj.factor_eq
#check YMGap.RG.PinnedHalfP4adj.p4adj_tau_const_witness
#print axioms YMGap.RG.PinnedHalfP4adj.p4adj_tau_const_witness
#check YMGap.RG.PinnedHalfP4adj.p4adj_eta_const_witness
#print axioms YMGap.RG.PinnedHalfP4adj.p4adj_eta_const_witness
#check YMGap.RG.PinnedHalfP4adj.nLeaves_val
#print axioms YMGap.RG.PinnedHalfP4adj.nLeaves_val
#check YMGap.RG.PinnedHalfP4adj.nLk_val
#print axioms YMGap.RG.PinnedHalfP4adj.nLk_val
#check YMGap.RG.PinnedHalfP4adj.p4adj_tau_arith
#print axioms YMGap.RG.PinnedHalfP4adj.p4adj_tau_arith
#check YMGap.RG.PinnedHalfP4adj.tau_ids
#print axioms YMGap.RG.PinnedHalfP4adj.tau_ids
