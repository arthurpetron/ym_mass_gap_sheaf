/-
# W = 1 base factor: the exact-rational part of `certificate_C46_t6.json` (kernel-checked)

**Label: PROVED by kernel computation (`decide`) — exact-rational facts only.  U(1)-true (the
certificate method uses no non-abelian feature; the matched U(1) at width 1 is gapped too).  NOT gap
evidence beyond the finite width-1 cube; NOT a claim about any operator by itself.**

Source: branch `ladder-math-2026-11-30` (f0e44584), `audits/LADDER-INPUTS-2026-11-30.md` §4.2 and
`scripts/w1cert/certificate_C46_t6.json` (C = 46, t0 = 6, n = 322 spin networks).  Every constant
below is the certificate's exact rational string, verbatim.

What this module checks (all by `decide`, i.e. by kernel evaluation of `Q'` integer
cross-multiplication; no `native_decide`, no `ofReduceBool`):

* the face-truncation constants: the finite part of the character tail
  `eps_t0 ≥ Σ_{t=7}^{11} (t+1)² wᵗ⁽ᵗ⁺²⁾ + 2·(13)² w¹⁶⁸`, the finite ratio checks
  `2·term(t+1) ≤ term(t)` for `12 ≤ t < 46`, `ρ·fmin ≥ eps_t0`, `0 ≤ ρ < 1`;
* the sup-norm bound `Mmax ≥ f_{≤6}(1)⁶ = (Σ_{t≤6} (t+1)² wᵗ⁽ᵗ⁺²⁾)⁶`;
* the high-spin block `d ≥ w^{C'}·Mmax` at `C' = 48`, `β² ≥ λ0(A)_upper·d`, `θ = 199/200`;
* the block combination `λ1(S≤) ≤ max(λ1(A) + θβ, d + β/θ)` in division-free form, and the block
  ordering `d + β/θ ≤ λ0(A) + θβ`;
* the final chain `ratio·l0·(1−ρ)⁶ ≥ λ1(S≤)·(1+ρ)⁶`, `ratio⁴ ≤ eta ≤ 337/100000`, and the same
  inequality in the reciprocal form used by the spectral chain (`W1CertLadder`).

What it does NOT check (named, see `W1CertLadder`): the 322×322 float matrix `M~` and its
entrywise error bound (`ε_M`, `eps_M² ≥ Σ Er²`), the Rayleigh lower bound and the two PSD
(dyadic-Cholesky + Gershgorin) certificates that produce `l0`, `u0`, `mu1`; the enumeration of the
322 networks and `C' = 48`; the infinite part of the character tail; `fmin` on SU(2) (a 3·10⁶-point
grid with a Lipschitz allowance); and every operator inequality.  These were checked exactly in
Python (`check_certificate.py`, ALL PASS) but not in Lean.

Note: the certificate's `ε_M = 63650503257/5·10¹⁹ ≈ 1.27301·10⁻⁹`; the audit's rounded
"`ε_M ≤ 1.27e-9`" is slightly too small — the true statement is `ε_M ≤ 1.2731·10⁻⁹`
(`epsM_le`, and `epsM_not_le_127` records the rounding).

Mathlib-free; constructive; axioms within `propext`, `Quot.sound` (here: none expected beyond them).
-/

import YMGap.Constructive.Geometric

namespace YMGap.RG.W1Cert

set_option autoImplicit false
set_option maxRecDepth 200000

open YMGap.Constructive

/-! ## Certificate constants (verbatim from `certificate_C46_t6.json`) -/

/-- `w = 779/1000`. -/
def wQ : Q' := Q'.mkPos 779 1000 (by decide)
/-- `θ = 199/200`. -/
def theta : Q' := Q'.mkPos 199 200 (by decide)
/-- `ε_M` (Frobenius bound of the entrywise float error of `M~`; Python-checked, not here). -/
def epsM : Q' := Q'.mkPos 63650503257 50000000000000000000 (by decide)
/-- `l0`: lower bound for `λ0(A)` (Rayleigh quotient with `ε_M` correction; Python-checked). -/
def l0 : Q' := Q'.mkPos 356580292229455028860094009413 250000000000000000000000000000 (by decide)
/-- `mu1`: upper bound for `λ1(A)` (PSD certificate with deflation; Python-checked). -/
def mu1 : Q' := Q'.mkPos 26974736 463489983 (by decide)
/-- `u0`: upper bound for `λ0(A)` (PSD certificate; Python-checked). -/
def u0 : Q' := Q'.mkPos 811980654 569258387 (by decide)
/-- `eps_t0`: bound for `sup |f − f_{≤6}|`. -/
def epsT0 : Q' := Q'.mkPos 9570339916411807597408239 1000000000000000000000000000000 (by decide)
/-- `fmin`: lower bound for `f` on SU(2) (grid-checked in Python, not here). -/
def fmin : Q' := Q'.mkPos 1092056842420496348885958671 125000000000000000000000000000 (by decide)
/-- `ρ` (face truncation). -/
def rho : Q' := Q'.mkPos 136931115107976641162527163 125000000000000000000000000000 (by decide)
/-- `Mmax ≥ ‖M_{≤6}‖ = f_{≤6}(1)⁶`. -/
def Mmax : Q' := Q'.mkPos 4480951453937279490567741840572071 500000000000000000000000000000 (by decide)
/-- `C' = 48`: the least `c(σ) > 46` over admissible cube labellings (Python enumeration). -/
def Cprime : Nat := 48
/-- `d`: high-spin block bound. -/
def dBlk : Q' := Q'.mkPos 5574400947293410421502828419 100000000000000000000000000000 (by decide)
/-- `β`: off-diagonal block bound. -/
def beta : Q' := Q'.mkPos 28197929699263867691 100000000000000000000 (by decide)
/-- Upper bound for `λ1(S_{≤6})`. -/
def lam1St : Q' := Q'.mkPos 10598133995546737142083955489 31250000000000000000000000000 (by decide)
/-- Upper bound for `λ1(S)/λ0(S)`. -/
def ratio : Q' := Q'.mkPos 240918986721565538139960075311 1000000000000000000000000000000 (by decide)
/-- Upper bound for `ratio⁴`. -/
def etaUp : Q' := Q'.mkPos 336886890738915895399312849 100000000000000000000000000000 (by decide)
/-- The rounded certified factor `η(1) ≤ 337/100000`. -/
def etaR : Q' := Q'.mkPos 337 100000 (by decide)

/-- Character-series term `(t+1)² w^{t(t+2)}` (the value at `U = 1` of the `t`-th heat-kernel
coefficient times the character `χ_t(1) = t+1`). -/
def term (t : Nat) : Q' := Q'.ofNat ((t + 1) * (t + 1)) * wQ ^ (t * (t + 2))

/-- Reciprocal of a rational with positive numerator: `den/num` (definitional; the eqv with the
true reciprocal is checked by `decide` where used). -/
def recipPos (q : Q') : Q' := ⟨(q.den : Int), q.num.toNat - 1⟩

/-- `1/(1−ρ)⁶`. -/
def cInv : Q' := recipPos (((1 : Q') - rho) ^ 6)
/-- `1/(1+ρ)⁶`. -/
def pInv : Q' := recipPos (((1 : Q') + rho) ^ 6)


/-! ## The spin-network count and `C' ≥ 48` (kernel enumeration) -/

/-- Cube edges in `certify.py`'s order (vertex `4x+2y+z`, edge `v → v+e_d` for `v_d = 0`):
`(0,4) (0,2) (0,1) (1,5) (1,3) (2,6) (2,3) (3,7) (4,6) (4,5) (5,7) (6,7)`.  `cubeDoneAt i` lists the
edge-index triples of the vertices whose three edges are all assigned once edge `i` is assigned. -/
def cubeDoneAt : Nat → List (Nat × Nat × Nat)
  | 2 => [(0, 1, 2)]
  | 4 => [(2, 3, 4)]
  | 6 => [(1, 5, 6)]
  | 7 => [(4, 6, 7)]
  | 9 => [(0, 8, 9)]
  | 10 => [(3, 9, 10)]
  | 11 => [(5, 8, 11), (7, 10, 11)]
  | _ => []

/-- Admissibility of doubled spins at a trivalent vertex: parity and triangle inequalities. -/
def admB (a b c : Nat) : Bool :=
  (a + b + c) % 2 == 0 && decide (a ≤ b + c) && decide (b ≤ a + c) && decide (c ≤ a + b)

def vertOK (acc : List Nat) (i : Nat) : Bool :=
  (cubeDoneAt i).all fun t => admB (acc.getD t.1 0) (acc.getD t.2.1 0) (acc.getD t.2.2 0)

/-- Depth-first count of admissible labellings with `c = Σ s(s+2) ≤ C`, split as
`(#{c ≤ 46}, #{46 < c})`. -/
def cubeCount (C : Nat) : Nat → List Nat → Nat → Nat × Nat
  | 0, _, tot => if tot ≤ 46 then (1, 0) else (0, 1)
  | k + 1, acc, tot =>
    (List.range 8).foldl (fun (s : Nat × Nat) x =>
      if tot + x * (x + 2) ≤ C then
        if vertOK (acc ++ [x]) acc.length then
          let r := cubeCount C k (acc ++ [x]) (tot + x * (x + 2))
          (s.1 + r.1, s.2 + r.2)
        else s
      else s) (0, 0)

/-- **Network count and `C' ≥ 48` (PROVED, kernel enumeration):** the admissible doubled-spin
labellings of the cube graph with `c ≤ 47` are exactly `322` with `c ≤ 46` and NONE with `c = 47`;
so every high-spin network has `c ≥ 48 = C'` (the exponent in `dBlk_ge`).  (Spins `s ≤ 7`
suffice since `8·10 > 47`.)  This matches `n = 322` and `C' = 48` of the certificate; that the
certificate's network LIST is this set is checked in Python only. -/
theorem cube_count_C47 : cubeCount 47 12 [] 0 = (322, 0) := by decide

/-! ## Kernel-checked facts -/

/-- `ε_M ≤ 1.2731·10⁻⁹` (exact value `≈ 1.27301·10⁻⁹`). -/
theorem epsM_le : epsM ≤ Q'.mkPos 12731 10000000000000 (by decide) := by decide
/-- The audit's rounded `1.27·10⁻⁹` is NOT an upper bound for the certificate's `ε_M`. -/
theorem epsM_not_le_127 : ¬ (epsM ≤ Q'.mkPos 127 100000000000 (by decide)) := by decide

/-- Sanity: `mu1 < l0 ≤ u0`. -/
theorem mu1_lt_l0 : mu1 < l0 := by decide
theorem l0_le_u0 : l0 ≤ u0 := by decide

/-- Finite part of the character tail: `eps_t0 ≥ Σ_{t=7}^{11} term t + 2·term 12`. -/
theorem epsT0_ge_tail :
    term 7 + term 8 + term 9 + term 10 + term 11 + Q'.ofNat 2 * term 12 ≤ epsT0 := by decide

/-- Finite ratio checks `2·term(t+1) ≤ term t` for `12 ≤ t < 46`. -/
theorem term_ratio_finite :
    ((List.range 34).all fun i => decide (Q'.ofNat 2 * term (i + 13) ≤ term (i + 12))) = true := by
  decide

/-- `ρ·fmin ≥ eps_t0`, i.e. `ρ ≥ eps_t0/fmin`. -/
theorem rho_mul_fmin_ge : epsT0 ≤ rho * fmin := by decide
theorem rho_nonneg : (0 : Q') ≤ rho := by decide
theorem rho_lt_one : rho < 1 := by decide
theorem fmin_pos : (0 : Q') < fmin := by decide

/-- `Mmax ≥ f_{≤6}(1)⁶`. -/
theorem Mmax_ge :
    (term 0 + term 1 + term 2 + term 3 + term 4 + term 5 + term 6) ^ 6 ≤ Mmax := by decide

/-- `d ≥ w^{C'}·Mmax` with `C' = 48`. -/
theorem dBlk_ge : wQ ^ Cprime * Mmax ≤ dBlk := by decide

/-- `β² ≥ u0·d` (so `β ≥ √(λ0(A)·d)` whenever `λ0(A) ≤ u0`). -/
theorem beta_sq_ge : u0 * dBlk ≤ beta * beta := by decide

/-- `λ1(S≤)` bound, first branch: `mu1 + θβ ≤ lam1St`. -/
theorem lam1St_ge_low : mu1 + theta * beta ≤ lam1St := by decide

/-- `λ1(S≤)` bound, second branch (division-free `d + β/θ ≤ lam1St`): `θd + β ≤ θ·lam1St`. -/
theorem lam1St_ge_high : theta * dBlk + beta ≤ theta * lam1St := by decide

/-- Block ordering (division-free `d + β/θ ≤ l0 + θβ`): the top eigenvalue stays in the low block. -/
theorem block_ordering : theta * dBlk + beta ≤ theta * (l0 + theta * beta) := by decide

/-- Final chain, division-free: `lam1St·(1+ρ)⁶ ≤ ratio·l0·(1−ρ)⁶`. -/
theorem ratio_chain :
    lam1St * ((1 : Q') + rho) ^ 6 ≤ ratio * l0 * ((1 : Q') - rho) ^ 6 := by decide

/-- The reciprocals are correct: `cInv·(1−ρ)⁶ ≃ 1`, `pInv·(1+ρ)⁶ ≃ 1`, both positive. -/
theorem cInv_eqv : (cInv * ((1 : Q') - rho) ^ 6).eqv 1 := by decide
theorem pInv_eqv : (pInv * ((1 : Q') + rho) ^ 6).eqv 1 := by decide
theorem cInv_nonneg : (0 : Q') ≤ cInv := by decide
theorem pInv_nonneg : (0 : Q') ≤ pInv := by decide

/-- Final chain in the reciprocal form used by `W1CertLadder`: `cInv·lam1St ≤ (ratio·pInv)·l0`. -/
theorem ratio_chain_recip : cInv * lam1St ≤ ratio * pInv * l0 := by decide

theorem ratio_nonneg : (0 : Q') ≤ ratio := by decide

/-- `ratio⁴ ≤ eta_upper < 337/100000`. -/
theorem ratio_pow4_le_etaUp : ratio * ratio * (ratio * ratio) ≤ etaUp := by decide
theorem etaUp_lt_etaR : etaUp < etaR := by decide
theorem ratio_pow4_le_etaR : ratio * ratio * (ratio * ratio) ≤ etaR := by decide

/-- Margins: `337/100000 < 1/5` and `< 958/1000`. -/
theorem etaR_lt_fifth : etaR < Q'.mkPos 1 5 (by decide) := by decide
theorem etaR_lt_958 : etaR < Q'.mkPos 958 1000 (by decide) := by decide

/-- **The whole exact-rational post-matrix chain of `certificate_C46_t6.json` (PROVED, kernel).** -/
theorem w1cert_rational_chain :
    (term 7 + term 8 + term 9 + term 10 + term 11 + Q'.ofNat 2 * term 12 ≤ epsT0) ∧
    epsT0 ≤ rho * fmin ∧ rho < 1 ∧
    (term 0 + term 1 + term 2 + term 3 + term 4 + term 5 + term 6) ^ 6 ≤ Mmax ∧
    wQ ^ Cprime * Mmax ≤ dBlk ∧ u0 * dBlk ≤ beta * beta ∧
    mu1 + theta * beta ≤ lam1St ∧ theta * dBlk + beta ≤ theta * lam1St ∧
    theta * dBlk + beta ≤ theta * (l0 + theta * beta) ∧
    lam1St * ((1 : Q') + rho) ^ 6 ≤ ratio * l0 * ((1 : Q') - rho) ^ 6 ∧
    ratio * ratio * (ratio * ratio) ≤ etaR :=
  ⟨epsT0_ge_tail, rho_mul_fmin_ge, rho_lt_one, Mmax_ge, dBlk_ge, beta_sq_ge, lam1St_ge_low,
    lam1St_ge_high, block_ordering, ratio_chain, ratio_pow4_le_etaR⟩

end YMGap.RG.W1Cert
#print axioms YMGap.RG.W1Cert.cube_count_C47
#print axioms YMGap.RG.W1Cert.epsM_le
#print axioms YMGap.RG.W1Cert.epsM_not_le_127
#print axioms YMGap.RG.W1Cert.mu1_lt_l0
#print axioms YMGap.RG.W1Cert.l0_le_u0
#print axioms YMGap.RG.W1Cert.epsT0_ge_tail
#print axioms YMGap.RG.W1Cert.term_ratio_finite
#print axioms YMGap.RG.W1Cert.rho_mul_fmin_ge
#print axioms YMGap.RG.W1Cert.rho_nonneg
#print axioms YMGap.RG.W1Cert.rho_lt_one
#print axioms YMGap.RG.W1Cert.fmin_pos
#print axioms YMGap.RG.W1Cert.Mmax_ge
#print axioms YMGap.RG.W1Cert.dBlk_ge
#print axioms YMGap.RG.W1Cert.beta_sq_ge
#print axioms YMGap.RG.W1Cert.lam1St_ge_low
#print axioms YMGap.RG.W1Cert.lam1St_ge_high
#print axioms YMGap.RG.W1Cert.block_ordering
#print axioms YMGap.RG.W1Cert.ratio_chain
#print axioms YMGap.RG.W1Cert.cInv_eqv
#print axioms YMGap.RG.W1Cert.pInv_eqv
#print axioms YMGap.RG.W1Cert.cInv_nonneg
#print axioms YMGap.RG.W1Cert.pInv_nonneg
#print axioms YMGap.RG.W1Cert.ratio_chain_recip
#print axioms YMGap.RG.W1Cert.ratio_nonneg
#print axioms YMGap.RG.W1Cert.ratio_pow4_le_etaUp
#print axioms YMGap.RG.W1Cert.etaUp_lt_etaR
#print axioms YMGap.RG.W1Cert.ratio_pow4_le_etaR
#print axioms YMGap.RG.W1Cert.etaR_lt_fifth
#print axioms YMGap.RG.W1Cert.etaR_lt_958
#print axioms YMGap.RG.W1Cert.w1cert_rational_chain
