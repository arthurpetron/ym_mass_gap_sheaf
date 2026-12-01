# PLUMB-W1CERT (2026-11-30): widths 0 and 1 of the width ladder in Lean

Base: origin/main `0d5242ca` (WidthLadder re-based at width 2). Local branch `plumb-w1cert-2026-11-30`, not pushed.
Math source: branch `ladder-math-2026-11-30` (f0e44584), `audits/LADDER-INPUTS-2026-11-30.md` §2.2, §4.2,
`scripts/w1cert/certificate_C46_t6.json` (+ `check_certificate.py`, log `check_C46_t6.log`: ALL PASS).
Every result is **U(1)-TRUE** (plumbing for the small widths; not non-abelian evidence). No chart change.

## Files
- `lean/YMGap/RG/W1CertRational.lean` — imports only `YMGap.Constructive.Geometric`. Kernel `decide` checks.
- `lean/YMGap/RG/W1CertLadder.lean` — imports `WidthLadder`, `W1CertRational`, RC scale lemmas. Named OPEN inputs + PROVED reductions.
- `lean/YMGap.lean` (two import lines), `lean/SORRY_LEDGER.md` (new section). Logs: `audits/plumb_w1cert_2026_11_30/`.

## PROVED, kernel-checked exact rationals (`YMGap.RG.W1Cert`, all by `decide`, no `native_decide`)
Constants are the certificate's rational strings verbatim (`l0, mu1, u0, epsM, epsT0, fmin, rho, Mmax, dBlk, beta,
lam1St, ratio, etaUp`, `etaR = 337/100000`, `theta = 199/200`, `wQ = 779/1000`, `Cprime = 48`);
`term t = (t+1)² · wQ^(t(t+2))`; `cInv = recipPos ((1−rho)^6)`, `pInv = recipPos ((1+rho)^6)`.
- `cube_count_C47 : cubeCount 47 12 [] 0 = (322, 0)` — 322 admissible doubled-spin cube labellings with c ≤ 46, none with c = 47 (so C' ≥ 48). axioms: [propext]
- `epsM_le : epsM ≤ 12731/10^13`; `epsM_not_le_127 : ¬ epsM ≤ 127/10^11` (**the audit's rounded "ε_M ≤ 1.27e-9" is false; ε_M = 1.27301e-9**)
- `mu1_lt_l0`, `l0_le_u0`
- `epsT0_ge_tail : term 7 + … + term 11 + 2·term 12 ≤ epsT0`
- `term_ratio_finite : ((List.range 34).all fun i => decide (2·term (i+13) ≤ term (i+12))) = true`
- `rho_mul_fmin_ge : epsT0 ≤ rho * fmin`, `rho_nonneg`, `rho_lt_one`, `fmin_pos`
- `Mmax_ge : (term 0 + … + term 6)^6 ≤ Mmax`
- `dBlk_ge : wQ ^ Cprime * Mmax ≤ dBlk`
- `beta_sq_ge : u0 * dBlk ≤ beta * beta`
- `lam1St_ge_low : mu1 + theta*beta ≤ lam1St`; `lam1St_ge_high : theta*dBlk + beta ≤ theta*lam1St`
- `block_ordering : theta*dBlk + beta ≤ theta*(l0 + theta*beta)`
- `ratio_chain : lam1St*(1+rho)^6 ≤ ratio*l0*(1−rho)^6`
- `cInv_eqv : (cInv*(1−rho)^6).eqv 1`, `pInv_eqv`, `cInv_nonneg`, `pInv_nonneg`, `ratio_nonneg`
- `ratio_chain_recip : cInv*lam1St ≤ ratio*pInv*l0`
- `ratio_pow4_le_etaUp`, `etaUp_lt_etaR`, `ratio_pow4_le_etaR : ratio*ratio*(ratio*ratio) ≤ etaR`
- `etaR_lt_fifth : etaR < 1/5`, `etaR_lt_958 : etaR < 958/1000`
- `w1cert_rational_chain` — conjunction of the chain steps above.
All `#print axioms`: "does not depend on any axioms", except `cube_count_C47`: [propext].

## Named OPEN hypotheses (Prop defs / one structure; NOT axioms; no sorry) (`YMGap.RG.W1CertLadder`)
- `MatrixBlock_OPEN (lam0A lam1A : RC) := RCle (rq l0) lam0A ∧ RCle lam1A (rq mu1)` — COMPUTED (Python-exact Rayleigh + dyadic-Cholesky/Gershgorin PSD on the 322×322 float matrix M~); rests on (F) the a-priori float error bound and **ε_M** (`‖M~ − P_L M_≤6 P_L‖ ≤ epsM`).
- `BlockSchur_OPEN (lam1A lam1St : RC) := ∀ m q, RCle lam1A (rq m) → m + theta*beta ≤ q → theta*dBlk + beta ≤ theta*q → RCle lam1St (rq q)` — θ-Schur block lemma; operator-norm premises encoded (rational parts kernel-checked above).
- `W1_G1G2_Bridge_OPEN (lam0S lam1S : RC) := ∀ r, 0 ≤ r → RCle lam1S (RCscale r lam0S) → TS779 1 (r*r*(r*r))` — **G1** (repo width-1 B/T = L²(Haar) OS form, T = M^{1/2} K M^{1/2}, fringe links decoupled) + **G2** (carrier dense in gauge-invariant L²), used only through this consequence.
- `structure W1SpectralModel` — RC fields `lam0S lam1S lam0St lam1St lam0A lam1A` and Prop fields `matrix : MatrixBlock_OPEN lam0A lam1A`, `interlace : RCle lam0A lam0St`, `block : BlockSchur_OPEN lam1A lam1St`, `trunc1 : RCle lam1S (RCscale cInv lam1St)`, `trunc0 : RCle (RCscale pInv lam0St) lam0S` (face truncation: needs sup|f − f≤6| ≤ eps_t0 incl. the infinite tail, and f ≥ fmin on SU(2)), `bridge : W1_G1G2_Bridge_OPEN lam0S lam1S`.
- `W1SpectralModel_OPEN : Prop := Nonempty W1SpectralModel`.
- `Width0VacuumNull_OPEN := ∀ y : VacuumComplement (nome_pos 1) (nome_lt_one 1) (width := 0), completedInner … y.val y.val = RCzero` — the repo-side Haar backtracking identity (LADDER-INPUTS §2.2). Not provable here without showing `intrinsicForm` depends only on the evaluated function at width 0 (it is built from the windowed joint-Cauchy construction, which also carries temporal links).

## PROVED reductions (`YMGap.RG.W1CertLadder`), axioms [propext, Quot.sound]
- `rq_le {p q : Q'} (h : p ≤ q) : RCle (rq p) (rq q)` ([propext]); `RCscale_rq (s v) : RCscale s (rq v) = rq (s*v)`
- `w1_ratio_of_model (M : W1SpectralModel) : RCle M.lam1S (RCscale ratio M.lam0S)`
- `TS779_one_of_model (M : W1SpectralModel) : TS779 1 etaR`
- `TS779_one_of_W1Model {η} (hη : etaR ≤ η) (h : W1SpectralModel_OPEN) : TS779 1 η`
- `TS779_zero_of_null (h : Width0VacuumNull_OPEN) (a : Q') : TS779 0 a` (every a, including a = 0)
- `h0_of_Width0 (η) (h : Width0VacuumNull_OPEN) : TS779 0 η`; `h1_of_W1Model {η} (hη : etaR ≤ η) (h : W1SpectralModel_OPEN) : TS779 1 η`
- `hfine_eta_of_from2_w01 (η) (hη : etaR ≤ η) (h2 : ∀ W, 2 ≤ W → TS779 W η) (hW0) (hW1) : hfine_Tmin_779_eta_OPEN η`
- `hfine_eta_of_ladder2_w01 (η η0 δ) (hη) (hbase : LadderBase2_OPEN η0) (hstep : LadderDoublingFrom1_OPEN δ) (hbudget) (hmono : WidthMonoFrom2_OPEN) (hW0) (hW1) : hfine_Tmin_779_eta_OPEN η`
- `T5_of_ladder2_w01 … : hfine_Tmin_779_OPEN`; `hfine_etaV_of_ladder2_w01 … : hfine_Tmin_779_eta_OPEN etaV`

## Subcertificate choice
Kernel-checked: all exact-rational post-matrix steps + the network enumeration (C' ≥ 48, n = 322).
NOT kernel-checked (inside `MatrixBlock_OPEN`): the 322×322 float matrix M~, its error bound, the Rayleigh
quotient and the two PSD certificates (a Lean Rayleigh check would need ~10⁵ dyadic entries as literals; the
PSD checks are O(n³) ≈ 5.5·10⁶ big-integer products — judged too heavy for kernel `decide` this round).
Also not checked: the infinite character tail beyond t = 46, fmin on SU(2), every operator inequality, G1, G2.

## Build (box, Linux x86_64, Lean v4.29.1, direct `lean -s 65536 -M 8192`, LEAN_NUM_THREADS=1, one process)
Dependencies: oleans of the 3400-module closure of `YMGap.RG.WidthLadder`, copied read-only from the Mac's
pushclone `.lake` (tar, no Lean run on the Mac); every source hash in their `.trace` files was verified equal to
Lake's `computeTextFileHash` of the `0d5242ca` sources (3400/3400 match). Lake's own trace check rejects them
(platform/args), so only the two new modules were compiled with `lean` directly.
- `W1CertRational`: wall 34.8 s, user 31.7 s, sys 3.6 s, CPU 102 %, peak RSS 2440 MiB (enumeration dominates; 0.9 s / 486 MiB without it).
- `W1CertLadder`: wall 4.9 s, user 4.2 s, sys 0.5 s, CPU 95 %, peak RSS 1706 MiB.
Root `YMGap.lean` (two import lines added) was NOT rebuilt; no full audit/guard run.
