# PLUMB (2026-12-01): BASE/IF first Lean slices (`plumb-baseif-2026-12-01`)

Branch `plumb-baseif-2026-12-01`, cut from origin/main `f574ae69` (verified).
Plan: `audits/PLAN-BASE-IF-P2OPP-2026-12-01.md` (28d014f3).  Mathlib-free;
axioms ⊆ {propext, Quot.sound}; no sorry / native_decide / Classical.choice;
no omega / simpa.  Nothing pushed.  Builds: box only, `lean -s 65536 -M 8192 -j 1`.

## Slice a — P4adj exact-rational interval certificate

**Status.** `PinnedHalfP4adj.P4adjTauBound_TRUSTED` is on main (commit `80191ab9`);
it was not only on the unpushed pinned branch.  This slice adds a kernel-checked
rational interval certificate for the exact-rational part of `check_p4.py`.
The float stage is a **docs-only residual**, script-checked by `check_p4.py`
(and the generator), not a Lean hypothesis.  This slice does **not** discharge
`P4adjTauBound_TRUSTED` as a bound on the true `τ(θ)`.

**Files.**
- `scripts/plumb_baseif_2026_12_01/gen_p4adj_interval.py` — re-derives tails, Fmax,
  5000-interval L_k (same formulae as `check_p4.py`), slack-adjusts the 20480 leaf
  ρ̂ from `p4_certificate.json`, emits Lean numerals.
- `lean/YMGap/RG/PinnedHalfP4adjData.lean` (generated numerals).
- `lean/YMGap/RG/PinnedHalfP4adjCert.lean` (kernel-checked theorems).

**Exact Lean statements.**
- `nLeaves_factor : nLeaves = nTheta * nFaces * nX * nX` (and `= 20480`).
- `E_eq`, `loss_eq`, `kerr_eq`, `factor_eq` — generated numerals equal the
  checker formulae, cleared denominators.
- `lk_max_le : lkUpMax * Lkd ≤ Lkn * lkUpDen`.
- `p4adj_rho_star_arith : rhoMinNum * factorn * rhoStard ≥ rhoStarn * rhoDen * factord`.
- `p4adj_tau_const_witness : P4adjTauBound_TRUSTED Unit (fun _ => (tauN, tauD))`
  — arithmetic on the generator's rational outputs, **not** a bound on the true `τ(θ)`.
- `p4adj_eta_const_witness : 1000 * tauN ^ 2 ≤ 958 * tauD ^ 2`
  — same caveat.

**#print axioms.** `p4adj_eta_const_witness`: `[propext]`.  All other printed
declarations of this slice: no axioms.  ⊆ {propext, Quot.sound}; none gained.

**DOCS-ONLY residual.** The float stage (cubature of `G_8`, the 5000 L_k values,
the 20480 leaf minima, and the float mins `gmin`/`dmin`) is not formalised and
is not packaged as a Lean `Prop`.  It is only script-checked by `check_p4.py`
(and `gen_p4adj_interval.py`, same formulae).  A kernel `decide +kernel` fold
over the 5000 / 20480 arrays hits the 8 GiB cap (elaborator can reduce a
1280-leaf block; the kernel cannot within `-M 8192`).  This matches PINNED-HALF
§13.4 ("too large for decide").  This slice does not attempt a chunked kernel check.

**U(1) tag.** U(1)-true (positivity, heat-kernel Lipschitz, Cauchy–Schwarz;
the arithmetic is group-blind).

**Grep.** omega / simpa / grind / aesop / Classical / sorry / native_decide /
simp? / simp_all / linarith / norm_num = 0.  `set_option maxRecDepth 400000`
in the data/cert files; `decide +kernel` on the numeral identities.

**Build stats** (box, `lean -s 65536 -M 8192 -j 1`):
| file | wall | user | peak RSS |
|---|---|---|---|
| PinnedHalfP4adjData | 0.36 s | 0.22 s | 434 MiB |
| PinnedHalfP4adj (docstring only) | 0.35 s | 0.23 s | 435 MiB |
| PinnedHalfP4adjCert | 0.34 s | 0.24 s | 440 MiB |

Existing statements in `PinnedHalfP4adj.lean` were not changed, except a
module-doc addendum pointing at the cert file and recording the docs-only residual.

## Slice b — rational one-step cone / Lorentz lemma

**Status.** Decide-free cleared-denominator arithmetic for “a nonnegative matrix
mapping a Lorentz cone of aperture `κ` into the subcone of aperture `τ κ`
contracts by `τ`”.  Conditional on the mapping inequality `mappedLe` and the
open-cone inequality `coneOpen` (inputs not proved here).

**Files.** `lean/YMGap/RG/LorentzStep.lean`.

**Exact Lean statements.**
- `coneOpen c0n c0d bn bd kn kd : Prop := bn * kn * c0d < c0n * bd * kd`.
- `mappedLe c0n c0d bn bd rn rd kn kd tn td : Prop :=
    (bn * rd * kd + rn * kn * bd) * (td * kd) * (c0d * bd * kd)
      ≤ (bd * rd * kd) * (tn * kn) * (c0n * bd * kd - bn * kn * c0d)`.
- `apertureLe` and `contractionLe` are definitionally `mappedLe`.
- `lorentz_step ... (_hc0 : 0 < c0d) ... (_hopen : coneOpen ...) (hmap : mappedLe ...) : apertureLe ...`.
- `lorentz_step_iff ... : mappedLe ... ↔ apertureLe ...`.
- `lorentz_contraction ... : contractionLe ...`.

**#print axioms.** All three printed theorems: no axioms.

**OPEN / residual.** None as arithmetic.  The numerical inputs `(b,r,c0,κ,τ)` of a
concrete transfer map are not supplied.

**U(1) tag.** U(1)-true (pure ordered-field arithmetic).

**Grep.** omega / simpa / Classical / sorry / native_decide = 0.

**Build stats** (box, `lean -s 65536 -M 8192 -j 1`):
| file | wall | user | peak RSS |
|---|---|---|---|
| LorentzStep | 0.31 s | 0.19 s | 434 MiB |

## Slice c — penalised tree_pinned

**Status.** Abstract min-induction with a bounded multiplicative penalty per
glue, in factor form.  Conditional on `OPEN_BASE` and `OPEN_IF`.

**Files.** `lean/YMGap/RG/TreePinnedPenalised.lean`.

**Exact Lean statements.**
- `structure RN` (`n / d` with `0 < d`); `le`, `mul`, `one`, `max'`.
- `inductive GlueTree | leaf | glue`.
- `structure PenalisedModel` with `Fac`, `IFac`, `pen`, `pen_ge_one`,
  `fac_mono`, `ifac_mono`, and
  `step : ∀ l r a, Fac l a → Fac r a → IFac l r a → Fac (glue l r) (a.mul (pen l r))`.
- `OPEN_BASE M a0 := M.Fac GlueTree.leaf a0`.
- `OPEN_IF M a0 := ∀ l r, M.IFac l r a0`.
- `accum M leaf = RN.one`;
  `accum M (glue l r) = (max' (accum M l) (accum M r)).mul (M.pen l r)`.
- `accum_ge_one (M) : ∀ t, RN.one.le (accum M t)`.
- `tree_pinned_penalised (M) (a0) (hb : OPEN_BASE M a0) (hi : OPEN_IF M a0) :
    ∀ t, M.Fac t (a0.mul (accum M t))`.

**#print axioms.** `tree_pinned_penalised`, `accum_ge_one`: `[propext]`.

**OPEN / residual.** `OPEN_BASE`, `OPEN_IF` (named hypotheses).  No wiring yet
to `PinnedLadderModel` / R1-w.

**U(1) tag.** U(1)-true as an implication (pure order/arithmetic).

**Grep.** omega / simpa / Classical / sorry / native_decide = 0.

**Build stats** (box, `lean -s 65536 -M 8192 -j 1`):
| file | wall | user | peak RSS |
|---|---|---|---|
| TreePinnedPenalised | 0.50 s | 0.38 s | 452 MiB |

## Slice d — half-block cosine bound

**Status.** Cleared Nat form of the half-block Hilbert cross-ratio bound
`CR ≤ 1/ρ_min²`, from Cauchy–Schwarz and a cosine lower bound.  Conditional
on `RhoLower`.

**Files.** `lean/YMGap/RG/HalfBlockCosine.lean`.

**Exact Lean statements.**
- `dot n a b := sum_{i<n} a i * b i`; `nsq n a := sum_{i<n} a i * a i`.
- `cauchy_schwarz n a b : dot n a b * dot n a b ≤ nsq n a * nsq n b`.
- `le_of_sq_le {a b} : a * a ≤ b * b → a ≤ b`.
- `RhoLower ρn ρd NL NR B :=
    ∀ x y, ρn * ρn * NL x * NR y ≤ ρd * ρd * B x y * B x y`.
- `CrossRatioLe ρn ρd B x y x' y' :=
    B x y * B x' y' * (ρn * ρn) ≤ B x y' * B x' y * (ρd * ρd)`.
- `half_block_cosine_of_rhoLower n L R ρn ρd B
    (hB : ∀ x y, B x y = dot n (L x) (R y))
    (hρ : RhoLower ρn ρd (fun x => nsq n (L x)) (fun y => nsq n (R y)) B)
    (x y x' y') : CrossRatioLe ρn ρd B x y x' y'`.

**#print axioms.** `le_of_sq_le`: no axioms.  `two_mul_le_sq_add`,
`cauchy_schwarz`, `half_block_cosine_of_rhoLower`: `[propext]`.

**OPEN / residual.** `RhoLower` (named hypothesis).  The logarithmic writing
`Δ(B) ≤ −2 log ρ_min` is the same inequality and is not a separate theorem.

**U(1) tag.** U(1)-true (Cauchy–Schwarz; group-blind).

**Grep.** omega / simpa / Classical / sorry / native_decide = 0.

**Build stats** (box, `lean -s 65536 -M 8192 -j 1`):
| file | wall | user | peak RSS |
|---|---|---|---|
| HalfBlockCosine | 0.89 s | 0.78 s | 467 MiB |
