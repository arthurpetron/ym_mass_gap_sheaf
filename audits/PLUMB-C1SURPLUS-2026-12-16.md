# PLUMB-C1SURPLUS-2026-12-16 — statement layer of the C1 surplus chain (A140, A146–A153)

Job YLP-18. Branch `c1surplus`, parent `c0625097`. Mathlib-free, constructive; `decide +kernel` only (no
`native_decide`), no `sorry`/`admit`/`Classical`/`omega`/`simpa`/`grind`/`by_contra` (code-only grep clean).
Additive only; `AXIOM_AUDIT.md` NOT updated; no lakefile/toolchain change.

**Scope, stated plainly.** This is a *statement layer and plumbing*. It formalises the scalar 2x2 Schur form of
A140/A112 step 6, the exact additive shift composition of A153, and per-layer closure for L1..L5 in which every
numeric certificate input and every convention is an explicit hypothesis. It does NOT prove a mass gap, does not
close the chart, and does not formalise any matrix-level block norm, Peano/curvature estimate, corner LMI, A151
surplus value, or `delta_acc` — those are certified outside Lean and enter as hypotheses.

## Files
- `lean/YMGap/RG/C1SurplusAlg.lean` — class `OCR` (abstract ordered commutative ring, field-free), derived
  lemmas, `instance : OCR Int`.
- `lean/YMGap/RG/C1SurplusSchur.lean` — `schurDen, schurSv, schurForm, accShift`; `schur_surplus_form`,
  `schur_form_pos`, `shift_sv`, `shift_form`, `surplus_compose`, `schur_surplus_form_shifted`.
- `lean/YMGap/RG/C1SurplusLayers.lean` — conventions, `LayerBlockCert`, `layer_closure`, C-acc unit arithmetic,
  `layerSpec1..5`, `layer_closes_of_spec`, `L1_closes .. L5_closes`.
- `lean/YMGap.lean` — three import lines appended.

## What is proved
1. **A140 scalar core.** With `den = Lam - m - eQQ > 0`, `ePP >= 0`, and a division-free witness `pq` with
   `ePQ^2 <= pq * den` (so `pq` upper-bounds `ePQ^2/den`):
   `schurSv m ePP pq * (a*a + b*b) <= (m-ePP) a^2 - 2 ePQ a b + (Lam-eQQ) b^2` for all `a, b`
   (`a = |p|`, `b = |q|`; the trilinear interpolation enters only through the hypotheses, the 2x2 form is the
   A112/A140 reduction). Strict positivity corollary `schur_form_pos`.
2. **Composition (A153).** `Delta` shifts `m` and `Lam` by the same `X = 2 F delta`, so `den` is unchanged and
   `schurSv (m - X) = schurSv m - X` exactly (`shift_sv`, `surplus_compose`); the shifted form is bounded below by
   `(sv - X)(a^2+b^2)` (`schur_surplus_form_shifted`).
3. **Layer closure.** For each of L1..L5, certificate `s <= sv`, `X <= 296240` and `sNew + 296240 <= s` give
   `sNew (a^2+b^2) <= shifted form`, `0 < sNew`, and strict positivity of the shifted form off the origin.
4. **Decided rational checks** (`decide +kernel`): `2*10000000034*148116 <= 10^10*296240`
   (`FAC <= 1.0000000034`, `delta_acc <= 1.48116e-8` => `X <= 2.9624e-8`), and per layer
   `0 < sNew`, `sNew + 296240 <= sA`, `sA < mLo < LamLo`.

Endpoints (unit 1e-13, outward rounded; a151_lmi_poly.json `s151`, a154_recomb.json sharp):

| layer | s151 (sA) | sharp (sNew) | mLo | LamLo |
|---|---|---|---|---|
| L1 | 1566081 | 1269841 | 5162007 | 459288688 |
| L2 | 1366589 | 1070349 | 6458362 | 474696330 |
| L3 | 532623 | 236383 | 8045051 | 474065203 |
| L4 | 515416 | 219176 | 8046054 | 470818111 |
| L5 | 637926 | 341686 | 8046461 | 452120526 |

## Hypotheses (named `Prop`s, never axioms)
Conventions, bundled in `C1Conventions`/`C1ConventionsHold`:
- `StoredBinary64DataExact_CONV` (a), `Binary64TransportExact_CONV` (b), `ConstantsAsGiven_CONV` (c: `c`, `tau`,
  `1e-7`), `StoredHermitianPartTb_CONV` (d) — accepted modelling conventions.
- `Nodes144BitwiseReproduction_OPEN` (e), `AccFoldBitwiseReproduction_OPEN` (e'),
  `DerivedFloatMatricesExact_OPEN` (f) — separately dischargeable once the numerical reproductions are closed;
  `C1ReproductionConventions` is their conjunction.
Numeric certificate inputs (per layer, via `htr : C1ConventionsHold cv -> LayerInputs d layerSpecK`):
`LayerBlockCert` (`0 < Lam-m-eQQ`, `0 <= ePP`, `ePQ^2 <= pq*(Lam-m-eQQ)`, `sA <= m - ePP - pq`), `mLo <= m`,
`LamLo <= Lam`. The per-layer `ePP/ePQ/eQQ` are not stored in any committed JSON, so they stay inside this
hypothesis. C-acc: `DeltaAccFac_OPEN Fi di` (`0<=Fi<=10000000034` in 1e-10 units, `0<=di<=148116` in 1e-13
units) and the scale identity `10^10 * X = accShift Fi di`.

## Caveats (not guessed; recorded as hypotheses)
- The `Int` model is an outward-rounded scaling of the JSON rationals (a model of the certificate, not an
  independent derivation of it). The `FAC`/`delta_acc` upper bounds are slightly looser than the stored values.
- The audit's H-trick propagation (A153) is not independently re-derived; only the additive-shift consequence is.
- Matrix-level facts (operator norms of blocks, Peano remainders, `G_true = H + Delta`, `||Delta|| <= delta_acc`)
  are not formalised; the scalar 2x2 reduction is taken as the A140 conclusion's content.
- Nothing here closes a chart or implies a mass gap; the chain is U(1)-false in the audit.

## Verification
Full gated root `+YMGap:olean` build (oleans reused): rc=0, zero warnings. `#print axioms` over all 80 new
declarations (Alg 34, Schur 13, Layers 33): 59 depend on no axioms, 21 on `[propext]` only (Alg 32/2,
Schur 4/9, Layers 23/10 respectively); none on `sorryAx`, `Classical.*` or `Lean.ofReduceBool`.
