# Reuse survey: the "Riemann hypothesis Lean repo" (2026-12-01)

Scope: what, if anything, from the Nov-2026 RH Lean artifacts can serve our Mathlib-free,
constructive SU(2) YM project (axioms ⊆ {propext, Quot.sound}; no sorry / native_decide / Classical.choice).
Everything below was opened on the box under /workspace/rh_survey (shallow clones, no builds).
Search results and READMEs are third-party claims; I did not build or check any proof.

## 1. Which repo
Most likely: **leanprover-community/riemann-hypothesis** — https://github.com/leanprover-community/riemann-hypothesis
(community clean-up of Levent Alpöge's claimed RH proof, announced 2026-11-20; ~1.6k stars). Confidence ~85–90% (no transcript record of the user naming it; it is the dominant RH Lean repo in Dec 2026).
Runner-up (same content, original of the readable edition): **lsernau/grh-lean** — https://github.com/lsernau/grh-lean
(grh/ ≈300k lines, grh-compact/ ≈76k lines). Others: Tomodovodoo/Riemann (mirror, 17.4M lines), luosiallen/riemann-hypothesis-lean-verify, rohanarun/alpoge-rh-replay.
Status per their READMEs: AI-written, "machine checks only, no mathematician has read it", no paper. Treat as unverified.
Also relevant but not an RH repo: **alerad/leancert** — https://github.com/alerad/leancert (certified interval numerics; found because it matches need (a)).

## 2. Contents (opened)
leanprover-community/riemann-hypothesis @58fd48ba: 809 .lean files (src/Lib ≈ background, src/New ≈ argument), toolchain v4.37.0-rc1,
requires Mathlib (31ce06ea) + TauCeti. comparator.json permits propext, Quot.sound, **Classical.choice**.
lsernau/grh-lean compact: 794 files, Lean v4.35.0, Mathlib 56a00585; README states axioms propext/Classical.choice/Quot.sound.
My greps: no `sorry`, no `native_decide`, no `axiom` declarations in src (the only hits were prose). `Classical`/`classical` appears in ~113 (compact) / 343 (community) files, and the Lib base file sets "classical decidability" globally.
Topics: adelic/automorphic forms, class field theory, Galois reps, Shimura varieties, theta lifts, Weil rep. Almost all of it is arithmetic geometry / number theory built on Mathlib's ℝ, ℂ, measure theory.
Searched for: Birkhoff, Perron(-Frobenius), Hilbert metric, certificate, jacobiTheta, heat kernel, SU(2): **0 hits** in compact src. "interval"/"Poisson"/"theta" hits are Mathlib-style analysis (Mellin/theta of Dirichlet characters, Poisson on adeles), not numerics.
Numeric bounds there are one-liners calling Mathlib: `Real.pi_gt_three`, `pi_le_four`, `Real.exp_bound'`, `log_two_gt_d9` (e.g. New/Filling/Moments.lean:163, New/Filling/FillingData.lean:123, New/RealPlace/ComplexGauge.lean:144). No interval/certificate pipeline.
Lib/Analytic/DirichletTheta/MellinTheta.lean (178 lines): Gaussian theta series of a Dirichlet character, Poisson symmetry, Mellin transform — over ℂ with Mathlib `mellin`, `tsum`, integrals. Same flavour as SU(2) heat-kernel theta series, but the statements are analytic and classical.

## 3. Reuse assessment
Verdict: **almost nothing in the RH repos is portable.** Everything is Mathlib+Classical; no numerics or operator-theory content matches our needs. Only ideas/tooling transfer.

Ranked list:
1. (a) Interval/rational enclosures — **alerad/leancert, algorithm only, reimplement.**
   - Files: LeanCert/Core/IntervalRat/Taylor.lean (`expComputable`, `expPointComputable`, `evalTaylorSeries`, `expRemainderBoundComputable`, ~2.2k lines; sin/cos/log variants), Core/TrigReduction.lean (rational π bounds `piRatLo = 314159265/100000000`, `piRatHi = 355/113`, proved from Mathlib `Real.pi_gt_d20`), Core/Dyadic.lean (mantissa·2^e with `shiftDown/shiftUp` directed rounding, `sqrtDown/Up` via `Nat.sqrt`; the docstring says it avoids gcd normalisation to be fast in kernel evaluation), Core/IntervalRat/Transcendental.lean (`sqrtIntervalTight`, log).
   - Uses Mathlib + Classical in the *soundness* theorems (statements are about ℝ). Its README says `kernel` trust mode = `decide +kernel`, no `Lean.ofReduceBool`; default mode is `native_decide`; the Li2 module has intentional `sorry` interface (CI-only). Its Table.lean checker docs assume `native_decide`.
   - The computable parts (Taylor coefficient lists, rational interval ops, directed rounding) are pure ℚ/ℤ/ℕ arithmetic and can be re-implemented over Nat/Int pairs in ~days. The soundness half must be restated: we have no ℝ, so state enclosures as *finite rational inequalities on explicit partial sums plus a rational tail bound* (e.g. θ-type series ∑ e^{-n²t}: rational partial sum + geometric tail bound, with e^{-x} bounded by a truncated alternating series with explicit remainder). That needs no Real.exp at all. Port difficulty: medium; the proof of each tail bound is elementary induction on ℕ (constructive).
   - Take-aways worth copying: (i) dyadic fixed-precision with directed rounding instead of gcd-normalised ℚ (kernel cost + memory; our 8 GiB cap came from the leaf fold), (ii) monotone endpoint evaluation when the interval does not straddle 0, (iii) π enclosure by 355/113 / decimal bounds — but we'd need our own constructive proof of those (Machin/Leibniz alternating series with rational remainder).
2. (b) Certificate pipelines — **idea only.** LeanCert's "untrusted search → Bool checker → soundness lemma → `decide +kernel`" and Engine/Table.lean (generic `checkAll` over `Array Row`, project-specific `checkRow` + one row-soundness lemma) match what we want for the 20480 leaves. Their default is native_decide (forbidden for us); kernel mode is more expensive. Port: write our own ~100 lines; use Nat arithmetic (GMP-accelerated in kernel), avoid `List`/structural recursion folds over 20k rows in one term — chunk into many files with a per-chunk `Bool` theorem and a final aggregate lemma. Also the same repo's Comparator idea (below).
3. (f) Proof engineering — **borrow patterns, no code.**
   - Comparator (https://github.com/leanprover/comparator, used by both RH repos: Challenge.lean states theorems with `sorry`, Main.lean proves them; comparator.json lists permitted_axioms and runs nanoda as a second kernel). We could mirror this with permitted_axioms = [propext, Quot.sound] to automate our statement-fidelity + axiom audit. Tool needs sandbox/memory (RH README: 64 GB for their size; ours is tiny) — I haven't run it or checked it handles Mathlib-free projects; likely works since it only needs Lean.
   - Their repos split ~800 small files, raise maxHeartbeats, `seal` big definitions; scripts/batch-building.py, CACHE.md are CI-cache machinery for Mathlib builds (not useful).
4. (d) theta/Poisson — **citation only.** Lib/Analytic/DirichletTheta/MellinTheta.lean states Poisson symmetry for Gaussian theta with Dirichlet characters over ℂ; not the SU(2) heat kernel and not constructive. If we ever need the Poisson/Jacobi-type identity for the SU(2) heat kernel, derive it on paper; the interval check only needs the convergent series side, not the dual side.
5. (c) Spectral / Birkhoff / Perron–Frobenius — **nothing found** in the RH repos (0 hits). Our own cone/aperture lemma (LorentzStep) and half-block cosine bound already cover what's needed; Mathlib itself I did not survey for Birkhoff–Hopf.
6. (e) Complex analysis / Mellin — **not needed**; the RH repos have plenty (Mathlib-based, classical) but irrelevant.

## 4. Recommendation
- Do not depend on or port from the RH repos; cite none of their proofs.
- Reimplement (own code, Mathlib-free) a small `RatInterval` / dyadic-enclosure kit modelled on LeanCert's algorithm: directed-rounding Nat/Int pairs, exp(−x) via alternating Taylor with explicit remainder, √ via Nat.sqrt-style bounds, cos via range reduction + Taylor, π via a rational series with explicit remainder, and series tails via geometric bounds. State everything as rational inequalities on the heat-kernel / character series partial sums (no ℝ). This is the route to discharging P4adjLeafRho (the float stage) in-kernel.
- Use chunked per-file Bool certificates + `decide +kernel`-style checks to stay under 8 GiB (LeanCert's table-checker structure is the pattern; avoid its native_decide default).
- Consider adding a Comparator-style Challenge/Main + axiom whitelist to our CI audit.
- Honest scale: the numerics kit is the one real win (est. 1–3 weeks for exp/cos/√/π + series tails; per-leaf data check is then a memory/engineering problem, not a math one). Everything else: nothing to borrow.
- Caveats: I read headers/signatures of the files cited, not their proofs; nothing was built; LeanCert's kernel-mode cost is unmeasured by me.
