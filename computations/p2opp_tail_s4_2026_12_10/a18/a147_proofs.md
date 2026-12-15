# A147: rigorous versions of the A125 aliasing/truncation error and of M(pi/24)

Status: draft for the next addendum.  NOT in the audit file and NOT committed.  Everything is U(1)-false unless marked.
Scripts (all in a18/): a147_err.py (run), a147_vf.py, a147_M_cert.py (written; not run because A146 is running), a147_selftest.py (run; passes).

Notation.  t* = (3pi/4 + pi/128, pi/128) is the C1 centre.  rho = pi/24, delta = R = pi/128 and N = 18 are the locked torus grid.
H_B(z, psi) (B in PP, PQ, QQ) are the blocks of E^T G'_poly(z, psi) E, with G'_poly as built in a122_dft1d.node.
M is any number with sup ||H_B|| <= M over the closed polydisc |z_j - t*_j| <= rho and over all psi.

---------------------------------------------------------------------------------------------------
## 1. The aliasing + truncation error (A125, "err <= 7.2e-5 per direction")

**Statement (proved; constant rigorous (arb)).**  Let f be holomorphic on a neighbourhood of the closed polydisc |u_j| <= rho, with values in a normed space and sup ||f|| <= M.
Let d_n (n in [0,N)^2) be the 2D DFT of the samples f(R e^{2 pi i m/N}), and let chat_n = d_n R^{-|n|}.  Then

  sup_{|u_j| <= delta} ||d_0^2 f(u)|| <= sum_{n in [0,N)^2, n0 >= 2} n0(n0-1) ||chat_n|| delta^{|n|-2} + M Err,

where Err = { [(1 - q^N)^-2 - 1] S_in + (2x^2/(1-x)^4 - S_in) } / delta^2, q = R/rho, x = delta/rho, and S_in = sum_{2<=n0<N, 0<=n1<N} n0(n0-1) x^{n0+n1}.
The same holds for d_1^2 by symmetry.

**Proof.**
- Cauchy on the distinguished boundary gives ||c_n|| <= M rho^{-|n|}.  This holds for vector-valued f because the Cauchy integral is a Bochner integral.
- f has only n >= 0 modes, so DFT bin n collects exactly the modes n + kN with k in N^2, and d_n = sum_k c_{n+kN} R^{|n+kN|}.  Hence
  ||chat_n - c_n|| <= M rho^{-|n|} sum_{k != 0} q^{N|k|} = M rho^{-|n|} [(1 - q^N)^-2 - 1].
- Write d_0^2 f(u) = sum_n n0(n0-1) c_n u^{n - 2e0} and bound term by term on |u_j| <= delta.  Inside the grid, swap c_n for chat_n at the cost above.  Outside the grid, use the Cauchy bound.
- The full sum is sum_{n0} n0(n0-1) x^{n0} * sum_{n1} x^{n1} = [2x^2/(1-x)^3] [1/(1-x)].  QED.
This is exactly the formula coded in a123_M.py, a124_M.py and a125_M.py, so I checked the code against the proof.

**Constants are exact.**  Here q = x = (pi/128)/(pi/24) = 3/16 is rational, so Err = (rational)/(pi/128)^2.  a147_err.py evaluates it with Fractions and arb (prec 200):
- **Err = 6.4929138037e-8 per unit M** (enclosure width 2e-22).
- The truncation part is 3.9086e-11 / delta^2.  The in-grid aliasing part is only 4.39e-11 in absolute terms (q^18 = 8.3e-14).
- err(M = 1.0645e3, A125 at psi = pi/2) = **6.912e-5**.
- err(M = 1.0678e3, A128 uniform in psi) = **6.934e-5**.
- **err <= 7.2e-5 holds iff M <= 1108.90** (lower endpoint).  So the value in use has 3.7% headroom on M.
- Cost in e per layer at err = 7.2e-5: (s^2/8)(err_0 + err_1) = 4.337e-8, matching A125's 4.3e-8.

**Status.**
- Formula: proved.
- Err: rigorous (arb).
- err_j <= 7.2e-5 is rigorous **conditional on a rigorous M <= 1108.9.**  With today's M = 1.0678e3 (rigorous* (float64)), err is rigorous*.  Once sec. 2 runs, it becomes rigorous (verified float64 + arb).

**Surprise (harmless, conservative).**  The A125 text says "err = 7.17e-5 per direction" for (pi/24, pi/128, 18), but that is the R = 1.25 delta row of a125_M.json (7.1669e-5).  The locked R = delta row is 6.9119e-5, which matches a147_err.py.  The batches were run with R = pi/128 (a125_dft2d batch argument), so the true constant is 6.91e-5.  A126 final uses max(6.91e-5, 7.2e-5) = 7.2e-5, so nothing downstream is wrong; it is just 4% conservative.

Scope note.  This bounds only the beyond-grid aliasing + truncation term.  The A137 K = 20 Cauchy tail (about 1.2e-9 in e) is also linear in M, so it shrinks with any smaller rigorous M.  The node values H_p themselves are float evaluations (rigorous* (float64)) and are not addressed here.

---------------------------------------------------------------------------------------------------
## 2. M(pi/24) (A123 -> A124 -> A125 -> A128: "M <= 1.0678e3", rigorous* (float64))

**Statement to prove.**  sup over |z_j - t*_j| <= pi/24 and over all psi of max_B ||H_B(z, psi)|| <= M_147, where the stored binary64 arrays (Tk for all 145 blocks, kh, Pi1, Q, E) are the exact inputs, as in A143/A144/A146.
The aim is M_147 <= 1.0678e3, and at the very least M_147 <= 1108.9, which keeps err <= 7.2e-5.

### 2.0 The chain (each step proved; A123 sec. 3 with the gaps closed)
  ||H_B|| <= ||E||^2 ||G||,   ||G|| <= ||Q||^2 ||PV(M)||_op <= ||Q||^2 ||PV(M)||_F <= ||Q||^2 ||Pi1||_2^3 ||M||_F   (PV = Pi1 (x) Pi1 (x) Pi1, so the Frobenius norm is multiplicative)
  ||M||_F <= ||S||^2 ||F||_F + tau/sqrt(n),   ||F||_F^2 <= sum_b m_b ||F_b||_2^2   (m_b = block size, sum m_b = 38416),
  F_b = -T_b^7 / lam0^7 (b != 0): ||F_b|| <= (U_b / L)^7 with U_b >= sup ||T_b(z)|| and L <= inf Re lam0(z) <= inf |lam0(z)|,
  F_00 = c P0 - (T Q)^7 / lam0^7 (A125 spectral split): ||F_00||_F <= c ||P0||_2 + sqrt(1467) ||(TQ)^7||_2 / L^7.
- **Gap closed (v):** A123 used "||E||, ||Q|| <= 1 (checked to 1e-13)" and "PV is a projector".  A147 certifies ||E||^2, ||Q||^2 <= 1 + ||X^T X - I||_F and ||Pi1||_2 (HOP certificate) and multiplies them in.  Each factor is 1 + O(1e-9).

### 2.1 S2 = ||S||^2 exactly, uniformly in psi (new; proved)
- S has one nonzero per column, so S S^H is diagonal and ||S||^2 = max_row sum_a C[row, a] |phi_a(psi)|^2, where C[row, a] = sum of |kh_I|^2 over the entries I with that row and S0-leg index a.
- phi = (1, sqrt2 D^{1/2}, sqrt3 D^1) (fastphi.py), with q(psi) = (sin psi, 0, cos psi, 0).  Then D^{1/2}(q) is a real rotation by beta = pi - 2psi, up to the calibration transpose/conjugation/flip, which does not change the moduli of the entries.  D^1 is the spin-1 Wigner d-matrix d^1(beta).
- Every |phi_a|^2 is therefore one of 1, 1 - x, 1 + x, 3((1 +- x)/2)^2, 3(1 - x^2)/2 or 3x^2, with x = cos 2psi in [-1, 1].
- So each row is an exact quadratic p_row(x), and its sup over [-1, 1] is computed exactly in arb (endpoints plus vertex).  The C[row, a] sums are exact at prec 300.
- The script identifies which a has which formula by matching against phis_q at 68 values of psi.  The candidates are O(1)-separated, and the script asserts the best match is < 1e-12 and the runner-up is > 1e-2.
- This **removes the A128 Bernstein factor 1.00308.**  The float data (grid max = value at psi = pi/2 = 4.111428885) suggest sup S2 = 4.1114289, i.e. 0.3% below the 4.12408 used.

### 2.2 Non-Perron blocks: the polydisc, not the box (new; proved; the big gain)
- The Cauchy estimate in sec. 1 needs M only on the polydisc |u_j| <= rho.  A124 bounded ||T_b|| on one cell centred at t* with |u_j| <= sqrt(2) rho, i.e. the box |Re u|, |Im u| <= rho.
- On the polydisc, the same Taylor lemma gives
  ||T_b(t* + u)|| <= ||A|| + rho(||D0|| + ||D1||) + (rho^2/2)(||D00|| + 2||D01|| + ||D11||) + sum_k nb_k g3(|k|_1 rho) + ||(T_0 - T_0^H)/2||,
  with g3(y) = e^y - 1 - y - y^2/2, because |k.u| <= |k|_1 rho.
- Every block also gets the entire-function bound ||T_b(z)|| <= nb_0 + 2 sum_{k != 0} nb_k e^{|k|_1 rho}.  A147 takes the min of the two.  This replaces A123's crude bound for the 124 small blocks, which relied on float eigenvalues at the A121 centres.
- **Numeric projection (float A124 norms, e3 rescaled by max_a g3(a rho)/g3(a sqrt2 rho)):** blocks (+-1, -+1) drop to U_b ~ 1.565 (was 1.732) and (+-1, +-1) to ~ 1.542 (was 1.708).  Since U enters to the 7th power, sqrt(sum m F^2) goes from 258.9 to about 175.5.
  **Projected M(pi/24) ~ 7.2e2 (numeric), i.e. about 32% below 1.0678e3, and err ~ 4.7e-5.**

### 2.3 Perron block (A123 cells and the A125 contour, made rigorous; proved modifications)
- Use the 16 A123 cells: real centres on a 4 x 4 grid, h = rho/4, full imaginary range, h and r inflated by 1e-12 to cover the float centres.
- **(a) Approximate eigenvector.**  A123 assumed the exact top eigenvector v.  A147 uses the float eigenvector v~, with v^ = v~/||v~||, Q~ = 1 - v^ v^^H.  Redo the Schur lemma in the orthonormal basis (v^, Q~); this is legitimate because the lemma only needs an orthonormal splitting:
  - (1,1): Re v^^H T v^ >= RQ(A) - h sum |v^^H Dj v^| - s2 - e3, with RQ the Rayleigh quotient.
  - (2,2): Re W(Q~ T Q~) <= lambda_max(Q~ A Q~) + h sum ||Dj|| + s2 + e3.
  - off-diagonal: beta = ||Q~ A v^|| (the residual, new) + r sum ||Q~ Dj v^|| + s2 + e3.
  - lambda_max(Q~ A Q~) <= mu1 is certified by Cholesky of mu1 I - A + alpha v~ v~^H.  For x orthogonal to v~ the rank-one term vanishes.
  - Cauchy interlacing gives lambda_1(A) <= lambda_max(Q~ A Q~), which feeds the contour lemma.  lambda_0(A) >= RQ, and lmin comes from a Cholesky certificate.
- **(b) Stored T_0 is not exactly Hermitian.**  T(z) = A(z) + A(conj z)^H - T_0^H (a122) equals T_0 plus Hermitian pairs.  The anti-Hermitian part (T_0 - T_0^H)/2, of float size ~4e-17, is a constant perturbation and is added to e3 (Schur lemma and contour eps).
  - Root counting: homotope from the Hermitian part A_H, which has exactly one eigenvalue right of the line because lambda_1(A_H) <= mu1' < line < mu0' <= RQ <= lambda_0(A_H).  No eigenvalue crosses the line along the homotopy (same bounds), and none crosses Gamma in the contour lemma.
- **(c) Fourier-sum rounding.**  X_float = Herm(X_exact) + Delta with ||Delta||_F <= 2 gamma_{K+4} sum_k |w_k| ||T_k||_F + sum_k |w_k - w_k^fl| ||T_k||_F + (symmetrisation).  The phases are computed in arb and rounded.  Delta is added (Weyl) to every norm, Rayleigh quotient and residual.  On a synthetic test the bound exceeds the actual difference by ~400x.
- **(d) e3** uses certified ||T_k||_2 (Gram + Cholesky) for the 42 Perron coefficients k != 0.  A123 used SVD floats.
- **(e) Contour.**  A125 sec. 1 is used verbatim with lmin_lo, lam1_hi and lam0_lo from (a).  eta is chosen on a float grid and the conditions eta > eps and lam0_lo >= ctr + hw + 2 eta are checked in arb.

### 2.4 Verified binary64 (a147_vf.py)
- The Cholesky certificate: with C - sI = L L^H + R_exact, lambda_min(C) >= s - ||R_fl||_F - (cdot(n) + 3u)(||C||_F + |s| sqrt n + ||L||_F^2)(1 + 1e-6), where cdot(n) = 2 gamma_{n+2} (Higham Lemma 3.5 for complex products, x2 safety).
- The rounding analysis assumes IEEE-754 round-to-nearest and holds for any BLAS summation order and for FMA.  All bound arithmetic runs in arb.
- Tag for results produced this way: **rigorous (verified float64 + arb)**.  That is a genuine proof under the IEEE model, but it is not an arb_mat enclosure of the products.  If the strict A146 "rigorous (arb)" label is wanted for the Cholesky residuals, lam_lb_blocks from a146_arb_inputs.py can be applied to the real 2n x 2n embedding [[Re, -Im], [Im, Re]], at about 20x the cost.
- Self-test (a147_selftest.py, run): every certificate encloses the true value; the op bounds exceed the float values by only 3e-11 to 2e-10.

### 2.5 Run plan (after A146; strictly serial; ~1.5-2 h total; peak RSS expected < 600 MiB)
  ./run18.sh a147_tk a147_M_cert.py tk                 (42 Gram certificates, n = 1468, ~10 min)
  ./run18.sh a147_perron a147_M_cert.py perron 0 16    (16 cells, ~2-3 min each; resumable via /tmp/ym35/a147/perron.jsonl)
  ./run18.sh a147_blocks a147_M_cert.py blocks         (144 blocks, NB + Taylor, ~30-45 min; resumable)
  ./run18.sh a147_s2 a147_M_cert.py s2                 (< 1 min)
  ./run18.sh a147_orth a147_M_cert.py orth             (E, Q 2744^2 Gram, Pi1; ~2 min)
  ./run18.sh a147_asm a147_M_cert.py assemble          (writes a18/a147_M.json; then a147_err.py picks up M)
- Failure modes: (i) Perron margin 0.157 at pi/24 is the thinnest step.  The rigor terms are ~1e-10, so it should hold.  If it does not, rerun with NC = 6.  (ii) If the polydisc gain is smaller than projected, any M <= 1108.9 still certifies err <= 7.2e-5.

### 2.6 Status of M(pi/24)
- The chain and all lemmas are proved, including the new ones in 2.1-2.3.
- **The numbers are NOT yet computed.**  M(pi/24) <= 1.0678e3 stays rigorous* (float64) until the stages above run.
- The projection M ~ 7.2e2 is numeric.
