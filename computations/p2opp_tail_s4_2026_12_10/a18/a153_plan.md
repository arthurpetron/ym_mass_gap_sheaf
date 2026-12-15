# A153 plan: certify convention C-acc (acc.bin vs exact DFT of the stored-input node values)

U(1)-false.  Script: `a153_acc_cert.py` (stages smith | prep | chunk CI [ranks] | run | combine | lebnum).  Scratch: /tmp/ym35/a153.

## Object
acc.bin (a130) = binary64 2D torus DFT (164 canonical nodes, 219 k with k0+k1 <= 20, N = 18, R = pi/128) of the 9 psi-modes of G'_poly(z_p, psi) in the parity basis fl(Q W).
Target X_k^ex = the same DFT in exact arithmetic of the exact node values (exact nodes, exact weights, exact psi_r, stored T_k / Q / W / Pi1 / kh exact, T_0 -> Hermitian part, basis Q W exact).

## Route (a posteriori, bitwise re-execution)
1. Re-run the a130 float node path bitwise (same pass1 chunk point sets, same code order, run18 1 thread); check per node the six a130 Perron diagnostics bit-for-bit.
2. Per node, rigorous bounds: pass1 Fourier sums; Perron eigenpair of the exact T(z_p) by the bordered-matrix lemma (both sides; componentwise residuals);
   P0, T^7 chain, Smith division model (self-tested bitwise vs numpy); non-Perron blocks; psi-uniform part ePsiF; per-sample rounding erm
   (fl(Q W) vs Q W by error-free Ozaki slicing, real dgemm gamma_n); CW rounding modeR.
3. eps_p = ePsiF_p + Lambda_9 erm_p + modeR_p (Lambda_9: rigorous 9-point Lebesgue constant).
4. delta_acc = sqrt(2 sum_p eps_p^2) sqrt(lam_max(G)|KL|) + fold (interpolation form + Cauchy-Schwarz; G Gram of exact weights, Gershgorin in arb).
5. Propagation: e_B += 2 FAC150 delta_acc (H-trick, A151 plan) injected into the A146 e-line inside the A150/A151 combine (outputs redirected to /tmp/ym35/a153);
   zero-injection check must reproduce the A151 surpluses.

## Self-test (done before the run)
- smith: all Smith emulations bitwise equal to numpy division.
- node 0: bitwise Perron diagnostics true; v1 bounds (a-priori fl(QW), matvec Frobenius residual, factor 17) gave eps_node 2.6e-7 (negative: would not close);
  v2 (Ozaki dQW 3.2e-14 instead of 7.7e-10; componentwise residuals; gamma_n real) ePsiF 9.77e-11, erm 1.87e-10.
- Needed: 2 FAC delta_acc < min surplus (L4 5.154e-8).

## Caveat
The bound is for the floats a130 produced, identified with the re-executed floats; identity is checked on the Perron diagnostics (164/164), not by re-folding acc.bin.
