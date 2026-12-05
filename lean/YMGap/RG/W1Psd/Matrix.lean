import YMGap.RG.W1CertLadder
import YMGap.RG.W1Psd.Bridge
import YMGap.RG.W1Psd.Check.Assemble
import YMGap.RG.W1Psd.Check.Diag
import YMGap.RG.W1Psd.Check.Frob
import YMGap.RG.W1Psd.Check.Rayleigh
/-
# W1Psd.Matrix — the W = 1 low-spin matrix block, kernel-checked down to the exact float matrix `M~`

**Label: PROVED (kernel `decide +kernel` checks + general lemmas) under ONE named, narrower OPEN Prop
`MatrixFromTilde_OPEN`; `MatrixBlock_OPEN` of `W1CertLadder` is DERIVED from it
(`matrixBlock_of_tilde`).  U(1)-TRUE: exact linear algebra on certificate data; NOT non-abelian
evidence.  NO chart change.**  Mathlib-free; axioms within `propext`, `Quot.sound`.

## What moved off the unchecked list (now kernel-checked / proved)
* the Rayleigh bound `l0 ≤ (zᵀM~z − ε_M zᵀz)/(zᵀK⁻¹z)` at the certificate vector (`rayleigh_l0`);
* the λ1 PSD certificate: `Gmat mu1 4 uTil = mu1·K⁻¹ − M~ − ε_M I + 4 u uᵀ` is PSD (`psdq_mu1`), via
  - the exact `M~` (all 51 883 lower-triangle entries, 2^-62 grid) decoded in-kernel, `Gmat` and the
    integer matrix `gz = 2^62·Gmat` (lowered diagonal) built in-kernel;
  - off-diagonal identity `Gmat ≡ gz/2^62` (symbolic, `off_eqv`); diagonal domination (kernel, `diag_all`);
  - the congruent copy `Hz = Q gz Q` (`Q = diag 2^{8−e_i}`), `psd_congr`;
  - the packed Cholesky certificate `Hz = R Rᵀ + s I + E`, `Σ|E| ≤ s` (kernel, 8 chunks, `rowK_total`),
    turned into PSD by lemma (b) `psd_of_cert`; packed products = dot products by lemma (a) `kd_eq_sum`;
* `Σ ErUp² ≤ ε_M²` (`erUp_frob_le`): the certificate's `ε_M` dominates the Frobenius norm of the
  (rounded-up) entrywise float-error bounds.

## What remains OPEN (inside `MatrixFromTilde_OPEN`)
* (F) the entrywise float error bound `|(P_L M_{≤6} P_L)_ij − M~_ij| ≤ Er_ij ≤ ErUp_ij` of
  `build_matrix.py` (a-priori Higham bounds over the SU(2) recoupling evaluation) — not checked;
* the standard linear algebra: Frobenius ⇒ operator norm, the Rayleigh principle for
  `A = K^{1/2} M K^{1/2}`, and Courant–Fischer with the rank-one deflation `τ u uᵀ`;
* that the 322 networks `Data.nets` (in this order) are the low-spin set `L = {c ≤ 46}` (the count 322
  and `C' = 48` are kernel-checked in `W1CertRational.cube_count_C47`; the list itself is not).
-/
namespace YMGap.RG.W1Psd
open YMGap.Constructive YMGap.Constructive.CReal
open YMGap.RG.Robust3ScheduleTmin
open YMGap.RG.RouteG
open YMGap.RG.WidthLadder
open YMGap.RG.W1Cert YMGap.RG.W1CertLadder
set_option autoImplicit false

/-! ## The new, narrower OPEN Prop -/

/-- **OPEN (narrower replacement of `MatrixBlock_OPEN`).**  For the exact certificate matrix `M~`
(`Mtil`, decoded in-kernel) and the true low-spin block `A` with top eigenvalues `lam0A ≥ lam1A`:
1. Rayleigh: for every integer vector `z` with `zᵀK⁻¹z > 0`, any rational `q` with
   `q·zᵀK⁻¹z ≤ zᵀM~z − ε_M zᵀz` satisfies `q ≤ λ0(A)`;
2. PSD ⇒ second eigenvalue: for every `μ`, `τ ≥ 0`, `u`, if `μK⁻¹ − M~ − ε_M I + τuuᵀ` is PSD then
   `λ1(A) ≤ μ`.
Both are standard consequences of (F) `‖P_L M_{≤6} P_L − M~‖_op ≤ ε_M` (entrywise bounds `Er` from
`build_matrix.py`; `‖ErUp‖_F ≤ ε_M` is kernel-checked, `erUp_frob_le`). -/
def MatrixFromTilde_OPEN (lam0A lam1A : RC) : Prop :=
  (∀ (z : Nat → Int) (q : Q'), 0 < DKnum z → q * rayDen z ≤ rayNum z → RCle (rq q) lam0A) ∧
  (∀ (μ τ : Q') (u : Nat → Q'), (0 : Q') ≤ τ → PSDQ (Gmat μ τ u) → RCle lam1A (rq μ))

/-! ## The λ1 PSD certificate (PROVED) -/

theorem rowE_eq_rowK (i : Nat) (hi : i < 322) : rowE i = rowK i := by
  unfold rowE rowK
  apply sumZ_congr; intro j hj
  rw [dotR_eq_dotK (valid_all i hi) (valid_all j hj)]

/-- `Hz` is PSD (lemma (b) + the kernel-checked chunk sums). -/
theorem Hz_psd : PSDZ nW Hz := by
  apply psd_of_cert nW Hz Rk 1 sI (by decide)
  show sumZ 322 rowE ≤ sI
  rw [sumZ_congr (fun i hi => rowE_eq_rowK i hi)]
  exact rowK_total

theorem diagOK_spec {i : Nat} (hi : i < 322) :
    (⟨gz i i, 2 ^ 62 - 1⟩ : Q') ≤ Gmat mu1 4 uTil i i ∧ eS i ≤ 8 := by
  have h := allR_spec diag_all i hi
  simp only [Nat.zero_add] at h
  unfold diagOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- `gz` is PSD (congruence with `Hz`). -/
theorem gz_psd : PSDZ nW gz := by
  refine psd_congr nW Hz gz (fun i => 2 ^ (8 - eS i)) (fun i => 2 ^ eS i) (2 ^ 8) (by decide) ?_
    (fun i j _ _ => rfl) Hz_psd
  intro i hi
  have he := (diagOK_spec hi).2
  show (2 : Int) ^ (8 - eS i) * 2 ^ eS i = 2 ^ 8
  rw [← Int.pow_add, Nat.sub_add_cancel he]

/-- **PROVED: `mu1·K⁻¹ − M~ − ε_M I + 4·uTil uTilᵀ` is positive semidefinite.** -/
theorem psdq_mu1 : PSDQ (Gmat mu1 4 uTil) :=
  ⟨2 ^ 62, gz, by decide, gz_psd, fun i j _ _ h => off_eqv i j h, fun i hi => (diagOK_spec hi).1⟩

/-- **PROVED: the certificate's Rayleigh bound** (kernel). -/
theorem rayleigh_cert : 0 < DKnum zStar ∧ l0 * rayDen zStar ≤ rayNum zStar :=
  ⟨rayDen_pos, rayleigh_l0⟩

/-! ## Narrowing `MatrixBlock_OPEN` (PROVED) -/

/-- **PROVED:** the new OPEN implies the old one. -/
theorem matrixBlock_of_tilde {lam0A lam1A : RC} (h : MatrixFromTilde_OPEN lam0A lam1A) :
    MatrixBlock_OPEN lam0A lam1A :=
  ⟨h.1 zStar l0 rayDen_pos rayleigh_l0, h.2 mu1 4 uTil (by decide) psdq_mu1⟩

/-- The width-1 spectral model with the matrix field replaced by the narrower OPEN. -/
structure W1SpectralModelT where
  lam0S : RC
  lam1S : RC
  lam0St : RC
  lam1St : RC
  lam0A : RC
  lam1A : RC
  matrixT : MatrixFromTilde_OPEN lam0A lam1A
  interlace : RCle lam0A lam0St
  block : BlockSchur_OPEN lam1A lam1St
  trunc1 : RCle lam1S (RCscale cInv lam1St)
  trunc0 : RCle (RCscale pInv lam0St) lam0S
  bridge : W1_G1G2_Bridge_OPEN lam0S lam1S

def W1SpectralModelT.toModel (M : W1SpectralModelT) : W1SpectralModel :=
  { lam0S := M.lam0S, lam1S := M.lam1S, lam0St := M.lam0St, lam1St := M.lam1St, lam0A := M.lam0A,
    lam1A := M.lam1A, matrix := matrixBlock_of_tilde M.matrixT, interlace := M.interlace,
    block := M.block, trunc1 := M.trunc1, trunc0 := M.trunc0, bridge := M.bridge }

/-- **OPEN:** a width-1 spectral model with the narrower matrix input exists. -/
def W1SpectralModelT_OPEN : Prop := Nonempty W1SpectralModelT

theorem W1SpectralModel_of_T (h : W1SpectralModelT_OPEN) : W1SpectralModel_OPEN :=
  match h with
  | ⟨M⟩ => ⟨M.toModel⟩

/-- **PROVED:** `TS779 1 η` for every `η ≥ 337/100000` under the narrower model. -/
theorem TS779_one_of_W1ModelT {η : Q'} (hη : etaR ≤ η) (h : W1SpectralModelT_OPEN) : TS779 1 η :=
  TS779_one_of_W1Model hη (W1SpectralModel_of_T h)

end YMGap.RG.W1Psd
