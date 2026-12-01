/-
**Closing `Fmin.CharTailLower_OPEN`: the infinite character tail, kernel-checked.**

`f(U) = Σ_t (t+1) w^{t(t+2)} χ_t(U)`, `w = 779/1000`, `χ_t = U_t(x)` (`x = cos θ`).

*Representation of `f` in the repo.*  The SU(2) heat kernel enters the repo only through
the finite character packets `heatKernelPacket K w` (coefficients
`coeffW w s = dimQ s · qpow w (c4 s) = (s+1) w^{s(s+2)}`, `s ≤ K`); there is no
`CReal`-valued class function `f`.  `Fmin.CharTailLower_OPEN` is a predicate on rational
functions `Q' → Q'`.  The honest finitary form is therefore proved **uniformly over all
partial sums**:

* `fK K x = Σ_{t≤K} coeffW w t · U_t(x)` and the packet form
  `fPacket K x = Σ_{t≤K} coeffAt (heatKernelPacket K w) t · U_t(x)` (`fPacket_eq`);
* `charTailLower_fK : ∀ K ≥ 6, CharTailLower_OPEN (fK K)` and
  `charTailLower_packet : ∀ K ≥ 6, CharTailLower_OPEN (fPacket K)`;
* `fmin_le_fK`, `fmin_le_packet : ∀ K ≥ 6, ∀ x ∈ [−1,1] ∩ ℚ, fmin ≤ f_K x`.

*Ingredients (all proved here, constructively over `Q'`):*
1. `cheb_bound`: `−(n+1) ≤ U_n(x) ≤ n+1` on `[−1,1]`, cos-free: the Pell-type invariant
   `U_{n+1}² − 2x U_{n+1} U_n + U_n² = 1` (`inv_cheb`) gives `(U_{n+1} − xU_n)² ≤ 1`, hence
   `|U_{n+1}| ≤ |x||U_n| + 1`; each step is an explicit sum-of-squares identity checked by the
   reflective ring normaliser.
2. `term_ratio`: `2·term(t+1) ≤ term t` for ALL `t ≥ 12` (general proof: `(t+2)² ≤ 2(t+1)²` and
   `4·779^d ≤ 1000^d` for `d ≥ 27`), extending `W1Cert.term_ratio_finite` (`t < 46`).
3. `tail_le_epsT0`: `Σ_{t=7}^{6+n} term t ≤ epsT0` for every `n` (finite part
   `W1Cert.epsT0_ge_tail` + geometric tail `Σ_{t≥12} term t ≤ 2·term 12`).
4. `fT_eqv`: the Bernstein-certified `Fmin.fT` equals `fK 6`.

*What remains.*  A limit-level statement (for a `CReal`-valued `f = lim f_K`) is not stated:
the repo has no such `f`, and `CharTailLower_OPEN` is a `Q' → Q'` predicate.  The bound is
uniform in `K`, so any limit object inherits `fmin ≤ f` by closedness.

Mathlib-free; axioms ⊆ {propext, Quot.sound}; no sorry / native_decide.  U(1)-true (pure
arithmetic).
-/
import YMGap.RG.FminCertificate
import YMGap.Continuum.Z4FiniteBoxHeatKernelPacketState
import YMGap.Constructive.CRealAbs

set_option maxRecDepth 200000

namespace YMGap.RG.FminTail

open YMGap.Constructive
open YMGap.Continuum.RingNormaliser
open YMGap.RG.Fmin
open YMGap.Continuum.BondMovingStep (coeffW coeffW_nonneg)
open YMGap.Continuum.SU2CharacterVacuumHaar (coeffAt)
open YMGap.Continuum.Z4FiniteBoxHeatKernelPacketState (heatKernelPacket coeffAt_heatKernelPacket)

local infix:50 " ≈ " => Q'.eqv

/-! ## 1. Integer facts: the term ratio for all `t ≥ 12` -/

theorem den_mul (p q : Q') : (p * q).den = p.den * q.den := by
  show p.den * q.den - 1 + 1 = p.den * q.den
  exact Nat.sub_add_cancel (Nat.mul_pos (Q'.den_pos p) (Q'.den_pos q))

theorem wpow (n : Nat) :
    (W1Cert.wQ ^ n).num = ((779 ^ n : Nat) : Int) ∧ (W1Cert.wQ ^ n).den = 1000 ^ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · show (779 : Int) * (W1Cert.wQ ^ n).num = _
      rw [ih.1, Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
    · show (W1Cert.wQ * W1Cert.wQ ^ n).den = _
      rw [den_mul, ih.2, Nat.pow_succ, Nat.mul_comm]; rfl

theorem step4 (A B : Nat) (h : 4 * A ≤ B) : 4 * (A * 779) ≤ B * 1000 :=
  calc 4 * (A * 779) = (4 * A) * 779 := (Nat.mul_assoc _ _ _).symm
    _ ≤ B * 779 := Nat.mul_le_mul_right 779 h
    _ ≤ B * 1000 := Nat.mul_le_mul_left B (by decide)

theorem pow4_base : 4 * 779 ^ 27 ≤ 1000 ^ 27 := Nat.le_of_ble_eq_true rfl

/-- `4·779^d ≤ 1000^d` for every `d ≥ 27`. -/
theorem pow4 : ∀ m, 4 * 779 ^ (m + 27) ≤ 1000 ^ (m + 27)
  | 0 => by rw [Nat.zero_add]; exact pow4_base
  | m + 1 => by
    rw [Nat.add_right_comm m 1 27, Nat.pow_succ 779 (m + 27),
      Nat.pow_succ 1000 (m + 27)]
    exact step4 _ _ (pow4 m)

/-- `(t+2)² ≤ 2(t+1)²` for `t ≥ 2`. -/
theorem sq_ratio (t : Nat) (ht : 2 ≤ t) : (t + 2) * (t + 2) ≤ 2 * ((t + 1) * (t + 1)) := by
  have h3 : 3 * (t + 1) ≤ (t + 1) * (t + 1) := Nat.mul_le_mul_right (t + 1) (Nat.succ_le_succ ht)
  have e1 : (t + 2) * (t + 2) = (t + 1) * (t + 1) + 2 * (t + 1) + 1 := by
    rw [show t + 2 = (t + 1) + 1 from rfl, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    simp only [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [e1]
  have e3 : 3 * (t + 1) = 2 * (t + 1) + (t + 1) := Nat.succ_mul 2 (t + 1)
  rw [e3] at h3
  rw [Nat.add_assoc, Nat.two_mul ((t + 1) * (t + 1))]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le t)) _) h3) _

theorem expo (t : Nat) : (t + 1) * (t + 1 + 2) = t * (t + 2) + (2 * t + 3) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm t 1 2, Nat.mul_add t (t + 2) 1, Nat.mul_one, Nat.two_mul]
  show t * (t + 2) + t + (t + 2 + 1) = t * (t + 2) + (t + t + (2 + 1))
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem ratio_abs (r s P Q A B : Nat) (hs : r ≤ 2 * s) (h4 : 4 * A ≤ B) :
    2 * (r * (P * A)) * (1 * Q) ≤ s * P * (1 * (1 * (Q * B))) := by
  rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
  have core : 2 * r * A ≤ s * B :=
    calc 2 * r * A ≤ 2 * (2 * s) * A := Nat.mul_le_mul_right A (Nat.mul_le_mul_left 2 hs)
      _ = s * (4 * A) := by
        rw [show 2 * (2 * s) = s * 4 by rw [← Nat.mul_assoc, Nat.mul_comm], Nat.mul_assoc]
      _ ≤ s * B := Nat.mul_le_mul_left s h4
  have e1 : 2 * (r * (P * A)) * Q = (2 * r * A) * (P * Q) := by
    rw [Nat.mul_comm P A, ← Nat.mul_assoc r A P, ← Nat.mul_assoc 2 (r * A) P, ← Nat.mul_assoc 2 r A,
      Nat.mul_assoc (2 * r * A) P Q]
  have e2 : s * P * (Q * B) = (s * B) * (P * Q) := by
    rw [Nat.mul_assoc s P (Q * B), Nat.mul_comm Q B, ← Nat.mul_assoc P B Q, Nat.mul_comm P B,
      Nat.mul_assoc B P Q, ← Nat.mul_assoc s B (P * Q)]
  rw [e1, e2]
  exact Nat.mul_le_mul_right _ core

/-- The integer core of the ratio: `2(t+2)²·779^{k'}·1000^k ≤ (t+1)²·779^k·1000^{k'}`. -/
theorem ratio_nat (j : Nat) :
    2 * ((j + 13 + 1) * (j + 13 + 1) * 779 ^ ((j + 13) * (j + 13 + 2))) *
        (1 * 1000 ^ ((j + 12) * (j + 12 + 2))) ≤
      (j + 12 + 1) * (j + 12 + 1) * 779 ^ ((j + 12) * (j + 12 + 2)) *
        (1 * (1 * 1000 ^ ((j + 13) * (j + 13 + 2)))) := by
  have ek : (j + 13) * (j + 13 + 2) = (j + 12) * (j + 12 + 2) + (2 * (j + 12) + 3) := expo (j + 12)
  have h4 := pow4 (2 * j)
  rw [show 2 * j + 27 = 2 * (j + 12) + 3 from rfl] at h4
  have hs : (j + 13 + 1) * (j + 13 + 1) ≤ 2 * ((j + 12 + 1) * (j + 12 + 1)) := sq_ratio (j + 12) (Nat.le_trans (by decide : 2 ≤ 12) (Nat.le_add_left 12 j))
  rw [ek, Nat.pow_add 779 ((j + 12) * (j + 12 + 2)) (2 * (j + 12) + 3),
    Nat.pow_add 1000 ((j + 12) * (j + 12 + 2)) (2 * (j + 12) + 3)]
  exact ratio_abs _ _ _ _ _ _ hs h4

theorem le_of_num_den {p q : Q'} {a b c d : Nat} (hpn : p.num = (a : Int)) (hpd : p.den = b)
    (hqn : q.num = (c : Int)) (hqd : q.den = d) (h : a * d ≤ c * b) : p ≤ q := by
  show p.num * (q.den : Int) ≤ q.num * (p.den : Int)
  rw [hpn, hpd, hqn, hqd, ← Int.natCast_mul, ← Int.natCast_mul]
  exact Int.ofNat_le.mpr h

theorem term_num (t : Nat) :
    (W1Cert.term t).num = (((t + 1) * (t + 1) * 779 ^ (t * (t + 2)) : Nat) : Int) := by
  show Int.ofNat ((t + 1) * (t + 1)) * (W1Cert.wQ ^ (t * (t + 2))).num = _
  rw [(wpow _).1, Int.natCast_mul]; rfl

theorem term_den (t : Nat) : (W1Cert.term t).den = 1 * 1000 ^ (t * (t + 2)) := by
  show (Q'.ofNat ((t + 1) * (t + 1)) * W1Cert.wQ ^ (t * (t + 2))).den = _
  rw [den_mul, (wpow _).2]; rfl

/-- **Term ratio for all `t ≥ 12`**: `2·term(t+1) ≤ term t` (general, not only `t < 46`). -/
theorem term_ratio (j : Nat) : Q'.ofNat 2 * W1Cert.term (j + 13) ≤ W1Cert.term (j + 12) := by
  refine le_of_num_den (a := 2 * ((j + 13 + 1) * (j + 13 + 1) * 779 ^ ((j + 13) * (j + 13 + 2))))
    (b := 1 * (1 * 1000 ^ ((j + 13) * (j + 13 + 2)))) ?_ ?_ (term_num (j + 12)) (term_den (j + 12)) ?_
  · show Int.ofNat 2 * (W1Cert.term (j + 13)).num = _
    rw [term_num, Int.natCast_mul]; rfl
  · rw [den_mul, term_den]; rfl
  · exact ratio_nat j

/-! ## 2. `Q'` order helpers -/

theorem le_sub {a b : Q'} (h : (0 : Q') ≤ b + -a) : a ≤ b := by
  have h' : (0 : Int) ≤ b.num * (a.den : Int) + -a.num * (b.den : Int) :=
    (Q'.zero_le_iff_num_nonneg _).mp h
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  rw [Int.neg_mul] at h'
  generalize b.num * (a.den : Int) = X at h'
  generalize a.num * (b.den : Int) = Y at h' ⊢
  exact Int.le_of_sub_nonneg (by rw [Int.sub_eq_add_neg]; exact h')

theorem nn_of_eqv {a b : Q'} (h : a ≈ b) (ha : (0 : Q') ≤ a) : (0 : Q') ≤ b :=
  Q'.le_trans' _ _ _ ha (Q'.le_of_eqv h)

theorem le_of_eqv_nn {a b E : Q'} (h : (b + -a) ≈ E) (hE : (0 : Q') ≤ E) : a ≤ b :=
  le_sub (nn_of_eqv (Q'.eqv_symm h) hE)

theorem le_of_two {a b E : Q'} (h : (Q'.ofInt 2 * (b + -a)) ≈ E) (hE : (0 : Q') ≤ E) : a ≤ b := by
  have h2 : (0 : Q') ≤ Q'.ofInt 2 * (b + -a) := nn_of_eqv (Q'.eqv_symm h) hE
  have hn : (0 : Int) ≤ 2 * (b + -a).num := (Q'.zero_le_iff_num_nonneg _).mp h2
  exact le_sub ((Q'.zero_le_iff_num_nonneg _).mpr (Int.le_of_mul_le_mul_left (a := 2) (by rw [Int.mul_zero]; exact hn) (by decide)))

theorem sq_nn (y : Q') : (0 : Q') ≤ y * y :=
  (Q'.zero_le_iff_num_nonneg _).mpr (by
    show (0 : Int) ≤ y.num * y.num
    by_cases h : (0 : Int) ≤ y.num
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge h)) (Int.le_of_lt (Int.lt_of_not_ge h)))

theorem ofNat_nn (k : Nat) : (0 : Q') ≤ Q'.ofNat k :=
  (Q'.zero_le_iff_num_nonneg _).mpr (Int.natCast_nonneg k)

theorem ofNat_succ (m : Nat) : (Q'.ofNat m + Q'.ofInt 1) ≈ Q'.ofNat (m + 1) := by
  show (Int.ofNat m * ((1 : Nat) : Int) + 1 * ((1 : Nat) : Int)) * ((1 : Nat) : Int) =
    Int.ofNat (m + 1) * ((1 * 1 - 1 + 1 : Nat) : Int)
  rw [show 1 * 1 - 1 + 1 = 1 from rfl]
  simp only [Int.natCast_one, Int.mul_one]
  rfl

theorem ofNat_mul (a b : Nat) : Q'.ofNat (a * b) ≈ (Q'.ofNat a * Q'.ofNat b) := by
  show ((a * b : Nat) : Int) * ((1 * 1 - 1 + 1 : Nat) : Int) = (((a : Nat) : Int) * ((b : Nat) : Int)) * ((1 : Nat) : Int)
  rw [show 1 * 1 - 1 + 1 = 1 from rfl, Int.natCast_mul]

/-! ## 3. The Chebyshev bound `|U_n(x)| ≤ n+1` on `[−1,1]` (cos-free) -/

/-- The invariant `a² − 2x·a·b + b²`. -/
def inv (x a b : Q') : Q' := a * a + -(Q'.ofInt 2 * x * a * b) + b * b

def invE (x a b : PolyExpr) : PolyExpr :=
  .add (.add (.mul a a) (.neg (.mul (.mul (.mul (.const 2) x) a) b))) (.mul b b)

theorem inv_step (x a b : Q') : inv x (Q'.ofInt 2 * x * a + -b) a ≈ inv x a b :=
  poly_identity_of_normal_eq
    (invE (.var 0) (.add (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.neg (.var 2))) (.var 1))
    (invE (.var 0) (.var 1) (.var 2)) (by decide) (fun | 0 => x | 1 => a | _ => b)

/-- **Pell-type invariant**: `U_{n+1}² − 2x U_{n+1} U_n + U_n² = 1`. -/
theorem inv_cheb (x : Q') : ∀ n, inv x (chebQ (n + 1) x) (chebQ n x) ≈ 1
  | 0 => poly_identity_of_normal_eq (invE (.var 0) (.mul (.const 2) (.var 0)) (.const 1))
      (.const 1) (by decide) (fun _ => x)
  | n + 1 => Q'.eqv_trans _ _ _ (inv_step x _ _) (inv_cheb x n)

section StepBound

private def P : PolyExpr := .add (.const 1) (.neg (.var 0))
private def Qe : PolyExpr := .add (.var 0) (.neg (.const (-1)))
private def Ue : PolyExpr := .add (.var 3) (.neg (.var 2))
private def Ve : PolyExpr := .add (.var 2) (.neg (.neg (.var 3)))
private def Ye : PolyExpr := .add (.var 1) (.neg (.mul (.var 0) (.var 2)))
private def Re : PolyExpr := .add (.const 1) (.neg (invE (.var 0) (.var 1) (.var 2)))
private def Se : PolyExpr := .mul (.const 2) (.add (.var 4) (.neg (.add (.var 3) (.const 1))))

private def E1 : PolyExpr :=
  .add (.add (.add (.add (.add (.mul P Ve) (.mul Qe Ue)) (.mul (.mul P Qe) (.mul (.var 2) (.var 2))))
    (.mul (.add (.const 1) (.neg Ye)) (.add (.const 1) (.neg Ye)))) Re) Se
private def L1 : PolyExpr := .mul (.const 2) (.add (.var 4) (.neg (.var 1)))

private def E2 : PolyExpr :=
  .add (.add (.add (.add (.add (.mul P Ue) (.mul Qe Ve)) (.mul (.mul P Qe) (.mul (.var 2) (.var 2))))
    (.mul (.add (.const 1) Ye) (.add (.const 1) Ye))) Re) Se
private def L2 : PolyExpr := .mul (.const 2) (.add (.var 1) (.neg (.neg (.var 4))))

private theorem id1 : normalize L1 = normalize E1 := by decide
private theorem id2 : normalize L2 = normalize E2 := by decide

/-- One step of the Chebyshev bound: from the invariant and `|b| ≤ N`, `|a| ≤ N + 1`. -/
theorem step_bound {x a b N M : Q'} (hx1 : Q'.ofInt (-1) ≤ x) (hx2 : x ≤ Q'.ofInt 1)
    (hinv : inv x a b ≈ 1) (hb1 : -N ≤ b) (hb2 : b ≤ N) (hM : (N + Q'.ofInt 1) ≈ M) :
    -M ≤ a ∧ a ≤ M := by
  let ρ : Nat → Q' := fun | 0 => x | 1 => a | 2 => b | 3 => N | _ => M
  have hp : (0 : Q') ≤ Q'.ofInt 1 + -x := sub_nonneg' hx2
  have hq : (0 : Q') ≤ x + -(Q'.ofInt (-1)) := sub_nonneg' hx1
  have hu : (0 : Q') ≤ N + -b := sub_nonneg' hb2
  have hv : (0 : Q') ≤ b + -(-N) := sub_nonneg' hb1
  have hr : (0 : Q') ≤ Q'.ofInt 1 + -(inv x a b) := sub_nonneg' (Q'.le_of_eqv hinv)
  have hs : (0 : Q') ≤ Q'.ofInt 2 * (M + -(N + Q'.ofInt 1)) :=
    Q'.mul_nonneg _ _ (by decide) (sub_nonneg' (Q'.le_of_eqv hM))
  have hpq : (0 : Q') ≤ (Q'.ofInt 1 + -x) * (x + -(Q'.ofInt (-1))) * (b * b) :=
    Q'.mul_nonneg _ _ (Q'.mul_nonneg _ _ hp hq) (sq_nn b)
  have hE1 : (0 : Q') ≤ eval ρ E1 :=
    Q'.zero_le_add _ _ (Q'.zero_le_add _ _ (Q'.zero_le_add _ _ (Q'.zero_le_add _ _
      (Q'.zero_le_add _ _ (Q'.mul_nonneg _ _ hp hv) (Q'.mul_nonneg _ _ hq hu)) hpq)
      (sq_nn _)) hr) hs
  have hE2 : (0 : Q') ≤ eval ρ E2 :=
    Q'.zero_le_add _ _ (Q'.zero_le_add _ _ (Q'.zero_le_add _ _ (Q'.zero_le_add _ _
      (Q'.zero_le_add _ _ (Q'.mul_nonneg _ _ hp hu) (Q'.mul_nonneg _ _ hq hv)) hpq)
      (sq_nn _)) hr) hs
  exact ⟨le_of_two (a := -M) (b := a) (poly_identity_of_normal_eq L2 E2 id2 ρ) hE2,
    le_of_two (a := a) (b := M) (poly_identity_of_normal_eq L1 E1 id1 ρ) hE1⟩

end StepBound

/-- **Chebyshev bound** `−(n+1) ≤ U_n(x) ≤ n+1` for rational `x ∈ [−1,1]`. -/
theorem cheb_bound {x : Q'} (hx1 : Q'.ofInt (-1) ≤ x) (hx2 : x ≤ Q'.ofInt 1) :
    ∀ n, -(Q'.ofNat (n + 1)) ≤ chebQ n x ∧ chebQ n x ≤ Q'.ofNat (n + 1)
  | 0 => ⟨show -(Q'.ofNat 1) ≤ Q'.ofInt 1 by decide, show Q'.ofInt 1 ≤ Q'.ofNat 1 by decide⟩
  | n + 1 => step_bound hx1 hx2 (inv_cheb x n) (cheb_bound hx1 hx2 n).1 (cheb_bound hx1 hx2 n).2
      (ofNat_succ (n + 1))

/-! ## 4. Partial sums of `f` -/

/-- `Σ_{t≤K} c t · U_t(x)`. -/
def chSum (c : Nat → Q') (x : Q') : Nat → Q'
  | 0 => c 0 * chebQ 0 x
  | K + 1 => chSum c x K + c (K + 1) * chebQ (K + 1) x

theorem chSum_congr {c c' : Nat → Q'} (x : Q') : ∀ K, (∀ s, s ≤ K → c s = c' s) →
    chSum c x K = chSum c' x K
  | 0, h => by show c 0 * _ = c' 0 * _; rw [h 0 (Nat.le_refl 0)]
  | K + 1, h => by
    show chSum c x K + c (K + 1) * _ = chSum c' x K + c' (K + 1) * _
    rw [chSum_congr x K (fun s hs => h s (Nat.le_succ_of_le hs)), h (K + 1) (Nat.le_refl _)]

/-- The heat-kernel partial sum `f_K(x) = Σ_{t≤K} (t+1) w^{t(t+2)} U_t(x)` (repo coefficients). -/
def fK (K : Nat) (x : Q') : Q' := chSum (coeffW W1Cert.wQ) x K

/-- The class function of the repo packet `heatKernelPacket K w` at `x = cos θ`. -/
def fPacket (K : Nat) (x : Q') : Q' := chSum (coeffAt (heatKernelPacket K W1Cert.wQ)) x K

theorem fPacket_eq (K : Nat) (x : Q') : fPacket K x = fK K x :=
  chSum_congr x K fun _ hs => coeffAt_heatKernelPacket (Nat.lt_succ_of_le hs)

/-! ### `fT = f_6` -/

private def mD : Q' := Q'.mkPos 1 Dsc (by decide)

private theorem coeff_ok : ∀ t, t ≤ 6 → (mD * Q'.ofInt (sc t)) ≈ coeffW W1Cert.wQ t
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | _ + 7, h => absurd h (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)))

private theorem fpart_eqv (x : Q') : ∀ n, n ≤ 6 →
    (mD * eval (fun _ => x) (Fpart n)) ≈ chSum (coeffW W1Cert.wQ) x n
  | 0, h => by
    show (mD * (Q'.ofInt (sc 0) * eval (fun _ => x) (Uexpr 0))) ≈ coeffW W1Cert.wQ 0 * chebQ 0 x
    rw [eval_Uexpr]
    exact Q'.eqv_trans _ _ _ (poly_identity_of_normal_eq (.mul (.var 0) (.mul (.var 1) (.var 2)))
      (.mul (.mul (.var 0) (.var 1)) (.var 2)) (by decide)
      (fun | 0 => mD | 1 => Q'.ofInt (sc 0) | _ => chebQ 0 x))
      (Q'.mul_eqv_congr_right _ _ _ (coeff_ok 0 h))
  | n + 1, h => by
    show (mD * (eval (fun _ => x) (Fpart n) + Q'.ofInt (sc (n + 1)) * eval (fun _ => x) (Uexpr (n + 1))))
      ≈ (chSum (coeffW W1Cert.wQ) x n + coeffW W1Cert.wQ (n + 1) * chebQ (n + 1) x)
    rw [eval_Uexpr]
    exact Q'.eqv_trans _ _ _ (poly_identity_of_normal_eq
      (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
      (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 3))) (by decide)
      (fun | 0 => mD | 1 => eval (fun _ => x) (Fpart n) | 2 => Q'.ofInt (sc (n + 1)) | _ => chebQ (n + 1) x))
      (Q'.add_eqv_congr' (fpart_eqv x n (Nat.le_of_succ_le h))
        (Q'.mul_eqv_congr_right _ _ _ (coeff_ok (n + 1) h)))

/-- The Bernstein-certified truncation is the partial sum `f_6`. -/
theorem fT_eqv (x : Q') : fT x ≈ fK 6 x := fpart_eqv x 6 (Nat.le_refl 6)

/-! ### The tail -/

def tailSum : Nat → Q'
  | 0 => 0
  | n + 1 => tailSum n + W1Cert.term (n + 7)

theorem term_nn (t : Nat) : (0 : Q') ≤ W1Cert.term t :=
  Q'.mul_nonneg _ _ (ofNat_nn _) (Q'.pow_nonneg _ (by decide) _)

theorem pow_eqv_qpow (q : Q') : ∀ n, (q ^ n) ≈ YMGap.Continuum.RGTransport.qpow q n
  | 0 => Q'.eqv_refl _
  | n + 1 => Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left _ _ _ (pow_eqv_qpow q n))
      (Q'.mul_comm_eqv _ _)

/-- `term t = coeffW w t · (t+1)`. -/
theorem term_coeff (t : Nat) :
    W1Cert.term t ≈ (coeffW W1Cert.wQ t * Q'.ofNat (t + 1)) :=
  Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (ofNat_mul (t + 1) (t + 1)))
    (Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left _ _ _ (pow_eqv_qpow _ _))
      (poly_identity_of_normal_eq (.mul (.mul (.var 0) (.var 0)) (.var 1))
        (.mul (.mul (.var 0) (.var 1)) (.var 0)) (by decide)
        (fun | 0 => Q'.ofNat (t + 1) | _ => YMGap.Continuum.RGTransport.qpow W1Cert.wQ (t * (t + 2)))))

theorem tail_mono : ∀ n k, tailSum n ≤ tailSum (n + k)
  | _, 0 => Q'.le_refl' _
  | n, k + 1 => Q'.le_trans' _ _ _ (tail_mono n k)
      (Q'.add_le_self_of_nonneg _ _ (term_nn _))

private def Ebound : Q' :=
  W1Cert.term 7 + W1Cert.term 8 + W1Cert.term 9 + W1Cert.term 10 + W1Cert.term 11 +
    Q'.ofNat 2 * W1Cert.term 12

theorem tail_inv : ∀ m, tailSum (m + 5) + Q'.ofNat 2 * W1Cert.term (m + 12) ≤ Ebound
  | 0 => Q'.le_of_eqv (poly_identity_of_normal_eq
      (.add (.add (.add (.add (.add (.add (.const 0) (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4))
        (.mul (.const 2) (.var 5)))
      (.add (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4))
        (.mul (.const 2) (.var 5))) (by decide)
      (fun | 0 => W1Cert.term 7 | 1 => W1Cert.term 8 | 2 => W1Cert.term 9 | 3 => W1Cert.term 10 | 4 => W1Cert.term 11 | _ => W1Cert.term 12))
  | m + 1 => by
    show tailSum (m + 5) + W1Cert.term (m + 12) + Q'.ofNat 2 * W1Cert.term (m + 13) ≤ Ebound
    refine Q'.le_trans' _ _ _ (Q'.add_le_add_left _ _ _ (term_ratio m)) ?_
    exact Q'.le_trans' _ _ _ (Q'.le_of_eqv (poly_identity_of_normal_eq
      (.add (.add (.var 0) (.var 1)) (.var 1)) (.add (.var 0) (.mul (.const 2) (.var 1))) (by decide)
      (fun | 0 => tailSum (m + 5) | _ => W1Cert.term (m + 12)))) (tail_inv m)

/-- **The infinite character tail is below `epsT0`, uniformly**: `Σ_{t=7}^{6+n} term t ≤ epsT0`. -/
theorem tail_le_epsT0 (n : Nat) : tailSum n ≤ W1Cert.epsT0 := by
  refine Q'.le_trans' _ _ (W1Cert.epsT0) ?_ W1Cert.epsT0_ge_tail
  by_cases hn : n ≤ 5
  · have h := tail_mono n (5 - n)
    rw [show n + (5 - n) = 0 + 5 from (Nat.add_sub_of_le hn).trans (Nat.zero_add 5).symm] at h
    exact Q'.le_trans' _ _ _ h (Q'.le_trans' _ _ _
      (Q'.add_le_self_of_nonneg _ _ (Q'.mul_nonneg _ _ (ofNat_nn 2) (term_nn _))) (tail_inv 0))
  · rw [show n = (n - 5) + 5 from (Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_not_le hn))).symm]
    exact Q'.le_trans' _ _ _
      (Q'.add_le_self_of_nonneg _ _ (Q'.mul_nonneg _ _ (ofNat_nn 2) (term_nn _))) (tail_inv (n - 5))

/-- `f_6 ≤ f_{6+n} + Σ_{t=7}^{6+n} term t` on `[−1,1]` (`|U_t| ≤ t+1`). -/
theorem partial_ge {x : Q'} (hx1 : Q'.ofInt (-1) ≤ x) (hx2 : x ≤ Q'.ofInt 1) :
    ∀ n, fK 6 x ≤ fK (n + 6) x + tailSum n
  | 0 => Q'.add_le_self_of_nonneg _ _ (Q'.le_refl' 0)
  | n + 1 => by
    have hU := (cheb_bound hx1 hx2 (n + 7)).1
    have hnn : (0 : Q') ≤ coeffW W1Cert.wQ (n + 7) * chebQ (n + 7) x + W1Cert.term (n + 7) := by
      refine nn_of_eqv (Q'.eqv_symm ?_)
        (Q'.mul_nonneg _ _ (coeffW_nonneg (w := W1Cert.wQ) (by decide) (n + 7)) (sub_nonneg' hU))
      exact Q'.eqv_trans _ _ _ (Q'.add_eqv_congr' (Q'.eqv_refl _) (term_coeff (n + 7)))
        (poly_identity_of_normal_eq (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
          (.mul (.var 0) (.add (.var 1) (.neg (.neg (.var 2))))) (by decide)
          (fun | 0 => coeffW W1Cert.wQ (n + 7) | 1 => chebQ (n + 7) x | _ => Q'.ofNat (n + 7 + 1)))
    show fK 6 x ≤ (fK (n + 6) x + coeffW W1Cert.wQ (n + 7) * chebQ (n + 7) x) +
      (tailSum n + W1Cert.term (n + 7))
    refine Q'.le_trans' _ _ _ (partial_ge hx1 hx2 n)
      (Q'.le_trans' _ _ _ (Q'.add_le_self_of_nonneg _ _ hnn) (Q'.le_of_eqv ?_))
    exact poly_identity_of_normal_eq (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) (by decide)
      (fun | 0 => fK (n + 6) x | 1 => tailSum n | 2 => coeffW W1Cert.wQ (n + 7) * chebQ (n + 7) x | _ => W1Cert.term (n + 7))

/-! ## 5. `CharTailLower_OPEN` discharged for every partial sum -/

/-- **`CharTailLower_OPEN` holds for every heat-kernel partial sum `f_K`, `K ≥ 6`.** -/
theorem charTailLower_fK (K : Nat) (hK : 6 ≤ K) : CharTailLower_OPEN (fK K) := by
  intro x h1 h2
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 6 := ⟨K - 6, (Nat.sub_add_cancel hK).symm⟩
  exact Q'.le_trans' _ _ _ (Q'.le_of_eqv (fT_eqv x))
    (Q'.le_trans' _ _ _ (partial_ge h1 h2 n) (Q'.add_le_add_left _ _ _ (tail_le_epsT0 n)))

/-- … and for the class function of the repo packet `heatKernelPacket K w`. -/
theorem charTailLower_packet (K : Nat) (hK : 6 ≤ K) : CharTailLower_OPEN (fPacket K) := by
  intro x h1 h2
  rw [fPacket_eq]
  exact charTailLower_fK K hK x h1 h2

/-- **`fmin ≤ f_K x`** on `[−1,1]`, uniformly in `K ≥ 6` (fully kernel-checked). -/
theorem fmin_le_fK (K : Nat) (hK : 6 ≤ K) (x : Q') (h1 : Q'.ofInt (-1) ≤ x) (h2 : x ≤ Q'.ofInt 1) :
    W1Cert.fmin ≤ fK K x :=
  fmin_le_f_of_tail _ (charTailLower_fK K hK) x h1 h2

theorem fmin_le_packet (K : Nat) (hK : 6 ≤ K) (x : Q') (h1 : Q'.ofInt (-1) ≤ x)
    (h2 : x ≤ Q'.ofInt 1) : W1Cert.fmin ≤ fPacket K x :=
  fmin_le_f_of_tail _ (charTailLower_packet K hK) x h1 h2

end YMGap.RG.FminTail

#check @YMGap.RG.FminTail.cheb_bound
#check @YMGap.RG.FminTail.term_ratio
#check @YMGap.RG.FminTail.tail_le_epsT0
#check @YMGap.RG.FminTail.fT_eqv
#check @YMGap.RG.FminTail.charTailLower_fK
#check @YMGap.RG.FminTail.charTailLower_packet
#check @YMGap.RG.FminTail.fmin_le_fK
#check @YMGap.RG.FminTail.fmin_le_packet
#print axioms YMGap.RG.FminTail.wpow
#print axioms YMGap.RG.FminTail.pow4
#print axioms YMGap.RG.FminTail.sq_ratio
#print axioms YMGap.RG.FminTail.ratio_nat
#print axioms YMGap.RG.FminTail.term_ratio
#print axioms YMGap.RG.FminTail.le_sub
#print axioms YMGap.RG.FminTail.le_of_two
#print axioms YMGap.RG.FminTail.ofNat_succ
#print axioms YMGap.RG.FminTail.ofNat_mul
#print axioms YMGap.RG.FminTail.inv_cheb
#print axioms YMGap.RG.FminTail.step_bound
#print axioms YMGap.RG.FminTail.cheb_bound
#print axioms YMGap.RG.FminTail.fPacket_eq
#print axioms YMGap.RG.FminTail.fT_eqv
#print axioms YMGap.RG.FminTail.term_coeff
#print axioms YMGap.RG.FminTail.tail_le_epsT0
#print axioms YMGap.RG.FminTail.partial_ge
#print axioms YMGap.RG.FminTail.charTailLower_fK
#print axioms YMGap.RG.FminTail.charTailLower_packet
#print axioms YMGap.RG.FminTail.fmin_le_fK
#print axioms YMGap.RG.FminTail.fmin_le_packet
