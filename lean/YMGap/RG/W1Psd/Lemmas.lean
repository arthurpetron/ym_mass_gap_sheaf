/-!
# W1Psd.Lemmas — finite sums, PSD-from-certificate (lemma (b)), packed-product coefficient (lemma (a))

Lean-core only (no Mathlib, no `grind`); axioms ⊆ {propext, Quot.sound}.  U(1)-true (pure arithmetic).

* `sumZ n f = f 0 + … + f (n-1)` over `Int`, `sumN` over `Nat` (explicit `Nat.rec`, kernel-friendly).
* `qf n H x = Σ_i Σ_j x_i H_ij x_j`;  `PSDZ n H := ∀ x, 0 ≤ qf n H x`.
* `psd_of_cert` (lemma (b)): if `Σ_i Σ_j |H_ij - sc·(R_i·R_j) - s δ_ij| ≤ s` and `0 ≤ sc`, then `PSDZ n H`.
* `psd_congr`: `H_ij = G_ij q_i q_j`, `q_i r_i = K ≠ 0` ⇒ (`PSDZ n H → PSDZ n G`).
* `kd_eq_sum` (lemma (a)): with `X = 2^B`, `a < X^L`, all base-`X` digits of `a` and `b` below `2^h`,
  `L·2^(2h+1) < X`: `((a*b) >>> (B(L-1))) % X = Σ_{k<L} digit_k(a) · digit_{L-1-k}(b)`.
-/
namespace YMGap.RG.W1Psd

/-! ## Finite sums -/

def sumZ (n : Nat) (f : Nat → Int) : Int := Nat.rec (motive := fun _ => Int) 0 (fun k ih => ih + f k) n
def sumN (n : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => ih + f k) n

@[simp] theorem sumZ_zero (f : Nat → Int) : sumZ 0 f = 0 := rfl
@[simp] theorem sumZ_succ (n : Nat) (f : Nat → Int) : sumZ (n + 1) f = sumZ n f + f n := rfl
@[simp] theorem sumN_zero (f : Nat → Nat) : sumN 0 f = 0 := rfl
@[simp] theorem sumN_succ (n : Nat) (f : Nat → Nat) : sumN (n + 1) f = sumN n f + f n := rfl

theorem sumZ_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) : sumZ n f = sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumN_congr {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k = g k) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, sumN_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumZ_add (n : Nat) (f g : Nat → Int) : sumZ n (fun k => f k + g k) = sumZ n f + sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ_succ, ih]; simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem sumZ_sub (n : Nat) (f g : Nat → Int) : sumZ n (fun k => f k - g k) = sumZ n f - sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ_succ, ih]; simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem sumZ_mul_left (n : Nat) (c : Int) (f : Nat → Int) : sumZ n (fun k => c * f k) = c * sumZ n f := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumZ_succ, ih, Int.mul_add]

theorem sumZ_mul_right (n : Nat) (c : Int) (f : Nat → Int) : sumZ n (fun k => f k * c) = sumZ n f * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumZ_succ, ih, Int.add_mul]

theorem sumZ_const (n : Nat) (c : Int) : sumZ n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumZ_succ, ih]; rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumN_add (n : Nat) (f g : Nat → Nat) : sumN n (fun k => f k + g k) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN_succ, ih]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem sumN_mul_left (n c : Nat) (f : Nat → Nat) : sumN n (fun k => c * f k) = c * sumN n f := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumN_succ, ih, Nat.mul_add]

theorem sumN_mul_right (n c : Nat) (f : Nat → Nat) : sumN n (fun k => f k * c) = sumN n f * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumN_succ, ih, Nat.add_mul]

theorem sumN_le {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k ≤ g k) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [sumN_succ]
    exact Nat.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem sumN_const (n c : Nat) : sumN n (fun _ => c) = n * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumN_succ, ih, Nat.succ_mul]

theorem sumZ_le {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k ≤ g k) : sumZ n f ≤ sumZ n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    simp only [sumZ_succ]
    exact Int.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem sumZ_nonneg {n : Nat} {f : Nat → Int} (h : ∀ k, k < n → 0 ≤ f k) : 0 ≤ sumZ n f := by
  have := sumZ_le (n := n) (f := fun _ => 0) (g := f) h
  rw [sumZ_const, Int.mul_zero] at this; exact this

theorem single_le_sumZ {n : Nat} {f : Nat → Int} (h : ∀ k, k < n → 0 ≤ f k) {i : Nat} (hi : i < n) :
    f i ≤ sumZ n f := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [sumZ_succ]
    have hn : 0 ≤ sumZ n f := sumZ_nonneg (fun k hk => h k (Nat.lt_succ_of_lt hk))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hA := ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) hlt
      have hB := h n (Nat.lt_succ_self n); exact Int.le_trans hA (Int.le_add_of_nonneg_right hB)
    · subst heq; exact Int.le_add_of_nonneg_left hn

theorem sumZ_comm (n m : Nat) (f : Nat → Nat → Int) :
    sumZ n (fun i => sumZ m (fun j => f i j)) = sumZ m (fun j => sumZ n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumZ_zero]; rw [sumZ_const]; simp
  | succ n ih =>
    simp only [sumZ_succ]
    rw [ih, ← sumZ_add]

theorem sumZ_delta (n : Nat) (g : Nat → Int) {i : Nat} (hi : i < n) :
    sumZ n (fun j => if i = j then g j else 0) = g i := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [sumZ_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [ih hlt]; have : i ≠ n := Nat.ne_of_lt hlt; simp [this]
    · subst heq
      have h0 : sumZ i (fun j => if i = j then g j else 0) = 0 := by
        rw [sumZ_congr (g := fun _ => 0) (fun k hk => by
          have : i ≠ k := fun h => Nat.lt_irrefl k (h ▸ hk)
          simp [this])]
        rw [sumZ_const]; simp
      rw [h0]; simp

theorem sumZ_neg (n : Nat) (f : Nat → Int) : sumZ n (fun k => -f k) = -sumZ n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ_succ, ih]; rw [Int.neg_add]

/-- `Σ_{t < hi - lo} f (lo + t)`. -/
def rangeZ (lo hi : Nat) (f : Nat → Int) : Int := sumZ (hi - lo) (fun t => f (lo + t))

theorem sumZ_split (a b : Nat) (f : Nat → Int) : sumZ (a + b) f = sumZ a f + sumZ b (fun t => f (a + t)) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, sumZ_succ, ih, sumZ_succ]; rw [Int.add_assoc]

theorem sumZ_eq_range {lo hi : Nat} (h : lo ≤ hi) (f : Nat → Int) :
    sumZ hi f = sumZ lo f + rangeZ lo hi f := by
  unfold rangeZ
  have : hi = lo + (hi - lo) := (Nat.add_sub_of_le h).symm
  conv => lhs; rw [this]
  exact sumZ_split lo (hi - lo) f

/-! ## Quadratic forms and lemma (b) -/

def iabs (z : Int) : Int := (z.natAbs : Int)

def qf (n : Nat) (H : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumZ n (fun i => sumZ n (fun j => x i * H i j * x j))

/-- Positive semidefiniteness of an integer matrix on indices `< n`, tested on integer vectors
(equivalent to rational vectors by homogeneity). -/
def PSDZ (n : Nat) (H : Nat → Nat → Int) : Prop := ∀ x : Nat → Int, 0 ≤ qf n H x

theorem mul_self_nonneg' (a : Int) : 0 ≤ a * a := by
  rw [← Int.natAbs_mul_self']; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := Int.natCast_nonneg _

theorem neg_iabs_le (a : Int) : -iabs a ≤ a := by
  unfold iabs; have h := @Int.le_natAbs (-a); rw [Int.natAbs_neg] at h; exact Int.neg_le_of_neg_le h

theorem iabs_mul (a b : Int) : iabs (a * b) = iabs a * iabs b := by
  unfold iabs; rw [Int.natAbs_mul, Int.natCast_mul]

/-- `|x_i| |x_j| ≤ Σ_k x_k²`. -/
theorem absmul_le_norm (n : Nat) (x : Nat → Int) {i j : Nat} (hi : i < n) (hj : j < n) :
    iabs (x i) * iabs (x j) ≤ sumZ n (fun k => x k * x k) := by
  have hnn : ∀ k, k < n → 0 ≤ x k * x k := fun k _ => mul_self_nonneg' _
  have sq : ∀ a : Int, iabs a * iabs a = a * a := fun a => by unfold iabs; exact Int.natAbs_mul_self' a
  rcases Int.le_total (iabs (x i)) (iabs (x j)) with h | h
  · have h1 : iabs (x i) * iabs (x j) ≤ iabs (x j) * iabs (x j) :=
      Int.mul_le_mul_of_nonneg_right h (iabs_nonneg _)
    rw [sq] at h1; exact Int.le_trans h1 (single_le_sumZ hnn hj)
  · have h1 : iabs (x i) * iabs (x j) ≤ iabs (x i) * iabs (x i) :=
      Int.mul_le_mul_of_nonneg_left h (iabs_nonneg _)
    rw [sq] at h1; exact Int.le_trans h1 (single_le_sumZ hnn hi)

/-- Gram part: `Σ_i Σ_j x_i (Σ_k R_ik R_jk) x_j = Σ_k (Σ_i x_i R_ik)^2 ≥ 0`. -/
theorem gram_nonneg (n : Nat) (R : Nat → Nat → Int) (x : Nat → Int) :
    0 ≤ sumZ n (fun i => sumZ n (fun j => x i * sumZ n (fun k => R i k * R j k) * x j)) := by
  have e1 : ∀ i j, x i * sumZ n (fun k => R i k * R j k) * x j
      = sumZ n (fun k => (x i * R i k) * (x j * R j k)) := by
    intro i j
    rw [← sumZ_mul_left, ← sumZ_mul_right]
    apply sumZ_congr; intro k _
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [e1]
  -- Σ_i Σ_j Σ_k = Σ_k Σ_i Σ_j
  have e2 : sumZ n (fun i => sumZ n (fun j => sumZ n (fun k => (x i * R i k) * (x j * R j k))))
      = sumZ n (fun k => sumZ n (fun i => sumZ n (fun j => (x i * R i k) * (x j * R j k)))) := by
    rw [sumZ_congr (g := fun i => sumZ n (fun k => sumZ n (fun j => (x i * R i k) * (x j * R j k))))
      (fun i _ => sumZ_comm n n (fun j k => (x i * R i k) * (x j * R j k)))]
    exact sumZ_comm n n (fun i k => sumZ n (fun j => (x i * R i k) * (x j * R j k)))
  rw [e2]
  apply sumZ_nonneg; intro k _
  have e3 : sumZ n (fun i => sumZ n (fun j => (x i * R i k) * (x j * R j k)))
      = sumZ n (fun i => x i * R i k) * sumZ n (fun j => x j * R j k) := by
    rw [← sumZ_mul_right]; apply sumZ_congr; intro i _; rw [sumZ_mul_left]
  rw [e3]; exact mul_self_nonneg' _

/-- **Lemma (b).** `H = sc·RRᵀ + s·I + E` with `Σ_{i,j}|E_ij| ≤ s`, `0 ≤ sc` ⇒ `H` is PSD. -/
theorem psd_of_cert (n : Nat) (H R : Nat → Nat → Int) (sc s : Int) (hsc : 0 ≤ sc)
    (hS : sumZ n (fun i => sumZ n (fun j =>
      iabs (H i j - sc * sumZ n (fun k => R i k * R j k) - (if i = j then s else 0)))) ≤ s) :
    PSDZ n H := by
  intro x
  let P : Nat → Nat → Int := fun i j => sumZ n (fun k => R i k * R j k)
  let E : Nat → Nat → Int := fun i j => H i j - sc * P i j - (if i = j then s else 0)
  let N : Int := sumZ n (fun k => x k * x k)
  have hN : 0 ≤ N := sumZ_nonneg (fun k _ => mul_self_nonneg' _)
  have hpt : ∀ i j, x i * H i j * x j
      = sc * (x i * P i j * x j) + (if i = j then s * (x i * x j) else 0) + x i * E i j * x j := by
    intro i j
    have hH : H i j = sc * P i j + (if i = j then s else 0) + E i j := by simp only [E]; rw [Int.sub_sub]; exact ((Int.add_comm _ _).trans (Int.sub_add_cancel _ _)).symm
    rw [hH]
    by_cases hij : i = j
    · simp only [hij, if_true]
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    · simp only [hij, if_false]
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_zero,
        Int.zero_mul, Int.add_zero]
  unfold qf
  rw [sumZ_congr (g := fun i => sc * sumZ n (fun j => x i * P i j * x j)
      + sumZ n (fun j => if i = j then s * (x i * x j) else 0) + sumZ n (fun j => x i * E i j * x j))
    (fun i _ => by rw [sumZ_congr (fun j _ => hpt i j), sumZ_add, sumZ_add, sumZ_mul_left])]
  rw [sumZ_add, sumZ_add, sumZ_mul_left]
  have hg : 0 ≤ sumZ n (fun i => sumZ n (fun j => x i * P i j * x j)) := gram_nonneg n R x
  have hd : sumZ n (fun i => sumZ n (fun j => if i = j then s * (x i * x j) else 0)) = s * N := by
    rw [sumZ_congr (g := fun i => s * (x i * x i)) (fun i hi => sumZ_delta n (fun j => s * (x i * x j)) hi)]
    rw [sumZ_mul_left]
  have he : -(sumZ n (fun i => sumZ n (fun j => iabs (E i j))) * N)
      ≤ sumZ n (fun i => sumZ n (fun j => x i * E i j * x j)) := by
    have : -(sumZ n (fun i => sumZ n (fun j => iabs (E i j))) * N)
        = sumZ n (fun i => sumZ n (fun j => -(iabs (E i j) * N))) := by
      rw [← sumZ_mul_right, ← sumZ_neg]
      apply sumZ_congr; intro i _
      rw [← sumZ_mul_right, ← sumZ_neg]
    rw [this]
    apply sumZ_le; intro i hi; apply sumZ_le; intro j hj
    have h1 := neg_iabs_le (x i * E i j * x j)
    have h2 : iabs (x i * E i j * x j) ≤ iabs (E i j) * N := by
      rw [iabs_mul, iabs_mul]
      have := absmul_le_norm n x hi hj
      have := Int.mul_le_mul_of_nonneg_left this (iabs_nonneg (E i j))
      calc iabs (x i) * iabs (E i j) * iabs (x j) = iabs (E i j) * (iabs (x i) * iabs (x j)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ ≤ _ := this
    exact Int.le_trans (Int.neg_le_neg h2) h1
  have hS' : sumZ n (fun i => sumZ n (fun j => iabs (E i j))) ≤ s := hS
  have hSN : sumZ n (fun i => sumZ n (fun j => iabs (E i j))) * N ≤ s * N :=
    Int.mul_le_mul_of_nonneg_right hS' hN
  have hsc' : 0 ≤ sc * sumZ n (fun i => sumZ n (fun j => x i * P i j * x j)) := Int.mul_nonneg hsc hg
  rw [hd, Int.add_assoc]; have h3 := Int.add_le_add hSN he; rw [Int.add_right_neg] at h3; exact Int.add_nonneg hsc' h3

/-- Congruence by a diagonal: `H_ij = G_ij q_i q_j`, `q_i r_i = K > 0` ⇒ (`PSDZ H → PSDZ G`). -/
theorem psd_congr (n : Nat) (H G : Nat → Nat → Int) (q r : Nat → Int) (K : Int) (hK : 0 < K)
    (hqr : ∀ i, i < n → q i * r i = K) (hH : ∀ i j, i < n → j < n → H i j = G i j * q i * q j) :
    PSDZ n H → PSDZ n G := by
  intro hP x
  have h := hP (fun i => x i * r i)
  unfold qf at h ⊢
  have e : sumZ n (fun i => sumZ n (fun j => x i * r i * H i j * (x j * r j)))
      = K * K * sumZ n (fun i => sumZ n (fun j => x i * G i j * x j)) := by
    rw [← sumZ_mul_left]; apply sumZ_congr; intro i hi
    rw [← sumZ_mul_left]; apply sumZ_congr; intro j hj
    rw [hH i j hi hj]
    have e2 : x i * r i * (G i j * q i * q j) * (x j * r j)
        = (q i * r i) * (q j * r j) * (x i * G i j * x j) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e2, hqr i hi, hqr j hj]
  rw [e] at h
  have hKK : 0 < K * K := Int.mul_pos hK hK
  rcases Int.lt_or_le (sumZ n (fun i => sumZ n (fun j => x i * G i j * x j))) 0 with hneg | hok
  · have := Int.mul_neg_of_pos_of_neg hKK hneg; exact absurd (Int.lt_of_le_of_lt h this) (Int.lt_irrefl 0)
  · exact hok

/-! ## Lemma (a): coefficient extraction from a product of packed numbers -/

/-- Base-`2^B` digit `k` of `x`. -/
def fld (B x k : Nat) : Nat := (x >>> (B * k)) % 2 ^ B
/-- Packed product read-out: digit `L-1` of `a * b`. -/
def kd (B L a b : Nat) : Nat := ((a * b) >>> (B * (L - 1))) % 2 ^ B

theorem fld_eq (B x k : Nat) : fld B x k = x / (2 ^ B) ^ k % 2 ^ B := by
  unfold fld; rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem div_lt_of_lt_mul' {x X Y : Nat} (h : x < X * Y) : x / X < Y := by
  apply Nat.lt_of_not_le; intro hc
  have := Nat.mul_le_mul_left X hc
  have h3 : X * (x / X) ≤ x := by
    first
    | exact Nat.mul_div_le x X
    | (have := Nat.mul_div_le x X; rw [Nat.mul_comm] at this; exact this)
  exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le h (Nat.le_trans this h3))

theorem lt_of_mul_lt_mul_right' {a b X : Nat} (h : a * X < b * X) : a < b := by
  apply Nat.lt_of_not_le; intro hc
  have := Nat.mul_le_mul_right X hc; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h this)

theorem mod_mul_succ' (x Y X : Nat) (hY : 0 < Y) (hX : 0 < X) :
    x % (Y * X) = x % Y + Y * (x / Y % X) := by
  have e1 := (Nat.mod_add_div x Y).symm
  have e2 := (Nat.mod_add_div (x / Y) X).symm
  have hb : x % Y + Y * (x / Y % X) < Y * X := by
    have h1 := Nat.mod_lt x hY
    have h2 := Nat.mod_lt (x / Y) hX
    have hA : Y * (x / Y % X) ≤ Y * (X - 1) := Nat.mul_le_mul_left Y (Nat.le_sub_one_of_lt h2)
    have hB : Y * (X - 1) + Y = Y * X := by
      rw [Nat.mul_sub, Nat.mul_one]; have : Y ≤ Y * X := Nat.le_mul_of_pos_right Y hX; exact Nat.sub_add_cancel this
    exact calc x % Y + Y * (x / Y % X) < Y + Y * (x / Y % X) := Nat.add_lt_add_right h1 _
      _ = Y * (x / Y % X) + Y := Nat.add_comm _ _
      _ ≤ Y * (X - 1) + Y := Nat.add_le_add_right hA Y
      _ = Y * X := hB
  have : x = (x % Y + Y * (x / Y % X)) + Y * X * (x / Y / X) := by
    conv => lhs; rw [e1, e2]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  conv => lhs; rw [this]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem sumN_succ_front (L : Nat) (f : Nat → Nat) : sumN (L + 1) f = f 0 + sumN L (fun k => f (k + 1)) := by
  induction L with
  | zero => simp
  | succ L ih => rw [sumN_succ, ih, sumN_succ]; rw [Nat.add_assoc]

theorem digits_sum (B : Nat) : ∀ (L x : Nat), x < (2 ^ B) ^ L →
    x = sumN L (fun k => fld B x k * (2 ^ B) ^ k) := by
  intro L
  induction L with
  | zero => intro x hx; simp at hx; subst hx; rfl
  | succ L ih =>
    intro x hx
    have hX : 0 < 2 ^ B := Nat.pow_pos (by decide)
    rw [sumN_succ_front]
    have hq : x / 2 ^ B < (2 ^ B) ^ L := by
      rw [Nat.pow_succ, Nat.mul_comm] at hx
      exact div_lt_of_lt_mul' hx
    have e1 := ih (x / 2 ^ B) hq
    have e2 : ∀ k, fld B x (k + 1) * (2 ^ B) ^ (k + 1) = 2 ^ B * (fld B (x / 2 ^ B) k * (2 ^ B) ^ k) := by
      intro k
      rw [fld_eq, fld_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm ((2 ^ B) ^ k) (2 ^ B)]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [sumN_congr (fun k _ => e2 k), sumN_mul_left, ← e1]
    have e0 : fld B x 0 * (2 ^ B) ^ 0 = x % 2 ^ B := by rw [fld_eq]; simp
    rw [e0]; exact (Nat.mod_add_div x (2 ^ B)).symm

theorem mod_pow_bound (B h b : Nat) (hX2 : 2 ≤ 2 ^ B) :
    ∀ p, (∀ m, m < p → fld B b m < 2 ^ h) → b % (2 ^ B) ^ p * 2 ^ B ≤ 2 ^ (h + 1) * (2 ^ B) ^ p := by
  intro p
  induction p with
  | zero => intro _; simp [Nat.mod_one]
  | succ p ih =>
    intro hd
    have ih' := ih (fun m hm => hd m (Nat.lt_succ_of_lt hm))
    have hdp : b / (2 ^ B) ^ p % 2 ^ B < 2 ^ h := by rw [← fld_eq]; exact hd p (Nat.lt_succ_self p)
    rw [Nat.pow_succ, mod_mul_succ' b _ _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) hX2)) (Nat.lt_of_lt_of_le (by decide) hX2), ← Nat.pow_succ]
    -- (r + X^p d) X ≤ 2^(h+1) X^(p+1)
    generalize hr : b % (2 ^ B) ^ p = r at ih'
    generalize hdd : b / (2 ^ B) ^ p % 2 ^ B = d at hdp
    generalize hXX : 2 ^ B = X at ih' hdp hX2 ⊢
    generalize hY : X ^ p = Y at ih' ⊢
    have hpow : X ^ (p + 1) = Y * X := by rw [Nat.pow_succ, hY]
    rw [hpow, Nat.pow_succ]
    have h1 : 2 ^ h * 2 * Y ≤ 2 ^ h * (Y * X) := by
      rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Y hX2
    have h2 : Y * d * X ≤ 2 ^ h * (Y * X) := by
      have : d ≤ 2 ^ h := Nat.le_of_lt hdp
      calc Y * d * X = d * (Y * X) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ 2 ^ h * (Y * X) := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul]
    have : 2 ^ h * 2 * (Y * X) = 2 ^ h * (Y * X) + 2 ^ h * (Y * X) := by
      rw [Nat.mul_assoc, Nat.two_mul]; simp only [Nat.mul_add, Nat.add_mul]
    rw [this]
    exact Nat.add_le_add (Nat.le_trans ih' h1) h2

/-- **Lemma (a).** Packed-product coefficient = dot product of digit vectors. -/
theorem kd_eq_sum (B L h a b : Nat) (hL1 : 1 ≤ L) (hX2 : 2 ≤ 2 ^ B)
    (ha : a < (2 ^ B) ^ L)
    (hda : ∀ k, k < L → fld B a k < 2 ^ h) (hdb : ∀ m, m < L → fld B b m < 2 ^ h)
    (hsz : L * (2 ^ h * 2 ^ (h + 1)) < 2 ^ B) :
    kd B L a b = sumN L (fun k => fld B a k * fld B b (L - 1 - k)) := by
  generalize hXd : 2 ^ B = X at hX2 hsz
  have hXpos : 0 < X := Nat.lt_of_lt_of_le (by decide) hX2
  have hY : 0 < X ^ (L - 1) := Nat.pow_pos hXpos
  -- per-digit decomposition of X^k * b
  have dec : ∀ k, k < L → X ^ k * b
      = X ^ k * (b % X ^ (L - 1 - k)) + X ^ (L - 1) * fld B b (L - 1 - k)
        + X ^ (L - 1) * (X * (b / X ^ (L - 1 - k + 1))) := by
    intro k hk
    have e1 := (Nat.mod_add_div b (X ^ (L - 1 - k))).symm
    have e2 := (Nat.mod_add_div (b / X ^ (L - 1 - k)) X).symm
    have e3 : b / X ^ (L - 1 - k) / X = b / X ^ (L - 1 - k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have e4 : fld B b (L - 1 - k) = b / X ^ (L - 1 - k) % X := by rw [fld_eq, hXd]
    have e5 : X ^ k * X ^ (L - 1 - k) = X ^ (L - 1) := by rw [← Nat.pow_add]; congr 1; exact Nat.add_sub_of_le (Nat.le_sub_one_of_lt hk)
    rw [e4]
    conv => lhs; rw [e1, e2, e3]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc (X ^ k) (X ^ (L - 1 - k)),
      ← Nat.mul_assoc (X ^ k) (X ^ (L - 1 - k)), e5, Nat.add_assoc]
  have hdig := digits_sum B L a (hXd ▸ ha)
  rw [hXd] at hdig
  have hab : a * b = sumN L (fun k => fld B a k * (X ^ k * b)) := by
    conv => lhs; rw [hdig]
    rw [← sumN_mul_right]; apply sumN_congr; intro k _; rw [Nat.mul_assoc]
  let Lo := sumN L (fun k => fld B a k * (X ^ k * (b % X ^ (L - 1 - k))))
  let Mid := sumN L (fun k => fld B a k * fld B b (L - 1 - k))
  let Hi := sumN L (fun k => fld B a k * (b / X ^ (L - 1 - k + 1)))
  have hsplit : a * b = Lo + X ^ (L - 1) * (Mid + X * Hi) := by
    rw [hab]
    rw [sumN_congr (g := fun k => fld B a k * (X ^ k * (b % X ^ (L - 1 - k)))
        + X ^ (L - 1) * (fld B a k * fld B b (L - 1 - k))
        + X ^ (L - 1) * (X * (fld B a k * (b / X ^ (L - 1 - k + 1))))) (fun k hk => by
          rw [dec k hk]; simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm])]
    rw [sumN_add, sumN_add, sumN_mul_left, sumN_mul_left, sumN_mul_left, Nat.mul_add, Nat.add_assoc]
  -- bounds
  have h2h : 2 ^ h ≤ 2 ^ h * 2 ^ (h + 1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hLo : Lo < X ^ (L - 1) := by
    have hb : ∀ k, k < L → fld B a k * (X ^ k * (b % X ^ (L - 1 - k))) * X
        ≤ 2 ^ h * 2 ^ (h + 1) * X ^ (L - 1) := by
      intro k hk
      have m := mod_pow_bound B h b (hXd ▸ hX2) (L - 1 - k) (fun m hm => hdb m (Nat.lt_of_lt_of_le hm (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))))
      rw [hXd] at m
      have e5 : X ^ k * X ^ (L - 1 - k) = X ^ (L - 1) := by rw [← Nat.pow_add]; congr 1; exact Nat.add_sub_of_le (Nat.le_sub_one_of_lt hk)
      calc fld B a k * (X ^ k * (b % X ^ (L - 1 - k))) * X
          = fld B a k * (X ^ k * (b % X ^ (L - 1 - k) * X)) := by simp only [Nat.mul_assoc]
        _ ≤ 2 ^ h * (X ^ k * (2 ^ (h + 1) * X ^ (L - 1 - k))) :=
            Nat.mul_le_mul (Nat.le_of_lt (hda k hk)) (Nat.mul_le_mul_left _ m)
        _ = 2 ^ h * 2 ^ (h + 1) * (X ^ k * X ^ (L - 1 - k)) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = 2 ^ h * 2 ^ (h + 1) * X ^ (L - 1) := by rw [e5]
    have hs : Lo * X ≤ L * (2 ^ h * 2 ^ (h + 1) * X ^ (L - 1)) := by
      show sumN L (fun k => fld B a k * (X ^ k * (b % X ^ (L - 1 - k)))) * X ≤ _
      rw [← sumN_mul_right, ← sumN_const]; exact sumN_le hb
    have hlt : L * (2 ^ h * 2 ^ (h + 1) * X ^ (L - 1)) < X * X ^ (L - 1) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hsz hY
    have : Lo * X < X ^ (L - 1) * X := by rw [Nat.mul_comm (X ^ (L - 1))]; exact Nat.lt_of_le_of_lt hs hlt
    exact lt_of_mul_lt_mul_right' this
  have hMid : Mid < X := by
    have : Mid ≤ L * (2 ^ h * 2 ^ (h + 1)) := by
      show sumN L (fun k => fld B a k * fld B b (L - 1 - k)) ≤ _
      rw [← sumN_const]; apply sumN_le; intro k hk
      exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt (hda k hk)) (Nat.le_of_lt (hdb (L - 1 - k) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hL1 Nat.one_pos)))))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ h)))
    exact Nat.lt_of_le_of_lt this hsz
  unfold kd
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, hXd, hsplit, Nat.add_mul_div_left _ _ hY,
    Nat.div_eq_of_lt hLo, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hMid]

end YMGap.RG.W1Psd
