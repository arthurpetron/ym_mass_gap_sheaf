/-
**Half-block cosine bound, as an inequality on nonnegative reals (Nats).**

Plan `PLAN-BASE-IF-P2OPP-2026-12-01` §3.2 (2) / plumber (c): analogue of
PINNED-HALF §13.2 step 2.  For a (possibly non-symmetric) block `B = L·R`,
the Hilbert cross-ratio is bounded by `1 / ρ_min²`, where
`ρ(x,y) = ⟨L_x, R_y⟩ / (‖L_x‖ ‖R_y‖)`.

On paper this is `Δ(B) ≤ −2 log ρ_min` (not always sharp for non-palindromic
blocks).  Here only the cross-ratio inequality is formalised, in cleared
Nat form, from Cauchy–Schwarz and a lower bound on `ρ`.  Square roots are
avoided: the bound is obtained by comparing squares and applying
`le_of_sq_le`.

Mathlib-free; axioms ⊆ {propext, Quot.sound}; no `omega`/`simpa`/`sorry`/
`native_decide`/`Classical`.  Tag: U(1)-true (Cauchy–Schwarz; group-blind).
-/

namespace YMGap.RG.HalfBlockCosine

set_option autoImplicit false

/-- Finite sum `f 0 + ⋯ + f (n-1)`. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

def dot (n : Nat) (a b : Nat → Nat) : Nat := sumN n (fun i => a i * b i)
def nsq (n : Nat) (a : Nat → Nat) : Nat := sumN n (fun i => a i * a i)

theorem dot_succ (n : Nat) (a b : Nat → Nat) :
    dot (n + 1) a b = dot n a b + a n * b n :=
  rfl

theorem nsq_succ (n : Nat) (a : Nat → Nat) :
    nsq (n + 1) a = nsq n a + a n * a n :=
  rfl

theorem uv_sq (u v : Nat) : (u * v) * (u * v) = (u * u) * (v * v) := by
  simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- `(x + k)² = x² + 2 x k + k²`. -/
theorem add_sq (x k : Nat) :
    (x + k) * (x + k) = x * x + 2 * x * k + k * k := by
  have hxk : x * k + k * x = 2 * x * k := by
    calc x * k + k * x
        = x * k + x * k := by rw [Nat.mul_comm k x]
      _ = 2 * (x * k) := (Nat.two_mul (x * k)).symm
      _ = 2 * x * k := (Nat.mul_assoc 2 x k).symm
  calc (x + k) * (x + k)
      = (x + k) * x + (x + k) * k := Nat.mul_add _ _ _
    _ = x * x + k * x + (x * k + k * k) := by rw [Nat.add_mul, Nat.add_mul]
    _ = x * x + k * x + x * k + k * k := by simp only [Nat.add_assoc]
    _ = x * x + (x * k + k * x) + k * k := by
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = x * x + 2 * x * k + k * k := by rw [hxk]

/-- If `x ≤ y`, then `x² + y² = 2 x y + (y − x)²`.  Uses `propext` via
    `Nat.add_sub_of_le`. -/
theorem sq_add_eq_two_mul_add_sq_sub {x y : Nat} (h : x ≤ y) :
    x * x + y * y = 2 * x * y + (y - x) * (y - x) := by
  have hk : x + (y - x) = y := Nat.add_sub_of_le h
  have hy : y = x + (y - x) := hk.symm
  have ysq : y * y = x * x + 2 * x * (y - x) + (y - x) * (y - x) := by
    have hsq : (x + (y - x)) * (x + (y - x))
        = x * x + 2 * x * (y - x) + (y - x) * (y - x) := add_sq x (y - x)
    exact (congrArg (fun z => z * z) hy).trans hsq
  have twoxy : 2 * x * y = 2 * x * x + 2 * x * (y - x) := by
    have hmul : 2 * x * (x + (y - x)) = 2 * x * x + 2 * x * (y - x) :=
      Nat.mul_add (2 * x) x (y - x)
    exact (congrArg (fun z => 2 * x * z) hy).trans hmul
  have h2xx : 2 * (x * x) = 2 * x * x := (Nat.mul_assoc 2 x x).symm
  calc x * x + y * y
      = x * x + (x * x + 2 * x * (y - x) + (y - x) * (y - x)) := by rw [ysq]
    _ = (x * x + x * x) + 2 * x * (y - x) + (y - x) * (y - x) := by
          simp only [Nat.add_assoc]
    _ = 2 * (x * x) + 2 * x * (y - x) + (y - x) * (y - x) := by
          rw [← Nat.two_mul]
    _ = 2 * x * x + 2 * x * (y - x) + (y - x) * (y - x) := by rw [h2xx]
    _ = 2 * x * y + (y - x) * (y - x) := by rw [← twoxy]

/-- `2 x y ≤ x² + y²`, from `(x − y)² ≥ 0`. -/
theorem two_mul_le_sq_add (x y : Nat) : 2 * x * y ≤ x * x + y * y := by
  cases Nat.le_total x y with
  | inl hxy =>
      have e := sq_add_eq_two_mul_add_sq_sub hxy
      have : 2 * x * y ≤ 2 * x * y + (y - x) * (y - x) := Nat.le_add_right _ _
      rw [← e] at this
      exact this
  | inr hyx =>
      have e := sq_add_eq_two_mul_add_sq_sub hyx
      have : 2 * y * x ≤ 2 * y * x + (x - y) * (x - y) := Nat.le_add_right _ _
      rw [← e] at this
      have h1 : 2 * y * x = 2 * x * y := by
        calc 2 * y * x
            = 2 * (y * x) := Nat.mul_assoc 2 y x
          _ = 2 * (x * y) := by rw [Nat.mul_comm y x]
          _ = 2 * x * y := (Nat.mul_assoc 2 x y).symm
      have h2 : y * y + x * x = x * x + y * y := Nat.add_comm _ _
      rw [h1, h2] at this
      exact this

/-- If `a² ≤ b²` then `a ≤ b`. -/
theorem sq_lt_of_lt {a b : Nat} (h : a < b) : a * a < b * b := by
  cases a with
  | zero =>
      exact Nat.mul_pos h h
  | succ a =>
      have hpos : 0 < a + 1 := Nat.succ_pos _
      have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) h
      have h1 : (a + 1) * (a + 1) < b * (a + 1) := Nat.mul_lt_mul_of_pos_right h hpos
      have h2 : b * (a + 1) < b * b := Nat.mul_lt_mul_of_pos_left h hb
      exact Nat.lt_trans h1 h2

theorem le_of_sq_le {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl hba =>
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h (sq_lt_of_lt hba)))
  | inr hle => exact hle

/-- Cross term of the Cauchy–Schwarz inductive step:
    `2 ⟨a,b⟩ u v ≤ |a|² v² + |b|² u²`. -/
theorem cs_cross (n : Nat) (a b : Nat → Nat) (u v : Nat) :
    2 * (dot n a b) * (u * v) ≤ nsq n a * (v * v) + nsq n b * (u * u) := by
  induction n with
  | zero =>
      have hd : dot 0 a b = 0 := rfl
      have hA : nsq 0 a = 0 := rfl
      have hB : nsq 0 b = 0 := rfl
      rw [hd, hA, hB]
      have hz : 2 * 0 * (u * v) = 0 := by
        have h20 : 2 * 0 = 0 := Nat.mul_zero 2
        rw [h20, Nat.zero_mul]
      have hr : 0 * (v * v) + 0 * (u * u) = 0 := by
        rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
      rw [hz, hr]
      exact Nat.le_refl 0
  | succ n ih =>
      have hL : 2 * (dot n a b + a n * b n) * (u * v)
          = 2 * (dot n a b) * (u * v) + 2 * (a n * b n) * (u * v) := by
        have h : 2 * (dot n a b + a n * b n)
            = 2 * (dot n a b) + 2 * (a n * b n) := Nat.mul_add 2 _ _
        rw [h, Nat.add_mul]
      have hR : (nsq n a + a n * a n) * (v * v) + (nsq n b + b n * b n) * (u * u)
          = (nsq n a * (v * v) + nsq n b * (u * u))
            + (a n * a n * (v * v) + b n * b n * (u * u)) := by
        rw [Nat.add_mul, Nat.add_mul]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      have hpt : 2 * (a n * v) * (b n * u)
          ≤ (a n * v) * (a n * v) + (b n * u) * (b n * u) :=
        two_mul_le_sq_add (a n * v) (b n * u)
      have hre : 2 * (a n * v) * (b n * u) = 2 * (a n * b n) * (u * v) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hsq : (a n * v) * (a n * v) + (b n * u) * (b n * u)
          = a n * a n * (v * v) + b n * b n * (u * u) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      have hstep : 2 * (a n * b n) * (u * v)
          ≤ a n * a n * (v * v) + b n * b n * (u * u) := by
        have : 2 * (a n * v) * (b n * u)
            ≤ (a n * v) * (a n * v) + (b n * u) * (b n * u) := hpt
        rw [hre, hsq] at this
        exact this
      have : 2 * (dot n a b) * (u * v) + 2 * (a n * b n) * (u * v)
          ≤ (nsq n a * (v * v) + nsq n b * (u * u))
            + (a n * a n * (v * v) + b n * b n * (u * u)) :=
        Nat.add_le_add ih hstep
      rw [dot_succ, nsq_succ, nsq_succ, hL, hR]
      exact this

/-- Cauchy–Schwarz on nonnegative Nats: `⟨a,b⟩² ≤ |a|² |b|²`. -/
theorem cauchy_schwarz (n : Nat) (a b : Nat → Nat) :
    dot n a b * dot n a b ≤ nsq n a * nsq n b := by
  induction n with
  | zero =>
      exact Nat.le_refl 0
  | succ n ih =>
      have lhs : (dot n a b + a n * b n) * (dot n a b + a n * b n)
          = dot n a b * dot n a b + 2 * (dot n a b) * (a n * b n)
            + (a n * b n) * (a n * b n) :=
        add_sq (dot n a b) (a n * b n)
      have rhs : (nsq n a + a n * a n) * (nsq n b + b n * b n)
          = nsq n a * nsq n b + nsq n a * (b n * b n)
            + nsq n b * (a n * a n) + (a n * a n) * (b n * b n) := by
        calc (nsq n a + a n * a n) * (nsq n b + b n * b n)
            = (nsq n a + a n * a n) * nsq n b
              + (nsq n a + a n * a n) * (b n * b n) := Nat.mul_add _ _ _
          _ = nsq n a * nsq n b + (a n * a n) * nsq n b
              + (nsq n a * (b n * b n) + (a n * a n) * (b n * b n)) := by
                rw [Nat.add_mul, Nat.add_mul]
          _ = nsq n a * nsq n b + nsq n a * (b n * b n)
              + nsq n b * (a n * a n) + (a n * a n) * (b n * b n) := by
                have : (a n * a n) * nsq n b = nsq n b * (a n * a n) := Nat.mul_comm _ _
                rw [this]
                simp only [Nat.add_assoc, Nat.add_comm]
      have huv : (a n * b n) * (a n * b n) = (a n * a n) * (b n * b n) := uv_sq (a n) (b n)
      have hcross : 2 * (dot n a b) * (a n * b n)
          ≤ nsq n a * (b n * b n) + nsq n b * (a n * a n) :=
        cs_cross n a b (a n) (b n)
      have hsum : dot n a b * dot n a b + 2 * (dot n a b) * (a n * b n)
            + (a n * b n) * (a n * b n)
          ≤ nsq n a * nsq n b + nsq n a * (b n * b n)
            + nsq n b * (a n * a n) + (a n * a n) * (b n * b n) := by
        rw [huv]
        have h1 : dot n a b * dot n a b + 2 * (dot n a b) * (a n * b n)
            ≤ nsq n a * nsq n b + (nsq n a * (b n * b n) + nsq n b * (a n * a n)) :=
          Nat.add_le_add ih hcross
        have h2 := Nat.add_le_add_right h1 ((a n * a n) * (b n * b n))
        simp only [Nat.add_assoc] at h2 ⊢
        exact h2
      rw [dot_succ, nsq_succ, nsq_succ, lhs, rhs]
      exact hsum

/-- Hypothesis: every pairwise block entry satisfies the squared cosine
    lower bound `ρn² · |L_x|² · |R_y|² ≤ ρd² · B(x,y)²`. -/
def RhoLower (ρn ρd : Nat) (NL NR : Nat → Nat) (B : Nat → Nat → Nat) : Prop :=
  ∀ x y, ρn * ρn * NL x * NR y ≤ ρd * ρd * B x y * B x y

/-- Cleared Hilbert cross-ratio bound `CR ≤ 1 / ρ_min²`:
    `B(x,y) B(x',y') ρn² ≤ B(x,y') B(x',y) ρd²`. -/
def CrossRatioLe (ρn ρd : Nat) (B : Nat → Nat → Nat) (x y x' y' : Nat) : Prop :=
  B x y * B x' y' * (ρn * ρn) ≤ B x y' * B x' y * (ρd * ρd)

/-- **Half-block cosine bound (PROVED, U(1)-true), conditional on `RhoLower`.**
    Cauchy–Schwarz on the two “same-parity” pairs and the cosine lower bound
    on the two “cross” pairs imply, after comparing squares, the cross-ratio
    inequality. -/
theorem half_block_cosine_of_rhoLower
    (n : Nat) (L R : Nat → Nat → Nat) (ρn ρd : Nat) (B : Nat → Nat → Nat)
    (hB : ∀ x y, B x y = dot n (L x) (R y))
    (hρ : RhoLower ρn ρd (fun x => nsq n (L x)) (fun y => nsq n (R y)) B)
    (x y x' y' : Nat) :
    CrossRatioLe ρn ρd B x y x' y' := by
  have cs_xy : B x y * B x y ≤ nsq n (L x) * nsq n (R y) := by
    rw [hB x y]; exact cauchy_schwarz n (L x) (R y)
  have cs_xpyp : B x' y' * B x' y' ≤ nsq n (L x') * nsq n (R y') := by
    rw [hB x' y']; exact cauchy_schwarz n (L x') (R y')
  have r_xyp : ρn * ρn * nsq n (L x) * nsq n (R y')
      ≤ ρd * ρd * B x y' * B x y' := hρ x y'
  have r_xpy : ρn * ρn * nsq n (L x') * nsq n (R y)
      ≤ ρd * ρd * B x' y * B x' y := hρ x' y
  have hCS : (B x y * B x' y') * (B x y * B x' y')
      ≤ (nsq n (L x) * nsq n (R y)) * (nsq n (L x') * nsq n (R y')) := by
    have h1 := Nat.mul_le_mul cs_xy cs_xpyp
    have re : B x y * B x y * (B x' y' * B x' y')
        = (B x y * B x' y') * (B x y * B x' y') := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [← re]; exact h1
  have hNL : nsq n (L x) * nsq n (R y) * nsq n (L x') * nsq n (R y')
      = nsq n (L x) * nsq n (R y') * nsq n (L x') * nsq n (R y) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hL : (B x y * B x' y' * (ρn * ρn)) * (B x y * B x' y' * (ρn * ρn))
      ≤ (nsq n (L x) * nsq n (R y) * nsq n (L x') * nsq n (R y'))
        * ((ρn * ρn) * (ρn * ρn)) := by
    have re : (B x y * B x' y' * (ρn * ρn)) * (B x y * B x' y' * (ρn * ρn))
        = (B x y * B x' y') * (B x y * B x' y') * ((ρn * ρn) * (ρn * ρn)) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [re]
    have re2 : (nsq n (L x) * nsq n (R y)) * (nsq n (L x') * nsq n (R y'))
          * ((ρn * ρn) * (ρn * ρn))
        = (nsq n (L x) * nsq n (R y) * nsq n (L x') * nsq n (R y'))
          * ((ρn * ρn) * (ρn * ρn)) := by
      simp only [Nat.mul_assoc]
    rw [← re2]
    exact Nat.mul_le_mul_right _ hCS
  have hmid : (B x y * B x' y' * (ρn * ρn)) * (B x y * B x' y' * (ρn * ρn))
      ≤ (ρn * ρn) * (ρn * ρn)
        * (nsq n (L x) * nsq n (R y') * nsq n (L x') * nsq n (R y)) := by
    have re : (nsq n (L x) * nsq n (R y) * nsq n (L x') * nsq n (R y'))
          * ((ρn * ρn) * (ρn * ρn))
        = (ρn * ρn) * (ρn * ρn)
          * (nsq n (L x) * nsq n (R y') * nsq n (L x') * nsq n (R y)) := by
      rw [hNL]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [re] at hL; exact hL
  have hρp : (ρn * ρn) * (ρn * ρn)
        * (nsq n (L x) * nsq n (R y') * nsq n (L x') * nsq n (R y))
      ≤ (B x y' * B x' y * (ρd * ρd)) * (B x y' * B x' y * (ρd * ρd)) := by
    have h1 := Nat.mul_le_mul r_xyp r_xpy
    have reL : (ρn * ρn * nsq n (L x) * nsq n (R y'))
          * (ρn * ρn * nsq n (L x') * nsq n (R y))
        = (ρn * ρn) * (ρn * ρn)
          * (nsq n (L x) * nsq n (R y') * nsq n (L x') * nsq n (R y)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have reR : (ρd * ρd * B x y' * B x y') * (ρd * ρd * B x' y * B x' y)
        = (B x y' * B x' y * (ρd * ρd)) * (B x y' * B x' y * (ρd * ρd)) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [reL, reR] at h1; exact h1
  have hchain : (B x y * B x' y' * (ρn * ρn)) * (B x y * B x' y' * (ρn * ρn))
      ≤ (B x y' * B x' y * (ρd * ρd)) * (B x y' * B x' y * (ρd * ρd)) :=
    Nat.le_trans hmid hρp
  exact le_of_sq_le hchain

end YMGap.RG.HalfBlockCosine

#check YMGap.RG.HalfBlockCosine.cauchy_schwarz
#print axioms YMGap.RG.HalfBlockCosine.cauchy_schwarz
#check YMGap.RG.HalfBlockCosine.half_block_cosine_of_rhoLower
#print axioms YMGap.RG.HalfBlockCosine.half_block_cosine_of_rhoLower
#check YMGap.RG.HalfBlockCosine.le_of_sq_le
#print axioms YMGap.RG.HalfBlockCosine.le_of_sq_le
#check YMGap.RG.HalfBlockCosine.two_mul_le_sq_add
#print axioms YMGap.RG.HalfBlockCosine.two_mul_le_sq_add
