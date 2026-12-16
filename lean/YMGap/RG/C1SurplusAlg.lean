/-
  YMGap.RG.C1SurplusAlg -- abstract ordered commutative ring interface (core-only).

  STATEMENT LAYER / PLUMBING for the C1 surplus chain of
  `audits/P2OPP-TAIL-TRANSPORT-2026-12-04.md` (Addenda 112, 140, 152, 153).
  This file contains no analysis: it fixes a small, constructive, Mathlib-free
  interface `OCR` (ordered commutative ring with the strict-order facts the Schur
  step needs), proves the elementary consequences used later, and gives the
  instance for the core type `Int`.  Rational quantities enter later as integer
  multiples of a fixed unit (outward-rounded endpoints), see `C1SurplusLayers`.

  Mathlib-free; no `sorry`/axioms; constructive (core `Int` lemmas only).
  U(1)-true plumbing; not evidence about the mass gap and not a chart-closure claim.
-/
set_option autoImplicit false

namespace YMGap.RG.C1Surplus

/-- Laws of an ordered commutative ring (each field is a law satisfied by `Int`
and by any ordered field).  No division: the audit's `e_PQ^2/(Lam-m-e_QQ)` is
handled through an upper-bound witness `pq` with `e_PQ^2 <= pq * (Lam-m-e_QQ)`. -/
class OCR (α : Type) extends Add α, Mul α, Neg α, Sub α, Zero α, One α, LE α, LT α where
  add_comm : ∀ a b : α, a + b = b + a
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  zero_add : ∀ a : α, 0 + a = a
  add_neg_cancel : ∀ a : α, a + -a = 0
  sub_eq : ∀ a b : α, a - b = a + -b
  mul_comm : ∀ a b : α, a * b = b * a
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  one_mul : ∀ a : α, 1 * a = a
  zero_mul : ∀ a : α, 0 * a = 0
  mul_add : ∀ a b c : α, a * (b + c) = a * b + a * c
  neg_mul : ∀ a b : α, (-a) * b = -(a * b)
  neg_add : ∀ a b : α, -(a + b) = -a + -b
  neg_neg : ∀ a : α, -(-a) = a
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  add_le_add_left : ∀ a b c : α, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : α, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  mul_self_nonneg : ∀ a : α, 0 ≤ a * a
  mul_pos : ∀ a b : α, 0 < a → 0 < b → 0 < a * b
  nonneg_of_mul_nonneg : ∀ d x : α, 0 < d → 0 ≤ d * x → 0 ≤ x
  le_of_lt : ∀ a b : α, a < b → a ≤ b
  lt_of_lt_of_le : ∀ a b c : α, a < b → b ≤ c → a < c

variable {α : Type} [OCR α]

theorem add_comm' (a b : α) : a + b = b + a := OCR.add_comm a b
theorem add_assoc' (a b c : α) : (a + b) + c = a + (b + c) := OCR.add_assoc a b c
theorem mul_comm' (a b : α) : a * b = b * a := OCR.mul_comm a b
theorem mul_assoc' (a b c : α) : (a * b) * c = a * (b * c) := OCR.mul_assoc a b c
theorem mul_add' (a b c : α) : a * (b + c) = a * b + a * c := OCR.mul_add a b c
theorem neg_mul' (a b : α) : (-a) * b = -(a * b) := OCR.neg_mul a b
theorem neg_add' (a b : α) : -(a + b) = -a + -b := OCR.neg_add a b
theorem neg_neg' (a : α) : -(-a) = a := OCR.neg_neg a
theorem sub_eq' (a b : α) : a - b = a + -b := OCR.sub_eq a b

theorem add_zero' (a : α) : a + 0 = a := by
  rw [add_comm']; exact OCR.zero_add a

theorem add_left_comm' (a b c : α) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc', add_comm' a b, add_assoc']

theorem mul_left_comm' (a b c : α) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc', mul_comm' a b, mul_assoc']

theorem add_mul' (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', mul_add', mul_comm' c a, mul_comm' c b]

theorem mul_neg' (a b : α) : a * (-b) = -(a * b) := by
  rw [mul_comm', neg_mul', mul_comm']

theorem neg_add_cancel' (a : α) : -a + a = 0 := by
  rw [add_comm']; exact OCR.add_neg_cancel a

theorem mul_zero' (a : α) : a * 0 = 0 := by
  rw [mul_comm']; exact OCR.zero_mul a

theorem mul_one' (a : α) : a * 1 = a := by
  rw [mul_comm']; exact OCR.one_mul a

theorem sub_add_cancel' (x y : α) : (x - y) + y = x := by
  rw [sub_eq', add_assoc', neg_add_cancel', add_zero']

theorem le_add_of_nonneg' (a c : α) (h : 0 ≤ c) : a ≤ a + c := by
  have h1 := OCR.add_le_add_left 0 c a h
  rw [add_zero'] at h1
  exact h1

theorem add_le_add_right' (a b c : α) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact OCR.add_le_add_left a b c h

theorem add_le_add' (a b c d : α) (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OCR.le_trans _ _ _ (add_le_add_right' a b c h1) (OCR.add_le_add_left c d b h2)

theorem sub_nonneg_of_le' (x y : α) (h : x ≤ y) : 0 ≤ y - x := by
  have h1 := add_le_add_right' x y (-x) h
  rw [OCR.add_neg_cancel] at h1
  rw [sub_eq']; exact h1

theorem le_of_sub_nonneg' (x y : α) (h : 0 ≤ y - x) : x ≤ y := by
  have h1 := OCR.add_le_add_left 0 (y - x) x h
  have e : x + (y - x) = y := by
    rw [sub_eq', add_left_comm', OCR.add_neg_cancel, add_zero']
  rw [add_zero', e] at h1
  exact h1

theorem mul_sub' (a b c : α) : a * (b - c) = a * b - a * c := by
  rw [sub_eq', sub_eq', mul_add', mul_neg']

theorem sub_mul' (a b c : α) : (a - b) * c = a * c - b * c := by
  rw [sub_eq', sub_eq', add_mul', neg_mul']

theorem mul_le_mul_of_nonneg_right' (x y c : α) (h : x ≤ y) (hc : 0 ≤ c) :
    x * c ≤ y * c := by
  apply le_of_sub_nonneg'
  rw [← sub_mul']
  exact OCR.mul_nonneg _ _ (sub_nonneg_of_le' x y h) hc

theorem mul_le_mul_of_nonneg_left' (x y c : α) (h : x ≤ y) (hc : 0 ≤ c) :
    c * x ≤ c * y := by
  rw [mul_comm' c x, mul_comm' c y]; exact mul_le_mul_of_nonneg_right' x y c h hc

theorem le_of_mul_le_mul_left' (d x y : α) (hd : 0 < d) (h : d * x ≤ d * y) : x ≤ y := by
  apply le_of_sub_nonneg'
  apply OCR.nonneg_of_mul_nonneg d _ hd
  rw [mul_sub']
  exact sub_nonneg_of_le' _ _ h

/-- `2xy <= x^2 + y^2`, from `0 <= (x - y)^2`. -/
theorem two_mul_le' (x y : α) : x * y + x * y ≤ x * x + y * y := by
  apply le_of_sub_nonneg'
  have h := OCR.mul_self_nonneg (x - y)
  have e : (x * x + y * y) - (x * y + x * y) = (x - y) * (x - y) := by
    simp only [sub_eq', neg_add', add_mul', mul_add', neg_mul', mul_neg', neg_neg',
      mul_comm' y x]
    simp only [add_assoc', add_comm', add_left_comm']
  rw [e]; exact h

theorem add_sub_cancel' (a b : α) : (a + b) - b = a := by
  rw [sub_eq', add_assoc', OCR.add_neg_cancel, add_zero']

theorem le_sub_of_add_le' (u x t : α) (h : u + x ≤ t) : u ≤ t - x := by
  have h1 := add_le_add_right' _ _ (-x) h
  rw [add_assoc', OCR.add_neg_cancel, add_zero'] at h1
  rw [sub_eq']; exact h1

theorem add_nonneg' (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' 0 a 0 b ha hb
  rw [add_zero'] at h; exact h

/-! ### The instance for core `Int` -/

instance instOCRInt : OCR Int where
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  toSub := inferInstance
  toZero := inferInstance
  toOne := inferInstance
  toLE := inferInstance
  toLT := inferInstance
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  sub_eq := fun _ _ => Int.sub_eq_add_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  zero_mul := Int.zero_mul
  mul_add := Int.mul_add
  neg_mul := Int.neg_mul
  neg_add := fun _ _ => Int.neg_add
  neg_neg := Int.neg_neg
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  add_le_add_left := fun _ _ c h => Int.add_le_add_left h c
  mul_nonneg := fun _ _ => Int.mul_nonneg
  mul_self_nonneg := fun a => by
    rcases Int.le_total a 0 with h | h
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    · exact Int.mul_nonneg h h
  mul_pos := fun _ _ => Int.mul_pos
  nonneg_of_mul_nonneg := fun _ _ hd h => Int.nonneg_of_mul_nonneg_right h hd
  le_of_lt := fun _ _ => Int.le_of_lt
  lt_of_lt_of_le := fun _ _ _ => Int.lt_of_lt_of_le

end YMGap.RG.C1Surplus
