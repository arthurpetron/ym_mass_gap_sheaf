/-
# Centre flip of SU(2) characters: `U_s(−x) = (−1)ˢ U_s(x)` (Chebyshev, second kind)

**Label: PROVED for all `s` (induction, not `decide`).  U(1)-TRUE as used (the U(1) analogue of the
centre-flux transport of PINNED-HALF §2.6 holds for every angle).  A finite algebraic identity only;
NOT gap evidence.**  Additive; imports nothing.

Source: `audits/PINNED-HALF-2026-11-30.md` §2.6 / §6 (CF): `χ_s(−U) = (−1)ˢ χ_s(U)`, i.e. with
`χ_s(U) = U_s(cos θ)` (`x = cos θ`, recurrence in `2x`) the Chebyshev polynomials of the second kind
`U_0 = 1`, `U_1 = 2x`, `U_{n+2} = 2x·U_{n+1} − U_n` satisfy `U_s(−x) = (−1)ˢ U_s(x)`.

* `cheb s x` — evaluation over `Int`; `cheb_neg : cheb s (−x) = (−1)^s · cheb s x` for every `s`, `x`.
* `coef s i` — the integer coefficient of `xⁱ` in `U_s` (coefficient functions, no list-length
  bookkeeping); `cheb_eval : cheb s x = pe (coef s) (s+1) x` identifies the two;
  `coef_parity_pair` (coefficients vanish off the parity of `s`), `coef_reflect :
  negx (coef s) = fun i => (−1)^s · coef s i` (the polynomial identity `U_s(−x) = (−1)ˢ U_s(x)` on
  coefficients), and `cheb_neg_of_coef` re-derives the evaluation identity from it.

Mathlib-free; constructive; axioms within `propext`, `Quot.sound`.
-/

namespace YMGap.RG.CentreFlip

set_option autoImplicit false

def cheb : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * cheb (n + 1) x - cheb n x

def shiftc (c : Nat → Int) : Nat → Int
  | 0 => 0
  | j + 1 => c j

def coef : Nat → Nat → Int
  | 0, i => if i = 0 then 1 else 0
  | 1, i => if i = 1 then 2 else 0
  | n + 2, 0 => - coef n 0
  | n + 2, j + 1 => 2 * coef (n + 1) j - coef n (j + 1)

theorem coef_succ_succ (n i : Nat) : coef (n + 2) i = 2 * shiftc (coef (n + 1)) i - coef n i := by
  cases i with
  | zero => simp [coef, shiftc]
  | succ j => simp [coef, shiftc]

def pe (c : Nat → Int) : Nat → Int → Int
  | 0, _ => 0
  | N + 1, x => pe c N x + c N * x ^ N

theorem pe_lin (a : Int) (c d : Nat → Int) (x : Int) :
    ∀ N, pe (fun i => a * c i - d i) N x = a * pe c N x - pe d N x
  | 0 => by simp [pe]
  | N + 1 => by
    simp only [pe, pe_lin a c d x N]
    simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem pe_shift (c : Nat → Int) (x : Int) : ∀ N, pe (shiftc c) (N + 1) x = x * pe c N x
  | 0 => by simp [pe, shiftc]
  | N + 1 => by
    show pe (shiftc c) (N + 1) x + c N * x ^ (N + 1) = x * (pe c N x + c N * x ^ N)
    rw [pe_shift c x N, Int.pow_succ, Int.mul_add]
    rw [Int.mul_comm (x ^ N) x, Int.mul_left_comm (c N) x]

theorem pe_ext (c : Nat → Int) (x : Int) (N : Nat) (hc : ∀ i, N ≤ i → c i = 0) :
    ∀ k, pe c (N + k) x = pe c N x
  | 0 => rfl
  | k + 1 => by
    show pe c (N + k) x + c (N + k) * x ^ (N + k) = pe c N x
    rw [pe_ext c x N hc k, hc (N + k) (Nat.le_add_right N k), Int.zero_mul, Int.add_zero]

theorem coef_deg_pair : ∀ n, (∀ i, n < i → coef n i = 0) ∧ (∀ i, n + 1 < i → coef (n + 1) i = 0)
  | 0 => ⟨fun i hi => by simp [coef]; exact Nat.ne_of_gt hi, fun i hi => by simp [coef]; exact Nat.ne_of_gt hi⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := coef_deg_pair n
    refine ⟨h1, fun i hi => ?_⟩
    cases i with
    | zero => exact absurd hi (Nat.not_lt_zero _)
    | succ j =>
      show 2 * coef (n + 1) j - coef n (j + 1) = 0
      rw [h1 j (Nat.lt_of_succ_lt_succ hi), h0 (j + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt_succ hi)))]; rfl

theorem coef_deg (n i : Nat) (h : n < i) : coef n i = 0 := (coef_deg_pair n).1 i h

theorem cheb_eval_pair (x : Int) : ∀ n,
    cheb n x = pe (coef n) (n + 1) x ∧ cheb (n + 1) x = pe (coef (n + 1)) (n + 2) x
  | 0 => ⟨by simp [cheb, pe, coef], by simp [cheb, pe, coef, Int.pow_one]⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := cheb_eval_pair x n
    refine ⟨h1, ?_⟩
    show 2 * x * cheb (n + 1) x - cheb n x = pe (coef (n + 2)) (n + 3) x
    have e1 : x * pe (coef (n + 1)) (n + 2) x = pe (shiftc (coef (n + 1))) (n + 3) x :=
      (pe_shift _ x (n + 2)).symm
    have e2 : pe (coef n) (n + 1) x = pe (coef n) (n + 3) x :=
      (pe_ext (coef n) x (n + 1) (fun i hi => coef_deg n i hi) 2).symm
    have e3 : pe (coef (n + 2)) (n + 3) x
        = pe (fun i => 2 * shiftc (coef (n + 1)) i - coef n i) (n + 3) x := by
      have : coef (n + 2) = fun i => 2 * shiftc (coef (n + 1)) i - coef n i :=
        funext (coef_succ_succ n)
      rw [this]
    rw [e3, pe_lin, h0, h1, Int.mul_assoc, e1, e2]
theorem negOne_pow_succ (n : Nat) : (-1 : Int) ^ (n + 1) = -((-1) ^ n) := by
  rw [Int.pow_succ, Int.mul_neg, Int.mul_one]

theorem cheb_neg_pair (x : Int) : ∀ n : Nat,
    cheb n (-x) = (-1) ^ n * cheb n x ∧ cheb (n + 1) (-x) = (-1) ^ (n + 1) * cheb (n + 1) x
  | 0 => by
    refine ⟨by simp [cheb], ?_⟩
    show 2 * (-x) = (-1) ^ (0 + 1) * (2 * x)
    rw [negOne_pow_succ, Int.pow_zero, Int.mul_neg, Int.neg_mul, Int.one_mul]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := cheb_neg_pair x n
    refine ⟨h1, ?_⟩
    show 2 * (-x) * cheb (n + 1) (-x) - cheb n (-x) =
      (-1) ^ (n + 1 + 1) * (2 * x * cheb (n + 1) x - cheb n x)
    rw [h0, h1, negOne_pow_succ (n + 1), negOne_pow_succ n, Int.neg_neg]
    generalize (-1 : Int) ^ n = s
    generalize cheb (n + 1) x = c1
    generalize cheb n x = c0
    simp only [Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [Int.mul_left_comm (2 * x) s c1]

theorem cheb_neg (s : Nat) (x : Int) : cheb s (-x) = (-1) ^ s * cheb s x := (cheb_neg_pair x s).1

theorem negOne_pow_parity : ∀ n : Nat, (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1
  | 0 => rfl
  | n + 1 => by
    rw [negOne_pow_succ, negOne_pow_parity n]
    by_cases h : n % 2 = 0
    · have h' : ¬ (n + 1) % 2 = 0 := by rw [Nat.add_mod, h]; decide
      rw [if_pos h, if_neg h']
    · have h' : (n + 1) % 2 = 0 := by rw [Nat.add_mod, Nat.mod_two_ne_zero.mp h]
      rw [if_neg h, if_pos h', Int.neg_neg]

theorem coef_parity_pair : ∀ n, (∀ i, (i + n) % 2 = 1 → coef n i = 0) ∧
    (∀ i, (i + (n + 1)) % 2 = 1 → coef (n + 1) i = 0)
  | 0 => ⟨fun i hi => by simp [coef]; intro h; subst h; exact absurd hi (by decide),
    fun i hi => by simp [coef]; intro h; subst h; exact absurd hi (by decide)⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := coef_parity_pair n
    refine ⟨h1, fun i hi => ?_⟩
    cases i with
    | zero => show - coef n 0 = 0; rw [h0 0 ((Nat.add_mod_right (0 + n) 2).symm.trans hi)]; rfl
    | succ j =>
      show 2 * coef (n + 1) j - coef n (j + 1) = 0
      have e1 : j + 1 + (n + 1 + 1) = j + (n + 1) + 1 + 1 := by simp only [Nat.add_comm, Nat.add_left_comm]
      have e2 : j + 1 + (n + 1 + 1) = j + 1 + n + 1 + 1 := by simp only [Nat.add_comm, Nat.add_left_comm]
      rw [h1 j ((Nat.add_mod_right (j + (n + 1)) 2).symm.trans (e1 ▸ hi)),
        h0 (j + 1) ((Nat.add_mod_right (j + 1 + n) 2).symm.trans (e2 ▸ hi))]; rfl

def negx (c : Nat → Int) (i : Nat) : Int := (-1) ^ i * c i

theorem coef_reflect (s : Nat) : negx (coef s) = fun i => (-1) ^ s * coef s i := by
  funext i
  show (-1) ^ i * coef s i = (-1) ^ s * coef s i
  by_cases h : (i + s) % 2 = 1
  · rw [(coef_parity_pair s).1 i h, Int.mul_zero, Int.mul_zero]
  · rw [negOne_pow_parity i, negOne_pow_parity s]
    by_cases hi : i % 2 = 0
    · rw [if_pos hi, if_pos (by
        have e : (i + s) % 2 = s % 2 := by rw [Nat.add_mod, hi, Nat.zero_add, Nat.mod_mod]
        rw [e] at h; exact Nat.mod_two_ne_one.mp h)]
    · rw [if_neg hi, if_neg (fun hs => h (by rw [Nat.add_mod, Nat.mod_two_ne_zero.mp hi, hs]))]

theorem cheb_eval (s : Nat) (x : Int) : cheb s x = pe (coef s) (s + 1) x := (cheb_eval_pair x s).1

theorem neg_pow' (x : Int) : ∀ i : Nat, (-x) ^ i = (-1) ^ i * x ^ i
  | 0 => by rw [Int.pow_zero, Int.pow_zero, Int.pow_zero]; rfl
  | i + 1 => by
    rw [Int.pow_succ, neg_pow' x i, negOne_pow_succ, Int.pow_succ]
    simp only [Int.mul_neg, Int.neg_mul, Int.mul_assoc]

theorem pe_negx (c : Nat → Int) (x : Int) : ∀ N, pe (negx c) N x = pe c N (-x)
  | 0 => rfl
  | N + 1 => by
    show pe (negx c) N x + (-1) ^ N * c N * x ^ N = pe c N (-x) + c N * (-x) ^ N
    rw [pe_negx c x N, neg_pow' x N, Int.mul_left_comm (c N), Int.mul_assoc]

theorem pe_smul (a : Int) (c : Nat → Int) (x : Int) : ∀ N, pe (fun i => a * c i) N x = a * pe c N x
  | 0 => by simp [pe]
  | N + 1 => by
    show pe (fun i => a * c i) N x + a * c N * x ^ N = a * (pe c N x + c N * x ^ N)
    rw [pe_smul a c x N, Int.mul_add, Int.mul_assoc]

/-- The evaluation identity re-derived from the coefficient identity (cross-check). -/
theorem cheb_neg_of_coef (s : Nat) (x : Int) : cheb s (-x) = (-1) ^ s * cheb s x := by
  rw [cheb_eval, cheb_eval, ← pe_negx, coef_reflect, pe_smul]
end YMGap.RG.CentreFlip

#check @YMGap.RG.CentreFlip.cheb
#print axioms YMGap.RG.CentreFlip.cheb
#check @YMGap.RG.CentreFlip.coef
#print axioms YMGap.RG.CentreFlip.coef
#check @YMGap.RG.CentreFlip.pe
#print axioms YMGap.RG.CentreFlip.pe
#check @YMGap.RG.CentreFlip.negx
#print axioms YMGap.RG.CentreFlip.negx
#check @YMGap.RG.CentreFlip.coef_succ_succ
#print axioms YMGap.RG.CentreFlip.coef_succ_succ
#check @YMGap.RG.CentreFlip.pe_lin
#print axioms YMGap.RG.CentreFlip.pe_lin
#check @YMGap.RG.CentreFlip.pe_shift
#print axioms YMGap.RG.CentreFlip.pe_shift
#check @YMGap.RG.CentreFlip.pe_ext
#print axioms YMGap.RG.CentreFlip.pe_ext
#check @YMGap.RG.CentreFlip.coef_deg
#print axioms YMGap.RG.CentreFlip.coef_deg
#check @YMGap.RG.CentreFlip.cheb_eval_pair
#print axioms YMGap.RG.CentreFlip.cheb_eval_pair
#check @YMGap.RG.CentreFlip.cheb_eval
#print axioms YMGap.RG.CentreFlip.cheb_eval
#check @YMGap.RG.CentreFlip.negOne_pow_succ
#print axioms YMGap.RG.CentreFlip.negOne_pow_succ
#check @YMGap.RG.CentreFlip.cheb_neg_pair
#print axioms YMGap.RG.CentreFlip.cheb_neg_pair
#check @YMGap.RG.CentreFlip.cheb_neg
#print axioms YMGap.RG.CentreFlip.cheb_neg
#check @YMGap.RG.CentreFlip.negOne_pow_parity
#print axioms YMGap.RG.CentreFlip.negOne_pow_parity
#check @YMGap.RG.CentreFlip.coef_parity_pair
#print axioms YMGap.RG.CentreFlip.coef_parity_pair
#check @YMGap.RG.CentreFlip.coef_reflect
#print axioms YMGap.RG.CentreFlip.coef_reflect
#check @YMGap.RG.CentreFlip.neg_pow'
#print axioms YMGap.RG.CentreFlip.neg_pow'
#check @YMGap.RG.CentreFlip.pe_negx
#print axioms YMGap.RG.CentreFlip.pe_negx
#check @YMGap.RG.CentreFlip.pe_smul
#print axioms YMGap.RG.CentreFlip.pe_smul
#check @YMGap.RG.CentreFlip.cheb_neg_of_coef
#print axioms YMGap.RG.CentreFlip.cheb_neg_of_coef
