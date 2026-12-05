import YMGap.RG.W1Psd.Defs
/-
# W1Psd.Bridge — symbolic links between the rational objects and the integer certificate

**PROVED (general theorems, no kernel computation).  U(1)-true.**
* `off_eqv` — off the diagonal, `Gmat mu1 4 uTil i j ≡ gz i j / 2^62` (exact rational identity).
* `dotR_eq_dotK` — for kernel-validated rows, the packed-product value `dotK` IS `Σ_k R_ik R_jk`
  (lemma (a) `kd_eq_sum` + the offset algebra `sum_shift`).
-/
namespace YMGap.RG.W1Psd
open YMGap.Constructive YMGap.RG.W1Cert
set_option autoImplicit false

theorem qnum_add (p q : Q') : (p + q).num = p.num * (q.den : Int) + q.num * (p.den : Int) := rfl
theorem qden_add (p q : Q') : (p + q).den = p.den * q.den := by
  show p.den * q.den - 1 + 1 = p.den * q.den
  exact Nat.sub_add_cancel (Nat.mul_pos (Q'.den_pos p) (Q'.den_pos q))
theorem qnum_mul (p q : Q') : (p * q).num = p.num * q.num := rfl
theorem qden_mul (p q : Q') : (p * q).den = p.den * q.den := by
  show p.den * q.den - 1 + 1 = p.den * q.den
  exact Nat.sub_add_cancel (Nat.mul_pos (Q'.den_pos p) (Q'.den_pos q))
theorem qnum_sub (p q : Q') : (p - q).num = p.num * (q.den : Int) + (-q.num) * (p.den : Int) := rfl
theorem qden_sub (p q : Q') : (p - q).den = p.den * q.den := qden_add p (-q)
theorem qnum_mk (n : Int) (d : Nat) : (⟨n, d⟩ : Q').num = n := rfl
theorem qden_mk (n : Int) (d : Nat) : (⟨n, d⟩ : Q').den = d + 1 := rfl

theorem off_eqv (i j : Nat) (hij : i ≠ j) : (Gmat mu1 4 uTil i j).eqv ⟨gz i j, 2 ^ 62 - 1⟩ := by
  unfold Gmat gz Mtil uTil
  rw [if_neg hij, if_neg hij]
  generalize Mz i j = m
  generalize uS i = a
  generalize uS j = b
  generalize eS i = p
  generalize eS j = q
  unfold Q'.eqv
  simp only [qnum_add, qden_add, qnum_mul, qden_mul, qnum_sub, qden_sub, qnum_mk, qden_mk]
  have h0n : (0 : Q').num = 0 := rfl
  have h0d : (0 : Q').den = 1 := rfl
  have h4n : (4 : Q').num = 4 := rfl
  have h4d : (4 : Q').den = 1 := rfl
  rw [h0n, h0d, h4n, h4d, Int.pow_add, Int.pow_add]
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Int.cast_ofNat_Int]
  generalize (2 : Int) ^ p = P
  generalize (2 : Int) ^ q = Q
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.zero_mul, Int.mul_zero, Int.zero_add, Int.zero_sub, Int.mul_one, Int.one_mul, Int.add_zero]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [Int.reduceMul, Int.reducePow, Int.reduceNeg]

theorem validRow_spec {i : Nat} (h : validRow i = true) :
    aRow i < (2 ^ 96) ^ 322 ∧ ∀ k, k < 322 →
      fld 96 (aRow i) k < 2 ^ 43 ∧ fld 96 (bRow i) k < 2 ^ 43 ∧ fld 96 (bRow i) (321 - k) = fld 96 (aRow i) k := by
  unfold validRow at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun k hk => ?_⟩
  have := allR_spec h.2 k hk
  simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- digits of `onesP` (kernel-checked). -/
theorem onesP_digits : allR 0 322 (fun m => fld 96 onesP m == 1) = true := by decide +kernel

theorem sumN_cast (n : Nat) (f : Nat → Nat) : ((sumN n f : Nat) : Int) = sumZ n (fun k => (f k : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN_succ, sumZ_succ, Int.natCast_add, ih]

theorem sum_shift (n : Nat) (x y : Nat → Int) (c : Int) :
    sumZ n (fun k => (x k - c) * (y k - c))
      = sumZ n (fun k => x k * y k) - c * (sumZ n x + sumZ n y) + (n : Int) * (c * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumZ_succ, ih, sumZ_succ, sumZ_succ, sumZ_succ, Int.natCast_succ]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul, Int.one_mul]
    simp only [Int.mul_comm c]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem dotR_eq_dotK {i j : Nat} (hi : validRow i = true) (hj : validRow j = true) :
    dotR i j = dotK i j := by
  obtain ⟨hai, hdi⟩ := validRow_spec hi
  obtain ⟨_, hdj⟩ := validRow_spec hj
  have hones := allR_spec onesP_digits
  simp only [Nat.zero_add, beq_iff_eq] at hones
  have hsz : 322 * (2 ^ 43 * 2 ^ (43 + 1)) < 2 ^ 96 := by decide
  have hX2 : 2 ≤ 2 ^ 96 := by decide
  have kab := kd_eq_sum 96 322 43 (aRow i) (bRow j) (by decide) hX2 hai
    (fun k hk => (hdi k hk).1) (fun m hm => (hdj m hm).2.1) hsz
  have kao := kd_eq_sum 96 322 43 (aRow i) onesP (by decide) hX2 hai
    (fun k hk => (hdi k hk).1) (fun m hm => by rw [hones m hm]; decide) hsz
  have e1 : sumN 322 (fun k => fld 96 (aRow i) k * fld 96 (bRow j) (322 - 1 - k))
      = sumN 322 (fun k => fld 96 (aRow i) k * fld 96 (aRow j) k) :=
    sumN_congr (fun k hk => by rw [show 322 - 1 - k = 321 - k from rfl, (hdj k hk).2.2])
  have e2 : sumN 322 (fun k => fld 96 (aRow i) k * fld 96 onesP (322 - 1 - k))
      = sumN 322 (fun k => fld 96 (aRow i) k) :=
    sumN_congr (fun k hk => by rw [hones (322 - 1 - k) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)), Nat.mul_one])
  have hrs : ∀ i', validRow i' = true → rsum i' = sumZ 322 (fun k => (fld 96 (aRow i') k : Int)) := by
    intro i' hv
    obtain ⟨ha', hd'⟩ := validRow_spec hv
    have k' := kd_eq_sum 96 322 43 (aRow i') onesP (by decide) hX2 ha'
      (fun k hk => (hd' k hk).1) (fun m hm => by rw [hones m hm]; decide) hsz
    unfold rsum; rw [k', sumN_cast]
    exact sumZ_congr (fun k hk => by rw [hones (322 - 1 - k) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)), Nat.mul_one])
  unfold dotR dotK Rk
  rw [hrs i hi, hrs j hj, kab, e1, sumN_cast]
  have := sum_shift 322 (fun k => (fld 96 (aRow i) k : Int)) (fun k => (fld 96 (aRow j) k : Int)) (2 ^ 42)
  simp only [nW]
  rw [this]
  simp only [Int.natCast_mul]
  rfl

end YMGap.RG.W1Psd
