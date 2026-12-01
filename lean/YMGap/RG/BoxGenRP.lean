/-
**Generic site reflection positivity on an arbitrary quaternion block carrier.**

Carrier `SU(2)^n`; reflection `Θ p = signSel (4n) sel (reindex σ p)` for any block involution
`σ` and coordinate sign selection `sel`.  Blocks are classified by two Boolean predicates
`lo` (strict lower half) and `fx` (the fixed plane, clean: σ-fixed, no sign flip); the
geometric hypotheses `Geo` say: `lo` and `fx` are disjoint, `σ` sends no block into
`lo` from `lo ∪ fx`, `fx` blocks are σ-fixed, and `sel` vanishes on `fx` coordinates.

`grp` (the time-reflection factorisation): for every supported polynomial `p` local to
`lo ∪ fx` and every supported weight `W` local to `fx` with a Haar square certificate,
`0 ≤ ∫ Θ(p) · p · W`.  Proof: split each monomial of `p` into its `lo` and `fx` masks,
integrate the strict halves (`haar_product`, Haar invariance of `Θ`), and recognise the
result as `∫ B·B·W` with `B` the conditional boundary polynomial (partial Haar over the
lower blocks), which the certificate makes nonnegative.

Generalises the repo's slab-specific `BF4ExactSlabSite{HaarFactorization,BoundaryReflection,
ConditionalSquare,WeightedSquare}` to any carrier (no slab geometry).  Mathlib-free;
axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.Continuum.BF4ExactSlabSiteWeightedSquare
import YMGap.RG.BoxSlabWindowForm

namespace YMGap.RG.GenRP

open YMGap.Constructive
open YMGap.Continuum.RingNormaliser
open YMGap.Continuum.BF4ExactCutoffOneSurfaceForestGaugeWordCarrierSemantics
open YMGap.Continuum.BF4GeometricHaarMehlerProjection
open YMGap.Continuum.BF4CompactActionCPOrder
open YMGap.Continuum.BF4ExactSlabAllExtentWeightedFactorization
open YMGap.Continuum.BF4ExactSlabSelectedFaceCanonicalWord
open YMGap.Continuum.QuaternionHaarSquareCertificate
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionArbitraryHaarHomogenization
open YMGap.Continuum.SU2QuaternionRatPolyDifferential
open YMGap.Continuum.SU2QuaternionHeadSubstitutionPrefix
open YMGap.Continuum.SU2QuaternionBlockLocality
open YMGap.Continuum.SU2QuaternionDisjointBlockHaarFactorization

local infix:50 " ≈ " => Q'.eqv

section Generic

variable {n : Nat} (σ : QuaternionBlockInvolution n) (sel : Nat → Bool) (lo fx : Nat → Bool)

/-- The reflection on polynomials. -/
def Th (p : RatPoly) : RatPoly :=
  signSelectedPolynomial (4 * n) sel (reindexQuaternionPolynomial σ p)

/-- Geometric hypotheses of the site reflection. -/
structure Geo : Prop where
  disj : ∀ b, b < n → lo b = true → fx b = false
  lo_refl : ∀ b, b < n → lo (σ.map b) = true → lo b = false ∧ fx b = false
  fx_fix : ∀ b, b < n → fx b = true → σ.map b = b
  fx_sel : ∀ c, c < 4 * n → fx (c / 4) = true → sel c = false

/-! ### Θ algebra -/

theorem Th_supported (p : RatPoly) : SupportedQuaternionBlocks n (Th σ sel p) :=
  YMGap.RG.SlabForm.signSelected_supported (YMGap.RG.SlabForm.reindex_supported σ p)

theorem haar_Th (p : RatPoly) (hp : SupportedQuaternionBlocks n p) :
    quaternionHaar n (Th σ sel p) ≈ quaternionHaar n p :=
  Q'.eqv_trans _ _ _ (quaternionHaar_signSelected _ sel _) (quaternionHaar_reindex σ p hp)

theorem Th_add (p q : RatPoly) : Th σ sel (polyAdd p q) = polyAdd (Th σ sel p) (Th σ sel q) := by
  unfold Th
  rw [reindexQuaternionPolynomial_add, signSelectedPolynomial_add]

theorem Th_mul_prefix (p q : RatPoly) :
    QuaternionPrefixPolynomialEqv n (Th σ sel (polyMul p q)) (polyMul (Th σ sel p) (Th σ sel q)) := by
  unfold Th
  rw [reindexQuaternionPolynomial_mul]
  exact signSelectedPolynomial_mul_prefix _ sel _ _

theorem Th_prefix {p q : RatPoly} (h : QuaternionPrefixPolynomialEqv n p q) :
    QuaternionPrefixPolynomialEqv n (Th σ sel p) (Th σ sel q) :=
  QuaternionPrefixPolynomialEqv.signSelected sel (QuaternionPrefixPolynomialEqv.reindex σ h)

/-! ### Locality -/

def LLo (p : RatPoly) : Prop := BlockLocal n (fun b => lo b = true) p
def LFx (p : RatPoly) : Prop := BlockLocal n (fun b => fx b = true) p
def LOne (p : RatPoly) : Prop := BlockLocal n (fun b => lo b = true ∨ fx b = true) p

theorem local_mono {P Q : Nat → Prop} (h : ∀ b, P b → Q b) {p : RatPoly}
    (hp : BlockLocal n P p) : BlockLocal n Q p :=
  fun t ht b hb hn => hp t ht b hb (fun hP => hn (h b hP))

variable {σ sel lo fx}

private theorem parity_zero (coordinates : Nat) (selected : Nat → Bool) (m : List Nat)
    (hm : ∀ i, i < coordinates → selected i = true → exponentAt m i = 0) :
    selectedExponentParity coordinates selected m = false := by
  unfold selectedExponentParity
  have step : ∀ xs : List Nat,
      (∀ i, i ∈ xs → selected i = true → exponentAt m i = 0) →
      xs.foldl (fun parity i => if selected i then xor parity (decide (exponentAt m i % 2 = 1))
        else parity) false = false := by
    intro xs hx
    induction xs with
    | nil => rfl
    | cons i xs ih =>
        simp only [List.foldl_cons]
        by_cases hs : selected i = true
        · rw [if_pos hs, hx i List.mem_cons_self hs]
          exact ih (fun j hj => hx j (List.mem_cons_of_mem i hj))
        · rw [if_neg hs]
          exact ih (fun j hj => hx j (List.mem_cons_of_mem i hj))
  exact step _ (fun i hi => hm i (List.mem_range.mp hi))

/-- Constructive `x < k * n → x / k < n` (core `Nat.div_lt_of_lt_mul` pulls in `Classical.choice`). -/
private theorem div_lt_of_lt_mul_c {x k n : Nat} (h : x < k * n) : x / k < n :=
  Nat.lt_of_not_le (fun hn => Nat.lt_irrefl x
    (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.mul_le_mul_left k hn) (Nat.mul_div_le x k))))

theorem fixed_reindex_exponent (G : Geo σ sel lo fx) {m : List Nat}
    (hm : ∀ b, b < n → ¬ fx b = true → BlockZero m b) {i : Nat} (hi : i < 4 * n) :
    exponentAt (reindexQuaternionExponents σ m) i = exponentAt m i := by
  rw [exponentAt_reindexQuaternionExponents σ m hi]
  have hblock : i / 4 < n := div_lt_of_lt_mul_c hi
  have hc : i % 4 < 4 := Nat.mod_lt _ (by decide)
  by_cases h : fx (i / 4) = true
  · rw [G.fx_fix _ hblock h, Nat.div_add_mod i 4]
  · have hr : ¬ fx (σ.map (i / 4)) = true := by
      intro h'
      apply h
      have hb' := σ.map_lt _ hblock
      have e := G.fx_fix _ hb' h'
      rw [σ.involutive _ hblock] at e
      rw [e]; exact h'
    rw [hm _ (σ.map_lt _ hblock) hr _ hc, ← Nat.div_add_mod i 4,
      hm _ hblock h _ hc]

theorem reindex_fixed (G : Geo σ sel lo fx) : ∀ p : RatPoly, LFx (n := n) fx p →
    QuaternionPrefixPolynomialEqv n (reindexQuaternionPolynomial σ p) p
  | [], _ => .nil
  | t :: p, hp => .cons
      ⟨Q'.eqv_refl _, fun _ hi => fixed_reindex_exponent G (hp t List.mem_cons_self) hi⟩
      (reindex_fixed G p (fun s hs => hp s (List.mem_cons_of_mem t hs)))

theorem sign_fixed (G : Geo σ sel lo fx) : ∀ p : RatPoly, LFx (n := n) fx p →
    signSelectedPolynomial (4 * n) sel p = p
  | [], _ => rfl
  | t :: p, hp => by
      have hz : selectedExponentParity (4 * n) sel t.1 = false := by
        apply parity_zero
        intro i hi hs
        have hn : ¬ fx (i / 4) = true := fun h => by
          rw [G.fx_sel i hi h] at hs; exact Bool.noConfusion hs
        have he := hp t List.mem_cons_self (i / 4) (div_lt_of_lt_mul_c hi) hn (i % 4) (Nat.mod_lt _ (by decide))
        rw [Nat.div_add_mod i 4] at he
        exact he
      change signSelectedTerm _ _ t :: signSelectedPolynomial _ _ p = t :: p
      rw [sign_fixed G p (fun s hs => hp s (List.mem_cons_of_mem t hs))]
      unfold signSelectedTerm
      rw [hz]
      rfl

/-- A fixed-plane polynomial is reflection invariant (prefix level). -/
theorem Th_fixed (G : Geo σ sel lo fx) {p : RatPoly} (hp : LFx (n := n) fx p) :
    QuaternionPrefixPolynomialEqv n (Th σ sel p) p := by
  have h := QuaternionPrefixPolynomialEqv.signSelected sel (reindex_fixed G p hp)
  unfold Th
  rw [sign_fixed G p hp] at h
  exact h

theorem Th_lower_local {p : RatPoly} (hp : LLo (n := n) lo p) :
    BlockLocal n (fun b => lo (σ.map b) = true) (Th σ sel p) :=
  (hp.reindex σ (fun _ _ h => h)).signSelected _ _

theorem upper_disjoint (G : Geo σ sel lo fx) {p q : RatPoly} (hp : LLo (n := n) lo p)
    (hq : LOne (n := n) lo fx q) : BlockDisjoint n (Th σ sel p) q := by
  intro s hs t ht k hk
  by_cases h : lo (σ.map k) = true
  · obtain ⟨h1, h2⟩ := G.lo_refl k hk h
    apply Or.inr
    apply hq t ht k hk
    rintro (e | e)
    · rw [h1] at e; exact Bool.noConfusion e
    · rw [h2] at e; exact Bool.noConfusion e
  · exact Or.inl (Th_lower_local hp s hs k hk h)

theorem lo_fx_disjoint (G : Geo σ sel lo fx) {p q : RatPoly} (hp : LLo (n := n) lo p)
    (hq : LFx (n := n) fx q) : BlockDisjoint n p q := by
  intro s hs t ht k hk
  by_cases h : lo k = true
  · apply Or.inr
    apply hq t ht k hk
    intro e; rw [G.disj k hk h] at e; exact Bool.noConfusion e
  · exact Or.inl (hp s hs k hk h)

/-- Both strict halves integrated; the fixed plane stays inside Haar. -/
theorem pairing_factor (G : Geo σ sel lo fx) {p q b : RatPoly}
    (hp : SupportedQuaternionBlocks n p) (hq : SupportedQuaternionBlocks n q)
    (hb : SupportedQuaternionBlocks n b)
    (lp : LLo (n := n) lo p) (lq : LLo (n := n) lo q) (lb : LFx (n := n) fx b) :
    quaternionHaar n (polyMul (Th σ sel p) (polyMul q b)) ≈
      quaternionHaar n p * (quaternionHaar n q * quaternionHaar n b) :=
  Q'.eqv_trans _ _ _
    (haar_product (Th_supported σ sel p) (supported_polyMul hq hb)
      (upper_disjoint G lp ((local_mono (fun _ h => Or.inl h) lq).mul
        (local_mono (fun _ h => Or.inr h) lb))))
    (Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (haar_Th σ sel p hp))
      (Q'.mul_eqv_congr_left _ _ _ (haar_product hq hb (lo_fx_disjoint G lq lb))))

private theorem factor_reorder (a b c d : RatPoly) :
    RatPolyCoeffEqv (polyMul (polyMul a b) (polyMul c d)) (polyMul a (polyMul c (polyMul b d))) :=
  coeffEvalExpr_eqv_of_normalize_eq
    (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (.mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 3)))) (by decide)
    (fun | 0 => a | 1 => b | 2 => c | _ => d)

private theorem scaled_pair (a b : Q') (p q : RatPoly) :
    quaternionHaar n (polyMul (polySmul a p) (polySmul b q)) ≈
      a * (b * quaternionHaar n (polyMul p q)) :=
  Q'.eqv_trans _ _ _ (quaternionHaar_polyMul_comm n _ _)
    (Q'.eqv_trans _ _ _ (quaternionHaar_polyMul_smul_right n a _ _)
      (Q'.mul_eqv_congr_left _ _ _ (Q'.eqv_trans _ _ _
        (quaternionHaar_polyMul_comm n _ _) (quaternionHaar_polyMul_smul_right n b _ _))))

theorem separated_pair (G : Geo σ sel lo fx) {p q b c : RatPoly}
    (hp : SupportedQuaternionBlocks n p) (hq : SupportedQuaternionBlocks n q)
    (hb : SupportedQuaternionBlocks n b) (hc : SupportedQuaternionBlocks n c)
    (lp : LLo (n := n) lo p) (lq : LLo (n := n) lo q)
    (lb : LFx (n := n) fx b) (lc : LFx (n := n) fx c) :
    quaternionHaar n (polyMul (polyMul (Th σ sel p) b) (polyMul q c)) ≈
      quaternionHaar n (polyMul (polySmul (quaternionHaar n p) b) (polySmul (quaternionHaar n q) c)) :=
  Q'.eqv_trans _ _ _ (haar_of_coeff_eqv _ (factor_reorder _ _ _ _))
    (Q'.eqv_trans _ _ _ (pairing_factor G hp hq (supported_polyMul hb hc) lp lq (lb.mul lc))
      (Q'.eqv_symm (scaled_pair _ _ _ _)))

/-! ### Weighted pairing -/

def weightedPair (n : Nat) (W p q : RatPoly) : Q' := quaternionHaar n (polyMul (polyMul p q) W)

private theorem weighted_add_left (W a b c : RatPoly) :
    weightedPair n W (polyAdd a b) c ≈ weightedPair n W a c + weightedPair n W b c := by
  unfold weightedPair
  rw [polyMul_add_left_exact, polyMul_add_left_exact]
  exact quaternionHaar_append n _ _

private theorem weighted_add_right (W a b c : RatPoly) :
    weightedPair n W a (polyAdd b c) ≈ weightedPair n W a b + weightedPair n W a c := by
  refine Q'.eqv_trans _ _ _
    (haar_of_coeff_eqv n ((RatPolyCoeffEqv.mul_add_right a b c).mul_right W)) ?_
  rw [polyMul_add_left_exact]
  exact quaternionHaar_append n _ _

private theorem weighted_zero_right (W p : RatPoly) : weightedPair n W p polyZero ≈ 0 :=
  haar_of_coeff_eqv n ((RatPolyCoeffEqv.mul_zero_right p).mul_right W)

theorem weighted_separated_pair (G : Geo σ sel lo fx) {W p q b c : RatPoly}
    (hW : SupportedQuaternionBlocks n W) (lW : LFx (n := n) fx W)
    (hp : SupportedQuaternionBlocks n p) (hq : SupportedQuaternionBlocks n q)
    (hb : SupportedQuaternionBlocks n b) (hc : SupportedQuaternionBlocks n c)
    (lp : LLo (n := n) lo p) (lq : LLo (n := n) lo q)
    (lb : LFx (n := n) fx b) (lc : LFx (n := n) fx c) :
    weightedPair n W (polyMul (Th σ sel p) b) (polyMul q c) ≈
      weightedPair n W (polySmul (quaternionHaar n p) b) (polySmul (quaternionHaar n q) c) := by
  refine Q'.eqv_trans _ _ _ (haar_of_coeff_eqv _
    ((RatPolyCoeffEqv.mul_assoc _ _ W).trans
      (RatPolyCoeffEqv.mul_left _ (RatPolyCoeffEqv.mul_assoc q c W)))) ?_
  exact Q'.eqv_trans _ _ _
    (separated_pair G hp hq hb (supported_polyMul hc hW) lp lq lb (lc.mul lW))
    (Q'.eqv_symm (haar_of_coeff_eqv _
      ((RatPolyCoeffEqv.mul_assoc _ _ W).trans
        (RatPolyCoeffEqv.mul_left _ (RatPolyCoeffEqv.polyMul_smul_left _ c W)))))

/-! ### Finite sums -/

def lowerSum {A : Type} (lower boundary : A → RatPoly) : List A → RatPoly
  | [] => polyZero
  | a :: xs => polyAdd (polyMul (lower a) (boundary a)) (lowerSum lower boundary xs)

def upperSum {A : Type} (σ : QuaternionBlockInvolution n) (sel : Nat → Bool)
    (lower boundary : A → RatPoly) : List A → RatPoly
  | [] => polyZero
  | a :: xs => polyAdd (polyMul (Th σ sel (lower a)) (boundary a)) (upperSum σ sel lower boundary xs)

def boundarySum {A : Type} (n : Nat) (lower boundary : A → RatPoly) : List A → RatPoly
  | [] => polyZero
  | a :: xs => polyAdd (polySmul (quaternionHaar n (lower a)) (boundary a))
      (boundarySum n lower boundary xs)

section FiniteSum

variable {A : Type} (G : Geo σ sel lo fx) (W : RatPoly)
  (hW : SupportedQuaternionBlocks n W) (lW : LFx (n := n) fx W)
  (lower boundary : A → RatPoly)
  (hl : ∀ a, SupportedQuaternionBlocks n (lower a))
  (hb : ∀ a, SupportedQuaternionBlocks n (boundary a))
  (ll : ∀ a, LLo (n := n) lo (lower a))
  (lb : ∀ a, LFx (n := n) fx (boundary a))

include G hW lW hl hb ll lb in
theorem weighted_row (a : A) : ∀ ys : List A,
    weightedPair n W (polyMul (Th σ sel (lower a)) (boundary a)) (lowerSum lower boundary ys) ≈
      weightedPair n W (polySmul (quaternionHaar n (lower a)) (boundary a))
        (boundarySum n lower boundary ys)
  | [] => Q'.eqv_trans _ _ _ (weighted_zero_right _ _) (Q'.eqv_symm (weighted_zero_right _ _))
  | b :: ys => Q'.eqv_trans _ _ _ (weighted_add_right _ _ _ _)
      (Q'.eqv_trans _ _ _ (Q'.add_eqv_congr'
        (weighted_separated_pair G hW lW (hl a) (hl b) (hb a) (hb b) (ll a) (ll b) (lb a) (lb b))
        (weighted_row a ys)) (Q'.eqv_symm (weighted_add_right _ _ _ _)))

include G hW lW hl hb ll lb in
theorem weighted_sum_pairing : ∀ xs ys : List A,
    weightedPair n W (upperSum σ sel lower boundary xs) (lowerSum lower boundary ys) ≈
      weightedPair n W (boundarySum n lower boundary xs) (boundarySum n lower boundary ys)
  | [], _ => Q'.eqv_refl _
  | a :: xs, ys => Q'.eqv_trans _ _ _ (weighted_add_left _ _ _ _)
      (Q'.eqv_trans _ _ _ (Q'.add_eqv_congr'
        (weighted_row G W hW lW lower boundary hl hb ll lb a ys)
        (weighted_sum_pairing xs ys)) (Q'.eqv_symm (weighted_add_left _ _ _ _)))

include hl hb in
theorem lowerSum_supported : ∀ xs : List A, SupportedQuaternionBlocks n (lowerSum lower boundary xs)
  | [] => fun _ h => False.elim (List.not_mem_nil h)
  | a :: xs => supported_add (supported_polyMul (hl a) (hb a)) (lowerSum_supported xs)

include hb in
theorem upperSum_supported : ∀ xs : List A,
    SupportedQuaternionBlocks n (upperSum σ sel lower boundary xs)
  | [] => fun _ h => False.elim (List.not_mem_nil h)
  | a :: xs => supported_add (supported_polyMul (Th_supported σ sel _) (hb a)) (upperSum_supported xs)

include hb in
theorem boundarySum_supported : ∀ xs : List A,
    SupportedQuaternionBlocks n (boundarySum n lower boundary xs)
  | [] => fun _ h => False.elim (List.not_mem_nil h)
  | a :: xs => supported_add (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact hb a s hs) (boundarySum_supported xs)

include G lb in
theorem lowerSum_reflection : ∀ xs : List A,
    QuaternionPrefixPolynomialEqv n (Th σ sel (lowerSum lower boundary xs))
      (upperSum σ sel lower boundary xs)
  | [] => .nil
  | a :: xs => by
    show QuaternionPrefixPolynomialEqv n
      (Th σ sel (polyAdd (polyMul (lower a) (boundary a)) (lowerSum lower boundary xs))) _
    rw [Th_add]
    exact QuaternionPrefixPolynomialEqv.append
      ((Th_mul_prefix σ sel _ _).trans (QuaternionPrefixPolynomialEqv.mul
        (QuaternionPrefixPolynomialEqv.refl _ _) (Th_fixed G (lb a))))
      (lowerSum_reflection xs)

end FiniteSum

/-! ### Masks and one-sided pieces -/

def mask (n : Nat) (f : Nat → Bool) (m : List Nat) : List Nat :=
  List.ofFn (fun i : Fin (4 * n) => if f (i.val / 4) = true then exponentAt m i.val else 0)

theorem mask_length (f : Nat → Bool) (m : List Nat) : (mask n f m).length = 4 * n :=
  List.length_ofFn

theorem mask_exponent (f : Nat → Bool) (m : List Nat) {i : Nat} (hi : i < 4 * n) :
    exponentAt (mask n f m) i = if f (i / 4) = true then exponentAt m i else 0 := by
  unfold exponentAt
  rw [← List.getElem_eq_getD (l := mask n f m) (i := i)
    (h := by rw [mask_length]; exact hi) 0]
  exact List.getElem_ofFn (h := by rw [List.length_ofFn]; exact hi)

theorem masked_supported (f : Nat → Bool) (m : List Nat) (c : Q') :
    SupportedQuaternionBlocks n [(mask n f m, c)] := by
  intro t ht
  have he := List.mem_singleton.mp ht
  subst t
  exact Nat.le_of_eq (mask_length f m)

theorem masked_local (f : Nat → Bool) (m : List Nat) (c : Q') :
    BlockLocal n (fun b => f b = true) [(mask n f m, c)] := by
  intro t ht b hb hn i hi
  have he := List.mem_singleton.mp ht
  subst t
  rw [mask_exponent f m (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hb)), show (4 * b + i) / 4 = b by rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hi, Nat.zero_add], if_neg hn]

structure OTerm (n : Nat) (lo fx : Nat → Bool) where
  term : RatTerm
  zero : ∀ b, b < n → lo b = false → fx b = false → BlockZero term.1 b

def lowerF (t : OTerm n lo fx) : RatPoly := [(mask n lo t.term.1, t.term.2)]
def boundF (t : OTerm n lo fx) : RatPoly := [(mask n fx t.term.1, 1)]

theorem term_split (G : Geo σ sel lo fx) (t : OTerm n lo fx) :
    QuaternionPrefixPolynomialEqv n (polyMul (lowerF t) (boundF t)) [t.term] := by
  apply QuaternionPrefixPolynomialEqv.cons
  · constructor
    · exact Q'.mul_one_eqv _
    · intro i hi
      change exponentAt (monoMul (mask n lo t.term.1) (mask n fx t.term.1)) i = _
      rw [YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection.exponentAt_monoMul, mask_exponent lo t.term.1 hi, mask_exponent fx t.term.1 hi]
      have hb : i / 4 < n := div_lt_of_lt_mul_c hi
      cases hl : lo (i / 4)
      · cases hf : fx (i / 4)
        · have hz := t.zero (i / 4) hb hl hf (i % 4) (Nat.mod_lt _ (by decide))
          rw [Nat.div_add_mod i 4] at hz
          show 0 + 0 = exponentAt t.term.1 i
          rw [hz]
        · show 0 + exponentAt t.term.1 i = exponentAt t.term.1 i
          exact Nat.zero_add _
      · rw [G.disj _ hb hl]
        show exponentAt t.term.1 i + 0 = exponentAt t.term.1 i
        rfl
  · exact .nil

def pieces (n : Nat) (lo fx : Nat → Bool) : (p : RatPoly) → LOne (n := n) lo fx p → List (OTerm n lo fx)
  | [], _ => []
  | t :: p, hp => ⟨t, fun b hb hl hf => hp t List.mem_cons_self b hb (by
        rintro (e | e)
        · rw [hl] at e; exact Bool.noConfusion e
        · rw [hf] at e; exact Bool.noConfusion e)⟩ ::
      pieces n lo fx p (fun s hs => hp s (List.mem_cons_of_mem t hs))

theorem pieces_pin (G : Geo σ sel lo fx) : ∀ (p : RatPoly) (hp : LOne (n := n) lo fx p),
    QuaternionPrefixPolynomialEqv n (lowerSum lowerF boundF (pieces n lo fx p hp)) p
  | [], _ => .nil
  | _ :: p, hp => (term_split G _).append (pieces_pin G p (fun s hs => hp s (List.mem_cons_of_mem _ hs)))

/-- The conditional boundary polynomial (partial Haar over the lower blocks). -/
def condPoly (n : Nat) (lo fx : Nat → Bool) (p : RatPoly) (hp : LOne (n := n) lo fx p) : RatPoly :=
  boundarySum n lowerF boundF (pieces n lo fx p hp)

/-- **Conditional weighted square.** -/
theorem cond_weighted_square (G : Geo σ sel lo fx) (p W : RatPoly) (hp : LOne (n := n) lo fx p)
    (hs : SupportedQuaternionBlocks n p) (hW : SupportedQuaternionBlocks n W)
    (lW : LFx (n := n) fx W) :
    quaternionHaar n (polyMul (polyMul (Th σ sel p) p) W) ≈
      quaternionHaar n (polyMul (polyMul (condPoly n lo fx p hp) (condPoly n lo fx p hp)) W) := by
  let xs := pieces n lo fx p hp
  let P := lowerSum lowerF boundF xs
  have hl := fun t : OTerm n lo fx => masked_supported (n := n) lo t.term.1 t.term.2
  have hb := fun t : OTerm n lo fx => masked_supported (n := n) fx t.term.1 1
  have ll := fun t : OTerm n lo fx => masked_local (n := n) lo t.term.1 t.term.2
  have lb := fun t : OTerm n lo fx => masked_local (n := n) fx t.term.1 1
  have hP : SupportedQuaternionBlocks n P := lowerSum_supported lowerF boundF hl hb xs
  have hi := prefix_symm (pieces_pin G p hp)
  have hT : QuaternionPrefixPolynomialEqv n (Th σ sel p) (upperSum σ sel lowerF boundF xs) :=
    (Th_prefix σ sel hi).trans (lowerSum_reflection G lowerF boundF lb xs)
  have he := quaternionHaar_prefixPolynomialEqv n
    (QuaternionPrefixPolynomialEqv.mul (QuaternionPrefixPolynomialEqv.mul hT hi)
      (QuaternionPrefixPolynomialEqv.refl n W))
    (supported_polyMul (supported_polyMul (Th_supported σ sel p) hs) hW)
    (supported_polyMul (supported_polyMul (upperSum_supported lowerF boundF hb xs) hP) hW)
  exact Q'.eqv_trans _ _ _ he
    (weighted_sum_pairing G W hW lW lowerF boundF hl hb ll lb xs xs)

theorem condPoly_supported (p : RatPoly) (hp : LOne (n := n) lo fx p) :
    SupportedQuaternionBlocks n (condPoly n lo fx p hp) :=
  boundarySum_supported lowerF boundF (fun t => masked_supported (n := n) fx t.term.1 1) _

/-- **Generic site reflection positivity.** -/
theorem grp (G : Geo σ sel lo fx) (p W : RatPoly) (hp : LOne (n := n) lo fx p)
    (hs : SupportedQuaternionBlocks n p) (hW : SupportedQuaternionBlocks n W)
    (lW : LFx (n := n) fx W) (cert : Certificate n W) :
    (0 : Q') ≤ quaternionHaar n (polyMul (polyMul (Th σ sel p) p) W) :=
  Q'.le_trans' _ _ _ (cert.square_insertion_nonnegative _ (condPoly_supported p hp))
    (Q'.ge_of_eqv (cond_weighted_square G p W hp hs hW lW))

end Generic

end YMGap.RG.GenRP

#check @YMGap.RG.GenRP.Geo
#check @YMGap.RG.GenRP.cond_weighted_square
#check @YMGap.RG.GenRP.grp
#print axioms YMGap.RG.GenRP.Th_supported
#print axioms YMGap.RG.GenRP.haar_Th
#print axioms YMGap.RG.GenRP.Th_add
#print axioms YMGap.RG.GenRP.Th_mul_prefix
#print axioms YMGap.RG.GenRP.Th_prefix
#print axioms YMGap.RG.GenRP.local_mono
#print axioms YMGap.RG.GenRP.fixed_reindex_exponent
#print axioms YMGap.RG.GenRP.reindex_fixed
#print axioms YMGap.RG.GenRP.sign_fixed
#print axioms YMGap.RG.GenRP.Th_fixed
#print axioms YMGap.RG.GenRP.Th_lower_local
#print axioms YMGap.RG.GenRP.upper_disjoint
#print axioms YMGap.RG.GenRP.lo_fx_disjoint
#print axioms YMGap.RG.GenRP.pairing_factor
#print axioms YMGap.RG.GenRP.separated_pair
#print axioms YMGap.RG.GenRP.weighted_separated_pair
#print axioms YMGap.RG.GenRP.weighted_row
#print axioms YMGap.RG.GenRP.weighted_sum_pairing
#print axioms YMGap.RG.GenRP.lowerSum_supported
#print axioms YMGap.RG.GenRP.upperSum_supported
#print axioms YMGap.RG.GenRP.boundarySum_supported
#print axioms YMGap.RG.GenRP.lowerSum_reflection
#print axioms YMGap.RG.GenRP.mask_exponent
#print axioms YMGap.RG.GenRP.masked_supported
#print axioms YMGap.RG.GenRP.masked_local
#print axioms YMGap.RG.GenRP.term_split
#print axioms YMGap.RG.GenRP.pieces
#print axioms YMGap.RG.GenRP.pieces_pin
#print axioms YMGap.RG.GenRP.cond_weighted_square
#print axioms YMGap.RG.GenRP.condPoly_supported
#print axioms YMGap.RG.GenRP.grp
