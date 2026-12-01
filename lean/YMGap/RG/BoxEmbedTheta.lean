/-
**toBox (part 1) — generic transport of the reflection through a Haar block embedding.**

For a `BlockEmbedding E : s ↪ t` of quaternion carriers, a target block involution `τ`
and a source involution `σ` intertwined by `E` (`τ (E.block i) = E.block (σ i)`), and
sign selections that agree on embedded coordinates, the target reflection of an embedded
polynomial is prefix-equivalent to the embedding of the source reflection
(`theta_embed`).  Coefficient equivalence and the padded coefficient equivalence used by
the repo's `ReflectionImage` are transported along `E` (`coeff_embed`, `padded_embed`).

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxSlabThetaInvolution
import YMGap.Continuum.SU2QuaternionHaarBlockEmbeddingAlgebra
import YMGap.Continuum.SU2QuaternionTranslationPolynomialImages

namespace YMGap.RG.ToBox

open YMGap.Constructive
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionHaarBlockEmbedding
open YMGap.Continuum.SU2QuaternionHaarRationalCanonicalizer (ratWeightedSum)
open YMGap.Continuum.SU2QuaternionRatPolyDifferential (RatPolyCoeffEqv)
open YMGap.Continuum.SU2QuaternionTranslationPolynomialImages (PaddedPolynomialCoeffEqv)
open YMGap.Continuum.BF4ExactCutoffOneSurfaceForestGaugeWordCarrierSemantics
  (identityQuaternionBlockInvolution)
open YMGap.RG.SlabForm (xl xl_perm parity_eq nodup_range_c)

local infix:50 " ≈ " => YMGap.Constructive.Q'.eqv

theorem exponentAt_zero : ∀ (m : List Nat) (c : Nat), m.length ≤ c → exponentAt m c = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: m, c + 1, h => by
    simp only [exponentAt, List.getD_cons_succ]
    exact exponentAt_zero m c (Nat.le_of_succ_le_succ h)

theorem reindex_length {n : Nat} (σ : QuaternionBlockInvolution n) (m : List Nat) :
    (reindexQuaternionExponents σ m).length = 4 * n := List.length_ofFn

theorem parity_congr (n : Nat) (sel : Nat → Bool) (m m' : List Nat)
    (h : ∀ c, c < n → exponentAt m c = exponentAt m' c) :
    selectedExponentParity n sel m = selectedExponentParity n sel m' := by
  rw [parity_eq, parity_eq]
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [h c (List.mem_range.mp hc)]

theorem xl_filter (f g : Nat → Bool) : ∀ L : List Nat,
    (∀ c, c ∈ L → g c = false → f c = false) → xl (L.map f) = xl ((L.filter g).map f)
  | [], _ => rfl
  | c :: L, h => by
    have ih := xl_filter f g L (fun x hx => h x (List.mem_cons_of_mem c hx))
    rw [List.filter_cons]
    cases hg : g c
    · rw [if_neg Bool.false_ne_true]
      show xor (f c) (xl (L.map f)) = xl ((L.filter g).map f)
      rw [h c List.mem_cons_self hg, ih, Bool.false_xor]
    · rw [if_pos rfl]
      show xor (f c) (xl (L.map f)) = xor (f c) (xl ((L.filter g).map f))
      rw [ih]

private theorem blk_div' (b c : Nat) : (4 * b + c % 4) / 4 = b := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]

private theorem blk_mod (b c : Nat) : (4 * b + c % 4) % 4 = c % 4 := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem blk_lt' {b n : Nat} (c : Nat) (hb : b < n) : 4 * b + c % 4 < 4 * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hb)

section Embed

variable {s t : Nat} (E : BlockEmbedding s t)

/-- Constructive `x < k * n → x / k < n` (core `Nat.div_lt_of_lt_mul` pulls in `Classical.choice`). -/
private theorem div_lt_of_lt_mul_c {x k n : Nat} (h : x < k * n) : x / k < n :=
  Nat.lt_of_not_le (fun hn => Nat.lt_irrefl x
    (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.mul_le_mul_left k hn) (Nat.mul_div_le x k))))

/-- **Parity transport.** The selected-coordinate parity of an embedded monomial equals
the source parity, when the selections agree on embedded coordinates. -/
theorem parity_embed (selT selS : Nat → Bool)
    (hsel : ∀ i, i < s → ∀ k, k < 4 → selT (4 * E.block i + k) = selS (4 * i + k))
    (M : List Nat) (hM : M.length ≤ 4 * s) :
    selectedExponentParity (4 * t) selT (E.exponents M) = selectedExponentParity (4 * s) selS M := by
  rw [parity_eq, parity_eq]
  let f : Nat → Bool := fun c => selT c && decide (exponentAt (E.exponents M) c % 2 = 1)
  let g : Nat → Bool := fun c => decide (c / 4 ∈ E.image)
  let ρ : Nat → Nat := fun c => 4 * E.block (c / 4) + c % 4
  have hoff : ∀ c, c ∈ List.range (4 * t) → g c = false → f c = false := by
    intro c hc hg
    have hc' := List.mem_range.mp hc
    have hn : c / 4 ∉ E.image := of_decide_eq_false hg
    show (selT c && decide (exponentAt (E.exponents M) c % 2 = 1)) = false
    rw [E.exponent_pin M hc', E.index_not_mem hn, exponentAt_zero M _ (Nat.le_trans hM (Nat.le_add_right _ _))]
    cases selT c <;> rfl
  have hperm : ((List.range (4 * t)).filter g).Perm ((List.range (4 * s)).map ρ) := by
    apply YMGap.Continuum.Z4CanonicalPolymerUniverse.perm_of_nodup_mem_iff
    · exact List.filter_sublist.nodup (nodup_range_c _)
    · apply YMGap.Continuum.CayleyPruferInjection.nodup_map_of_injOn _ _ (nodup_range_c _)
      intro a ha b hb hab
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      have hia : a / 4 < s := div_lt_of_lt_mul_c ha'
      have hib : b / 4 < s := div_lt_of_lt_mul_c hb'
      have hab' : 4 * E.block (a / 4) + a % 4 = 4 * E.block (b / 4) + b % 4 := hab
      have h1 : E.block (a / 4) = E.block (b / 4) := by rw [← blk_div' (E.block (a / 4)) a, hab', blk_div']
      have h2 : a % 4 = b % 4 := by rw [← blk_mod (E.block (a / 4)) a, hab', blk_mod]
      have h3 : a / 4 = b / 4 := by rw [← E.index_block hia, ← E.index_block hib, h1]
      exact calc a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
        _ = 4 * (b / 4) + b % 4 := by rw [h2, h3]
        _ = b := Nat.div_add_mod b 4
    · intro c
      rw [List.mem_filter, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨hc, hg⟩
        have hin : c / 4 ∈ E.image := of_decide_eq_true hg
        have hix := E.index_lt hin
        refine ⟨4 * E.index (c / 4) + c % 4, List.mem_range.mpr (blk_lt' c hix), ?_⟩
        show 4 * E.block ((4 * E.index (c / 4) + c % 4) / 4) + (4 * E.index (c / 4) + c % 4) % 4 = c
        rw [show (4 * E.index (c / 4) + c % 4) / 4 = E.index (c / 4) from blk_div' _ c,
          show (4 * E.index (c / 4) + c % 4) % 4 = c % 4 from blk_mod _ c, E.block_index hin]
        exact Nat.div_add_mod c 4
      · rintro ⟨c', hc', rfl⟩
        have hc'' := List.mem_range.mp hc'
        have hi : c' / 4 < s := div_lt_of_lt_mul_c hc''
        have hlt := E.block_lt hi
        refine ⟨show 4 * E.block (c' / 4) + c' % 4 < 4 * t from blk_lt' c' hlt, decide_eq_true ?_⟩
        show (4 * E.block (c' / 4) + c' % 4) / 4 ∈ E.image
        rw [show (4 * E.block (c' / 4) + c' % 4) / 4 = E.block (c' / 4) from blk_div' _ c']
        exact E.block_mem hi
  show xl ((List.range (4 * t)).map f) = _
  rw [xl_filter f g _ hoff, xl_perm (hperm.map f), List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  have hc' := List.mem_range.mp hc
  have hi : c / 4 < s := div_lt_of_lt_mul_c hc'
  have hk : c % 4 < 4 := Nat.mod_lt _ (by decide)
  have hlt := E.block_lt hi
  show (selT (4 * E.block (c / 4) + c % 4) &&
      decide (exponentAt (E.exponents M) (4 * E.block (c / 4) + c % 4) % 2 = 1)) =
    (selS c && decide (exponentAt M c % 2 = 1))
  rw [hsel _ hi _ hk, E.exponent_pin M (blk_lt' c hlt),
    show (4 * E.block (c / 4) + c % 4) / 4 = E.block (c / 4) from blk_div' _ c,
    show (4 * E.block (c / 4) + c % 4) % 4 = c % 4 from blk_mod _ c, E.index_block hi,
    show 4 * (c / 4) + c % 4 = c from Nat.div_add_mod c 4]

/-- Exponent vectors: `τ`-reindexing after embedding = embedding after `σ`-reindexing. -/
theorem exps_theta (τ : QuaternionBlockInvolution t) (σ : QuaternionBlockInvolution s)
    (hblock : ∀ i, i < s → τ.map (E.block i) = E.block (σ.map i))
    (m : List Nat) (hm : m.length ≤ 4 * s) (c : Nat) (hc : c < 4 * t) :
    exponentAt (reindexQuaternionExponents τ (E.exponents m)) c =
      exponentAt (E.exponents (reindexQuaternionExponents σ m)) c := by
  have hb : c / 4 < t := div_lt_of_lt_mul_c hc
  have hτ := τ.map_lt (c / 4) hb
  rw [exponentAt_reindexQuaternionExponents τ _ hc, E.exponent_pin _ (blk_lt' c hτ), E.exponent_pin _ hc,
    show (4 * τ.map (c / 4) + c % 4) / 4 = τ.map (c / 4) from blk_div' _ c,
    show (4 * τ.map (c / 4) + c % 4) % 4 = c % 4 from blk_mod _ c]
  by_cases hin : c / 4 ∈ E.image
  · have hi := E.index_lt hin
    have hσ := σ.map_lt _ hi
    have hmap : τ.map (c / 4) = E.block (σ.map (E.index (c / 4))) := by
      have h := hblock _ hi
      rw [E.block_index hin] at h
      exact h
    rw [hmap, E.index_block hσ, exponentAt_reindexQuaternionExponents σ m (blk_lt' c hi),
      show (4 * E.index (c / 4) + c % 4) / 4 = E.index (c / 4) from blk_div' _ c,
      show (4 * E.index (c / 4) + c % 4) % 4 = c % 4 from blk_mod _ c]
  · have hout : τ.map (c / 4) ∉ E.image := by
      intro h
      apply hin
      have hj := E.index_lt h
      have h2 := hblock _ hj
      rw [E.block_index h, τ.involutive _ hb] at h2
      rw [h2]
      exact E.block_mem (σ.map_lt _ hj)
    rw [E.index_not_mem hout, E.index_not_mem hin, exponentAt_zero m _ (Nat.le_trans hm (Nat.le_add_right _ _)),
      exponentAt_zero _ _ (by rw [reindex_length]; exact Nat.le_add_right _ _)]

/-- **Reflection transport through the embedding** (prefix level, any supported `p`). -/
theorem theta_embed (τ : QuaternionBlockInvolution t) (σ : QuaternionBlockInvolution s)
    (selT selS : Nat → Bool)
    (hblock : ∀ i, i < s → τ.map (E.block i) = E.block (σ.map i))
    (hsel : ∀ i, i < s → ∀ k, k < 4 → selT (4 * E.block i + k) = selS (4 * i + k)) :
    ∀ p : RatPoly, SupportedQuaternionBlocks s p →
    QuaternionPrefixPolynomialEqv t
      (signSelectedPolynomial (4 * t) selT (reindexQuaternionPolynomial τ (E.polynomial p)))
      (E.polynomial (signSelectedPolynomial (4 * s) selS (reindexQuaternionPolynomial σ p)))
  | [], _ => .nil
  | (m, a) :: rest, hp => by
    have hm : m.length ≤ 4 * s := hp (m, a) List.mem_cons_self
    refine .cons ⟨?_, fun c hc => exps_theta E τ σ hblock m hm c hc⟩
      (theta_embed τ σ selT selS hblock hsel rest (fun x hx => hp x (List.mem_cons_of_mem _ hx)))
    show (if selectedExponentParity (4 * t) selT (reindexQuaternionExponents τ (E.exponents m))
        then -a else a) ≈
      (if selectedExponentParity (4 * s) selS (reindexQuaternionExponents σ m) then -a else a)
    rw [parity_congr (4 * t) selT _ _ (exps_theta E τ σ hblock m hm),
      parity_embed E selT selS hsel _ (Nat.le_of_eq (reindex_length σ m))]
    exact Q'.eqv_refl _

theorem rws_poly (weight : List Nat → Q') : ∀ p : RatPoly,
    ratWeightedSum weight (E.polynomial p) = ratWeightedSum (fun m => weight (E.exponents m)) p
  | [] => rfl
  | (m, a) :: rest => by
    show a * weight (E.exponents m) + ratWeightedSum weight (E.polynomial rest) =
      a * weight (E.exponents m) + ratWeightedSum _ rest
    rw [rws_poly weight rest]

theorem coeff_embed {p q : RatPoly} (h : RatPolyCoeffEqv p q) :
    RatPolyCoeffEqv (E.polynomial p) (E.polynomial q) := fun weight => by
  rw [rws_poly E weight p, rws_poly E weight q]
  exact h _

theorem exponents_padded (m : List Nat) (hm : m.length ≤ 4 * s) :
    E.exponents (reindexQuaternionExponents (identityQuaternionBlockInvolution s) m) = E.exponents m := by
  unfold BlockEmbedding.exponents
  congr 1
  funext c
  by_cases hin : c.val / 4 ∈ E.image
  · have hi := E.index_lt hin
    rw [exponentAt_reindexQuaternionExponents _ _ (blk_lt' c.val hi),
      show (4 * E.index (c.val / 4) + c.val % 4) / 4 = E.index (c.val / 4) from blk_div' _ c.val,
      show (4 * E.index (c.val / 4) + c.val % 4) % 4 = c.val % 4 from blk_mod _ c.val]
    rfl
  · rw [E.index_not_mem hin, exponentAt_zero m _ (Nat.le_trans hm (Nat.le_add_right _ _)),
      exponentAt_zero _ _ (by rw [reindex_length]; exact Nat.le_add_right _ _)]

theorem polynomial_padded : ∀ p : RatPoly, SupportedQuaternionBlocks s p →
    E.polynomial (reindexQuaternionPolynomial (identityQuaternionBlockInvolution s) p) = E.polynomial p
  | [], _ => rfl
  | (m, a) :: rest, hp => by
    show (E.exponents (reindexQuaternionExponents (identityQuaternionBlockInvolution s) m), a) ::
        E.polynomial (reindexQuaternionPolynomial (identityQuaternionBlockInvolution s) rest) =
      (E.exponents m, a) :: E.polynomial rest
    rw [exponents_padded E m (hp (m, a) List.mem_cons_self),
      polynomial_padded rest (fun x hx => hp x (List.mem_cons_of_mem _ hx))]

/-- Padded coefficient equivalence (the repo's `ReflectionImage` relation) transported. -/
theorem padded_embed {p q : RatPoly} (h : PaddedPolynomialCoeffEqv s p q)
    (hp : SupportedQuaternionBlocks s p) (hq : SupportedQuaternionBlocks s q) :
    RatPolyCoeffEqv (E.polynomial p) (E.polynomial q) := by
  have h' := coeff_embed E h
  rwa [polynomial_padded E p hp, polynomial_padded E q hq] at h'

end Embed

end YMGap.RG.ToBox

#check @YMGap.RG.ToBox.parity_embed
#check @YMGap.RG.ToBox.exps_theta
#check @YMGap.RG.ToBox.theta_embed
#check @YMGap.RG.ToBox.coeff_embed
#check @YMGap.RG.ToBox.padded_embed
#print axioms YMGap.RG.ToBox.exponentAt_zero
#print axioms YMGap.RG.ToBox.parity_congr
#print axioms YMGap.RG.ToBox.xl_filter
#print axioms YMGap.RG.ToBox.parity_embed
#print axioms YMGap.RG.ToBox.exps_theta
#print axioms YMGap.RG.ToBox.theta_embed
#print axioms YMGap.RG.ToBox.rws_poly
#print axioms YMGap.RG.ToBox.coeff_embed
#print axioms YMGap.RG.ToBox.exponents_padded
#print axioms YMGap.RG.ToBox.polynomial_padded
#print axioms YMGap.RG.ToBox.padded_embed
