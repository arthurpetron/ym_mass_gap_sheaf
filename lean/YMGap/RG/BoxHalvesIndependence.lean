/-
**G6 — the two halves are independent given the face configuration `ζ` (Fubini).**

Unnormalized (replica-free) form, on the repo's exact quaternion Haar functional
`quaternionHaar blocks` (product Haar on `SU(2)^blocks`, one block of 4 quaternion
coordinates per link):

* `linkIdx N` / `decode N` — each link of a box with coordinates `< N` gets its own
  block (`decode_linkIdx`, `linkIdx_inj`).
* `pin ζ` — substitute the rational values `ζ c` for the pinned coordinates `c`
  (the face links), an evaluation map on `RatPoly`; it is multiplicative up to
  termwise `≈` (`pin_polyMul_TE`) and kills pinned blocks (`pin_local`).
* `halves_independent_pinned`: if `X` only involves links of the left half and `Y`
  only links of the right half, and every face link is pinned by `ζ`, then
  `∫ pin_ζ(X·Y) = (∫ pin_ζ X)(∫ pin_ζ Y)`.
* `conditional_factorization`: with the face weight `Z` (links in `Σ` only),
  `∫ pin_ζ((X·Y)·Z) = (∫ pin_ζ X)(∫ pin_ζ Y)(∫ pin_ζ Z)`.
* `halves_independent_given_face`: the Gibbs instance, `X = F₁·W_{left∖Σ}`,
  `Y = F₂·W_{right∖Σ}`, `Z = W_Σ` (G2 weights; per-plaquette factors local to the
  plaquette's 4 links), and `integrand_eqv`: that integrand equals `F₁F₂·W_B` as a
  polynomial function (via `gibbsWeight_split`).

Uses `SU2QuaternionDisjointBlockHaarFactorization.haar_product` (exact finite-moment
Fubini, no independence axiom).  Mathlib-free; axioms ⊆ {propext, Quot.sound}.
U(1)-true.
-/
import YMGap.RG.BoxGibbsWeight
import YMGap.Continuum.SU2QuaternionDisjointBlockHaarFactorization

namespace YMGap.RG.Box3

open YMGap.Constructive
open YMGap.Continuum.RingNormaliser
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.BF4GeometricHaarMehlerProjection
open YMGap.Continuum.BF4CompactActionCPOrder
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection
open YMGap.Continuum.SU2QuaternionBlockLocality
open YMGap.Continuum.SU2QuaternionDisjointBlockHaarFactorization

local infix:50 " ≈ " => Q'.eqv

/-! ## Link ↔ quaternion-block indexing -/

def Ax.toNat : Ax → Nat
  | .a0 => 0
  | .a1 => 1
  | .a2 => 2

def Ax.fromNat : Nat → Ax
  | 0 => .a0
  | 1 => .a1
  | _ => .a2

def linkIdx (N : Nat) (l : Link) : Nat := l.d.toNat + 3 * (l.v.z + N * (l.v.y + N * l.v.x))

def decode (N : Nat) (b : Nat) : Link :=
  ⟨⟨b / 3 / N / N, b / 3 / N % N, b / 3 % N⟩, Ax.fromNat (b % 3)⟩

theorem decode_linkIdx (N : Nat) (l : Link) (hy : l.v.y < N) (hz : l.v.z < N) :
    decode N (linkIdx N l) = l := by
  obtain ⟨⟨x, y, z⟩, d⟩ := l
  simp only at hy hz
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
  have hd : d.toNat < 3 := by cases d <;> decide
  have e1 : (d.toNat + 3 * (z + N * (y + N * x))) % 3 = d.toNat := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have e2 : (d.toNat + 3 * (z + N * (y + N * x))) / 3 = z + N * (y + N * x) := by
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt hd, Nat.zero_add]
  have e3 : (z + N * (y + N * x)) % N = z := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  have e4 : (z + N * (y + N * x)) / N = y + N * x := by
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hz, Nat.zero_add]
  have e5 : (y + N * x) % N = y := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  have e6 : (y + N * x) / N = x := by
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hy, Nat.zero_add]
  unfold decode linkIdx
  simp only
  rw [e1, e2, e3, e4, e5, e6]
  cases d <;> rfl

/-- Distinct links of the box get distinct blocks. -/
theorem linkIdx_inj (N : Nat) {l l' : Link} (hy : l.v.y < N) (hz : l.v.z < N)
    (hy' : l'.v.y < N) (hz' : l'.v.z < N) (h : linkIdx N l = linkIdx N l') : l = l' := by
  rw [← decode_linkIdx N l hy hz, ← decode_linkIdx N l' hy' hz', h]

/-! ## Pinning (evaluation at the face configuration) -/

def pinFrom (ζ : Nat → Option Q') : Nat → List Nat → List Nat × Q'
  | _, [] => ([], 1)
  | k, e :: es =>
    match ζ k with
    | none => (e :: (pinFrom ζ (k + 1) es).1, (pinFrom ζ (k + 1) es).2)
    | some v => (0 :: (pinFrom ζ (k + 1) es).1, qpow v e * (pinFrom ζ (k + 1) es).2)

def pinT (ζ : Nat → Option Q') (t : RatTerm) : RatTerm :=
  ((pinFrom ζ 0 t.1).1, t.2 * (pinFrom ζ 0 t.1).2)

/-- Substitute `ζ c` for every pinned coordinate `c`. -/
def pin (ζ : Nat → Option Q') (p : RatPoly) : RatPoly := p.map (pinT ζ)

theorem pinFrom_length (ζ : Nat → Option Q') :
    ∀ (m : List Nat) (k : Nat), (pinFrom ζ k m).1.length = m.length
  | [], _ => rfl
  | e :: es, k => by
    unfold pinFrom
    cases ζ k <;> simp only [List.length_cons, pinFrom_length ζ es (k + 1)]

theorem pinFrom_exp (ζ : Nat → Option Q') :
    ∀ (m : List Nat) (k j : Nat), exponentAt (pinFrom ζ k m).1 j =
      if (ζ (k + j)).isSome then 0 else exponentAt m j
  | [], k, j => by
    show exponentAt [] j = _
    cases (ζ (k + j)).isSome <;> rfl
  | e :: es, k, 0 => by
    unfold pinFrom
    rw [Nat.add_zero]
    cases ζ k <;> rfl
  | e :: es, k, j + 1 => by
    unfold pinFrom
    have ih := pinFrom_exp ζ es (k + 1) j
    have hk : k + (j + 1) = k + 1 + j := (Nat.add_assoc k j 1).symm.trans (Nat.add_right_comm k j 1)
    rw [hk]
    cases ζ k <;> exact ih

/-- All four coordinates of block `b` are pinned. -/
def Pinned (ζ : Nat → Option Q') (b : Nat) : Prop := ∀ c, c < 4 → (ζ (4 * b + c)).isSome = true

theorem pin_supported {ζ : Nat → Option Q'} {blocks : Nat} {p : RatPoly}
    (h : SupportedQuaternionBlocks blocks p) : SupportedQuaternionBlocks blocks (pin ζ p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  show (pinFrom ζ 0 s.1).1.length ≤ _
  rw [pinFrom_length]
  exact h s hs

/-- **Pinning kills the pinned blocks.** -/
theorem pin_local {ζ : Nat → Option Q'} {blocks : Nat} {A F : Nat → Prop} [DecidablePred A]
    {p : RatPoly} (hp : BlockLocal blocks A p) (hF : ∀ b, F b → Pinned ζ b) :
    BlockLocal blocks (fun b => A b ∧ ¬ F b) (pin ζ p) := by
  intro t ht block hb hn c hc
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  show exponentAt (pinFrom ζ 0 s.1).1 (4 * block + c) = 0
  rw [pinFrom_exp, Nat.zero_add]
  cases hsome : (ζ (4 * block + c)).isSome
  · show exponentAt s.1 (4 * block + c) = 0
    by_cases ha : A block
    · exact absurd ⟨ha, fun hf => by
        have := hF block hf c hc
        rw [hsome] at this
        cases this⟩ hn
    · exact hp s hs block hb ha c hc
  · rfl

/-! ## Termwise equivalence -/

/-- Same monomials in the same order, coefficients `≈`. -/
def TE : RatPoly → RatPoly → Prop
  | [], [] => True
  | a :: p, b :: q => a.1 = b.1 ∧ a.2 ≈ b.2 ∧ TE p q
  | _, _ => False

theorem TE_refl : ∀ p : RatPoly, TE p p
  | [] => trivial
  | a :: p => ⟨rfl, Q'.eqv_refl _, TE_refl p⟩

theorem TE_append : ∀ {p p' q q' : RatPoly}, TE p p' → TE q q' → TE (p ++ q) (p' ++ q')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h1, h2, h3⟩, h => ⟨h1, h2, TE_append h3 h⟩
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h

theorem TE_trans : ∀ {p q r : RatPoly}, TE p q → TE q r → TE p r
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ =>
      ⟨a1.trans b1, Q'.eqv_trans _ _ _ a2 b2, TE_trans a3 b3⟩
  | [], [], _ :: _, _, h => False.elim h
  | [], _ :: _, _, h, _ => False.elim h
  | _ :: _, [], _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h

theorem haar_TE (blocks : Nat) : ∀ {p q : RatPoly}, TE p q →
    quaternionHaar blocks p ≈ quaternionHaar blocks q
  | [], [], _ => Q'.eqv_refl _
  | a :: p, b :: q, ⟨h1, h2, h3⟩ => by
    show a.2 * quaternionHaarMono blocks a.1 + quaternionHaar blocks p ≈
      b.2 * quaternionHaarMono blocks b.1 + quaternionHaar blocks q
    rw [h1]
    exact Q'.eqv_trans _ _ _ (Q'.add_eqv_congr_right _ _ _ (Q'.mul_eqv_congr_right _ _ _ h2))
      (Q'.add_eqv_congr_left _ _ _ (haar_TE blocks h3))
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

def rowMul (s : RatTerm) (t : RatTerm) : RatTerm := (monoMul s.1 t.1, s.2 * t.2)

theorem polyMul_cons (s : RatTerm) (p q : RatPoly) :
    polyMul (s :: p) q = q.map (rowMul s) ++ polyMul p q := by
  unfold polyMul; rw [List.flatMap_cons]; rfl

theorem TE_row {s s' : RatTerm} (hs1 : s.1 = s'.1) (hs2 : s.2 ≈ s'.2) :
    ∀ {q q' : RatPoly}, TE q q' → TE (q.map (rowMul s)) (q'.map (rowMul s'))
  | [], [], _ => trivial
  | t :: q, t' :: q', ⟨h1, h2, h3⟩ => by
    refine ⟨?_, ?_, TE_row hs1 hs2 h3⟩
    · show monoMul s.1 t.1 = monoMul s'.1 t'.1
      rw [hs1, h1]
    · show s.2 * t.2 ≈ s'.2 * t'.2
      exact Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ hs2) (Q'.mul_eqv_congr_left _ _ _ h2)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem polyMul_TE : ∀ {p p' q q' : RatPoly}, TE p p' → TE q q' →
    TE (polyMul p q) (polyMul p' q')
  | [], [], _, _, _, _ => trivial
  | s :: p, s' :: p', q, q', ⟨h1, h2, h3⟩, hq => by
    rw [polyMul_cons, polyMul_cons]
    exact TE_append (TE_row h1 h2 hq) (polyMul_TE h3 hq)
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h

theorem pinFrom_monoMul (ζ : Nat → Option Q') :
    ∀ (a b : List Nat) (k : Nat),
      (pinFrom ζ k (monoMul a b)).1 = monoMul (pinFrom ζ k a).1 (pinFrom ζ k b).1 ∧
      (pinFrom ζ k (monoMul a b)).2 ≈ (pinFrom ζ k a).2 * (pinFrom ζ k b).2
  | [], b, k => ⟨rfl, Q'.eqv_symm (Q'.one_mul_eqv _)⟩
  | x :: xs, [], k => by
    refine ⟨?_, ?_⟩
    · show (pinFrom ζ k (x :: xs)).1 = monoMul (pinFrom ζ k (x :: xs)).1 []
      unfold pinFrom
      cases ζ k <;> rfl
    · exact Q'.eqv_symm (Q'.mul_one_eqv _)
  | x :: xs, y :: ys, k => by
    have ih := pinFrom_monoMul ζ xs ys (k + 1)
    show (pinFrom ζ k ((x + y) :: monoMul xs ys)).1 = _ ∧ (pinFrom ζ k ((x + y) :: monoMul xs ys)).2 ≈ _
    unfold pinFrom
    cases ζ k with
    | none =>
      exact ⟨by show (x + y) :: _ = (x + y) :: _; rw [ih.1], ih.2⟩
    | some v =>
      refine ⟨by show 0 :: _ = (0 + 0) :: _; rw [ih.1], ?_⟩
      show qpow v (x + y) * _ ≈ (qpow v x * _) * (qpow v y * _)
      exact Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (qpow_add v x y))
        (Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left _ _ _ ih.2) (q_mul4_swap _ _ _ _))

theorem pin_row (ζ : Nat → Option Q') (s : RatTerm) :
    ∀ q : RatPoly, TE (pin ζ (q.map (rowMul s))) ((pin ζ q).map (rowMul (pinT ζ s)))
  | [] => trivial
  | t :: q => by
    have h := pinFrom_monoMul ζ s.1 t.1 0
    refine ⟨h.1, ?_, pin_row ζ s q⟩
    show (s.2 * t.2) * (pinFrom ζ 0 (monoMul s.1 t.1)).2 ≈
      (s.2 * (pinFrom ζ 0 s.1).2) * (t.2 * (pinFrom ζ 0 t.1).2)
    exact Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left _ _ _ h.2) (q_mul4_swap _ _ _ _)

/-- **Pinning is multiplicative** (termwise). -/
theorem pin_polyMul_TE (ζ : Nat → Option Q') :
    ∀ p q : RatPoly, TE (pin ζ (polyMul p q)) (polyMul (pin ζ p) (pin ζ q))
  | [], _ => trivial
  | s :: p, q => by
    rw [polyMul_cons]
    show TE (pin ζ (q.map (rowMul s) ++ polyMul p q)) (polyMul (pinT ζ s :: pin ζ p) (pin ζ q))
    rw [polyMul_cons]
    unfold pin; rw [List.map_append]
    exact TE_append (pin_row ζ s q) (pin_polyMul_TE ζ p q)

/-! ## Independence of the halves given `ζ` -/

section Halves

variable {blocks N : Nat} {B : Box} {i : Ax} {n : Nat} {ζ : Nat → Option Q'}

/-- Blocks whose link lies in the left / right half / the face. -/
def InL (N : Nat) (B : Box) (i : Ax) (n : Nat) (b : Nat) : Prop := LIn (left B i n) (decode N b)
def InR (N : Nat) (B : Box) (i : Ax) (n : Nat) (b : Nat) : Prop := LIn (right B i n) (decode N b)
def InF (N : Nat) (B : Box) (i : Ax) (n : Nat) (b : Nat) : Prop := LFace B i n (decode N b)

instance : DecidablePred (InL N B i n) := fun b => by unfold InL; exact inferInstance
instance : DecidablePred (InR N B i n) := fun b => by unfold InR; exact inferInstance
instance : DecidablePred (InF N B i n) := fun b => by unfold InF; exact inferInstance

theorem pinned_disjoint (hpin : ∀ b, InF N B i n b → Pinned ζ b) {X Y : RatPoly}
    (hX : BlockLocal blocks (InL N B i n) X) (hY : BlockLocal blocks (InR N B i n) Y) :
    BlockDisjoint blocks (pin ζ X) (pin ζ Y) := by
  have hX' := pin_local hX hpin
  have hY' := pin_local hY hpin
  intro s hs t ht b hb
  by_cases hl : InL N B i n b ∧ ¬ InF N B i n b
  · exact Or.inr (hY' t ht b hb (fun hr => hl.2 ((lin_both _).mp ⟨hl.1, hr.1⟩)))
  · exact Or.inl (hX' s hs b hb hl)

/-- **Halves independent given the face configuration.** -/
theorem halves_independent_pinned (hpin : ∀ b, InF N B i n b → Pinned ζ b) {X Y : RatPoly}
    (hXs : SupportedQuaternionBlocks blocks X) (hYs : SupportedQuaternionBlocks blocks Y)
    (hX : BlockLocal blocks (InL N B i n) X) (hY : BlockLocal blocks (InR N B i n) Y) :
    quaternionHaar blocks (pin ζ (polyMul X Y)) ≈
      quaternionHaar blocks (pin ζ X) * quaternionHaar blocks (pin ζ Y) :=
  Q'.eqv_trans _ _ _ (haar_TE blocks (pin_polyMul_TE ζ X Y))
    (haar_product (pin_supported hXs) (pin_supported hYs) (pinned_disjoint hpin hX hY))

/-- **Conditional factorization with the face weight.** -/
theorem conditional_factorization (hpin : ∀ b, InF N B i n b → Pinned ζ b) {X Y Z : RatPoly}
    (hXs : SupportedQuaternionBlocks blocks X) (hYs : SupportedQuaternionBlocks blocks Y)
    (hZs : SupportedQuaternionBlocks blocks Z)
    (hX : BlockLocal blocks (InL N B i n) X) (hY : BlockLocal blocks (InR N B i n) Y)
    (hZ : BlockLocal blocks (InF N B i n) Z) :
    quaternionHaar blocks (pin ζ (polyMul (polyMul X Y) Z)) ≈
      (quaternionHaar blocks (pin ζ X) * quaternionHaar blocks (pin ζ Y)) *
        quaternionHaar blocks (pin ζ Z) := by
  have hZ' := pin_local (ζ := ζ) hZ hpin
  have hd : BlockDisjoint blocks (polyMul (pin ζ X) (pin ζ Y)) (pin ζ Z) :=
    fun _ _ t ht b hb => Or.inr (hZ' t ht b hb (fun h => h.2 h.1))
  have hT : TE (pin ζ (polyMul (polyMul X Y) Z)) (polyMul (polyMul (pin ζ X) (pin ζ Y)) (pin ζ Z)) := by
    have h1 := pin_polyMul_TE ζ (polyMul X Y) Z
    have h2 := polyMul_TE (pin_polyMul_TE ζ X Y) (TE_refl (pin ζ Z))
    exact TE_trans h1 h2
  refine Q'.eqv_trans _ _ _ (haar_TE blocks hT) ?_
  refine Q'.eqv_trans _ _ _ (haar_product (supported_polyMul (pin_supported hXs) (pin_supported hYs))
    (pin_supported hZs) hd) ?_
  exact Q'.mul_eqv_congr_right _ _ _
    (haar_product (pin_supported hXs) (pin_supported hYs) (pinned_disjoint hpin hX hY))

end Halves

/-! ## The Gibbs instance -/

section Gibbs

variable {blocks N : Nat} {B : Box} {i : Ax} {n : Nat} {ζ : Nat → Option Q'}

theorem local_mono {A A' : Nat → Prop} {p : RatPoly} (hA : ∀ b, A b → A' b)
    (h : BlockLocal blocks A p) : BlockLocal blocks A' p :=
  fun t ht b hb hn => h t ht b hb (fun ha => hn (hA b ha))

theorem gibbs_local {A : Nat → Prop} (w : Plaq → RatPoly) :
    ∀ L : List Plaq, (∀ q ∈ L, BlockLocal blocks A (w q)) → BlockLocal blocks A (gibbsWeight w L)
  | [], _ => BlockLocal.one blocks A
  | q :: L, h => BlockLocal.mul (h q List.mem_cons_self)
      (gibbs_local w L (fun r hr => h r (List.mem_cons_of_mem q hr)))

theorem gibbs_supported (w : Plaq → RatPoly) (hw : ∀ q, SupportedQuaternionBlocks blocks (w q)) :
    ∀ L : List Plaq, SupportedQuaternionBlocks blocks (gibbsWeight w L)
  | [] => by
    intro t ht
    have := List.mem_singleton.mp ht
    subst this
    exact Nat.zero_le _
  | q :: L => supported_polyMul (hw q) (gibbs_supported w hw L)

/-- Per-plaquette factors only involve the plaquette's four links. -/
def PlaqLocal (blocks N : Nat) (w : Plaq → RatPoly) : Prop :=
  ∀ q, BlockLocal blocks (fun b => decode N b ∈ plaqLinks q) (w q)

theorem leftOff_weight_local {w : Plaq → RatPoly} (hw : PlaqLocal blocks N w) (U : List Plaq) :
    BlockLocal blocks (InL N B i n) (gibbsWeight w (plaqsLeftOff U B i n)) :=
  gibbs_local w _ (fun q hq => local_mono (fun b hb => leftOff_links hq _ hb) (hw q))

theorem rightOff_weight_local {w : Plaq → RatPoly} (hw : PlaqLocal blocks N w) (U : List Plaq) :
    BlockLocal blocks (InR N B i n) (gibbsWeight w (plaqsRightOff U B i n)) :=
  gibbs_local w _ (fun q hq => local_mono (fun b hb => rightOff_links hq _ hb) (hw q))

theorem face_weight_local {w : Plaq → RatPoly} (hw : PlaqLocal blocks N w) (U : List Plaq) :
    BlockLocal blocks (InF N B i n) (gibbsWeight w (plaqsFace U B i n)) :=
  gibbs_local w _ (fun q hq => local_mono (fun b hb => face_links hq _ hb) (hw q))

/-- **G6 (Gibbs form).**  Given the face configuration `ζ` (all face links pinned),
`∫ pin_ζ[(F₁W_{L∖Σ})(F₂W_{R∖Σ}) W_Σ] = ∫ pin_ζ(F₁W_{L∖Σ}) · ∫ pin_ζ(F₂W_{R∖Σ}) · ∫ pin_ζ W_Σ`. -/
theorem halves_independent_given_face (hpin : ∀ b, InF N B i n b → Pinned ζ b)
    (U : List Plaq) {w : Plaq → RatPoly} (hw : PlaqLocal blocks N w)
    (hws : ∀ q, SupportedQuaternionBlocks blocks (w q)) {F₁ F₂ : RatPoly}
    (hF₁s : SupportedQuaternionBlocks blocks F₁) (hF₂s : SupportedQuaternionBlocks blocks F₂)
    (hF₁ : BlockLocal blocks (InL N B i n) F₁) (hF₂ : BlockLocal blocks (InR N B i n) F₂) :
    quaternionHaar blocks (pin ζ (polyMul
        (polyMul (polyMul F₁ (gibbsWeight w (plaqsLeftOff U B i n)))
          (polyMul F₂ (gibbsWeight w (plaqsRightOff U B i n))))
        (gibbsWeight w (plaqsFace U B i n)))) ≈
      (quaternionHaar blocks (pin ζ (polyMul F₁ (gibbsWeight w (plaqsLeftOff U B i n)))) *
        quaternionHaar blocks (pin ζ (polyMul F₂ (gibbsWeight w (plaqsRightOff U B i n))))) *
      quaternionHaar blocks (pin ζ (gibbsWeight w (plaqsFace U B i n))) :=
  conditional_factorization hpin
    (supported_polyMul hF₁s (gibbs_supported w hws _))
    (supported_polyMul hF₂s (gibbs_supported w hws _))
    (gibbs_supported w hws _)
    (BlockLocal.mul hF₁ (leftOff_weight_local hw U))
    (BlockLocal.mul hF₂ (rightOff_weight_local hw U))
    (face_weight_local hw U)

/-- The integrand above is `F₁F₂·W_B` as a polynomial function (G2). -/
theorem integrand_eqv {B : Box} {i : Ax} {n : Nat} (hc : Cut B i n) (U : List Plaq)
    (w : Plaq → RatPoly) (F₁ F₂ : RatPoly) :
    RatPolyEqv (polyMul
        (polyMul (polyMul F₁ (gibbsWeight w (plaqsLeftOff U B i n)))
          (polyMul F₂ (gibbsWeight w (plaqsRightOff U B i n))))
        (gibbsWeight w (plaqsFace U B i n)))
      (polyMul (polyMul F₁ F₂) (gibbsWeight w (plaqsOf U B))) := by
  intro ρ
  have hs := gibbsWeight_split hc U w ρ
  let e := evalRatPoly ρ
  refine Q'.eqv_trans _ _ _ (evalRatPoly_mul ρ _ _) ?_
  refine Q'.eqv_symm (Q'.eqv_trans _ _ _ (evalRatPoly_mul ρ _ _) ?_)
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left _ _ _ hs) ?_
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left _ _ _ (evalRatPoly_mul ρ _ _)) ?_
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_left _ _ _
    (Q'.mul_eqv_congr_right _ _ _ (evalRatPoly_mul ρ _ _))) ?_
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (evalRatPoly_mul ρ _ _)) ?_
  refine Q'.eqv_symm ?_
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (evalRatPoly_mul ρ _ _)) ?_
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _
    (Q'.mul_eqv_congr_right _ _ _ (evalRatPoly_mul ρ _ _))) ?_
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _
    (Q'.mul_eqv_congr_left _ _ _ (evalRatPoly_mul ρ _ _))) ?_
  refine Q'.eqv_trans _ _ _ (Q'.mul_eqv_congr_right _ _ _ (q_mul4_swap _ _ _ _)) ?_
  exact Q'.mul_assoc_eqv _ _ _

end Gibbs

end YMGap.RG.Box3

#check @YMGap.RG.Box3.decode_linkIdx
#check @YMGap.RG.Box3.linkIdx_inj
#check @YMGap.RG.Box3.pin_local
#check @YMGap.RG.Box3.pin_polyMul_TE
#check @YMGap.RG.Box3.haar_TE
#check @YMGap.RG.Box3.halves_independent_pinned
#check @YMGap.RG.Box3.conditional_factorization
#check @YMGap.RG.Box3.halves_independent_given_face
#check @YMGap.RG.Box3.integrand_eqv
#print axioms YMGap.RG.Box3.decode_linkIdx
#print axioms YMGap.RG.Box3.linkIdx_inj
#print axioms YMGap.RG.Box3.pin_local
#print axioms YMGap.RG.Box3.pin_polyMul_TE
#print axioms YMGap.RG.Box3.haar_TE
#print axioms YMGap.RG.Box3.halves_independent_pinned
#print axioms YMGap.RG.Box3.conditional_factorization
#print axioms YMGap.RG.Box3.halves_independent_given_face
#print axioms YMGap.RG.Box3.integrand_eqv
