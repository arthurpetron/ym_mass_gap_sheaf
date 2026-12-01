/-
**G3 (part 6) — reflection invariance of the slab Wilson weight.**

The slab plaquette holonomy is the oriented word `U_p = U₁U₂U₃⁻¹U₄⁻¹` of its four
link quaternions (link blocks `slinkIdx`), the plaquette weight is an arbitrary
finite character sum `w_p = Σ_s c_s χ_s(Re U_p)` (this covers the truncated Wilson
weight `fT` of W1Cert/G9 and the heat-kernel weights), and the slab weight is
`W = Π_{p∈P} w_p`.

* `HC n X Y` — Haar-context equivalence (`∀ supported q, ∫ q·X ≈ ∫ q·Y`), closed under
  products (`HC.mul`); implied by `PE`, by prefix equivalence and by coefficient
  equivalence.
* `ThQ_mul`, `ThQ_conj`, `ThQ_coord`, `ThQ_oriented`, `ThQ_word` — `Θ` on quaternion
  polynomials: link `ℓ ↦ θℓ`, temporal links inverted.
* `reflWord` — `Re(A·B̄·C̄·D) ≅ Re(C·B·Ā·D̄)` (coefficient level): the reflected temporal
  plaquette has the same real trace as the plaquette of the reflected links.
* `plaq_reflect` — `Θ w_p ~ w_{θp}` for every in-slab plaquette.
* **`slabWilsonWeight_theta_invariant`** — `Θ W ~ W` (HC) for every reflection-closed
  plaquette list in the slab; `reflP_map_perm` builds closure from `Nodup` + membership.
* **`windowSymmetry_wilson`** — `WindowSymmetry_OPEN` holds for the slab Wilson weight
  on all supported observables.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxSlabThetaInvolution
import YMGap.Continuum.SU2QuaternionOrientedWordSelection
import YMGap.Continuum.BF4ExactSlabSpatialLinkReflection
import YMGap.Continuum.SU2QuaternionCoordinateConjugation
import YMGap.Continuum.QuaternionHaarSquareCertificate
import YMGap.Continuum.SU2TorusRPWord

namespace YMGap.RG.SlabForm

open YMGap.RG.Box3
open YMGap.RG.Slab
open YMGap.Constructive
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.BF4GeometricHaarMehlerProjection
open YMGap.Continuum.BF4CompactActionCPOrder
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection
open YMGap.Continuum.BF4GeometricSpinNetworkMehler
open YMGap.Continuum.BF4ExactSlabSelectedFaceCanonicalWord
open YMGap.Continuum.SU2QuaternionRatPolyDifferential
open YMGap.Continuum.BF4ExactCutoffOneSurfaceForestGaugeWordCarrierSemantics
open YMGap.Continuum.SU2QuaternionSpinTwoConditionalHaar (orientedCoordinateQuaternion)
open YMGap.Continuum.SU2QuaternionOrientedWordSelection (word)
open YMGap.Continuum.SU2HaarAlgebra (PE pe_haar pe_mulL pe_mulR pe_comm pe_assoc pe_trans pe_symm
  pe_refl pe_const)

local infix:50 " ≈ " => YMGap.Constructive.Q'.eqv

abbrev NB (N H : Nat) : Nat := N * N * N * (2 * H + 1) * 4

/-! ## Haar-context equivalence -/

def HC (n : Nat) (X Y : RatPoly) : Prop :=
  ∀ q, SupportedQuaternionBlocks n q → quaternionHaar n (polyMul q X) ≈ quaternionHaar n (polyMul q Y)

theorem HC.refl (n : Nat) (X : RatPoly) : HC n X X := fun _ _ => Q'.eqv_refl _

theorem HC.trans {n : Nat} {X Y Z : RatPoly} (h : HC n X Y) (h' : HC n Y Z) : HC n X Z :=
  fun q hq => Q'.eqv_trans _ _ _ (h q hq) (h' q hq)

theorem HC.of_pe {n : Nat} {X Y : RatPoly} (h : PE n X Y) : HC n X Y :=
  fun q _ => pe_haar n (pe_mulL n q h)

theorem HC.of_coeff {n : Nat} {X Y : RatPoly} (h : RatPolyCoeffEqv X Y) : HC n X Y :=
  fun q _ => YMGap.Continuum.QuaternionHaarSquareCertificate.haar_of_coeff
    (RatPolyCoeffEqv.mul (RatPolyCoeffEqv.refl q) h)

theorem HC.of_prefix {n : Nat} {X Y : RatPoly} (h : QuaternionPrefixPolynomialEqv n X Y)
    (hX : SupportedQuaternionBlocks n X) (hY : SupportedQuaternionBlocks n Y) : HC n X Y :=
  fun q hq => quaternionHaar_prefixPolynomialEqv n
    (QuaternionPrefixPolynomialEqv.mul (QuaternionPrefixPolynomialEqv.refl n q) h)
    (supported_polyMul hq hX) (supported_polyMul hq hY)

theorem HC.mul {n : Nat} {X X' Y Y' : RatPoly} (hX : HC n X X') (hY : HC n Y Y')
    (hYs : SupportedQuaternionBlocks n Y) (hX's : SupportedQuaternionBlocks n X') :
    HC n (polyMul X Y) (polyMul X' Y') := fun q hq => by
  have e1 : PE n (polyMul q (polyMul X Y)) (polyMul (polyMul q Y) X) :=
    pe_trans n (pe_mulL n q (pe_comm n X Y)) (pe_symm n (pe_assoc n q Y X))
  have e2 : PE n (polyMul (polyMul q Y) X') (polyMul (polyMul q X') Y) :=
    pe_trans n (pe_assoc n q Y X')
      (pe_trans n (pe_mulL n q (pe_comm n Y X')) (pe_symm n (pe_assoc n q X' Y)))
  exact Q'.eqv_trans _ _ _ (pe_haar n e1) (Q'.eqv_trans _ _ _ (hX _ (supported_polyMul hq hYs))
    (Q'.eqv_trans _ _ _ (pe_haar n e2) (Q'.eqv_trans _ _ _ (hY _ (supported_polyMul hq hX's))
      (pe_haar n (pe_assoc n q X' Y')))))

theorem HC.haar {n : Nat} {X Y : RatPoly} (h : HC n X Y) :
    quaternionHaar n X ≈ quaternionHaar n Y :=
  Q'.eqv_trans _ _ _ (pe_haar n (pe_symm n (pe_const n 1 (Q'.eqv_refl 1) X)))
    (Q'.eqv_trans _ _ _ (h polyOne (YMGap.Continuum.QuaternionHaarSquareCertificate.supported_one n))
      (pe_haar n (pe_const n 1 (Q'.eqv_refl 1) Y)))

/-! ## Support helpers -/

theorem sup_add {n : Nat} {p q : RatPoly} (hp : SupportedQuaternionBlocks n p)
    (hq : SupportedQuaternionBlocks n q) : SupportedQuaternionBlocks n (polyAdd p q) :=
  fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t)

theorem sup_smul {n : Nat} (c : Q') {p : RatPoly} (hp : SupportedQuaternionBlocks n p) :
    SupportedQuaternionBlocks n (polySmul c p) := fun t ht => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs

theorem sup_neg {n : Nat} {p : RatPoly} (hp : SupportedQuaternionBlocks n p) :
    SupportedQuaternionBlocks n (polyNeg p) := fun t ht => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs

theorem sup_var {n c : Nat} (hc : c < 4 * n) : SupportedQuaternionBlocks n (polyVar c) := by
  intro t ht
  rw [List.mem_singleton.mp ht]
  show (YMGap.Continuum.RingNormaliser.varMono c).length ≤ 4 * n
  unfold YMGap.Continuum.RingNormaliser.varMono
  rw [List.length_append, List.length_replicate, List.length_singleton]
  exact hc

structure QSup (n : Nat) (q : PolyQuaternion) : Prop where
  s : SupportedQuaternionBlocks n q.scalar
  i : SupportedQuaternionBlocks n q.iPart
  j : SupportedQuaternionBlocks n q.jPart
  k : SupportedQuaternionBlocks n q.kPart

private theorem four_mul_add_lt {b n j : Nat} (hb : b < n) (hj : j < 4) : 4 * b + j < 4 * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hb)

theorem QSup.coord {n b : Nat} (hb : b < n) : QSup n (PolyQuaternion.coordinateVariable b) :=
  ⟨sup_var (four_mul_add_lt (j := 0) hb (by decide)), sup_var (four_mul_add_lt hb (by decide)),
    sup_var (four_mul_add_lt hb (by decide)), sup_var (four_mul_add_lt hb (by decide))⟩

theorem QSup.conj {n : Nat} {q : PolyQuaternion} (h : QSup n q) : QSup n (PolyQuaternion.conj q) :=
  ⟨h.s, sup_neg h.i, sup_neg h.j, sup_neg h.k⟩

theorem QSup.mul {n : Nat} {q r : PolyQuaternion} (hq : QSup n q) (hr : QSup n r) :
    QSup n (PolyQuaternion.mul q r) :=
  ⟨sup_add (supported_polyMul hq.s hr.s) (sup_neg (sup_add (supported_polyMul hq.i hr.i)
      (sup_add (supported_polyMul hq.j hr.j) (supported_polyMul hq.k hr.k)))),
    sup_add (supported_polyMul hq.s hr.i) (sup_add (supported_polyMul hq.i hr.s)
      (sup_add (supported_polyMul hq.j hr.k) (sup_neg (supported_polyMul hq.k hr.j)))),
    sup_add (supported_polyMul hq.s hr.j) (sup_add (supported_polyMul hq.j hr.s)
      (sup_add (supported_polyMul hq.k hr.i) (sup_neg (supported_polyMul hq.i hr.k)))),
    sup_add (supported_polyMul hq.s hr.k) (sup_add (supported_polyMul hq.k hr.s)
      (sup_add (supported_polyMul hq.i hr.j) (sup_neg (supported_polyMul hq.j hr.i))))⟩

theorem QSup.oriented {n b : Nat} (hb : b < n) (r : Bool) :
    QSup n (orientedCoordinateQuaternion b r) := by
  cases r
  · exact QSup.coord hb
  · exact (QSup.coord hb).conj

theorem QSup.word {n a b c d : Nat} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (r0 r1 r2 r3 : Bool) : QSup n (word a b c d r0 r1 r2 r3) :=
  (((QSup.oriented ha r0).mul (QSup.oriented hb r1)).mul (QSup.oriented hc r2)).mul
    (QSup.oriented hd r3)

theorem sup_character {n : Nat} {p : RatPoly} (hp : SupportedQuaternionBlocks n p) :
    ∀ s, SupportedQuaternionBlocks n (characterPolynomial p s)
  | 0 => YMGap.Continuum.QuaternionHaarSquareCertificate.supported_one n
  | 1 => sup_smul 2 hp
  | s + 2 => sup_add (supported_polyMul (sup_smul 2 hp) (sup_character hp (s + 1)))
      (sup_smul (-1) (sup_character hp s))

/-! ## Character sums -/

/-- `Σ_i c_i χ_{s+i}(x)`. -/
def charSum : Nat → List Q' → RatPoly → RatPoly
  | _, [], _ => []
  | s, c :: cs, x => polyAdd (polySmul c (characterPolynomial x s)) (charSum (s + 1) cs x)

theorem charSum_sup {n : Nat} {x : RatPoly} (hx : SupportedQuaternionBlocks n x) :
    ∀ (s : Nat) (cs : List Q'), SupportedQuaternionBlocks n (charSum s cs x)
  | _, [] => fun _ h => nomatch h
  | s, c :: cs => sup_add (sup_smul c (sup_character hx s)) (charSum_sup hx (s + 1) cs)

theorem charSum_prefix {n : Nat} {x y : RatPoly} (h : QuaternionPrefixPolynomialEqv n x y) :
    ∀ (s : Nat) (cs : List Q'), QuaternionPrefixPolynomialEqv n (charSum s cs x) (charSum s cs y)
  | _, [] => .nil
  | s, c :: cs => QuaternionPrefixPolynomialEqv.append
      (QuaternionPrefixPolynomialEqv.smul c (QuaternionPrefixPolynomialEqv.character h s))
      (charSum_prefix h (s + 1) cs)

theorem charSum_coeff {x y : RatPoly} (h : RatPolyCoeffEqv x y) :
    ∀ (s : Nat) (cs : List Q'), RatPolyCoeffEqv (charSum s cs x) (charSum s cs y)
  | _, [] => RatPolyCoeffEqv.refl _
  | s, c :: cs => RatPolyCoeffEqv.add
      (RatPolyCoeffEqv.smul c (characterPolynomial_coeffEqv h s)) (charSum_coeff h (s + 1) cs)

/-! ## `Θ` on quaternion polynomials -/

theorem Theta_neg (R H : Nat) (p : RatPoly) : Theta R H (polyNeg p) = polyNeg (Theta R H p) := by
  unfold Theta
  rw [reindexQuaternionPolynomial_neg, signSelectedPolynomial_neg]

theorem Theta_smul_prefix (R H : Nat) (c : Q') (p : RatPoly) :
    QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4) (Theta R H (polySmul c p))
      (polySmul c (Theta R H p)) := by
  unfold Theta
  rw [reindexQuaternionPolynomial_smul]
  exact signSelectedPolynomial_smul_prefix _ timeSel c _

theorem Theta_character_prefix (R H : Nat) (x : RatPoly) (s : Nat) :
    QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4) (Theta R H (characterPolynomial x s))
      (characterPolynomial (Theta R H x) s) :=
  QuaternionPrefixPolynomialEqv.trans
    (QuaternionPrefixPolynomialEqv.signSelected timeSel
      (reindexQuaternionPolynomial_character_prefix (timeReflBlocks R H) x s))
    (signSelectedPolynomial_character_prefix _ timeSel _ s)

theorem Theta_charSum (R H : Nat) (x : RatPoly) :
    ∀ (s : Nat) (cs : List Q'), QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4)
      (Theta R H (charSum s cs x)) (charSum s cs (Theta R H x))
  | _, [] => .nil
  | s, c :: cs => by
    show QuaternionPrefixPolynomialEqv _ (Theta R H (polyAdd _ _)) _
    rw [Theta_add]
    exact QuaternionPrefixPolynomialEqv.append
      (QuaternionPrefixPolynomialEqv.trans (Theta_smul_prefix R H c _)
        (QuaternionPrefixPolynomialEqv.smul c (Theta_character_prefix R H x s)))
      (Theta_charSum R H x (s + 1) cs)

def ThQ (R H : Nat) (q : PolyQuaternion) : PolyQuaternion :=
  ⟨Theta R H q.scalar, Theta R H q.iPart, Theta R H q.jPart, Theta R H q.kPart⟩

theorem ThQ_mul (R H : Nat) (q r : PolyQuaternion) :
    QuaternionPrefixPolyQuaternionEqv (R * (2 * H + 1) * 4) (ThQ R H (PolyQuaternion.mul q r))
      (PolyQuaternion.mul (ThQ R H q) (ThQ R H r)) := by
  have m := fun a b => Theta_mul_prefix R H a b
  constructor
  · show QuaternionPrefixPolynomialEqv _ (Theta R H (polyAdd (polyMul q.scalar r.scalar)
      (polyNeg (polyAdd (polyMul q.iPart r.iPart) (polyAdd (polyMul q.jPart r.jPart)
        (polyMul q.kPart r.kPart)))))) _
    rw [Theta_add, Theta_neg, Theta_add, Theta_add]
    exact (m _ _).append (((m _ _).append ((m _ _).append (m _ _))).neg)
  · show QuaternionPrefixPolynomialEqv _ (Theta R H (polyAdd (polyMul q.scalar r.iPart)
      (polyAdd (polyMul q.iPart r.scalar) (polyAdd (polyMul q.jPart r.kPart)
        (polyNeg (polyMul q.kPart r.jPart)))))) _
    rw [Theta_add, Theta_add, Theta_add, Theta_neg]
    exact (m _ _).append ((m _ _).append ((m _ _).append (m _ _).neg))
  · show QuaternionPrefixPolynomialEqv _ (Theta R H (polyAdd (polyMul q.scalar r.jPart)
      (polyAdd (polyMul q.jPart r.scalar) (polyAdd (polyMul q.kPart r.iPart)
        (polyNeg (polyMul q.iPart r.kPart)))))) _
    rw [Theta_add, Theta_add, Theta_add, Theta_neg]
    exact (m _ _).append ((m _ _).append ((m _ _).append (m _ _).neg))
  · show QuaternionPrefixPolynomialEqv _ (Theta R H (polyAdd (polyMul q.scalar r.kPart)
      (polyAdd (polyMul q.kPart r.scalar) (polyAdd (polyMul q.iPart r.jPart)
        (polyNeg (polyMul q.jPart r.iPart)))))) _
    rw [Theta_add, Theta_add, Theta_add, Theta_neg]
    exact (m _ _).append ((m _ _).append ((m _ _).append (m _ _).neg))

theorem ThQ_conj (R H : Nat) (q : PolyQuaternion) :
    ThQ R H (PolyQuaternion.conj q) = PolyQuaternion.conj (ThQ R H q) := by
  show (⟨Theta R H q.scalar, Theta R H (polyNeg q.iPart), Theta R H (polyNeg q.jPart),
    Theta R H (polyNeg q.kPart)⟩ : PolyQuaternion) = _
  rw [Theta_neg, Theta_neg, Theta_neg]
  rfl

theorem negneg_prefix (n : Nat) : ∀ p : RatPoly,
    QuaternionPrefixPolynomialEqv n (polyNeg (polyNeg p)) p
  | [] => .nil
  | t :: p => .cons ⟨Q'.neg_neg_eqv t.2, fun _ _ => rfl⟩ (negneg_prefix n p)

theorem conjconj_prefix (n : Nat) (q : PolyQuaternion) :
    QuaternionPrefixPolyQuaternionEqv n (PolyQuaternion.conj (PolyQuaternion.conj q)) q :=
  ⟨QuaternionPrefixPolynomialEqv.refl n _, negneg_prefix n _, negneg_prefix n _, negneg_prefix n _⟩

/-- Temporal blocks have kind `3`. -/
def tempB (b : Nat) : Bool := decide (b % 4 = 3)

theorem timeSel_shift (R H b j : Nat) (hj : j < 4) :
    timeSel (4 * (timeReflBlocks R H).map b + j) = decide (b % 4 = 3 ∧ j ≠ 0) := by
  unfold timeSel
  rw [show (4 * (timeReflBlocks R H).map b + j) / 4 = (timeReflBlocks R H).map b by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hj, Nat.zero_add],
    show (4 * (timeReflBlocks R H).map b + j) % 4 = j by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]]
  show decide (reflBlock (2 * H) b % 4 = 3 ∧ j ≠ 0) = _
  rw [reflBlock_mod4]

theorem Theta_var (R H b j : Nat) (hb : b < R * (2 * H + 1) * 4) (hj : j < 4) :
    QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4) (Theta R H (polyVar (4 * b + j)))
      (if decide (b % 4 = 3 ∧ j ≠ 0) then polyNeg (polyVar (4 * (timeReflBlocks R H).map b + j))
        else polyVar (4 * (timeReflBlocks R H).map b + j)) := by
  have h := QuaternionPrefixPolynomialEqv.signSelected timeSel
    (YMGap.Continuum.BF4ExactSlabSpatialLinkReflection.reindex_coordinate_prefix
      (timeReflBlocks R H) b hb j hj)
  have hlt : 4 * (timeReflBlocks R H).map b + j < 4 * (R * (2 * H + 1) * 4) := by
    have := (timeReflBlocks R H).map_lt b hb
    exact four_mul_add_lt this hj
  rw [YMGap.Continuum.SU2QuaternionCoordinateConjugation.signSelectedPolynomial_var _ _ _ hlt,
    timeSel_shift R H b j hj] at h
  exact h

theorem ThQ_coord (R H b : Nat) (hb : b < R * (2 * H + 1) * 4) :
    QuaternionPrefixPolyQuaternionEqv (R * (2 * H + 1) * 4)
      (ThQ R H (PolyQuaternion.coordinateVariable b))
      (orientedCoordinateQuaternion ((timeReflBlocks R H).map b) (tempB b)) := by
  have h0 := Theta_var R H b 0 hb (by decide)
  have h1 := Theta_var R H b 1 hb (by decide)
  have h2 := Theta_var R H b 2 hb (by decide)
  have h3 := Theta_var R H b 3 hb (by decide)
  by_cases ht : b % 4 = 3
  · have e : tempB b = true := decide_eq_true ht
    rw [e]
    rw [if_neg (by simp)] at h0
    rw [if_pos (by simp [ht])] at h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · have e : tempB b = false := decide_eq_false ht
    rw [e]
    rw [if_neg (by simp)] at h0
    rw [if_neg (by simp [ht])] at h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩

theorem ThQ_oriented (R H b : Nat) (hb : b < R * (2 * H + 1) * 4) (r : Bool) :
    QuaternionPrefixPolyQuaternionEqv (R * (2 * H + 1) * 4)
      (ThQ R H (orientedCoordinateQuaternion b r))
      (orientedCoordinateQuaternion ((timeReflBlocks R H).map b) (xor r (tempB b))) := by
  cases r
  · rw [Bool.false_xor]
    exact ThQ_coord R H b hb
  · rw [Bool.true_xor]
    show QuaternionPrefixPolyQuaternionEqv _
      (ThQ R H (PolyQuaternion.conj (PolyQuaternion.coordinateVariable b))) _
    rw [ThQ_conj]
    refine QuaternionPrefixPolyQuaternionEqv.trans
      (QuaternionPrefixPolyQuaternionEqv.conj (ThQ_coord R H b hb)) ?_
    cases tempB b
    · exact QuaternionPrefixPolyQuaternionEqv.refl _ _
    · exact conjconj_prefix _ _

theorem ThQ_word (R H a b c d : Nat) (ha : a < R * (2 * H + 1) * 4) (hb : b < R * (2 * H + 1) * 4)
    (hc : c < R * (2 * H + 1) * 4) (hd : d < R * (2 * H + 1) * 4) (r0 r1 r2 r3 : Bool) :
    QuaternionPrefixPolyQuaternionEqv (R * (2 * H + 1) * 4) (ThQ R H (word a b c d r0 r1 r2 r3))
      (word ((timeReflBlocks R H).map a) ((timeReflBlocks R H).map b)
        ((timeReflBlocks R H).map c) ((timeReflBlocks R H).map d)
        (xor r0 (tempB a)) (xor r1 (tempB b)) (xor r2 (tempB c)) (xor r3 (tempB d))) := by
  unfold word
  refine QuaternionPrefixPolyQuaternionEqv.trans (ThQ_mul R H _ _) ?_
  refine QuaternionPrefixPolyQuaternionEqv.mul ?_ (ThQ_oriented R H d hd r3)
  refine QuaternionPrefixPolyQuaternionEqv.trans (ThQ_mul R H _ _) ?_
  refine QuaternionPrefixPolyQuaternionEqv.mul ?_ (ThQ_oriented R H c hc r2)
  refine QuaternionPrefixPolyQuaternionEqv.trans (ThQ_mul R H _ _) ?_
  exact QuaternionPrefixPolyQuaternionEqv.mul (ThQ_oriented R H a ha r0) (ThQ_oriented R H b hb r1)

/-! ## The reflected temporal plaquette -/

open YMGap.Continuum.SU2TorusRPWord (conj_mul conj_conj scalar_comm qrefl qmul qassoc qtrans qsymm)

/-- `Re(A·B̄·C̄·D) ≅ Re(C·B·Ā·D̄)`. -/
theorem reflWord (a b c d : Nat) :
    RatPolyCoeffEqv (word a b c d false true true false).scalar
      (word c b a d false false true true).scalar := by
  let A := PolyQuaternion.coordinateVariable a
  let Bq := PolyQuaternion.coordinateVariable b
  let C := PolyQuaternion.coordinateVariable c
  let D := PolyQuaternion.coordinateVariable d
  let X := PolyQuaternion.mul (PolyQuaternion.mul A (PolyQuaternion.conj Bq)) (PolyQuaternion.conj C)
  show RatPolyCoeffEqv (PolyQuaternion.mul X D).scalar
    (PolyQuaternion.mul (PolyQuaternion.mul (PolyQuaternion.mul C Bq) (PolyQuaternion.conj A))
      (PolyQuaternion.conj D)).scalar
  have hX : PolyQuaternionCoeffEqv (PolyQuaternion.conj X)
      (PolyQuaternion.mul C (PolyQuaternion.mul Bq (PolyQuaternion.conj A))) :=
    qtrans (conj_mul _ _) (qmul (conj_conj C) (qtrans (conj_mul A (PolyQuaternion.conj Bq))
      (qmul (conj_conj Bq) (qrefl _))))
  have h1 : PolyQuaternionCoeffEqv (PolyQuaternion.conj (PolyQuaternion.mul X D))
      (PolyQuaternion.mul (PolyQuaternion.conj D)
        (PolyQuaternion.mul C (PolyQuaternion.mul Bq (PolyQuaternion.conj A)))) :=
    qtrans (conj_mul X D) (qmul (qrefl _) hX)
  refine RatPolyCoeffEqv.trans h1.scalar ?_
  refine RatPolyCoeffEqv.trans (scalar_comm _ _) ?_
  exact (qmul (qsymm (qassoc C Bq (PolyQuaternion.conj A))) (qrefl (PolyQuaternion.conj D))).scalar

/-! ## Slab plaquette weights -/

def bi (N H : Nat) (l : SLink) : Nat := slinkIdx N (2 * H) l

def plaqWordS (N H : Nat) : SPlaq → PolyQuaternion
  | .sp q t => word (bi N H (.sp ⟨q.v, q.p.fst⟩ t)) (bi N H (.sp ⟨q.v.bump q.p.fst, q.p.snd⟩ t))
      (bi N H (.sp ⟨q.v.bump q.p.snd, q.p.fst⟩ t)) (bi N H (.sp ⟨q.v, q.p.snd⟩ t))
      false false true true
  | .tm v d t => word (bi N H (.sp ⟨v, d⟩ t)) (bi N H (.tm (v.bump d) t))
      (bi N H (.sp ⟨v, d⟩ (t + 1))) (bi N H (.tm v t)) false false true true

/-- `w_p = Σ_i c_i χ_i(Re U_p)`. -/
def plaqWeightS (N H : Nat) (cs : List Q') (p : SPlaq) : RatPoly :=
  charSum 0 cs (plaqWordS N H p).scalar

theorem enc_mod4 (T r t k : Nat) (hk : k < 4) : enc T r t k % 4 = k := by
  unfold enc
  rw [Nat.mul_comm _ 4, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

theorem tempB_sp (N H : Nat) (l : Link) (t : Nat) : tempB (bi N H (.sp l t)) = false := by
  unfold tempB bi slinkIdx
  rw [enc_mod4 _ _ _ _ (Nat.lt_succ_of_lt (Ax.toK_lt l.d))]
  obtain ⟨v, d⟩ := l
  cases d <;> rfl

theorem tempB_tm (N H : Nat) (v : V3) (t : Nat) : tempB (bi N H (.tm v t)) = true := by
  unfold tempB bi slinkIdx
  rw [enc_mod4 _ _ _ _ (by decide)]
  rfl

theorem m0 {α : Type} {a b c d : α} : a ∈ [a, b, c, d] := .head _
theorem m1 {α : Type} {a b c d : α} : b ∈ [a, b, c, d] := .tail _ (.head _)
theorem m2 {α : Type} {a b c d : α} : c ∈ [a, b, c, d] := .tail _ (.tail _ (.head _))
theorem m3 {α : Type} {a b c d : α} : d ∈ [a, b, c, d] := .tail _ (.tail _ (.tail _ (.head _)))

section Slab

variable {N : Nat} {S : Slab} (hN : S.B.hi.x < N ∧ S.B.hi.y < N ∧ S.B.hi.z < N)
include hN

theorem bi_lt {l : SLink} (hl : SLIn S l) : bi N S.H l < NB N S.H := slinkIdx_lt hN hl

omit hN in
theorem bi_refl {l : SLink} (hl : SLIn S l) :
    (timeReflBlocks (N * N * N) S.H).map (bi N S.H l) = bi N S.H (refl S l) :=
  timeReflBlocks_slink (N * N * N) N S hl

theorem plaqWordS_sup {p : SPlaq} (hp : SPIn S p) : QSup (NB N S.H) (plaqWordS N S.H p) := by
  have hin := plaqLinksS_in hp
  cases p with
  | sp q t =>
    exact QSup.word (bi_lt hN (hin _ m0))
      (bi_lt hN (hin _ m1))
      (bi_lt hN (hin _ m2))
      (bi_lt hN (hin _ m3)) _ _ _ _
  | tm v d t =>
    exact QSup.word (bi_lt hN (hin _ m0))
      (bi_lt hN (hin _ m1))
      (bi_lt hN (hin _ m2))
      (bi_lt hN (hin _ m3)) _ _ _ _

theorem plaqWeightS_sup (cs : List Q') {p : SPlaq} (hp : SPIn S p) :
    SupportedQuaternionBlocks (NB N S.H) (plaqWeightS N S.H cs p) :=
  charSum_sup (plaqWordS_sup hN hp).s 0 cs

/-- **Per-plaquette reflection covariance:** `Θ w_p ~ w_{θp}`. -/
theorem plaq_reflect (cs : List Q') {p : SPlaq} (hp : SPIn S p) :
    HC (NB N S.H) (Theta (N * N * N) S.H (plaqWeightS N S.H cs p))
      (plaqWeightS N S.H cs (reflP S p)) := by
  have hin := plaqLinksS_in hp
  have hT := Theta_charSum (N * N * N) S.H (plaqWordS N S.H p).scalar 0 cs
  cases p with
  | sp q t =>
    have l1 : SLIn S (.sp ⟨q.v, q.p.fst⟩ t) := hin _ m0
    have l2 : SLIn S (.sp ⟨q.v.bump q.p.fst, q.p.snd⟩ t) := hin _ m1
    have l3 : SLIn S (.sp ⟨q.v.bump q.p.snd, q.p.fst⟩ t) := hin _ m2
    have l4 : SLIn S (.sp ⟨q.v, q.p.snd⟩ t) := hin _ m3
    have hw := (ThQ_word (N * N * N) S.H _ _ _ _ (bi_lt hN l1) (bi_lt hN l2) (bi_lt hN l3)
      (bi_lt hN l4) false false true true).scalar
    rw [bi_refl l1, bi_refl l2, bi_refl l3, bi_refl l4, tempB_sp, tempB_sp, tempB_sp,
      tempB_sp] at hw
    have hpre := QuaternionPrefixPolynomialEqv.trans hT (charSum_prefix hw 0 cs)
    refine HC.of_prefix hpre (Theta_supported _ _ _) ?_
    exact plaqWeightS_sup hN cs (reflP_in hp)
  | tm v d t =>
    have ht : t < 2 * S.H := hp.2
    have l1 : SLIn S (.sp ⟨v, d⟩ t) := hin _ m0
    have l2 : SLIn S (.tm (v.bump d) t) := hin _ m1
    have l3 : SLIn S (.sp ⟨v, d⟩ (t + 1)) := hin _ m2
    have l4 : SLIn S (.tm v t) := hin _ m3
    have hw := (ThQ_word (N * N * N) S.H _ _ _ _ (bi_lt hN l1) (bi_lt hN l2) (bi_lt hN l3)
      (bi_lt hN l4) false false true true).scalar
    rw [bi_refl l1, bi_refl l2, bi_refl l3, bi_refl l4, tempB_sp, tempB_tm, tempB_sp,
      tempB_tm] at hw
    have hpre := QuaternionPrefixPolynomialEqv.trans hT (charSum_prefix hw 0 cs)
    have hsup : SupportedQuaternionBlocks (NB N S.H) (charSum 0 cs
        (word (bi N S.H (refl S (.sp ⟨v, d⟩ t))) (bi N S.H (refl S (.tm (v.bump d) t)))
          (bi N S.H (refl S (.sp ⟨v, d⟩ (t + 1)))) (bi N S.H (refl S (.tm v t)))
          (xor false false) (xor false true) (xor true false) (xor true true)).scalar) :=
      charSum_sup (QSup.word (bi_lt hN (refl_in l1)) (bi_lt hN (refl_in l2))
        (bi_lt hN (refl_in l3)) (bi_lt hN (refl_in l4)) _ _ _ _).s 0 cs
    refine HC.trans (HC.of_prefix hpre (Theta_supported _ _ _) hsup) (HC.of_coeff ?_)
    refine RatPolyCoeffEqv.trans (charSum_coeff (reflWord _ _ _ _) 0 cs) ?_
    show RatPolyCoeffEqv _ (charSum 0 cs (word (bi N S.H (.sp ⟨v, d⟩ (2 * S.H - t - 1)))
      (bi N S.H (.tm (v.bump d) (2 * S.H - t - 1))) (bi N S.H (.sp ⟨v, d⟩ (2 * S.H - t - 1 + 1)))
      (bi N S.H (.tm v (2 * S.H - t - 1))) false false true true).scalar)
    rw [show 2 * S.H - t - 1 + 1 = 2 * S.H - t from Nat.sub_one_add_one (Nat.pos_iff_ne_zero.mp (Nat.sub_pos_of_lt ht))]
    show RatPolyCoeffEqv (charSum 0 cs (word (bi N S.H (.sp ⟨v, d⟩ (2 * S.H - (t + 1))))
      (bi N S.H (.tm (v.bump d) (2 * S.H - t - 1))) (bi N S.H (.sp ⟨v, d⟩ (2 * S.H - t)))
      (bi N S.H (.tm v (2 * S.H - t - 1))) false false true true).scalar) _
    rw [show 2 * S.H - (t + 1) = 2 * S.H - t - 1 from (Nat.sub_sub _ _ _).symm]
    exact RatPolyCoeffEqv.refl _

end Slab

/-! ## Products over plaquette lists -/

theorem Theta_polyOne (R H : Nat) :
    QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4) (Theta R H polyOne) polyOne := by
  have hnil : ∀ (sel : Nat → Bool) (L : List Nat),
      xl (L.map fun c => sel c && decide (exponentAt ([] : List Nat) c % 2 = 1)) = false := by
    intro sel L
    induction L with
    | nil => rfl
    | cons c L ih =>
      show xor (sel c && decide (exponentAt ([] : List Nat) c % 2 = 1)) _ = false
      rw [ih]; cases sel c <;> rfl
  rw [Theta_eq_gen, thetaGen_eq_map]
  refine .cons ⟨?_, ?_⟩ .nil
  · show (if selectedExponentParity (4 * (R * (2 * H + 1) * 4)) timeSel
        (reindexQuaternionExponents (timeReflBlocks R H) []) then -(1 : Q') else 1) ≈ 1
    rw [parity_reindex _ _ (timeSel_compat R H), parity_eq, hnil]
    exact Q'.eqv_refl 1
  · intro c hc
    show exponentAt (reindexQuaternionExponents (timeReflBlocks R H) []) c = exponentAt [] c
    rw [exponentAt_reindexQuaternionExponents _ _ hc]
    rfl

theorem Theta_slabWeight (R H : Nat) (w : SPlaq → RatPoly) : ∀ P : List SPlaq,
    QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4) (Theta R H (slabWeight w P))
      (slabWeight (fun p => Theta R H (w p)) P)
  | [] => Theta_polyOne R H
  | p :: P => QuaternionPrefixPolynomialEqv.trans (Theta_mul_prefix R H (w p) _)
      (QuaternionPrefixPolynomialEqv.mul (QuaternionPrefixPolynomialEqv.refl _ _)
        (Theta_slabWeight R H w P))

theorem slabWeight_sup {n : Nat} (w : SPlaq → RatPoly) : ∀ P : List SPlaq,
    (∀ p ∈ P, SupportedQuaternionBlocks n (w p)) → SupportedQuaternionBlocks n (slabWeight w P)
  | [], _ => YMGap.Continuum.QuaternionHaarSquareCertificate.supported_one n
  | p :: P, h => supported_polyMul (h p List.mem_cons_self)
      (slabWeight_sup w P fun q hq => h q (List.mem_cons_of_mem p hq))

theorem slabWeight_HC {n : Nat} (f g : SPlaq → RatPoly) : ∀ P : List SPlaq,
    (∀ p ∈ P, HC n (f p) (g p)) → (∀ p ∈ P, SupportedQuaternionBlocks n (f p)) →
    (∀ p ∈ P, SupportedQuaternionBlocks n (g p)) → HC n (slabWeight f P) (slabWeight g P)
  | [], _, _, _ => HC.refl n _
  | p :: P, h, hf, hg => HC.mul (h p List.mem_cons_self)
      (slabWeight_HC f g P (fun q hq => h q (List.mem_cons_of_mem p hq))
        (fun q hq => hf q (List.mem_cons_of_mem p hq)) (fun q hq => hg q (List.mem_cons_of_mem p hq)))
      (slabWeight_sup f P fun q hq => hf q (List.mem_cons_of_mem p hq)) (hg p List.mem_cons_self)

theorem slabWeight_map (w : SPlaq → RatPoly) (φ : SPlaq → SPlaq) : ∀ P : List SPlaq,
    slabWeight w (P.map φ) = slabWeight (fun p => w (φ p)) P
  | [] => rfl
  | p :: P => by
    show polyMul (w (φ p)) (slabWeight w (P.map φ)) = _
    rw [slabWeight_map w φ P]; rfl

theorem slabWeight_perm_pe (n : Nat) (w : SPlaq → RatPoly) {L M : List SPlaq}
    (h : List.Perm L M) : PE n (slabWeight w L) (slabWeight w M) := by
  induction h with
  | nil => exact pe_refl n _
  | cons q _ ih => exact pe_mulL n (w q) ih
  | swap a b L =>
    show PE n (polyMul (w b) (polyMul (w a) (slabWeight w L)))
      (polyMul (w a) (polyMul (w b) (slabWeight w L)))
    refine pe_trans n (pe_symm n (pe_assoc n _ _ _)) ?_
    exact pe_trans n (pe_mulR n _ (pe_comm n _ _)) (pe_assoc n _ _ _)
  | trans _ _ ih1 ih2 => exact pe_trans n ih1 ih2

/-- A reflection-closed duplicate-free list of slab plaquettes is permuted by `θ`. -/
theorem reflP_map_perm {S : Slab} {P : List SPlaq} (hnd : P.Nodup) (hin : ∀ p ∈ P, SPIn S p)
    (hcl : ∀ p ∈ P, reflP S p ∈ P) : (P.map (reflP S)).Perm P := by
  apply YMGap.Continuum.Z4CanonicalPolymerUniverse.perm_of_nodup_mem_iff
  · apply YMGap.Continuum.CayleyPruferInjection.nodup_map_of_injOn _ _ hnd
    intro a ha b hb hab
    rw [← reflP_reflP (hin a ha), ← reflP_reflP (hin b hb), hab]
  · exact hnd
  · intro x
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact hcl p hp
    · intro h
      exact List.mem_map.mpr ⟨reflP S x, hcl x h, reflP_reflP (hin x h)⟩

/-- The slab Wilson weight. -/
def slabWilsonWeight (N H : Nat) (cs : List Q') (P : List SPlaq) : RatPoly :=
  slabWeight (plaqWeightS N H cs) P

theorem slabWilsonWeight_sup {N : Nat} {S : Slab}
    (hN : S.B.hi.x < N ∧ S.B.hi.y < N ∧ S.B.hi.z < N) (cs : List Q') {P : List SPlaq}
    (hin : ∀ p ∈ P, SPIn S p) :
    SupportedQuaternionBlocks (NB N S.H) (slabWilsonWeight N S.H cs P) :=
  slabWeight_sup _ P fun p hp => plaqWeightS_sup hN cs (hin p hp)

/-- **Reflection invariance of the slab Wilson weight.** -/
theorem slabWilsonWeight_theta_invariant {N : Nat} {S : Slab}
    (hN : S.B.hi.x < N ∧ S.B.hi.y < N ∧ S.B.hi.z < N) (cs : List Q') {P : List SPlaq}
    (hin : ∀ p ∈ P, SPIn S p) (hperm : (P.map (reflP S)).Perm P) :
    HC (NB N S.H) (Theta (N * N * N) S.H (slabWilsonWeight N S.H cs P))
      (slabWilsonWeight N S.H cs P) := by
  unfold slabWilsonWeight
  refine HC.trans (HC.of_prefix (Theta_slabWeight _ _ _ P) (Theta_supported _ _ _)
    (slabWeight_sup _ P fun p _ => Theta_supported _ _ _)) ?_
  refine HC.trans (slabWeight_HC _ (fun p => plaqWeightS N S.H cs (reflP S p)) P
    (fun p hp => plaq_reflect hN cs (hin p hp)) (fun p _ => Theta_supported _ _ _)
    (fun p hp => plaqWeightS_sup hN cs (reflP_in (hin p hp)))) ?_
  rw [← slabWeight_map]
  exact HC.of_pe (slabWeight_perm_pe _ _ hperm)

/-- **Window symmetry for any HC-reflection-invariant supported weight.** -/
theorem windowForm_symm_hc (R H : Nat) {W F G : RatPoly}
    (hW : HC (R * (2 * H + 1) * 4) (Theta R H W) W)
    (hWs : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) W)
    (hF : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) F)
    (hG : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) G) :
    windowForm R H W F G ≈ windowForm R H W G F := by
  unfold windowForm
  have hs1 : SupportedQuaternionBlocks (R * (2 * H + 1) * 4)
      (polyMul (polyMul (Theta R H F) G) W) :=
    supported_polyMul (supported_polyMul (Theta_supported R H F) hG) hWs
  have hFG : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) (polyMul F (Theta R H G)) :=
    supported_polyMul hF (Theta_supported R H G)
  refine Q'.eqv_trans _ _ _ (Q'.eqv_symm (haar_Theta R H _ hs1)) ?_
  have hpre : QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4)
      (Theta R H (polyMul (polyMul (Theta R H F) G) W))
      (polyMul (polyMul F (Theta R H G)) (Theta R H W)) := by
    refine QuaternionPrefixPolynomialEqv.trans (Theta_mul_prefix R H _ W) ?_
    refine QuaternionPrefixPolynomialEqv.mul ?_ (QuaternionPrefixPolynomialEqv.refl _ _)
    refine QuaternionPrefixPolynomialEqv.trans (Theta_mul_prefix R H _ G) ?_
    exact QuaternionPrefixPolynomialEqv.mul (Theta_involutive R H F)
      (QuaternionPrefixPolynomialEqv.refl _ _)
  refine Q'.eqv_trans _ _ _ (quaternionHaar_prefixPolynomialEqv _ hpre (Theta_supported R H _)
    (supported_polyMul hFG (Theta_supported R H W))) ?_
  refine Q'.eqv_trans _ _ _ (hW _ hFG) ?_
  exact pe_haar _ (pe_mulR _ W (pe_comm _ F (Theta R H G)))

/-- **`WindowSymmetry_OPEN` discharged for the slab Wilson weight.** -/
theorem windowSymmetry_wilson {N : Nat} {S : Slab}
    (hN : S.B.hi.x < N ∧ S.B.hi.y < N ∧ S.B.hi.z < N) (cs : List Q') {P : List SPlaq}
    (hin : ∀ p ∈ P, SPIn S p) (hperm : (P.map (reflP S)).Perm P) :
    WindowSymmetry_OPEN (N * N * N) S.H (slabWilsonWeight N S.H cs P)
      (SupportedQuaternionBlocks (NB N S.H)) :=
  fun _ _ hF hG => windowForm_symm_hc (N * N * N) S.H
    (slabWilsonWeight_theta_invariant hN cs hin hperm) (slabWilsonWeight_sup hN cs hin) hF hG

end YMGap.RG.SlabForm

#check @YMGap.RG.SlabForm.HC.mul
#check @YMGap.RG.SlabForm.HC.haar
#check @YMGap.RG.SlabForm.ThQ_mul
#check @YMGap.RG.SlabForm.ThQ_coord
#check @YMGap.RG.SlabForm.ThQ_word
#check @YMGap.RG.SlabForm.reflWord
#check @YMGap.RG.SlabForm.plaq_reflect
#check @YMGap.RG.SlabForm.Theta_slabWeight
#check @YMGap.RG.SlabForm.reflP_map_perm
#check @YMGap.RG.SlabForm.slabWilsonWeight_theta_invariant
#check @YMGap.RG.SlabForm.windowForm_symm_hc
#check @YMGap.RG.SlabForm.windowSymmetry_wilson
#print axioms YMGap.RG.SlabForm.HC.mul
#print axioms YMGap.RG.SlabForm.HC.haar
#print axioms YMGap.RG.SlabForm.ThQ_mul
#print axioms YMGap.RG.SlabForm.ThQ_coord
#print axioms YMGap.RG.SlabForm.ThQ_word
#print axioms YMGap.RG.SlabForm.reflWord
#print axioms YMGap.RG.SlabForm.plaq_reflect
#print axioms YMGap.RG.SlabForm.Theta_slabWeight
#print axioms YMGap.RG.SlabForm.reflP_map_perm
#print axioms YMGap.RG.SlabForm.slabWilsonWeight_theta_invariant
#print axioms YMGap.RG.SlabForm.windowForm_symm_hc
#print axioms YMGap.RG.SlabForm.windowSymmetry_wilson
