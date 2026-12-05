/-
**toBox (part 2) — the repo corrected slab embedded into the box slab carrier.**

For the repo's boundary-complete slab of (even) extent `X = 2H` the spatial link
coordinates range over `0..X+1`, so it sits inside the cube box `[0,X+1]³` with `N = X+2`
sites per side and time horizon `2H`.  `conv` sends a repo `Z4Link` to a box-slab link;
`pi = slinkIdx ∘ conv` is injective on the repo link list, giving a Haar block embedding
`emb : (bcsl X).length ↪ NB (X+2) H`, which intertwines the repo time reflection
(`correctedSlabQuaternionBlockInvolution`, `correctedSlabTimeVectorCoordinate`) with
the box `Theta` (`theta_emb`).  `toBox` transports window observables; `haar_toBox`,
`toBox_mirror` (Θ ∘ toBox ~ toBox ∘ mirror).

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxEmbedTheta
import YMGap.RG.BoxSlabWilsonWeight
import YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindowReflection

namespace YMGap.RG.ToBox

open YMGap.Constructive
open YMGap.RG.Box3
open YMGap.RG.Slab
open YMGap.RG.SlabForm
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionHaarBlockEmbedding
open YMGap.Continuum.BF4GeometricHaarMehlerProjection (quaternionHaar)
open YMGap.Continuum.ClusterCount4DProgress (Dir4 Z4Link Z4Plane addE dirsOf edgesOf)
open YMGap.Continuum.Z4HalfTimeReflectionGeometry
open YMGap.Continuum.Z4HalfTimeReflectionFaceReindex (listIndexOf getD_listIndexOf_of_mem)
open YMGap.Continuum.BF4ExactSlabVacuumReflection
open YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindow
  (WindowExpression placedPolynomial placed_supported mirror Within)
open YMGap.Continuum.Z4HalfTimeReflectionAdjacentEvenCrossPlaneGeometry (adjacentEvenExtent)

local infix:50 " ≈ " => YMGap.Constructive.Q'.eqv

/-! ### Geometry: `conv`, membership, injectivity, reflection -/

/-- The cube box `[0,X+1]³` containing all spatial link bases of the repo slab. -/
def cubeBox (X : Nat) : Box := ⟨⟨0, 0, 0⟩, ⟨X + 1, X + 1, X + 1⟩⟩

def cubeSlab (X H : Nat) : Slab := ⟨cubeBox X, H⟩

/-- Repo `Z4Link` (x0,x1,x2 spatial, x3 time) ↦ box-slab link. -/
def conv : Z4Link → SLink
  | ((a, b, c, d), .x0) => .sp ⟨⟨a, b, c⟩, .a0⟩ d
  | ((a, b, c, d), .x1) => .sp ⟨⟨a, b, c⟩, .a1⟩ d
  | ((a, b, c, d), .x2) => .sp ⟨⟨a, b, c⟩, .a2⟩ d
  | ((a, b, c, d), .x3) => .tm ⟨a, b, c⟩ d

def unconv : SLink → Z4Link
  | .sp ⟨v, .a0⟩ t => ((v.x, v.y, v.z, t), .x0)
  | .sp ⟨v, .a1⟩ t => ((v.x, v.y, v.z, t), .x1)
  | .sp ⟨v, .a2⟩ t => ((v.x, v.y, v.z, t), .x2)
  | .tm v t => ((v.x, v.y, v.z, t), .x3)

theorem unconv_conv : ∀ l : Z4Link, unconv (conv l) = l
  | ((_, _, _, _), .x0) => rfl
  | ((_, _, _, _), .x1) => rfl
  | ((_, _, _, _), .x2) => rfl
  | ((_, _, _, _), .x3) => rfl

theorem mem4 {α : Type} {x a b c d : α} (h : x ∈ [a, b, c, d]) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => cases h with
    | head => exact Or.inr (Or.inl rfl)
    | tail _ h => cases h with
      | head => exact Or.inr (Or.inr (Or.inl rfl))
      | tail _ h => cases h with
        | head => exact Or.inr (Or.inr (Or.inr rfl))
        | tail _ h => cases h

theorem sp_in0 {X H a b c d : Nat} (ha : a ≤ X) (hb : b ≤ X + 1) (hc : c ≤ X + 1)
    (hd : d ≤ 2 * H) : SLIn (cubeSlab X H) (.sp ⟨⟨a, b, c⟩, .a0⟩ d) :=
  ⟨⟨(vin_iff _ _).mpr ⟨⟨Nat.zero_le _, Nat.le_succ_of_le ha⟩, ⟨Nat.zero_le _, hb⟩,
    ⟨Nat.zero_le _, hc⟩⟩, Nat.lt_succ_of_le ha⟩, hd⟩

theorem sp_in1 {X H a b c d : Nat} (ha : a ≤ X + 1) (hb : b ≤ X) (hc : c ≤ X + 1)
    (hd : d ≤ 2 * H) : SLIn (cubeSlab X H) (.sp ⟨⟨a, b, c⟩, .a1⟩ d) :=
  ⟨⟨(vin_iff _ _).mpr ⟨⟨Nat.zero_le _, ha⟩, ⟨Nat.zero_le _, Nat.le_succ_of_le hb⟩,
    ⟨Nat.zero_le _, hc⟩⟩, Nat.lt_succ_of_le hb⟩, hd⟩

theorem sp_in2 {X H a b c d : Nat} (ha : a ≤ X + 1) (hb : b ≤ X + 1) (hc : c ≤ X)
    (hd : d ≤ 2 * H) : SLIn (cubeSlab X H) (.sp ⟨⟨a, b, c⟩, .a2⟩ d) :=
  ⟨⟨(vin_iff _ _).mpr ⟨⟨Nat.zero_le _, ha⟩, ⟨Nat.zero_le _, hb⟩,
    ⟨Nat.zero_le _, Nat.le_succ_of_le hc⟩⟩, Nat.lt_succ_of_le hc⟩, hd⟩

theorem tm_in {X H a b c d : Nat} (ha : a ≤ X + 1) (hb : b ≤ X + 1) (hc : c ≤ X + 1)
    (hd : d < 2 * H) : SLIn (cubeSlab X H) (.tm ⟨a, b, c⟩ d) :=
  ⟨(vin_iff _ _).mpr ⟨⟨Nat.zero_le _, ha⟩, ⟨Nat.zero_le _, hb⟩, ⟨Nat.zero_le _, hc⟩⟩, hd⟩

/-- **Membership.** Every repo slab link lands in the cube slab. -/
theorem conv_in {X H : Nat} (hX : X = 2 * H) {l : Z4Link}
    (hl : l ∈ boundaryCompleteSlabLinks X) : SLIn (cubeSlab X H) (conv l) := by
  obtain ⟨pl, hpl, he⟩ := (mem_boundaryCompleteSlabLinks_iff X l).mp hl
  obtain ⟨hbox, hadm⟩ := (mem_boundaryCompleteSlabPlaquettes X pl).mp hpl
  obtain ⟨⟨a, b, c, d⟩, P⟩ := pl
  obtain ⟨ha, hb, hc, hd⟩ :=
    (YMGap.Continuum.Z4FiniteBoxExhaustion.mem_boxPlaquettes _ _).mp hbox
  have ha' : a < X + 1 := ha
  have hb' : b < X + 1 := hb
  have hc' : c < X + 1 := hc
  clear ha hb hc hd
  cases P <;> (first | change d ≤ X at hadm | change d < X at hadm) <;>
    rcases mem4 he with rfl | rfl | rfl | rfl <;>
    dsimp only [dirsOf, addE, conv] <;>
    first
    | (refine sp_in0 ?_ ?_ ?_ ?_ <;>
        (first | exact ha' | exact hb' | exact hc' | exact Nat.le_of_lt_succ ha' | exact Nat.le_of_lt_succ hb' | exact Nat.le_of_lt_succ hc' | exact Nat.le_of_lt ha' | exact Nat.le_of_lt hb' | exact Nat.le_of_lt hc' | (rw [← hX]; exact hadm) | (rw [← hX]; exact Nat.le_of_lt hadm)))
    | (refine sp_in1 ?_ ?_ ?_ ?_ <;>
        (first | exact ha' | exact hb' | exact hc' | exact Nat.le_of_lt_succ ha' | exact Nat.le_of_lt_succ hb' | exact Nat.le_of_lt_succ hc' | exact Nat.le_of_lt ha' | exact Nat.le_of_lt hb' | exact Nat.le_of_lt hc' | (rw [← hX]; exact hadm) | (rw [← hX]; exact Nat.le_of_lt hadm)))
    | (refine sp_in2 ?_ ?_ ?_ ?_ <;>
        (first | exact ha' | exact hb' | exact hc' | exact Nat.le_of_lt_succ ha' | exact Nat.le_of_lt_succ hb' | exact Nat.le_of_lt_succ hc' | exact Nat.le_of_lt ha' | exact Nat.le_of_lt hb' | exact Nat.le_of_lt hc' | (rw [← hX]; exact hadm) | (rw [← hX]; exact Nat.le_of_lt hadm)))
    | (refine tm_in ?_ ?_ ?_ ?_ <;>
        (first | exact ha' | exact hb' | exact hc' | exact Nat.le_of_lt_succ ha' | exact Nat.le_of_lt_succ hb' | exact Nat.le_of_lt_succ hc' | exact Nat.le_of_lt ha' | exact Nat.le_of_lt hb' | exact Nat.le_of_lt hc' | (rw [← hX]; exact hadm) | (rw [← hX]; exact Nat.le_of_lt hadm)))

/-- Decoder for box-slab link indices. -/
def slinkDec (N T b : Nat) : SLink :=
  match decK b with
  | 0 => .sp ⟨⟨decR T b / N / N, decR T b / N % N, decR T b % N⟩, .a0⟩ (decT T b)
  | 1 => .sp ⟨⟨decR T b / N / N, decR T b / N % N, decR T b % N⟩, .a1⟩ (decT T b)
  | 2 => .sp ⟨⟨decR T b / N / N, decR T b / N % N, decR T b % N⟩, .a2⟩ (decT T b)
  | _ => .tm ⟨decR T b / N / N, decR T b / N % N, decR T b % N⟩ (decT T b)

theorem divmod {q z N : Nat} (hz : z < N) : (q * N + z) / N = q ∧ (q * N + z) % N = z := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hz
  rw [Nat.mul_comm q N]
  exact ⟨by rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz]⟩

theorem vdec {N : Nat} {v : V3} (hy : v.y < N) (hz : v.z < N) :
    vIdx N v / N / N = v.x ∧ vIdx N v / N % N = v.y ∧ vIdx N v % N = v.z := by
  unfold vIdx
  obtain ⟨h1, h2⟩ := divmod (q := v.x * N + v.y) hz
  obtain ⟨h3, h4⟩ := divmod (q := v.x) hy
  rw [h1, h3, h4, h2]
  exact ⟨rfl, rfl, rfl⟩

theorem slinkDec_idx {X H : Nat} : ∀ {l : SLink}, SLIn (cubeSlab X H) l →
    slinkDec (X + 2) (2 * H) (slinkIdx (X + 2) (2 * H) l) = l
  | .sp ⟨v, ax⟩ t, ⟨⟨hv, _⟩, ht⟩ => by
    obtain ⟨_, ⟨_, hy⟩, ⟨_, hz⟩⟩ := (vin_iff _ _).mp hv
    have hy' : v.y ≤ X + 1 := hy
    have hz' : v.z ≤ X + 1 := hz
    have hk : Ax.toK ax < 4 := by cases ax <;> decide
    obtain ⟨h1, h2, h3⟩ := dec_enc (2 * H) (vIdx (X + 2) v) t (Ax.toK ax) ht hk
    obtain ⟨g1, g2, g3⟩ := vdec (N := X + 2) (v := v) (Nat.lt_succ_of_le hy') (Nat.lt_succ_of_le hz')
    show slinkDec (X + 2) (2 * H) (enc (2 * H) (vIdx (X + 2) v) t (Ax.toK ax)) = _
    unfold slinkDec
    rw [h1, h2, h3, g1, g2, g3]
    cases ax <;> rfl
  | .tm v t, ⟨hv, ht⟩ => by
    obtain ⟨_, ⟨_, hy⟩, ⟨_, hz⟩⟩ := (vin_iff _ _).mp hv
    have hy' : v.y ≤ X + 1 := hy
    have hz' : v.z ≤ X + 1 := hz
    obtain ⟨h1, h2, h3⟩ := dec_enc (2 * H) (vIdx (X + 2) v) t 3 (Nat.le_of_lt ht) (by decide)
    obtain ⟨g1, g2, g3⟩ := vdec (N := X + 2) (v := v) (Nat.lt_succ_of_le hy') (Nat.lt_succ_of_le hz')
    show slinkDec (X + 2) (2 * H) (enc (2 * H) (vIdx (X + 2) v) t 3) = _
    unfold slinkDec
    rw [h1, h2, h3, g1, g2, g3]

/-- **The reindexing map π** on repo links. -/
def pi (X H : Nat) (l : Z4Link) : Nat := slinkIdx (X + 2) (2 * H) (conv l)

/-- **Injectivity** of π on the repo slab link list. -/
theorem pi_inj {X H : Nat} (hX : X = 2 * H) {l1 l2 : Z4Link}
    (h1 : l1 ∈ boundaryCompleteSlabLinks X) (h2 : l2 ∈ boundaryCompleteSlabLinks X)
    (h : pi X H l1 = pi X H l2) : l1 = l2 := by
  have e := congrArg (slinkDec (X + 2) (2 * H)) h
  unfold pi at e
  rw [slinkDec_idx (conv_in hX h1), slinkDec_idx (conv_in hX h2)] at e
  rw [← unconv_conv l1, ← unconv_conv l2, e]

theorem pi_lt {X H : Nat} (hX : X = 2 * H) {l : Z4Link}
    (hl : l ∈ boundaryCompleteSlabLinks X) : pi X H l < NB (X + 2) H :=
  slinkIdx_lt (S := cubeSlab X H) ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    (conv_in hX hl)

/-- **The block embedding** of the repo slab carrier into the cube box-slab carrier. -/
def emb (X H : Nat) (hX : X = 2 * H) :
    BlockEmbedding (boundaryCompleteSlabLinks X).length (NB (X + 2) H) where
  image := (boundaryCompleteSlabLinks X).map (pi X H)
  length := by rw [List.length_map]
  nodup := YMGap.Continuum.CayleyPruferInjection.nodup_map_of_injOn _ _
    (boundaryCompleteSlabLinks_nodup X) (fun _ ha _ hb hab => pi_inj hX ha hb hab)
  physical := fun b hb => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
    exact pi_lt hX hl

theorem getD_map_lt {α β : Type} (f : α → β) (d : α) (z : β) :
    ∀ (xs : List α) (i : Nat), i < xs.length → (xs.map f).getD i z = f (xs.getD i d)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_lt f d z xs i (Nat.lt_of_succ_lt_succ h)

theorem emb_block {X H : Nat} {hX : X = 2 * H} {i : Nat}
    (hi : i < (boundaryCompleteSlabLinks X).length) :
    (emb X H hX).block i = pi X H (correctedSlabLinkAt X i) := by
  show ((boundaryCompleteSlabLinks X).map (pi X H)).getD i 0 = _
  unfold correctedSlabLinkAt
  exact getD_map_lt (pi X H) _ 0 _ i hi

theorem linkAt_listIndex {X : Nat} {l : Z4Link} (hl : l ∈ boundaryCompleteSlabLinks X) :
    correctedSlabLinkAt X (listIndexOf l (boundaryCompleteSlabLinks X)) = l := by
  unfold correctedSlabLinkAt
  exact getD_listIndexOf_of_mem _ _ _ hl

theorem getD_idxOf {α : Type} [BEq α] [LawfulBEq α] (fb : α) :
    ∀ (xs : List α) (a : α), a ∈ xs → xs.getD (xs.idxOf a) fb = a
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, a, h => by
    rw [List.idxOf_cons]
    cases hb : (x == a)
    · have hne : a ≠ x := fun e => by
        rw [e, beq_self_eq_true] at hb
        exact Bool.noConfusion hb
      have hmem : a ∈ xs := (List.mem_cons.mp h).resolve_left hne
      show xs.getD (xs.idxOf a) fb = a
      exact getD_idxOf fb xs a hmem
    · exact eq_of_beq hb

theorem conv_refl {X H : Nat} (hX : X = 2 * H) :
    ∀ l : Z4Link, conv (timeReflectLink X l) = refl (cubeSlab X H) (conv l)
  | ((a, b, c, d), .x0) => by subst hX; rfl
  | ((a, b, c, d), .x1) => by subst hX; rfl
  | ((a, b, c, d), .x2) => by subst hX; rfl
  | ((a, b, c, d), .x3) => by
    subst hX
    show SLink.tm ⟨a, b, c⟩ (2 * H - (d + 1)) = SLink.tm ⟨a, b, c⟩ (2 * H - d - 1)
    rw [Nat.sub_sub]

/-- **Reflection compatibility** of the embedding with the time reflections. -/
theorem emb_refl {X H : Nat} (hX : X = 2 * H) (i : Nat)
    (hi : i < (boundaryCompleteSlabLinks X).length) :
    (timeReflBlocks ((X + 2) * (X + 2) * (X + 2)) H).map ((emb X H hX).block i) =
      (emb X H hX).block ((correctedSlabQuaternionBlockInvolution X).map i) := by
  have hmem : correctedSlabLinkAt X i ∈ boundaryCompleteSlabLinks X :=
    correctedSlabLinkAt_mem (List.mem_range.mpr hi)
  have hσ := (correctedSlabQuaternionBlockInvolution X).map_lt i hi
  rw [emb_block hσ, emb_block hi]
  show _ = pi X H (correctedSlabLinkAt X
    (listIndexOf (timeReflectLink X (correctedSlabLinkAt X i)) (boundaryCompleteSlabLinks X)))
  rw [linkAt_listIndex (timeReflectLink_mem_boundaryCompleteSlabLinks hmem)]
  unfold pi
  rw [conv_refl hX]
  exact timeReflBlocks_slink _ (X + 2) (cubeSlab X H) (conv_in hX hmem)

theorem kind3 (N T : Nat) : ∀ l : Z4Link, slinkIdx N T (conv l) % 4 = 3 ↔ l.2 = Dir4.x3
  | ((a, b, c, d), .x0) => by
    show enc T (vIdx N ⟨a, b, c⟩) d 0 % 4 = 3 ↔ Dir4.x0 = Dir4.x3
    rw [enc_mod4 _ _ _ _ (by decide)]
    exact ⟨fun h => absurd h (by decide), fun h => by cases h⟩
  | ((a, b, c, d), .x1) => by
    show enc T (vIdx N ⟨a, b, c⟩) d 1 % 4 = 3 ↔ Dir4.x1 = Dir4.x3
    rw [enc_mod4 _ _ _ _ (by decide)]
    exact ⟨fun h => absurd h (by decide), fun h => by cases h⟩
  | ((a, b, c, d), .x2) => by
    show enc T (vIdx N ⟨a, b, c⟩) d 2 % 4 = 3 ↔ Dir4.x2 = Dir4.x3
    rw [enc_mod4 _ _ _ _ (by decide)]
    exact ⟨fun h => absurd h (by decide), fun h => by cases h⟩
  | ((a, b, c, d), .x3) => by
    show enc T (vIdx N ⟨a, b, c⟩) d 3 % 4 = 3 ↔ Dir4.x3 = Dir4.x3
    rw [enc_mod4 _ _ _ _ (by decide)]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Sign-selection compatibility.** -/
theorem emb_sel {X H : Nat} (hX : X = 2 * H) (i : Nat)
    (hi : i < (boundaryCompleteSlabLinks X).length) (k : Nat) (hk : k < 4) :
    timeSel (4 * (emb X H hX).block i + k) = correctedSlabTimeVectorCoordinate X (4 * i + k) := by
  rw [emb_block hi]
  unfold timeSel correctedSlabTimeVectorCoordinate
  rw [show (4 * pi X H (correctedSlabLinkAt X i) + k) / 4 = pi X H (correctedSlabLinkAt X i) by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hk, Nat.zero_add],
    show (4 * pi X H (correctedSlabLinkAt X i) + k) % 4 = k by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk],
    show (4 * i + k) / 4 = i by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hk, Nat.zero_add],
    show (4 * i + k) % 4 = k by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]]
  apply decide_eq_decide.mpr
  exact ⟨fun h => ⟨(kind3 (X + 2) (2 * H) _).mp h.1, h.2⟩,
    fun h => ⟨(kind3 (X + 2) (2 * H) _).mpr h.1, h.2⟩⟩

/-- **Θ ∘ E ~ E ∘ Θ_repo** on supported repo polynomials (prefix level). -/
theorem theta_emb {X H : Nat} (hX : X = 2 * H) (p : RatPoly)
    (hp : SupportedQuaternionBlocks (boundaryCompleteSlabLinks X).length p) :
    QuaternionPrefixPolynomialEqv (NB (X + 2) H)
      (Theta ((X + 2) * (X + 2) * (X + 2)) H ((emb X H hX).polynomial p))
      ((emb X H hX).polynomial (reflectCorrectedSlabPolynomial X p)) :=
  theta_embed (emb X H hX) (timeReflBlocks _ H) (correctedSlabQuaternionBlockInvolution X)
    timeSel (correctedSlabTimeVectorCoordinate X) (fun i hi => emb_refl hX i hi)
    (fun i hi k hk => emb_sel hX i hi k hk) p hp

/-! ### toBox -/

/-- **toBox**: a repo window observable placed at start `A`, embedded in the cube box slab. -/
def toBox (X H : Nat) (hX : X = 2 * H) (A : Nat) {width : Nat} (e : WindowExpression width) :
    RatPoly :=
  (emb X H hX).polynomial (placedPolynomial X A e)

section Ops
variable {X H : Nat} (hX : X = 2 * H) (A : Nat) {width : Nat}

theorem toBox_add (e f : WindowExpression width) :
    toBox X H hX A (.add e f) = polyAdd (toBox X H hX A e) (toBox X H hX A f) :=
  (emb X H hX).polynomial_add _ _

theorem toBox_mul (e f : WindowExpression width) :
    toBox X H hX A (.mul e f) = polyMul (toBox X H hX A e) (toBox X H hX A f) :=
  (emb X H hX).polynomial_mul _ _

theorem toBox_smul (c : Q') (e : WindowExpression width) :
    toBox X H hX A (.smul c e) = polySmul c (toBox X H hX A e) :=
  (emb X H hX).polynomial_smul _ _

theorem toBox_one :
    QuaternionPrefixPolynomialEqv (NB (X + 2) H) (toBox X H hX A (WindowExpression.one (width := width))) polyOne :=
  (emb X H hX).polynomial_one_prefix

theorem toBox_supported (e : WindowExpression width) :
    SupportedQuaternionBlocks (NB (X + 2) H) (toBox X H hX A e) :=
  (emb X H hX).polynomial_supported _

/-- **haar_toBox.** Box Haar of `toBox e` = repo slab Haar of the placed observable. -/
theorem haar_toBox (e : WindowExpression width) :
    quaternionHaar (NB (X + 2) H) (toBox X H hX A e) ≈
      quaternionHaar (boundaryCompleteSlabLinks X).length (placedPolynomial X A e) :=
  (emb X H hX).haar _ (placed_supported X A e)

end Ops

/-- **toBox_mirror.** On the repo's even slab `X = adjacentEvenExtent radius = 2H`,
the box reflection of `toBox e` is Haar-congruent (`HC`) to `toBox (mirror h e)`. -/
theorem toBox_mirror {radius H A h width : Nat} (hX : adjacentEvenExtent radius = 2 * H)
    (hw : width ≤ adjacentEvenExtent radius) (hcenter : A + h = radius + 1)
    (e : WindowExpression width) (he : Within h e) :
    HC (NB (adjacentEvenExtent radius + 2) H)
      (Theta ((adjacentEvenExtent radius + 2) * (adjacentEvenExtent radius + 2) *
        (adjacentEvenExtent radius + 2)) H (toBox _ H hX A e))
      (toBox _ H hX A (mirror h e)) := by
  have hr := YMGap.Continuum.BF4ExactSlabFixedSpatialWilsonWindowReflection.placed_reflection
    hw hcenter e he
  refine HC.trans (HC.of_prefix (theta_emb hX _ (placed_supported _ A e))
    (Theta_supported _ _ _) ((emb _ H hX).polynomial_supported _)) (HC.of_coeff ?_)
  exact padded_embed (emb _ H hX) hr
    (reflectCorrectedSlabPolynomial_support _ _)
    (placed_supported _ A (mirror h e))

end YMGap.RG.ToBox

#check @YMGap.RG.ToBox.conv_in
#check @YMGap.RG.ToBox.pi_inj
#check @YMGap.RG.ToBox.emb_refl
#check @YMGap.RG.ToBox.emb_sel
#check @YMGap.RG.ToBox.theta_emb
#check @YMGap.RG.ToBox.haar_toBox
#check @YMGap.RG.ToBox.toBox_mirror
#print axioms YMGap.RG.ToBox.unconv_conv
#print axioms YMGap.RG.ToBox.conv_in
#print axioms YMGap.RG.ToBox.slinkDec_idx
#print axioms YMGap.RG.ToBox.pi_inj
#print axioms YMGap.RG.ToBox.pi_lt
#print axioms YMGap.RG.ToBox.emb
#print axioms YMGap.RG.ToBox.emb_block
#print axioms YMGap.RG.ToBox.getD_idxOf
#print axioms YMGap.RG.ToBox.conv_refl
#print axioms YMGap.RG.ToBox.emb_refl
#print axioms YMGap.RG.ToBox.kind3
#print axioms YMGap.RG.ToBox.emb_sel
#print axioms YMGap.RG.ToBox.theta_emb
#print axioms YMGap.RG.ToBox.toBox_add
#print axioms YMGap.RG.ToBox.toBox_mul
#print axioms YMGap.RG.ToBox.toBox_smul
#print axioms YMGap.RG.ToBox.toBox_one
#print axioms YMGap.RG.ToBox.toBox_supported
#print axioms YMGap.RG.ToBox.haar_toBox
#print axioms YMGap.RG.ToBox.toBox_mirror
