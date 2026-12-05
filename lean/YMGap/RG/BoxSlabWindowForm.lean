/-
**G3 (part 4) — slab block indexing, the time reflection on polynomials, its
Haar invariance, and the window form.**

Link blocks of a slab are numbered
`enc r t k = (r·(T+1) + t)·4 + k` (`r` a spatial vertex index, `t ≤ T = 2H` the
time, `k < 3` a spatial direction, `k = 3` the temporal direction).

* `enc`/`decR`/`decT`/`decK` with both round trips (`dec_enc`, `enc_dec`).
* `timeReflBlocks R H : QuaternionBlockInvolution (R·(2H+1)·4)` — the reflection
  `t ↦ 2H − t` (spatial) / `t ↦ 2H−1−t` (temporal) on block indices, a genuine
  involution of the full block range; `timeReflBlocks_slink` — it agrees with the
  geometric reflection `Slab.refl` on every in-slab link (`slinkIdx`).
* `Theta` = `signSelectedPolynomial ∘ reindexQuaternionPolynomial` (block
  permutation + inversion of temporal links, i.e. sign flip of their imaginary
  quaternion coordinates).
* `haar_Theta` — **Haar invariance** of the reflection (supported polynomials);
  `Theta_add` (exact), `Theta_mul_prefix`, `haar_Theta_mul` — multiplicativity
  under Haar.
* `windowForm W F G := ∫ Θ(F)·G·W` with `windowForm_add_left` (unconditional) and
  `windowForm_add_right` (given `ThetaSymmetricWeight`), and the named open input
  `WindowReflectionPositivity_OPEN` (U(1)-true: OS reflection positivity of the
  Wilson slab weight; for U(1)/SU(2) it is the classical Osterwalder–Seiler
  argument, not yet formalized here for the anisotropic box).

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxSlabGeometry
import YMGap.RG.BoxHalvesIndependence

namespace YMGap.RG.SlabForm

open YMGap.RG.Box3
open YMGap.RG.Slab
open YMGap.Constructive
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.BF4GeometricHaarMehlerProjection
open YMGap.Continuum.BF4CompactActionCPOrder
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection

local infix:50 " ≈ " => YMGap.Constructive.Q'.eqv

/-! ## Block encoding -/

def enc (T r t k : Nat) : Nat := (r * (T + 1) + t) * 4 + k
def decK (b : Nat) : Nat := b % 4
def decT (T b : Nat) : Nat := (b / 4) % (T + 1)
def decR (T b : Nat) : Nat := (b / 4) / (T + 1)

theorem enc_div4 (T r t k : Nat) (hk : k < 4) : enc T r t k / 4 = r * (T + 1) + t := by
  unfold enc
  rw [Nat.mul_comm _ 4, Nat.mul_add_div (by decide : 0 < 4), Nat.div_eq_of_lt hk, Nat.add_zero]

theorem dec_enc (T r t k : Nat) (ht : t ≤ T) (hk : k < 4) :
    decR T (enc T r t k) = r ∧ decT T (enc T r t k) = t ∧ decK (enc T r t k) = k := by
  have hT : 0 < T + 1 := Nat.succ_pos T
  have ht' : t < T + 1 := Nat.lt_succ_of_le ht
  refine ⟨?_, ?_, ?_⟩
  · unfold decR
    rw [enc_div4 T r t k hk, Nat.mul_comm r, Nat.mul_add_div hT, Nat.div_eq_of_lt ht', Nat.add_zero]
  · unfold decT
    rw [enc_div4 T r t k hk, Nat.mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt ht']
  · unfold decK enc
    rw [Nat.mul_comm _ 4, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

theorem enc_dec (T b : Nat) : enc T (decR T b) (decT T b) (decK b) = b := by
  unfold enc decR decT decK
  rw [Nat.mul_comm ((b / 4) / (T + 1)) (T + 1), Nat.div_add_mod (b / 4) (T + 1),
    Nat.mul_comm (b / 4) 4, Nat.div_add_mod b 4]

theorem decT_le (T b : Nat) : decT T b ≤ T := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos T))
theorem decK_lt (b : Nat) : decK b < 4 := Nat.mod_lt _ (by decide)

theorem enc_lt {T R r t k : Nat} (hr : r < R) (ht : t ≤ T) (hk : k < 4) :
    enc T r t k < R * (T + 1) * 4 := by
  unfold enc
  have h1 : r * (T + 1) + t < R * (T + 1) := by
    have : r * (T + 1) + t < (r + 1) * (T + 1) := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left (Nat.lt_succ_of_le ht) _
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right _ hr)
  have h2 : r * (T + 1) + t + 1 ≤ R * (T + 1) := h1
  have h3 : (r * (T + 1) + t + 1) * 4 ≤ R * (T + 1) * 4 := Nat.mul_le_mul_right 4 h2
  rw [Nat.add_mul] at h3
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (by rw [Nat.one_mul] at h3; exact h3)

theorem decR_lt {T R b : Nat} (hb : b < R * (T + 1) * 4) : decR T b < R := by
  unfold decR
  have h1 : b / 4 < R * (T + 1) := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos T)).mpr h1

/-! ## The time reflection on time/direction labels -/

/-- `t ↦ T − t` for spatial labels, `t ↦ T−1−t` for temporal labels `t < T`
(temporal label `T` is a padding slot, fixed). -/
def reflT (T t k : Nat) : Nat :=
  if k = 3 then (if t < T then T - 1 - t else t) else T - t

theorem reflT_le {T t k : Nat} (ht : t ≤ T) : reflT T t k ≤ T := by
  unfold reflT
  by_cases hk : k = 3
  · rw [if_pos hk]
    by_cases h : t < T
    · rw [if_pos h]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
    · rw [if_neg h]; exact ht
  · rw [if_neg hk]; exact Nat.sub_le _ _

theorem reflT_reflT {T t k : Nat} (ht : t ≤ T) : reflT T (reflT T t k) k = t := by
  unfold reflT
  by_cases hk : k = 3
  · rw [if_pos hk, if_pos hk]
    by_cases h : t < T
    · rw [if_pos h, if_pos (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) h))) : T - 1 - t < T)]
      exact Nat.sub_sub_self (Nat.le_sub_one_of_lt h)
    · rw [if_neg h, if_neg h]
  · rw [if_neg hk, if_neg hk]; exact Nat.sub_sub_self ht

def reflBlock (T b : Nat) : Nat := enc T (decR T b) (reflT T (decT T b) (decK b)) (decK b)

/-- **The slab time reflection as a quaternion block involution.** -/
def timeReflBlocks (R H : Nat) : QuaternionBlockInvolution (R * (2 * H + 1) * 4) where
  map := reflBlock (2 * H)
  map_lt := fun b hb => enc_lt (decR_lt hb) (reflT_le (decT_le _ b)) (decK_lt b)
  involutive := fun b _ => by
    unfold reflBlock
    obtain ⟨h1, h2, h3⟩ := dec_enc (2 * H) (decR (2 * H) b)
      (reflT (2 * H) (decT (2 * H) b) (decK b)) (decK b) (reflT_le (decT_le _ b)) (decK_lt b)
    rw [h1, h2, h3, reflT_reflT (decT_le _ b)]
    exact enc_dec _ b

/-! ## Slab link indexing -/

def Ax.toK : Ax → Nat
  | .a0 => 0
  | .a1 => 1
  | .a2 => 2

theorem Ax.toK_lt (d : Ax) : Ax.toK d < 3 := by cases d <;> decide

def vIdx (N : Nat) (v : V3) : Nat := (v.x * N + v.y) * N + v.z

def slinkIdx (N T : Nat) : SLink → Nat
  | .sp l t => enc T (vIdx N l.v) t (Ax.toK l.d)
  | .tm v t => enc T (vIdx N v) t 3

/-- The block involution realizes the geometric reflection on in-slab links. -/
theorem timeReflBlocks_slink (R N : Nat) (S : Slab) :
    ∀ {l : SLink}, SLIn S l →
      (timeReflBlocks R S.H).map (slinkIdx N (2 * S.H) l) = slinkIdx N (2 * S.H) (refl S l)
  | .sp l t, ⟨_, ht⟩ => by
    show reflBlock (2 * S.H) (enc (2 * S.H) (vIdx N l.v) t (Ax.toK l.d)) =
      enc (2 * S.H) (vIdx N l.v) (2 * S.H - t) (Ax.toK l.d)
    have hk : Ax.toK l.d < 4 := Nat.lt_succ_of_lt (Ax.toK_lt l.d)
    obtain ⟨h1, h2, h3⟩ := dec_enc (2 * S.H) (vIdx N l.v) t (Ax.toK l.d) ht hk
    unfold reflBlock
    rw [h1, h2, h3]
    unfold reflT
    rw [if_neg (Nat.ne_of_lt (Ax.toK_lt l.d))]
  | .tm v t, ⟨_, ht⟩ => by
    show reflBlock (2 * S.H) (enc (2 * S.H) (vIdx N v) t 3) =
      enc (2 * S.H) (vIdx N v) (2 * S.H - t - 1) 3
    obtain ⟨h1, h2, h3⟩ := dec_enc (2 * S.H) (vIdx N v) t 3 (Nat.le_of_lt ht) (by decide)
    unfold reflBlock
    rw [h1, h2, h3]
    unfold reflT
    rw [if_pos rfl, if_pos ht, show 2 * S.H - 1 - t = 2 * S.H - t - 1 by rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm 1 t]]

theorem vIdx_lt {N : Nat} {v : V3} (hx : v.x < N) (hy : v.y < N) (hz : v.z < N) :
    vIdx N v < N * N * N := by
  unfold vIdx
  have h1 : v.x * N + v.y < N * N := by
    have : v.x * N + v.y < (v.x + 1) * N := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hy _
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right _ hx)
  have h2 : (v.x * N + v.y) * N + v.z < (v.x * N + v.y + 1) * N := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left hz _
  exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ h1)

/-- Every in-slab link of a box inside `[0,N)³` has a block index below the block count. -/
theorem slinkIdx_lt {N : Nat} {S : Slab} (hN : S.B.hi.x < N ∧ S.B.hi.y < N ∧ S.B.hi.z < N) :
    ∀ {l : SLink}, SLIn S l → slinkIdx N (2 * S.H) l < N * N * N * (2 * S.H + 1) * 4
  | .sp l t, ⟨⟨hv, _⟩, ht⟩ => by
    have h := (vin_iff _ _).mp hv
    exact enc_lt (vIdx_lt (Nat.lt_of_le_of_lt h.1.2 hN.1) (Nat.lt_of_le_of_lt h.2.1.2 hN.2.1)
      (Nat.lt_of_le_of_lt h.2.2.2 hN.2.2)) ht
      (Nat.lt_succ_of_lt (Ax.toK_lt l.d))
  | .tm v t, ⟨hv, ht⟩ => by
    have h := (vin_iff _ _).mp hv
    exact enc_lt (vIdx_lt (Nat.lt_of_le_of_lt h.1.2 hN.1) (Nat.lt_of_le_of_lt h.2.1.2 hN.2.1)
      (Nat.lt_of_le_of_lt h.2.2.2 hN.2.2)) (Nat.le_of_lt ht) (by decide)

/-! ## The reflection on polynomials -/

/-- Imaginary quaternion coordinates of temporal links (inversion `U ↦ U⁻¹ = Ū`). -/
def timeSel (c : Nat) : Bool := decide ((c / 4) % 4 = 3 ∧ c % 4 ≠ 0)

/-- `Θ p = p ∘ θ`: permute link blocks, invert temporal links. -/
def Theta (R H : Nat) (p : RatPoly) : RatPoly :=
  signSelectedPolynomial (4 * (R * (2 * H + 1) * 4)) timeSel
    (reindexQuaternionPolynomial (timeReflBlocks R H) p)

theorem reindex_supported {blocks : Nat} (σ : QuaternionBlockInvolution blocks) (p : RatPoly) :
    SupportedQuaternionBlocks blocks (reindexQuaternionPolynomial σ p) := by
  intro term hterm
  obtain ⟨source, _, hEq⟩ := List.mem_map.mp hterm
  rw [← hEq]
  exact Nat.le_of_eq (reindexQuaternionExponents_length σ source.1)

theorem signSelected_supported {blocks c : Nat} {sel : Nat → Bool} {p : RatPoly}
    (hp : SupportedQuaternionBlocks blocks p) :
    SupportedQuaternionBlocks blocks (signSelectedPolynomial c sel p) := by
  intro term hterm
  obtain ⟨source, hs, hEq⟩ := List.mem_map.mp hterm
  rw [← hEq]
  exact hp source hs

theorem Theta_supported (R H : Nat) (p : RatPoly) :
    SupportedQuaternionBlocks (R * (2 * H + 1) * 4) (Theta R H p) :=
  signSelected_supported (reindex_supported _ p)

/-- **Haar invariance of the time reflection.** -/
theorem haar_Theta (R H : Nat) (p : RatPoly)
    (hp : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) p) :
    quaternionHaar (R * (2 * H + 1) * 4) (Theta R H p) ≈
      quaternionHaar (R * (2 * H + 1) * 4) p :=
  Q'.eqv_trans _ _ _ (quaternionHaar_signSelected _ timeSel _)
    (quaternionHaar_reindex (timeReflBlocks R H) p hp)

theorem Theta_add (R H : Nat) (p q : RatPoly) :
    Theta R H (polyAdd p q) = polyAdd (Theta R H p) (Theta R H q) := by
  unfold Theta
  rw [reindexQuaternionPolynomial_add, signSelectedPolynomial_add]

theorem Theta_mul_prefix (R H : Nat) (p q : RatPoly) :
    QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4) (Theta R H (polyMul p q))
      (polyMul (Theta R H p) (Theta R H q)) := by
  unfold Theta
  rw [reindexQuaternionPolynomial_mul]
  exact signSelectedPolynomial_mul_prefix _ timeSel _ _

/-- Under Haar, `Θ` is multiplicative. -/
theorem haar_Theta_mul (R H : Nat) (p q : RatPoly) :
    quaternionHaar (R * (2 * H + 1) * 4) (Theta R H (polyMul p q)) ≈
      quaternionHaar (R * (2 * H + 1) * 4) (polyMul (Theta R H p) (Theta R H q)) :=
  quaternionHaar_prefixPolynomialEqv _ (Theta_mul_prefix R H p q) (Theta_supported R H _)
    (supported_polyMul (Theta_supported R H p) (Theta_supported R H q))

/-- Combined: `∫ Θ(p·q) = ∫ Θp · Θq` and `∫ Θ(p·q) = ∫ p·q` for supported `p q`. -/
theorem haar_Theta_mul_invariant (R H : Nat) (p q : RatPoly)
    (hp : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) p)
    (hq : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) q) :
    quaternionHaar (R * (2 * H + 1) * 4) (polyMul (Theta R H p) (Theta R H q)) ≈
      quaternionHaar (R * (2 * H + 1) * 4) (polyMul p q) :=
  Q'.eqv_trans _ _ _ (Q'.eqv_symm (haar_Theta_mul R H p q))
    (haar_Theta R H _ (supported_polyMul hp hq))

/-! ## The window form -/

theorem polyMul_append_left (p p' q : RatPoly) :
    polyMul (p ++ p') q = polyMul p q ++ polyMul p' q := by
  unfold polyMul
  exact List.flatMap_append

theorem polyMul_append_right (p q q' : RatPoly) :
    RatPolyEqv (polyMul p (q ++ q')) (polyMul p q ++ polyMul p q') := by
  intro ρ
  refine Q'.eqv_trans _ _ _ (evalRatPoly_mul ρ p _) ?_
  refine Q'.eqv_symm (Q'.eqv_trans _ _ _ (evalRatPoly_add ρ (polyMul p q) (polyMul p q')) ?_)
  refine Q'.eqv_trans _ _ _ (Q'.add_eqv_congr' (evalRatPoly_mul ρ p q) (evalRatPoly_mul ρ p q')) ?_
  refine Q'.eqv_trans _ _ _ (Q'.eqv_symm (Q'.mul_add_eqv _ _ _)) ?_
  exact Q'.mul_eqv_congr_left _ _ _ (Q'.eqv_symm (evalRatPoly_add ρ q q'))

/-- `⟨F, G⟩_W = ∫ Θ(F) · G · W` on the slab with `R` spatial vertex slots. -/
def windowForm (R H : Nat) (W F G : RatPoly) : Q' :=
  quaternionHaar (R * (2 * H + 1) * 4) (polyMul (polyMul (Theta R H F) G) W)

theorem windowForm_add_left (R H : Nat) (W F F' G : RatPoly) :
    windowForm R H W (polyAdd F F') G ≈ windowForm R H W F G + windowForm R H W F' G := by
  unfold windowForm
  rw [Theta_add]
  unfold polyAdd
  rw [polyMul_append_left, polyMul_append_left]
  exact quaternionHaar_append _ _ _

/-- Additivity in the second slot holds syntactically after distributing
`(ΘF)·(G+G') = (ΘF)·G ++ (ΘF)·G'` — the flatMap order is per left term, so we use
the left-distributive normal form and commute via `windowFormR`. -/
def windowFormR (R H : Nat) (W F G : RatPoly) : Q' :=
  quaternionHaar (R * (2 * H + 1) * 4) (polyMul (polyMul G (Theta R H F)) W)

theorem windowFormR_add_right (R H : Nat) (W F G G' : RatPoly) :
    windowFormR R H W F (polyAdd G G') ≈ windowFormR R H W F G + windowFormR R H W F G' := by
  unfold windowFormR polyAdd
  rw [polyMul_append_left, polyMul_append_left]
  exact quaternionHaar_append _ _ _

/-- The window weight is reflection-symmetric (as a polynomial, under Haar). -/
def ThetaSymmetricWeight (R H : Nat) (W : RatPoly) : Prop :=
  ∀ F G : RatPoly, windowForm R H W F G ≈ windowFormR R H W F G

theorem windowForm_add_right (R H : Nat) (W : RatPoly) (hW : ThetaSymmetricWeight R H W)
    (F G G' : RatPoly) :
    windowForm R H W F (polyAdd G G') ≈ windowForm R H W F G + windowForm R H W F G' :=
  Q'.eqv_trans _ _ _ (hW F _)
    (Q'.eqv_trans _ _ _ (windowFormR_add_right R H W F G G')
      (Q'.add_eqv_congr' (Q'.eqv_symm (hW F G)) (Q'.eqv_symm (hW F G'))))

/-- **Named open input (G3 remainder): OS reflection positivity of the slab
window form on lower-half observables `Adm`.**  U(1)-true (Osterwalder–Seiler
for the Wilson action; for U(1) the character expansion has nonnegative
coefficients). -/
def WindowReflectionPositivity_OPEN (R H : Nat) (W : RatPoly) (Adm : RatPoly → Prop) : Prop :=
  ∀ F, Adm F → (0 : Q') ≤ windowForm R H W F F

/-- Window symmetry under exchange `F ↔ G` (needs `Θ` involutive and the weight
`Θ`-invariant); a named input. U(1)-true. -/
def WindowSymmetry_OPEN (R H : Nat) (W : RatPoly) (Adm : RatPoly → Prop) : Prop :=
  ∀ F G, Adm F → Adm G → windowForm R H W F G ≈ windowForm R H W G F

/-- With the trivial weight `W = 1` the window form of `F = 1` is the Haar mass. -/
theorem windowForm_unit (R H : Nat) :
    windowForm R H polyOne polyOne polyOne ≈ quaternionHaar (R * (2 * H + 1) * 4)
      (polyMul (polyMul (Theta R H polyOne) polyOne) polyOne) :=
  Q'.eqv_refl _

end YMGap.RG.SlabForm

#check @YMGap.RG.SlabForm.dec_enc
#check @YMGap.RG.SlabForm.enc_dec
#check @YMGap.RG.SlabForm.timeReflBlocks
#check @YMGap.RG.SlabForm.timeReflBlocks_slink
#check @YMGap.RG.SlabForm.slinkIdx_lt
#check @YMGap.RG.SlabForm.haar_Theta
#check @YMGap.RG.SlabForm.Theta_add
#check @YMGap.RG.SlabForm.Theta_mul_prefix
#check @YMGap.RG.SlabForm.haar_Theta_mul
#check @YMGap.RG.SlabForm.haar_Theta_mul_invariant
#check @YMGap.RG.SlabForm.windowForm_add_left
#check @YMGap.RG.SlabForm.windowForm_add_right
#check @YMGap.RG.SlabForm.WindowReflectionPositivity_OPEN
#check @YMGap.RG.SlabForm.WindowSymmetry_OPEN
#print axioms YMGap.RG.SlabForm.dec_enc
#print axioms YMGap.RG.SlabForm.enc_dec
#print axioms YMGap.RG.SlabForm.timeReflBlocks
#print axioms YMGap.RG.SlabForm.timeReflBlocks_slink
#print axioms YMGap.RG.SlabForm.slinkIdx_lt
#print axioms YMGap.RG.SlabForm.haar_Theta
#print axioms YMGap.RG.SlabForm.Theta_add
#print axioms YMGap.RG.SlabForm.Theta_mul_prefix
#print axioms YMGap.RG.SlabForm.haar_Theta_mul
#print axioms YMGap.RG.SlabForm.haar_Theta_mul_invariant
#print axioms YMGap.RG.SlabForm.windowForm_add_left
#print axioms YMGap.RG.SlabForm.windowForm_add_right
