/-
**G3 (part 5) — the reflection `Θ` is an involution; window symmetry.**

* Generic: for a quaternion block involution `σ` and a coordinate selection `sel`
  compatible with it (`sel (π c) = sel c`, `π c = 4σ(c/4) + c%4`):
  - `parity_reindex` — the selected-exponent parity is invariant under reindexing
    (the coordinate map `π` permutes `[0,4B)`, `range_map_pi_perm`);
  - `thetaGen_involutive` — `Θ(Θ p)` is prefix-equivalent to `p`.
* Slab: `timeSel_compat`, `Theta_involutive`, `haar_Theta_Theta`.
* `thetaSymmetricWeight_holds` — the earlier hypothesis-Prop `ThetaSymmetricWeight`
  holds for every weight (it is only the commutativity of `ΘF` and `G` under Haar).
* `windowForm_symm` — **window symmetry** `⟨F,G⟩_W ≈ ⟨G,F⟩_W` for supported `F, G, W`
  with `Θ W` prefix-equivalent to `W` (`ThetaInvariantWeight`); hence
  `windowSymmetry_of_invariant : ThetaInvariantWeight → WindowSymmetry_OPEN … Supported`.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxSlabWindowForm
import YMGap.Continuum.SU2HaarAlgebra
import YMGap.Continuum.Z4CanonicalPolymerUniverse
import YMGap.Continuum.CayleyPruferInjection

namespace YMGap.RG.SlabForm

open YMGap.Constructive
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.BF4GeometricHaarMehlerProjection
open YMGap.Continuum.BF4CompactActionCPOrder
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection
open YMGap.Continuum.SU2HaarAlgebra (PE pe_haar pe_mulR pe_comm)

local infix:50 " ≈ " => YMGap.Constructive.Q'.eqv

/-! ## Coordinate permutation induced by a block involution -/

section Generic

variable {B : Nat} (σ : QuaternionBlockInvolution B)

theorem nodup_range_c : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨nodup_range_c n, List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_singleton.mp hb
    rw [hb']; exact Nat.ne_of_lt ha'

def piC (c : Nat) : Nat := 4 * σ.map (c / 4) + c % 4

theorem piC_div (c : Nat) : piC σ c / 4 = σ.map (c / 4) := by
  unfold piC; rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]

theorem piC_mod (c : Nat) : piC σ c % 4 = c % 4 := by
  unfold piC; rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- Constructive `x < k * n → x / k < n` (core `Nat.div_lt_of_lt_mul` pulls in `Classical.choice`). -/
private theorem div_lt_of_lt_mul_c {x k n : Nat} (h : x < k * n) : x / k < n :=
  Nat.lt_of_not_le (fun hn => Nat.lt_irrefl x
    (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.mul_le_mul_left k hn) (Nat.mul_div_le x k))))

theorem piC_lt {c : Nat} (hc : c < 4 * B) : piC σ c < 4 * B := by
  have h1 : c / 4 < B := div_lt_of_lt_mul_c hc
  have h2 := σ.map_lt (c / 4) h1
  unfold piC
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 h2)

theorem piC_piC {c : Nat} (hc : c < 4 * B) : piC σ (piC σ c) = c := by
  have h1 : c / 4 < B := div_lt_of_lt_mul_c hc
  have h := σ.involutive (c / 4) h1
  show 4 * σ.map (piC σ c / 4) + piC σ c % 4 = c
  rw [piC_div, piC_mod, h]; exact Nat.div_add_mod c 4

theorem range_map_pi_perm : ((List.range (4 * B)).map (piC σ)).Perm (List.range (4 * B)) := by
  apply YMGap.Continuum.Z4CanonicalPolymerUniverse.perm_of_nodup_mem_iff
  · apply YMGap.Continuum.CayleyPruferInjection.nodup_map_of_injOn _ _ (nodup_range_c _)
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    rw [← piC_piC σ ha', ← piC_piC σ hb', hab]
  · exact nodup_range_c _
  · intro c
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact List.mem_range.mpr (piC_lt σ (List.mem_range.mp ha))
    · intro h
      have hc := List.mem_range.mp h
      exact List.mem_map.mpr ⟨piC σ c, List.mem_range.mpr (piC_lt σ hc), piC_piC σ hc⟩

end Generic

/-! ## Parity as an xor of a list -/

def xl : List Bool → Bool
  | [] => false
  | a :: l => xor a (xl l)

theorem xl_perm {L M : List Bool} (h : L.Perm M) : xl L = xl M := by
  induction h with
  | nil => rfl
  | cons a _ ih => show xor a (xl _) = xor a (xl _); rw [ih]
  | swap a b l =>
    show xor b (xor a (xl l)) = xor a (xor b (xl l))
    cases a <;> cases b <;> cases xl l <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem parity_fold (sel : Nat → Bool) (m : List Nat) :
    ∀ (L : List Nat) (acc : Bool),
      L.foldl (fun cur c => if sel c then xor cur (decide (exponentAt m c % 2 = 1)) else cur) acc =
        xor acc (xl (L.map fun c => sel c && decide (exponentAt m c % 2 = 1)))
  | [], acc => by cases acc <;> rfl
  | c :: L, acc => by
    rw [List.foldl_cons, parity_fold sel m L, List.map_cons]
    show _ = xor acc (xor (sel c && decide (exponentAt m c % 2 = 1)) (xl _))
    cases sel c <;> cases decide (exponentAt m c % 2 = 1) <;> cases acc <;>
      cases xl (L.map fun c => sel c && decide (exponentAt m c % 2 = 1)) <;> rfl

theorem parity_eq (N : Nat) (sel : Nat → Bool) (m : List Nat) :
    selectedExponentParity N sel m =
      xl ((List.range N).map fun c => sel c && decide (exponentAt m c % 2 = 1)) := by
  unfold selectedExponentParity
  rw [parity_fold]
  cases xl ((List.range N).map fun c => sel c && decide (exponentAt m c % 2 = 1)) <;> rfl

/-- Compatibility of a coordinate selection with the block involution. -/
def SelCompat {B : Nat} (σ : QuaternionBlockInvolution B) (sel : Nat → Bool) : Prop :=
  ∀ c, c < 4 * B → sel (piC σ c) = sel c

/-- **Parity invariance under reindexing.** -/
theorem parity_reindex {B : Nat} (σ : QuaternionBlockInvolution B) (sel : Nat → Bool)
    (hsel : SelCompat σ sel) (m : List Nat) :
    selectedExponentParity (4 * B) sel (reindexQuaternionExponents σ m) =
      selectedExponentParity (4 * B) sel m := by
  rw [parity_eq, parity_eq]
  let g : Nat → Bool := fun c => sel c && decide (exponentAt m c % 2 = 1)
  have hmap : ((List.range (4 * B)).map fun c =>
        sel c && decide (exponentAt (reindexQuaternionExponents σ m) c % 2 = 1)) =
      ((List.range (4 * B)).map (piC σ)).map g := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    have hc' := List.mem_range.mp hc
    show _ = (sel (piC σ c) && decide (exponentAt m (piC σ c) % 2 = 1))
    rw [exponentAt_reindexQuaternionExponents σ m hc', hsel c hc']
    rfl
  rw [hmap]
  exact xl_perm (List.Perm.map g (range_map_pi_perm σ))

/-! ## The generic reflection is an involution -/

def thetaTerm {B : Nat} (σ : QuaternionBlockInvolution B) (sel : Nat → Bool) (t : RatTerm) :
    RatTerm :=
  signSelectedTerm (4 * B) sel (reindexQuaternionExponents σ t.1, t.2)

def thetaGen {B : Nat} (σ : QuaternionBlockInvolution B) (sel : Nat → Bool) (p : RatPoly) :
    RatPoly :=
  signSelectedPolynomial (4 * B) sel (reindexQuaternionPolynomial σ p)

theorem thetaGen_eq_map {B : Nat} (σ : QuaternionBlockInvolution B) (sel : Nat → Bool)
    (p : RatPoly) : thetaGen σ sel p = p.map (thetaTerm σ sel) := by
  unfold thetaGen signSelectedPolynomial reindexQuaternionPolynomial
  rw [List.map_map]
  rfl

theorem thetaTerm_involutive {B : Nat} (σ : QuaternionBlockInvolution B) (sel : Nat → Bool)
    (hsel : SelCompat σ sel) (t : RatTerm) :
    QuaternionPrefixTermEqv B (thetaTerm σ sel (thetaTerm σ sel t)) t := by
  obtain ⟨m, c⟩ := t
  have hpar := parity_reindex σ sel hsel (reindexQuaternionExponents σ m)
  constructor
  · show (if selectedExponentParity (4 * B) sel
          (reindexQuaternionExponents σ (reindexQuaternionExponents σ m))
        then -(if selectedExponentParity (4 * B) sel (reindexQuaternionExponents σ m)
          then -c else c)
        else (if selectedExponentParity (4 * B) sel (reindexQuaternionExponents σ m)
          then -c else c)) ≈ c
    rw [hpar]
    cases selectedExponentParity (4 * B) sel (reindexQuaternionExponents σ m)
    · exact Q'.eqv_refl c
    · exact Q'.neg_neg_eqv c
  · intro k hk
    show exponentAt (reindexQuaternionExponents σ (reindexQuaternionExponents σ m)) k =
      exponentAt m k
    rw [exponentAt_reindexQuaternionExponents σ _ hk]
    have hk' : 4 * σ.map (k / 4) + k % 4 < 4 * B := piC_lt σ hk
    rw [exponentAt_reindexQuaternionExponents σ _ hk']
    exact congrArg (exponentAt m) (piC_piC σ hk)

/-- **`Θ ∘ Θ ≃ id`** (prefix equivalence) for any compatible selection. -/
theorem thetaGen_involutive {B : Nat} (σ : QuaternionBlockInvolution B) (sel : Nat → Bool)
    (hsel : SelCompat σ sel) (p : RatPoly) :
    QuaternionPrefixPolynomialEqv B (thetaGen σ sel (thetaGen σ sel p)) p := by
  rw [thetaGen_eq_map, thetaGen_eq_map, List.map_map]
  induction p with
  | nil => exact .nil
  | cons t p ih => exact .cons (thetaTerm_involutive σ sel hsel t) ih

/-! ## The slab reflection -/

theorem reflBlock_mod4 (T b : Nat) : reflBlock T b % 4 = b % 4 := by
  unfold reflBlock enc decK
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]

theorem timeSel_compat (R H : Nat) : SelCompat (timeReflBlocks R H) timeSel := by
  intro c _
  unfold timeSel
  rw [piC_div, piC_mod]
  show decide ((reflBlock (2 * H) (c / 4)) % 4 = 3 ∧ c % 4 ≠ 0) = _
  rw [reflBlock_mod4]

theorem Theta_eq_gen (R H : Nat) (p : RatPoly) :
    Theta R H p = thetaGen (timeReflBlocks R H) timeSel p := rfl

/-- **The slab time reflection is an involution** (prefix equivalence). -/
theorem Theta_involutive (R H : Nat) (p : RatPoly) :
    QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4) (Theta R H (Theta R H p)) p :=
  thetaGen_involutive _ _ (timeSel_compat R H) p

theorem haar_Theta_Theta (R H : Nat) (p : RatPoly)
    (hp : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) p) :
    quaternionHaar (R * (2 * H + 1) * 4) (Theta R H (Theta R H p)) ≈
      quaternionHaar (R * (2 * H + 1) * 4) p :=
  quaternionHaar_prefixPolynomialEqv _ (Theta_involutive R H p) (Theta_supported R H _) hp

/-! ## Window symmetry -/

/-- The earlier hypothesis-Prop `ThetaSymmetricWeight` holds unconditionally. -/
theorem thetaSymmetricWeight_holds (R H : Nat) (W : RatPoly) : ThetaSymmetricWeight R H W :=
  fun F G => pe_haar _ (pe_mulR _ W (pe_comm _ (Theta R H F) G))

theorem windowForm_add_right' (R H : Nat) (W F G G' : RatPoly) :
    windowForm R H W F (polyAdd G G') ≈ windowForm R H W F G + windowForm R H W F G' :=
  windowForm_add_right R H W (thetaSymmetricWeight_holds R H W) F G G'

/-- The weight is reflection invariant. -/
def ThetaInvariantWeight (R H : Nat) (W : RatPoly) : Prop :=
  QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4) (Theta R H W) W

/-- **Window symmetry.** -/
theorem windowForm_symm (R H : Nat) {W F G : RatPoly} (hW : ThetaInvariantWeight R H W)
    (hWs : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) W)
    (hF : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) F)
    (hG : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) G) :
    windowForm R H W F G ≈ windowForm R H W G F := by
  unfold windowForm
  have hs1 : SupportedQuaternionBlocks (R * (2 * H + 1) * 4)
      (polyMul (polyMul (Theta R H F) G) W) :=
    supported_polyMul (supported_polyMul (Theta_supported R H F) hG) hWs
  have hs2 : SupportedQuaternionBlocks (R * (2 * H + 1) * 4)
      (polyMul (polyMul F (Theta R H G)) W) :=
    supported_polyMul (supported_polyMul hF (Theta_supported R H G)) hWs
  refine Q'.eqv_trans _ _ _ (Q'.eqv_symm (haar_Theta R H _ hs1)) ?_
  have hpre : QuaternionPrefixPolynomialEqv (R * (2 * H + 1) * 4)
      (Theta R H (polyMul (polyMul (Theta R H F) G) W))
      (polyMul (polyMul F (Theta R H G)) W) := by
    refine QuaternionPrefixPolynomialEqv.trans (Theta_mul_prefix R H _ W) ?_
    refine QuaternionPrefixPolynomialEqv.mul ?_ hW
    refine QuaternionPrefixPolynomialEqv.trans (Theta_mul_prefix R H _ G) ?_
    exact QuaternionPrefixPolynomialEqv.mul (Theta_involutive R H F)
      (QuaternionPrefixPolynomialEqv.refl _ _)
  refine Q'.eqv_trans _ _ _
    (quaternionHaar_prefixPolynomialEqv _ hpre (Theta_supported R H _) hs2) ?_
  exact pe_haar _ (pe_mulR _ W (pe_comm _ F (Theta R H G)))

/-- `WindowSymmetry_OPEN` is discharged on supported observables for every
reflection-invariant supported weight. -/
theorem windowSymmetry_of_invariant (R H : Nat) {W : RatPoly} (hW : ThetaInvariantWeight R H W)
    (hWs : SupportedQuaternionBlocks (R * (2 * H + 1) * 4) W) :
    WindowSymmetry_OPEN R H W (SupportedQuaternionBlocks (R * (2 * H + 1) * 4)) :=
  fun _ _ hF hG => windowForm_symm R H hW hWs hF hG

end YMGap.RG.SlabForm

#check @YMGap.RG.SlabForm.range_map_pi_perm
#check @YMGap.RG.SlabForm.parity_reindex
#check @YMGap.RG.SlabForm.thetaGen_involutive
#check @YMGap.RG.SlabForm.timeSel_compat
#check @YMGap.RG.SlabForm.Theta_involutive
#check @YMGap.RG.SlabForm.haar_Theta_Theta
#check @YMGap.RG.SlabForm.thetaSymmetricWeight_holds
#check @YMGap.RG.SlabForm.windowForm_add_right'
#check @YMGap.RG.SlabForm.windowForm_symm
#check @YMGap.RG.SlabForm.windowSymmetry_of_invariant
#print axioms YMGap.RG.SlabForm.range_map_pi_perm
#print axioms YMGap.RG.SlabForm.parity_reindex
#print axioms YMGap.RG.SlabForm.thetaGen_involutive
#print axioms YMGap.RG.SlabForm.timeSel_compat
#print axioms YMGap.RG.SlabForm.Theta_involutive
#print axioms YMGap.RG.SlabForm.haar_Theta_Theta
#print axioms YMGap.RG.SlabForm.thetaSymmetricWeight_holds
#print axioms YMGap.RG.SlabForm.windowForm_add_right'
#print axioms YMGap.RG.SlabForm.windowForm_symm
#print axioms YMGap.RG.SlabForm.windowSymmetry_of_invariant
