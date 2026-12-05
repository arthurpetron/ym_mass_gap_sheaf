/-
**Anisotropic reflection positivity on the box carrier `B × [0, 2H]`.**

The spatial box `S.B` (any box inside `[0,N)³`) and the time half-extent `S.H` are
independent.  Proof by a NEW site reflection-positivity argument on the box carrier
(`YMGap.RG.GenRP.grp`, the generic time-reflection factorisation), not via the repo slab:

* blocks are split by time label: `boxLo` (time label `< H`) and `boxFx` (spatial links at
  time `H`; σ-fixed, no sign flip); the temporal padding slot is in neither;
* the weight factorises as `lower × Θ(lower) × face`:
  `W = Π_{Pl} w_p · Π_{θ Pl} w_p · Π_{Pf} w_p`, `Θ(Π_{Pl} w_p) ~ Π_{θ Pl} w_p` (Haar context);
* the face weight is a product of heat-kernel character expansions
  `w_p = Σ_{s ≤ K} c_s(w) χ_s(Re U_p)`, each an explicit Haar square certificate
  (`QuaternionHaarAllNomeHeatCertificate.prefixCertificate`), so `Π_{Pf} w_p` is SOS;
* the lower weight is absorbed into the observable, and partial Haar over the lower blocks
  is carried out inside `grp`.

Main results: `box_window_rp` (any lower plaquette list `Pl`, any face list `Pf`) and
`box_window_rp_slab` (the full slab Wilson weight of any reflection-closed duplicate-free
plaquette universe `U`).  Heat-kernel weights `0 < w < 1`, `headCutoff w ≤ K`.
Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true.
-/
import YMGap.RG.BoxGenRP
import YMGap.RG.BoxToBoxBridge
import YMGap.Continuum.SU2QuaternionProductHeatContraction

namespace YMGap.RG.BoxRP

open YMGap.Constructive
open YMGap.RG.Box3
open YMGap.RG.Slab
open YMGap.RG.SlabForm
open YMGap.RG.GenRP
open YMGap.RG.ToBox (heatCs fps_charSum)
open YMGap.Continuum.RingNormaliser
open YMGap.Continuum.BF4ExactCutoffOneSurfaceForestGaugeWordCarrierSemantics
open YMGap.Continuum.SU2QuaternionPolynomialHaarCarrier
open YMGap.Continuum.BF4GeometricHaarMehlerProjection
open YMGap.Continuum.BF4GeometricSpinNetworkMehler
open YMGap.Continuum.BF4CompactActionCPOrder
open YMGap.Continuum.SU2QuaternionArbitraryHaarRadialPositivity
open YMGap.Continuum.SU2QuaternionArbitraryHaarBlockReflection
open YMGap.Continuum.BF4ExactSlabSelectedFaceCanonicalWord
open YMGap.Continuum.SU2QuaternionRatPolyDifferential
open YMGap.Continuum.SU2QuaternionBlockLocality
open YMGap.Continuum.QuaternionHaarSquareCertificate
open YMGap.Continuum.QuaternionHaarUnitScalarSquare
open YMGap.Continuum.QuaternionHaarHeatCertificate (heatPrefix)
open YMGap.Continuum.BF4ExactSlabSymmetricPowerHaarTrace
open YMGap.Continuum.SU2QuaternionFactorizedHaarContraction
open YMGap.Continuum.SU2QuaternionSolidZonalCharacter
open YMGap.Continuum.BF4ExactPhysicalCenteredVacuumHaarResummation (finitePolySum)
open YMGap.Continuum.BF4ExactSlabRetainedHeatHeadComparison (headCutoff)
open YMGap.Continuum.SU2CharacterVacuumHaar (coeffAt)
open YMGap.Continuum.Z4FiniteBoxHeatKernelPacketState (heatKernelPacket coeffAt_heatKernelPacket)
open YMGap.Continuum.SU2QuaternionSpinTwoConditionalHaar (orientedCoordinateQuaternion)
open YMGap.Continuum.SU2QuaternionOrientedWordSelection (word)
open YMGap.Continuum.BF4ExactSlabAllExtentWeightedFactorization (haar_of_coeff_eqv)
open YMGap.Continuum.SU2HaarAlgebra (PE pe_haar pe_mulL pe_mulR pe_comm pe_assoc pe_trans pe_symm
  pe_refl pe_const)

local infix:50 " ≈ " => Q'.eqv

/-! ## 1. Block sides of the box carrier -/

/-- Strict lower half: time label `< H` (spatial and temporal links). -/
def boxLo (H b : Nat) : Bool := decide (decT (2 * H) b < H)
/-- Fixed plane: spatial links at time `H`. -/
def boxFx (H b : Nat) : Bool := decide (decK b ≠ 3 ∧ decT (2 * H) b = H)

theorem reflBlock_dec (H b : Nat) :
    decT (2 * H) (reflBlock (2 * H) b) = reflT (2 * H) (decT (2 * H) b) (decK b) ∧
      decK (reflBlock (2 * H) b) = decK b := by
  obtain ⟨_, h2, h3⟩ := dec_enc (2 * H) (decR (2 * H) b)
    (reflT (2 * H) (decT (2 * H) b) (decK b)) (decK b) (reflT_le (decT_le _ b)) (decK_lt b)
  exact ⟨h2, h3⟩

/-- Constructive half of `Nat.sub_lt_iff_lt_add` (the core iff pulls in `Classical.choice`). -/
private theorem lt_add_of_sub_lt_c {a b c : Nat} (hb : b ≤ a) (h : a - b < c) : a < c + b := by
  have h2 := Nat.add_lt_add_right h b
  rw [Nat.sub_add_cancel hb] at h2
  exact h2

/-- **The box time reflection satisfies the generic site-RP geometry.** -/
theorem boxGeo (R H : Nat) : Geo (timeReflBlocks R H) timeSel (boxLo H) (boxFx H) where
  disj := fun b _ h => by
    have h' := of_decide_eq_true h
    exact decide_eq_false (fun ⟨_, h2⟩ => Nat.ne_of_lt h' h2)
  lo_refl := fun b _ h => by
    have h' : decT (2 * H) (reflBlock (2 * H) b) < H := of_decide_eq_true h
    rw [(reflBlock_dec H b).1] at h'
    have ht := decT_le (2 * H) b
    unfold reflT at h'
    by_cases hk : decK b = 3
    · rw [if_pos hk] at h'
      have hge : H ≤ decT (2 * H) b := by
        by_cases hlt : decT (2 * H) b < 2 * H
        · rw [if_pos hlt] at h'
          have h3 := Nat.succ_le_of_lt (lt_add_of_sub_lt_c (Nat.le_sub_one_of_lt hlt) h')
          rw [Nat.succ_eq_add_one, Nat.sub_one_add_one (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)), Nat.two_mul] at h3
          rw [Nat.two_mul]; exact Nat.le_of_add_le_add_left h3
        · rw [if_neg hlt] at h'; exact absurd (Nat.lt_of_lt_of_le h' (Nat.le_mul_of_pos_left H (by decide))) hlt
      exact ⟨decide_eq_false (Nat.not_lt.mpr hge), decide_eq_false (fun ⟨h1, _⟩ => h1 hk)⟩
    · rw [if_neg hk] at h'
      exact ⟨decide_eq_false (fun hT => Nat.lt_asymm hT (Nat.lt_of_add_lt_add_left (n := H) (by rw [← Nat.two_mul]; exact lt_add_of_sub_lt_c ht h'))),
        decide_eq_false (fun ⟨_, h2⟩ => Nat.lt_irrefl H (by rw [h2, Nat.two_mul, Nat.add_sub_cancel] at h'; exact h'))⟩
  fx_fix := fun b _ h => by
    obtain ⟨hk, ht⟩ := of_decide_eq_true h
    show enc (2 * H) (decR (2 * H) b) (reflT (2 * H) (decT (2 * H) b) (decK b)) (decK b) = b
    have e : reflT (2 * H) (decT (2 * H) b) (decK b) = decT (2 * H) b := by
      unfold reflT; rw [if_neg hk, ht, Nat.two_mul, Nat.add_sub_cancel]
    rw [e]
    exact enc_dec _ b
  fx_sel := fun c _ h => by
    have hk : (c / 4) % 4 ≠ 3 := (of_decide_eq_true h).1
    exact decide_eq_false (fun ⟨h1, _⟩ => hk h1)

theorem Th_eq_Theta (R H : Nat) (p : RatPoly) :
    Th (timeReflBlocks R H) timeSel p = Theta R H p := rfl

/-! ## 2. Link sides -/

theorem bi_sp_dec (N H : Nat) (l : Link) {t : Nat} (ht : t ≤ 2 * H) :
    decT (2 * H) (bi N H (.sp l t)) = t ∧ decK (bi N H (.sp l t)) = Ax.toK l.d := by
  obtain ⟨_, h2, h3⟩ := dec_enc (2 * H) (vIdx N l.v) t (Ax.toK l.d) ht
    (Nat.lt_succ_of_lt (Ax.toK_lt l.d))
  exact ⟨h2, h3⟩

theorem bi_tm_dec (N H : Nat) (v : V3) {t : Nat} (ht : t ≤ 2 * H) :
    decT (2 * H) (bi N H (.tm v t)) = t ∧ decK (bi N H (.tm v t)) = 3 := by
  obtain ⟨_, h2, h3⟩ := dec_enc (2 * H) (vIdx N v) t 3 ht (by decide)
  exact ⟨h2, h3⟩

theorem Ax.toK_ne3 (d : Ax) : Ax.toK d ≠ 3 := Nat.ne_of_lt (Ax.toK_lt d)

/-- Lower-half links live on `boxLo ∪ boxFx` blocks. -/
theorem link_lower {N : Nat} {S : Slab} : ∀ {l : SLink}, SLIn S l → Lower S l →
    (boxLo S.H (bi N S.H l) = true ∨ boxFx S.H (bi N S.H l) = true)
  | .sp l t, ⟨_, ht⟩, hl => by
    have hl' : t ≤ S.H := hl
    obtain ⟨hT, hK⟩ := bi_sp_dec N S.H l ht
    by_cases h : t < S.H
    · exact Or.inl (decide_eq_true (by rw [hT]; exact h))
    · exact Or.inr (decide_eq_true ⟨by rw [hK]; exact Ax.toK_ne3 l.d, by rw [hT]; exact Nat.le_antisymm hl' (Nat.le_of_not_lt h)⟩)
  | .tm v t, ⟨_, ht⟩, hl => by
    have hl' : t + 1 ≤ S.H := hl
    obtain ⟨hT, _⟩ := bi_tm_dec N S.H v (Nat.le_of_lt ht)
    exact Or.inl (decide_eq_true (by rw [hT]; exact hl'))

/-- Face links live on `boxFx` blocks. -/
theorem link_face {N : Nat} {S : Slab} : ∀ {l : SLink}, SLIn S l → Face S l →
    boxFx S.H (bi N S.H l) = true
  | .sp l t, ⟨_, ht⟩, hf => by
    have hf' : t = S.H := hf
    obtain ⟨hT, hK⟩ := bi_sp_dec N S.H l ht
    exact decide_eq_true ⟨by rw [hK]; exact Ax.toK_ne3 l.d, by rw [hT]; exact hf'⟩
  | .tm _ _, _, hf => False.elim hf

/-! ## 3. Locality of plaquette weights -/

structure QLoc (n : Nat) (P : Nat → Prop) (q : PolyQuaternion) : Prop where
  s : BlockLocal n P q.scalar
  i : BlockLocal n P q.iPart
  j : BlockLocal n P q.jPart
  k : BlockLocal n P q.kPart

theorem QLoc.coord {n : Nat} {P : Nat → Prop} {b : Nat} (hb : P b) :
    QLoc n P (PolyQuaternion.coordinateVariable b) := by
  have h : ∀ j, j < 4 → P ((4 * b + j) / 4) := fun j hj => by
    rw [show (4 * b + j) / 4 = b by rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hj, Nat.zero_add]]; exact hb
  exact ⟨BlockLocal.coordinate _ (h 0 (by decide)), BlockLocal.coordinate _ (h 1 (by decide)),
    BlockLocal.coordinate _ (h 2 (by decide)), BlockLocal.coordinate _ (h 3 (by decide))⟩

theorem QLoc.conj {n : Nat} {P : Nat → Prop} {q : PolyQuaternion} (h : QLoc n P q) :
    QLoc n P (PolyQuaternion.conj q) :=
  ⟨h.s, h.i.neg, h.j.neg, h.k.neg⟩

theorem QLoc.mul {n : Nat} {P : Nat → Prop} {q r : PolyQuaternion} (hq : QLoc n P q)
    (hr : QLoc n P r) : QLoc n P (PolyQuaternion.mul q r) :=
  ⟨(hq.s.mul hr.s).add ((hq.i.mul hr.i).add ((hq.j.mul hr.j).add (hq.k.mul hr.k))).neg,
    (hq.s.mul hr.i).add ((hq.i.mul hr.s).add ((hq.j.mul hr.k).add (hq.k.mul hr.j).neg)),
    (hq.s.mul hr.j).add ((hq.j.mul hr.s).add ((hq.k.mul hr.i).add (hq.i.mul hr.k).neg)),
    (hq.s.mul hr.k).add ((hq.k.mul hr.s).add ((hq.i.mul hr.j).add (hq.j.mul hr.i).neg))⟩

theorem QLoc.oriented {n : Nat} {P : Nat → Prop} {b : Nat} (hb : P b) (r : Bool) :
    QLoc n P (orientedCoordinateQuaternion b r) := by
  cases r
  · exact QLoc.coord hb
  · exact (QLoc.coord hb).conj

theorem QLoc.word {n : Nat} {P : Nat → Prop} {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (r0 r1 r2 r3 : Bool) : QLoc n P (word a b c d r0 r1 r2 r3) :=
  (((QLoc.oriented ha r0).mul (QLoc.oriented hb r1)).mul (QLoc.oriented hc r2)).mul
    (QLoc.oriented hd r3)

theorem charSum_local {n : Nat} {P : Nat → Prop} {x : RatPoly} (hx : BlockLocal n P x) :
    ∀ (s : Nat) (cs : List Q'), BlockLocal n P (charSum s cs x)
  | _, [] => fun _ h => nomatch h
  | s, c :: cs => ((hx.character s).smul c).add (charSum_local hx (s + 1) cs)

theorem plaqWord_loc {n N H : Nat} {P : Nat → Prop} :
    ∀ {p : SPlaq}, (∀ l ∈ plaqLinksS p, P (bi N H l)) → QLoc n P (plaqWordS N H p)
  | .sp _ _, h => QLoc.word (h _ m0) (h _ m1) (h _ m2) (h _ m3) _ _ _ _
  | .tm _ _ _, h => QLoc.word (h _ m0) (h _ m1) (h _ m2) (h _ m3) _ _ _ _

theorem plaqWeight_loc {n N H : Nat} {P : Nat → Prop} (cs : List Q') {p : SPlaq}
    (h : ∀ l ∈ plaqLinksS p, P (bi N H l)) : BlockLocal n P (plaqWeightS N H cs p) :=
  charSum_local (plaqWord_loc h).s 0 cs

theorem slabWeight_local {n : Nat} {P : Nat → Prop} (w : SPlaq → RatPoly) :
    ∀ L : List SPlaq, (∀ p ∈ L, BlockLocal n P (w p)) → BlockLocal n P (slabWeight w L)
  | [], _ => BlockLocal.one n P
  | p :: L, h => (h p List.mem_cons_self).mul
      (slabWeight_local w L fun q hq => h q (List.mem_cons_of_mem p hq))

theorem slabWeight_append (n : Nat) (w : SPlaq → RatPoly) :
    ∀ L M : List SPlaq, PE n (slabWeight w (L ++ M)) (polyMul (slabWeight w L) (slabWeight w M))
  | [], M => pe_symm n (pe_const n 1 (Q'.eqv_refl 1) (slabWeight w M))
  | p :: L, M => pe_trans n (pe_mulL n (w p) (slabWeight_append n w L M))
      (pe_symm n (pe_assoc n (w p) (slabWeight w L) (slabWeight w M)))

/-! ## 4. Heat-kernel face certificates (SOS via the character expansion) -/

theorem map_congr_range' {f g : Nat → Q'} : ∀ (a m : Nat),
    (∀ s, a ≤ s → s < a + m → f s = g s) → (List.range' a m).map f = (List.range' a m).map g
  | _, 0, _ => rfl
  | a, m + 1, h => by
    show f a :: (List.range' (a + 1) m).map f = g a :: (List.range' (a + 1) m).map g
    rw [h a (Nat.le_refl a) (Nat.lt_add_of_pos_right (Nat.succ_pos m)),
      map_congr_range' (a + 1) m (fun s h1 h2 => h s (Nat.le_of_succ_le h1) (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (by rw [Nat.add_assoc, Nat.add_comm 1 m]))))]

/-- The box character sum with heat coefficients is the repo heat prefix. -/
theorem charSum_heat (w : Q') (K : Nat) (x : RatPoly) :
    charSum 0 (heatCs w K) x = heatPrefix w K x := by
  unfold heatPrefix heatCs
  rw [List.range_eq_range', fps_charSum]
  rw [map_congr_range' 0 (K + 1) (fun s _ h => coeffAt_heatKernelPacket (by rw [Nat.zero_add] at h; exact h))]

theorem oriented_supported {n b : Nat} (hb : b < n) (r : Bool) :
    Supported n (orientedCoordinateQuaternion b r) := by
  cases r
  · exact Supported.coordinate hb
  · exact (Supported.coordinate hb).conj

theorem oriented_norm {n b : Nat} (hb : b < n) (r : Bool) :
    HaarCarrierEqv n (polyQuaternionNorm (orientedCoordinateQuaternion b r)) polyOne := by
  cases r
  · exact haarNorm_coordinate hb
  · exact HaarCarrierEqv.trans (RatPolyCoeffEqv.haarCarrier (polyQuaternionNorm_conj _))
      (haarNorm_coordinate hb)

theorem word_supported {n a b c d : Nat} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (r0 r1 r2 r3 : Bool) : Supported n (word a b c d r0 r1 r2 r3) :=
  (((oriented_supported ha r0).mul (oriented_supported hb r1)).mul
    (oriented_supported hc r2)).mul (oriented_supported hd r3)

theorem word_norm {n a b c d : Nat} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (r0 r1 r2 r3 : Bool) : HaarCarrierEqv n (polyQuaternionNorm (word a b c d r0 r1 r2 r3)) polyOne :=
  haarNorm_mul (haarNorm_mul (haarNorm_mul (oriented_norm ha r0) (oriented_norm hb r1))
    (oriented_norm hc r2)) (oriented_norm hd r3)

section Slab

variable {N : Nat} {S : Slab} (hN : S.B.hi.x < N ∧ S.B.hi.y < N ∧ S.B.hi.z < N)
include hN

theorem plaqWord_supported {p : SPlaq} (hp : SPIn S p) : Supported (NB N S.H) (plaqWordS N S.H p) := by
  have hin := plaqLinksS_in hp
  cases p with
  | sp q t =>
    exact word_supported (bi_lt hN (hin _ m0)) (bi_lt hN (hin _ m1))
      (bi_lt hN (hin _ m2)) (bi_lt hN (hin _ m3)) _ _ _ _
  | tm v d t =>
    exact word_supported (bi_lt hN (hin _ m0)) (bi_lt hN (hin _ m1))
      (bi_lt hN (hin _ m2)) (bi_lt hN (hin _ m3)) _ _ _ _

theorem plaqWord_norm {p : SPlaq} (hp : SPIn S p) :
    HaarCarrierEqv (NB N S.H) (polyQuaternionNorm (plaqWordS N S.H p)) polyOne := by
  have hin := plaqLinksS_in hp
  cases p with
  | sp q t =>
    exact word_norm (bi_lt hN (hin _ m0)) (bi_lt hN (hin _ m1))
      (bi_lt hN (hin _ m2)) (bi_lt hN (hin _ m3)) _ _ _ _
  | tm v d t =>
    exact word_norm (bi_lt hN (hin _ m0)) (bi_lt hN (hin _ m1))
      (bi_lt hN (hin _ m2)) (bi_lt hN (hin _ m3)) _ _ _ _

/-- **Per-plaquette heat certificate**: `w_p` is an explicit Haar sum of squares. -/
def plaqCert {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (K : Nat) (hK : headCutoff w ≤ K)
    {p : SPlaq} (hp : SPIn S p) : Certificate (NB N S.H) (plaqWeightS N S.H (heatCs w K) p) := by
  unfold plaqWeightS
  rw [charSum_heat]
  exact YMGap.Continuum.QuaternionHaarAllNomeHeatCertificate.prefixCertificate hw0 hw1
    (plaqWord_supported hN hp) (plaqWord_norm hN hp) K hK

/-- **Product certificate** for any in-slab plaquette list. -/
def weightCert {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (K : Nat) (hK : headCutoff w ≤ K) :
    ∀ P : List SPlaq, (∀ p ∈ P, SPIn S p) →
      Certificate (NB N S.H) (slabWilsonWeight N S.H (heatCs w K) P)
  | [], _ => .one _
  | p :: P, h => (plaqCert hN hw0 hw1 K hK (h p List.mem_cons_self)).mul
      (weightCert hw0 hw1 K hK P fun q hq => h q (List.mem_cons_of_mem p hq))

/-! ## 5. Weight factorisation -/

/-- `Θ(Π_{Pl} w_p) ~ Π_{θ Pl} w_p` in Haar context. -/
theorem theta_lower (cs : List Q') {Pl : List SPlaq} (hin : ∀ p ∈ Pl, SPIn S p) :
    HC (NB N S.H) (Theta (N * N * N) S.H (slabWilsonWeight N S.H cs Pl))
      (slabWilsonWeight N S.H cs (Pl.map (reflP S))) := by
  unfold slabWilsonWeight
  refine HC.trans (HC.of_prefix (Theta_slabWeight _ _ _ Pl) (Theta_supported _ _ _)
    (slabWeight_sup _ Pl fun p _ => Theta_supported _ _ _)) ?_
  rw [slabWeight_map]
  exact slabWeight_HC _ (fun p => plaqWeightS N S.H cs (reflP S p)) Pl
    (fun p hp => plaq_reflect hN cs (hin p hp)) (fun p _ => Theta_supported _ _ _)
    (fun p hp => plaqWeightS_sup hN cs (reflP_in (hin p hp)))

omit hN in
theorem lower_weight_local (cs : List Q') {Pl : List SPlaq}
    (hPl : ∀ p ∈ Pl, SPIn S p ∧ PLower S p) :
    LOne (n := NB N S.H) (boxLo S.H) (boxFx S.H) (slabWilsonWeight N S.H cs Pl) :=
  slabWeight_local _ Pl fun p hp => plaqWeight_loc cs fun l hl =>
    link_lower (plaqLinksS_in (hPl p hp).1 l hl) (plaqLinksS_lower (hPl p hp).2 l hl)

omit hN in
theorem face_weight_local (cs : List Q') {Pf : List SPlaq}
    (hPf : ∀ p ∈ Pf, SPIn S p ∧ PFaceS S p) :
    LFx (n := NB N S.H) (boxFx S.H) (slabWilsonWeight N S.H cs Pf) :=
  slabWeight_local _ Pf fun p hp => plaqWeight_loc cs fun l hl =>
    link_face (plaqLinksS_in (hPf p hp).1 l hl) (plaqLinksS_face (hPf p hp).2 l hl)

end Slab

/-! ## 6. Anisotropic window reflection positivity -/

/-- Admissible observables: supported polynomials in the lower-half link variables
(time label `< H`, plus spatial links at time `H`). -/
def BoxAdm (N H : Nat) (F : RatPoly) : Prop :=
  SupportedQuaternionBlocks (NB N H) F ∧ LOne (n := NB N H) (boxLo H) (boxFx H) F

private theorem reorder1 (a b c d e : RatPoly) :
    RatPolyCoeffEqv (polyMul (polyMul a b) (polyMul c (polyMul d e)))
      (polyMul (polyMul (polyMul a b) (polyMul c e)) d) :=
  coeffEvalExpr_eqv_of_normalize_eq
    (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4))))
    (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 4))) (.var 3)) (by decide)
    (fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => e)

private theorem reorder2 (a b c d e : RatPoly) :
    RatPolyCoeffEqv (polyMul (polyMul (polyMul a b) (polyMul c e)) d)
      (polyMul (polyMul (polyMul a d) (polyMul b c)) e) :=
  coeffEvalExpr_eqv_of_normalize_eq
    (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 4))) (.var 3))
    (.mul (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)) (by decide)
    (fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => e)

/-- **Anisotropic reflection positivity** (core form, weight `lower × θ(lower) × face`).
The lower/reflected plaquettes carry ARBITRARY character coefficients `cs` (no sign
condition); only the face plaquettes need the heat-kernel coefficients (SOS). -/
theorem box_window_rp_core {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (K : Nat)
    (hK : headCutoff w ≤ K) {N : Nat} {S : Slab}
    (hN : S.B.hi.x < N ∧ S.B.hi.y < N ∧ S.B.hi.z < N) (cs : List Q') (Pl Pf : List SPlaq)
    (hPl : ∀ p ∈ Pl, SPIn S p ∧ PLower S p) (hPf : ∀ p ∈ Pf, SPIn S p ∧ PFaceS S p)
    (F : RatPoly) (hF : BoxAdm N S.H F) :
    (0 : Q') ≤ quaternionHaar (NB N S.H) (polyMul (polyMul (Theta (N * N * N) S.H F) F)
      (polyMul (slabWilsonWeight N S.H cs Pl)
        (polyMul (slabWilsonWeight N S.H cs (Pl.map (reflP S)))
          (slabWilsonWeight N S.H (heatCs w K) Pf)))) := by
  let n := NB N S.H
  let R := N * N * N
  let A := slabWilsonWeight N S.H cs Pl
  let Ar := slabWilsonWeight N S.H cs (Pl.map (reflP S))
  let Wf := slabWilsonWeight N S.H (heatCs w K) Pf
  let TF := Theta R S.H F
  let TA := Theta R S.H A
  have hFs := hF.1
  have hAs : SupportedQuaternionBlocks n A :=
    slabWilsonWeight_sup hN cs fun p hp => (hPl p hp).1
  have hWf : SupportedQuaternionBlocks n Wf :=
    slabWilsonWeight_sup hN (heatCs w K) fun p hp => (hPf p hp).1
  have hQ : SupportedQuaternionBlocks n (polyMul (polyMul TF F) (polyMul A Wf)) :=
    supported_polyMul (supported_polyMul (Theta_supported _ _ _) hFs) (supported_polyMul hAs hWf)
  -- the generic RP applied to p = F·A with the face weight
  have hg := grp (boxGeo R S.H) (polyMul F A) Wf (hF.2.mul (lower_weight_local cs hPl))
    (supported_polyMul hFs hAs) hWf (face_weight_local (heatCs w K) hPf)
    (weightCert hN hw0 hw1 K hK Pf fun p hp => (hPf p hp).1)
  rw [Th_eq_Theta] at hg
  have e5 : quaternionHaar n (polyMul (polyMul (Theta R S.H (polyMul F A)) (polyMul F A)) Wf) ≈
      quaternionHaar n (polyMul (polyMul (polyMul TF TA) (polyMul F A)) Wf) :=
    quaternionHaar_prefixPolynomialEqv n
      (QuaternionPrefixPolynomialEqv.mul (QuaternionPrefixPolynomialEqv.mul
        (Theta_mul_prefix R S.H F A) (QuaternionPrefixPolynomialEqv.refl n _))
        (QuaternionPrefixPolynomialEqv.refl n Wf))
      (supported_polyMul (supported_polyMul (Theta_supported _ _ _)
        (supported_polyMul hFs hAs)) hWf)
      (supported_polyMul (supported_polyMul (supported_polyMul (Theta_supported _ _ _)
        (Theta_supported _ _ _)) (supported_polyMul hFs hAs)) hWf)
  have e3 := theta_lower hN cs (fun p hp => (hPl p hp).1) _ hQ
  have chain : quaternionHaar n (polyMul (polyMul TF F) (polyMul A (polyMul Ar Wf))) ≈
      quaternionHaar n (polyMul (polyMul (Theta R S.H (polyMul F A)) (polyMul F A)) Wf) :=
    Q'.eqv_trans _ _ _ (haar_of_coeff_eqv n (reorder1 TF F A Ar Wf))
      (Q'.eqv_trans _ _ _ (Q'.eqv_symm e3)
        (Q'.eqv_trans _ _ _ (haar_of_coeff_eqv n (reorder2 TF F A TA Wf)) (Q'.eqv_symm e5)))
  exact Q'.le_trans' _ _ _ hg (Q'.ge_of_eqv chain)

/-- Window positivity is invariant under Haar-product-equivalent weights. -/
theorem windowForm_weight_pe {R H : Nat} {W W' F : RatPoly} (h : PE (R * (2 * H + 1) * 4) W W') :
    windowForm R H W F F ≈ windowForm R H W' F F :=
  pe_haar _ (pe_mulL _ _ h)

/-- **Anisotropic window reflection positivity on `B × [0,2H]`** with heat-kernel
character weights: weight `Π_{Pl} w_p · Π_{θ Pl} w_p · Π_{Pf} w_p` for any lower plaquette
list `Pl` and any face plaquette list `Pf`; the box `S.B` and `S.H` are independent. -/
theorem box_window_rp {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (K : Nat)
    (hK : headCutoff w ≤ K) {N : Nat} {S : Slab}
    (hN : S.B.hi.x < N ∧ S.B.hi.y < N ∧ S.B.hi.z < N) (Pl Pf : List SPlaq)
    (hPl : ∀ p ∈ Pl, SPIn S p ∧ PLower S p) (hPf : ∀ p ∈ Pf, SPIn S p ∧ PFaceS S p) :
    WindowReflectionPositivity_OPEN (N * N * N) S.H
      (slabWilsonWeight N S.H (heatCs w K) (Pl ++ Pl.map (reflP S) ++ Pf)) (BoxAdm N S.H) := by
  intro F hF
  have hpe : PE (NB N S.H) (slabWilsonWeight N S.H (heatCs w K) (Pl ++ Pl.map (reflP S) ++ Pf))
      (polyMul (slabWilsonWeight N S.H (heatCs w K) Pl)
        (polyMul (slabWilsonWeight N S.H (heatCs w K) (Pl.map (reflP S)))
          (slabWilsonWeight N S.H (heatCs w K) Pf))) :=
    pe_trans _ (slabWeight_append _ _ _ _)
      (pe_trans _ (pe_mulR _ _ (slabWeight_append _ _ _ _)) (pe_assoc _ _ _ _))
  exact Q'.le_trans' _ _ _ (box_window_rp_core hw0 hw1 K hK hN (heatCs w K) Pl Pf hPl hPf F hF)
    (Q'.ge_of_eqv (windowForm_weight_pe hpe))

/-! ## 7. The full slab Wilson weight -/

theorem reflP_upper {S : Slab} : ∀ {p : SPlaq}, SPIn S p → PUpper S p → PLower S (reflP S p)
  | .sp _ t, ⟨_, ht⟩, hu => by
    have hu' : S.H ≤ t := hu
    show 2 * S.H - t ≤ S.H
    exact Nat.sub_le_of_le_add (by rw [Nat.two_mul]; exact Nat.add_le_add_left hu' _)
  | .tm _ _ t, ⟨_, ht⟩, hu => by
    have hu' : S.H ≤ t := hu
    show 2 * S.H - t - 1 + 1 ≤ S.H
    rw [Nat.sub_one_add_one (Nat.pos_iff_ne_zero.mp (Nat.sub_pos_of_lt ht))]
    exact Nat.sub_le_of_le_add (by rw [Nat.two_mul]; exact Nat.add_le_add_left hu' _)

theorem reflP_nonface {S : Slab} {p : SPlaq} (hp : SPIn S p) (hf : ¬ PFaceS S p) :
    ¬ PFaceS S (reflP S p) := fun h => by
  have e := reflP_face h
  rw [reflP_reflP hp] at e
  rw [← e] at h
  exact hf h

theorem lowerOff_mem {S : Slab} {U : List SPlaq} {p : SPlaq} (h : p ∈ splaqsLowerOff U S) :
    p ∈ U ∧ SPIn S p ∧ PLower S p ∧ ¬ PFaceS S p := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨h1, of_decide_eq_true h2⟩

theorem upperOff_mem {S : Slab} {U : List SPlaq} {p : SPlaq} (h : p ∈ splaqsUpperOff U S) :
    p ∈ U ∧ SPIn S p ∧ PUpper S p ∧ ¬ PFaceS S p := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨h1, of_decide_eq_true h2⟩

theorem face_mem {S : Slab} {U : List SPlaq} {p : SPlaq} (h : p ∈ splaqsFace U S) :
    SPIn S p ∧ PFaceS S p :=
  of_decide_eq_true (List.mem_filter.mp h).2

/-- In a reflection-closed duplicate-free universe, `θ` maps the strict lower plaquettes
onto the strict upper ones. -/
theorem lowerOff_reflect_perm {S : Slab} {U : List SPlaq} (hnd : U.Nodup)
    (hcl : ∀ p ∈ U, SPIn S p → reflP S p ∈ U) :
    ((splaqsLowerOff U S).map (reflP S)).Perm (splaqsUpperOff U S) := by
  apply YMGap.Continuum.Z4CanonicalPolymerUniverse.perm_of_nodup_mem_iff
  · apply YMGap.Continuum.CayleyPruferInjection.nodup_map_of_injOn _ _ (hnd.filter _)
    intro a ha b hb hab
    rw [← reflP_reflP (lowerOff_mem ha).2.1, ← reflP_reflP (lowerOff_mem hb).2.1, hab]
  · exact hnd.filter _
  · intro x
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hU, hin, hl, hf⟩ := lowerOff_mem hp
      exact List.mem_filter.mpr ⟨hcl p hU hin, decide_eq_true
        ⟨reflP_in hin, reflP_lower hin hl, reflP_nonface hin hf⟩⟩
    · intro h
      obtain ⟨hU, hin, hu, hf⟩ := upperOff_mem h
      refine List.mem_map.mpr ⟨reflP S x, List.mem_filter.mpr ⟨hcl x hU hin, decide_eq_true
        ⟨reflP_in hin, reflP_upper hin hu, reflP_nonface hin hf⟩⟩, reflP_reflP hin⟩

/-- **Anisotropic window reflection positivity for the full slab Wilson weight**
(heat-kernel character weights) of any reflection-closed duplicate-free plaquette
universe `U`, on `B × [0,2H]` with `B` and `H` independent. -/
theorem box_window_rp_slab {w : Q'} (hw0 : (0 : Q') < w) (hw1 : w < (1 : Q')) (K : Nat)
    (hK : headCutoff w ≤ K) {N : Nat} {S : Slab}
    (hN : S.B.hi.x < N ∧ S.B.hi.y < N ∧ S.B.hi.z < N) (U : List SPlaq) (hnd : U.Nodup)
    (hcl : ∀ p ∈ U, SPIn S p → reflP S p ∈ U) :
    WindowReflectionPositivity_OPEN (N * N * N) S.H
      (slabWilsonWeight N S.H (heatCs w K) (splaqsOf U S)) (BoxAdm N S.H) := by
  intro F hF
  have hperm : (splaqsOf U S).Perm (splaqsLowerOff U S ++ (splaqsLowerOff U S).map (reflP S) ++
      splaqsFace U S) :=
    (slab_plaq_partition_perm S U).trans
      (((lowerOff_reflect_perm hnd hcl).symm.append_left _).append_right _)
  exact Q'.le_trans' _ _ _
    (box_window_rp hw0 hw1 K hK hN _ _ (fun p hp => ⟨(lowerOff_mem hp).2.1, (lowerOff_mem hp).2.2.1⟩)
      (fun p hp => face_mem hp) F hF)
    (Q'.le_of_eqv (windowForm_weight_pe (slabWeight_perm_pe _ _ hperm.symm)))

end YMGap.RG.BoxRP

#check @YMGap.RG.BoxRP.boxGeo
#check @YMGap.RG.BoxRP.box_window_rp_core
#check @YMGap.RG.BoxRP.box_window_rp
#check @YMGap.RG.BoxRP.box_window_rp_slab
#print axioms YMGap.RG.BoxRP.boxGeo
#print axioms YMGap.RG.BoxRP.reflBlock_dec
#print axioms YMGap.RG.BoxRP.Th_eq_Theta
#print axioms YMGap.RG.BoxRP.bi_sp_dec
#print axioms YMGap.RG.BoxRP.bi_tm_dec
#print axioms YMGap.RG.BoxRP.link_lower
#print axioms YMGap.RG.BoxRP.link_face
#print axioms YMGap.RG.BoxRP.QLoc.coord
#print axioms YMGap.RG.BoxRP.QLoc.mul
#print axioms YMGap.RG.BoxRP.QLoc.word
#print axioms YMGap.RG.BoxRP.charSum_local
#print axioms YMGap.RG.BoxRP.plaqWord_loc
#print axioms YMGap.RG.BoxRP.plaqWeight_loc
#print axioms YMGap.RG.BoxRP.slabWeight_local
#print axioms YMGap.RG.BoxRP.slabWeight_append
#print axioms YMGap.RG.BoxRP.map_congr_range'
#print axioms YMGap.RG.BoxRP.charSum_heat
#print axioms YMGap.RG.BoxRP.oriented_supported
#print axioms YMGap.RG.BoxRP.oriented_norm
#print axioms YMGap.RG.BoxRP.word_supported
#print axioms YMGap.RG.BoxRP.word_norm
#print axioms YMGap.RG.BoxRP.plaqWord_supported
#print axioms YMGap.RG.BoxRP.plaqWord_norm
#print axioms YMGap.RG.BoxRP.plaqCert
#print axioms YMGap.RG.BoxRP.weightCert
#print axioms YMGap.RG.BoxRP.theta_lower
#print axioms YMGap.RG.BoxRP.lower_weight_local
#print axioms YMGap.RG.BoxRP.face_weight_local
#print axioms YMGap.RG.BoxRP.BoxAdm
#print axioms YMGap.RG.BoxRP.box_window_rp_core
#print axioms YMGap.RG.BoxRP.windowForm_weight_pe
#print axioms YMGap.RG.BoxRP.box_window_rp
#print axioms YMGap.RG.BoxRP.reflP_upper
#print axioms YMGap.RG.BoxRP.reflP_nonface
#print axioms YMGap.RG.BoxRP.lowerOff_reflect_perm
#print axioms YMGap.RG.BoxRP.box_window_rp_slab
