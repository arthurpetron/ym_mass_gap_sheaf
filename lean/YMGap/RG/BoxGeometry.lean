/-
**G1 — anisotropic boxes, faces, halves, and the gluing tree of `(W,W,W)`.**

Finite lattice geometry for the pinned-half reduction (R1), as NEW definitions
(no existing file touched).  A box is `[lo, hi] ⊂ ℕ³` with independent extents
(`a, b, c` = `hi − lo` per axis), so the anisotropic boxes of the pinned-half
audit are first-class.

* `V3`, `Ax` — points of `ℕ³` and the three axes; `Box` with `lo hi : V3`.
* `Link` (`v`, direction `d`), `Plaq` (`v`, plane `p ∈ {xy, xz, yz}`), and the
  membership predicates `LIn`, `PIn`; `plaqLinks` (the 4 boundary links).
* `left B i n`, `right B i n` — the two halves of `B` cut by the plane `x_i = n`;
  `LFace B i n` / `PFace B i n` — links / plaquettes lying in that face `Σ`.
* Theorems: link and plaquette split (`lin_split`, `pin_split`), overlap = face
  (`lin_both`, `pin_both`), plaquette links stay in the box / in the face
  (`plaqLinks_in`, `plaqLinks_face`).
* `GTree`, `ValidTree`, `dyTree` (dyadic halving, cut at `lo + ⌊ext/2⌋`),
  `cubeTree W`; `cubeTree_valid`, `cubeTree_box`, `cubeTree_unitLeaves`.

Mathlib-free; axioms ⊆ {propext, Quot.sound}.  U(1)-true (pure geometry).
-/

namespace YMGap.RG.Box3

inductive Ax where
  | a0 | a1 | a2
  deriving DecidableEq, Repr

structure V3 where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def V3.get (v : V3) : Ax → Nat
  | .a0 => v.x
  | .a1 => v.y
  | .a2 => v.z

def V3.set (v : V3) : Ax → Nat → V3
  | .a0, n => ⟨n, v.y, v.z⟩
  | .a1, n => ⟨v.x, n, v.z⟩
  | .a2, n => ⟨v.x, v.y, n⟩

/-- `v + e_i`. -/
def V3.bump (v : V3) (i : Ax) : V3 := v.set i (v.get i + 1)

theorem V3.get_set (v : V3) (i j : Ax) (n : Nat) :
    (v.set i n).get j = if j = i then n else v.get j := by
  cases i <;> cases j <;> rfl

structure Box where
  lo : V3
  hi : V3
  deriving DecidableEq, Repr

/-- Extent of `B` along axis `i`. -/
def Box.ext (B : Box) (i : Ax) : Nat := B.hi.get i - B.lo.get i

def Box.Valid (B : Box) : Prop := ∀ i, B.lo.get i ≤ B.hi.get i

/-- The anisotropic box `[0,a]×[0,b]×[0,c]`. -/
def box (a b c : Nat) : Box := ⟨⟨0, 0, 0⟩, ⟨a, b, c⟩⟩

/-- The cube `(W,W,W)`. -/
def cube (W : Nat) : Box := box W W W

theorem Ax.forall_iff (P : Ax → Prop) : (∀ i, P i) ↔ P .a0 ∧ P .a1 ∧ P .a2 :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h0, h1, h2⟩ i => by cases i <;> assumption⟩

instance (P : Ax → Prop) [DecidablePred P] : Decidable (∀ i, P i) :=
  decidable_of_iff _ (Ax.forall_iff P).symm

def VIn (B : Box) (v : V3) : Prop := ∀ i, B.lo.get i ≤ v.get i ∧ v.get i ≤ B.hi.get i

instance (B : Box) (v : V3) : Decidable (VIn B v) := by unfold VIn; exact inferInstance

structure Link where
  v : V3
  d : Ax
  deriving DecidableEq, Repr

/-- Plaquette planes. -/
inductive PD where
  | xy | xz | yz
  deriving DecidableEq, Repr

def PD.fst : PD → Ax
  | .xy => .a0
  | .xz => .a0
  | .yz => .a1

def PD.snd : PD → Ax
  | .xy => .a1
  | .xz => .a2
  | .yz => .a2

structure Plaq where
  v : V3
  p : PD
  deriving DecidableEq, Repr

def LIn (B : Box) (l : Link) : Prop := VIn B l.v ∧ l.v.get l.d < B.hi.get l.d

def PIn (B : Box) (q : Plaq) : Prop :=
  VIn B q.v ∧ q.v.get q.p.fst < B.hi.get q.p.fst ∧ q.v.get q.p.snd < B.hi.get q.p.snd

instance (B : Box) (l : Link) : Decidable (LIn B l) := by unfold LIn; exact inferInstance
instance (B : Box) (q : Plaq) : Decidable (PIn B q) := by unfold PIn; exact inferInstance

/-- The four boundary links of a plaquette. -/
def plaqLinks (q : Plaq) : List Link :=
  [⟨q.v, q.p.fst⟩, ⟨q.v.bump q.p.fst, q.p.snd⟩, ⟨q.v.bump q.p.snd, q.p.fst⟩, ⟨q.v, q.p.snd⟩]

/-! ## Halves and the face `Σ = {x_i = n}` -/

def left (B : Box) (i : Ax) (n : Nat) : Box := ⟨B.lo, B.hi.set i n⟩
def right (B : Box) (i : Ax) (n : Nat) : Box := ⟨B.lo.set i n, B.hi⟩

/-- `Cut B i n`: the plane `x_i = n` meets `B` (`lo_i ≤ n ≤ hi_i`). -/
def Cut (B : Box) (i : Ax) (n : Nat) : Prop := B.lo.get i ≤ n ∧ n ≤ B.hi.get i

/-- Links of `B` lying in the face `Σ`. -/
def LFace (B : Box) (i : Ax) (n : Nat) (l : Link) : Prop := LIn B l ∧ l.d ≠ i ∧ l.v.get i = n

/-- Plaquettes of `B` lying in the face `Σ`. -/
def PFace (B : Box) (i : Ax) (n : Nat) (q : Plaq) : Prop :=
  PIn B q ∧ q.p.fst ≠ i ∧ q.p.snd ≠ i ∧ q.v.get i = n

instance (B : Box) (i : Ax) (n : Nat) (l : Link) : Decidable (LFace B i n l) := by
  unfold LFace; exact inferInstance
instance (B : Box) (i : Ax) (n : Nat) (q : Plaq) : Decidable (PFace B i n q) := by
  unfold PFace; exact inferInstance

theorem vin_iff (B : Box) (v : V3) : VIn B v ↔
    (B.lo.x ≤ v.x ∧ v.x ≤ B.hi.x) ∧ (B.lo.y ≤ v.y ∧ v.y ≤ B.hi.y) ∧
      (B.lo.z ≤ v.z ∧ v.z ≤ B.hi.z) := Ax.forall_iff _

theorem cut_iff (B : Box) (i : Ax) (n : Nat) : Cut B i n ↔ B.lo.get i ≤ n ∧ n ≤ B.hi.get i :=
  Iff.rfl


theorem lin_split {B : Box} {i : Ax} {n : Nat} (hc : Cut B i n) (l : Link) :
    LIn B l ↔ LIn (left B i n) l ∨ LIn (right B i n) l := by
  obtain ⟨⟨x, y, z⟩, d⟩ := l
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  simp only [Cut] at hc
  constructor
  · intro h
    by_cases hh : V3.get ⟨x, y, z⟩ i < n
    · left
      cases i <;> cases d <;>
        simp only [LIn, vin_iff, left, right, V3.get, V3.set] at * <;> (try and_intros) <;> omega
    · right
      cases i <;> cases d <;>
        simp only [LIn, vin_iff, left, right, V3.get, V3.set] at * <;> (try and_intros) <;> omega
  · intro h
    rcases h with h | h <;> cases i <;> cases d <;>
      simp only [LIn, vin_iff, left, right, V3.get, V3.set] at * <;> (try and_intros) <;> omega

theorem lin_both {B : Box} {i : Ax} {n : Nat} (l : Link) :
    LIn (left B i n) l ∧ LIn (right B i n) l ↔ LFace B i n l := by
  obtain ⟨⟨x, y, z⟩, d⟩ := l
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  constructor <;> intro h <;> cases i <;> cases d <;>
    simp only [LFace, LIn, vin_iff, left, right, V3.get, V3.set, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and, and_true, not_true_eq_false, false_and, and_false] at * <;>
    (try and_intros) <;> omega

theorem pin_split {B : Box} {i : Ax} {n : Nat} (hc : Cut B i n) (q : Plaq) :
    PIn B q ↔ PIn (left B i n) q ∨ PIn (right B i n) q := by
  obtain ⟨⟨x, y, z⟩, p⟩ := q
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  simp only [Cut] at hc
  constructor
  · intro h
    by_cases hh : V3.get ⟨x, y, z⟩ i < n
    · left
      cases i <;> cases p <;>
        simp only [PIn, vin_iff, left, right, V3.get, V3.set, PD.fst, PD.snd] at * <;>
        (try and_intros) <;> omega
    · right
      cases i <;> cases p <;>
        simp only [PIn, vin_iff, left, right, V3.get, V3.set, PD.fst, PD.snd] at * <;>
        (try and_intros) <;> omega
  · intro h
    rcases h with h | h <;> cases i <;> cases p <;>
      simp only [PIn, vin_iff, left, right, V3.get, V3.set, PD.fst, PD.snd] at * <;>
      (try and_intros) <;> omega

theorem pin_both {B : Box} {i : Ax} {n : Nat} (q : Plaq) :
    PIn (left B i n) q ∧ PIn (right B i n) q ↔ PFace B i n q := by
  obtain ⟨⟨x, y, z⟩, p⟩ := q
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  constructor <;> intro h <;> cases i <;> cases p <;>
    simp only [PFace, PIn, vin_iff, left, right, V3.get, V3.set, PD.fst, PD.snd, ne_eq,
      reduceCtorEq, not_false_eq_true, true_and, and_true, not_true_eq_false, false_and,
      and_false] at * <;> (try and_intros) <;> omega

/-- The halves are sub-boxes. -/
theorem lin_left_sub {B : Box} {i : Ax} {n : Nat} (hc : Cut B i n) {l : Link}
    (h : LIn (left B i n) l) : LIn B l := (lin_split hc l).mpr (Or.inl h)

theorem lin_right_sub {B : Box} {i : Ax} {n : Nat} (hc : Cut B i n) {l : Link}
    (h : LIn (right B i n) l) : LIn B l := (lin_split hc l).mpr (Or.inr h)

theorem plaqLinks_in {B : Box} {q : Plaq} (h : PIn B q) : ∀ l ∈ plaqLinks q, LIn B l := by
  obtain ⟨⟨x, y, z⟩, p⟩ := q
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  intro l hl
  cases p <;>
    simp only [plaqLinks, PD.fst, PD.snd, V3.bump, V3.get, V3.set, List.mem_cons,
      List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl <;>
    simp only [PIn, LIn, vin_iff, V3.get, PD.fst, PD.snd] at * <;> (try and_intros) <;> omega

theorem plaqLinks_face {B : Box} {i : Ax} {n : Nat} {q : Plaq} (h : PFace B i n q) :
    ∀ l ∈ plaqLinks q, LFace B i n l := by
  obtain ⟨⟨x, y, z⟩, p⟩ := q
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  intro l hl
  cases i <;> cases p <;>
    simp only [plaqLinks, PD.fst, PD.snd, V3.bump, V3.get, V3.set, List.mem_cons,
      List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl <;>
    simp only [PFace, LFace, PIn, LIn, vin_iff, V3.get, PD.fst, PD.snd, ne_eq,
      reduceCtorEq, not_false_eq_true, true_and, and_true, not_true_eq_false, false_and,
      and_false, false_implies, implies_true] at * <;> (try and_intros) <;> omega

/-- A plaquette of the left half that is not in `Σ` is not in the right half. -/
theorem pin_left_not_right {B : Box} {i : Ax} {n : Nat} {q : Plaq}
    (h : PIn (left B i n) q) (hn : ¬ PFace B i n q) : ¬ PIn (right B i n) q :=
  fun hr => hn ((pin_both q).mp ⟨h, hr⟩)

/-! ## Gluing trees -/

inductive GTree where
  | leaf (B : Box)
  | node (B : Box) (i : Ax) (n : Nat) (l r : GTree)
  deriving Repr

def GTree.box : GTree → Box
  | .leaf B => B
  | .node B _ _ _ _ => B

def GTree.leaves : GTree → List Box
  | .leaf B => [B]
  | .node _ _ _ l r => l.leaves ++ r.leaves

/-- Every internal node cuts its box strictly inside, and its children are exactly
the two halves. -/
def ValidTree : GTree → Prop
  | .leaf B => B.Valid
  | .node B i n l r =>
      B.Valid ∧ B.lo.get i < n ∧ n < B.hi.get i ∧ l.box = left B i n ∧ r.box = right B i n ∧
        ValidTree l ∧ ValidTree r

def UnitLeaves (t : GTree) : Prop := ∀ B ∈ t.leaves, ∀ i, B.ext i ≤ 1

/-- First axis with extent `≥ 2`. -/
def splitAxis (B : Box) : Option Ax :=
  if 2 ≤ B.ext .a0 then some .a0
  else if 2 ≤ B.ext .a1 then some .a1
  else if 2 ≤ B.ext .a2 then some .a2
  else none

/-- Midpoint cut `lo + ⌊ext/2⌋`. -/
def mid (B : Box) (i : Ax) : Nat := B.lo.get i + B.ext i / 2

/-- Dyadic halving tree with fuel. -/
def dyTree : Nat → Box → GTree
  | 0, B => .leaf B
  | f + 1, B =>
      match splitAxis B with
      | none => .leaf B
      | some i => .node B i (mid B i) (dyTree f (left B i (mid B i))) (dyTree f (right B i (mid B i)))

def sumExt (B : Box) : Nat := B.ext .a0 + B.ext .a1 + B.ext .a2

/-- The gluing tree of the cube `(W,W,W)`. -/
def cubeTree (W : Nat) : GTree := dyTree (3 * W) (cube W)

theorem dyTree_box : ∀ f B, (dyTree f B).box = B
  | 0, _ => rfl
  | f + 1, B => by
    unfold dyTree
    cases splitAxis B <;> rfl

theorem splitAxis_some {B : Box} {i : Ax} (h : splitAxis B = some i) : 2 ≤ B.ext i := by
  unfold splitAxis at h
  by_cases h0 : 2 ≤ B.ext .a0
  · rw [if_pos h0] at h; cases h; exact h0
  · rw [if_neg h0] at h
    by_cases h1 : 2 ≤ B.ext .a1
    · rw [if_pos h1] at h; cases h; exact h1
    · rw [if_neg h1] at h
      by_cases h2 : 2 ≤ B.ext .a2
      · rw [if_pos h2] at h; cases h; exact h2
      · rw [if_neg h2] at h; cases h

theorem splitAxis_none {B : Box} (h : splitAxis B = none) : ∀ i, B.ext i ≤ 1 := by
  unfold splitAxis at h
  by_cases h0 : 2 ≤ B.ext .a0
  · rw [if_pos h0] at h; cases h
  · rw [if_neg h0] at h
    by_cases h1 : 2 ≤ B.ext .a1
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      by_cases h2 : 2 ≤ B.ext .a2
      · rw [if_pos h2] at h; cases h
      · intro i; cases i <;> omega

theorem left_valid {B : Box} {i : Ax} {n : Nat} (hv : B.Valid) (hc : Cut B i n) :
    (left B i n).Valid := by
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  have h0 := hv .a0; have h1 := hv .a1; have h2 := hv .a2
  simp only [Cut] at hc
  intro j
  cases i <;> cases j <;> simp only [left, V3.get, V3.set] at * <;> omega

theorem right_valid {B : Box} {i : Ax} {n : Nat} (hv : B.Valid) (hc : Cut B i n) :
    (right B i n).Valid := by
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  have h0 := hv .a0; have h1 := hv .a1; have h2 := hv .a2
  simp only [Cut] at hc
  intro j
  cases i <;> cases j <;> simp only [right, V3.get, V3.set] at * <;> omega

theorem mid_inside {B : Box} {i : Ax} (hv : B.Valid) (h2 : 2 ≤ B.ext i) :
    B.lo.get i < mid B i ∧ mid B i < B.hi.get i := by
  have := hv i
  unfold mid; unfold Box.ext at *
  constructor <;> omega

theorem sumExt_left {B : Box} {i : Ax} (hv : B.Valid) (h2 : 2 ≤ B.ext i) :
    sumExt (left B i (mid B i)) < sumExt B := by
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  have h0 := hv .a0; have h1 := hv .a1; have h3 := hv .a2
  cases i <;> simp only [sumExt, mid, left, Box.ext, V3.get, V3.set] at * <;> omega

theorem sumExt_right {B : Box} {i : Ax} (hv : B.Valid) (h2 : 2 ≤ B.ext i) :
    sumExt (right B i (mid B i)) < sumExt B := by
  obtain ⟨⟨lx, ly, lz⟩, ⟨hx, hy, hz⟩⟩ := B
  have h0 := hv .a0; have h1 := hv .a1; have h3 := hv .a2
  cases i <;> simp only [sumExt, mid, right, Box.ext, V3.get, V3.set] at * <;> omega

theorem dyTree_valid : ∀ f B, B.Valid → ValidTree (dyTree f B)
  | 0, _, hv => hv
  | f + 1, B, hv => by
    unfold dyTree
    cases hs : splitAxis B with
    | none => exact hv
    | some i =>
      have h2 := splitAxis_some hs
      have hm := mid_inside hv h2
      have hc : Cut B i (mid B i) := ⟨Nat.le_of_lt hm.1, Nat.le_of_lt hm.2⟩
      exact ⟨hv, hm.1, hm.2, dyTree_box _ _, dyTree_box _ _,
        dyTree_valid f _ (left_valid hv hc), dyTree_valid f _ (right_valid hv hc)⟩

theorem dyTree_unit : ∀ f B, B.Valid → sumExt B ≤ f → UnitLeaves (dyTree f B)
  | 0, B, _, hs => by
    intro B' hB' i
    simp only [dyTree, GTree.leaves, List.mem_cons, List.not_mem_nil, or_false] at hB'
    subst hB'
    have : sumExt B' = 0 := Nat.le_zero.mp hs
    cases i <;> simp only [sumExt] at this <;> omega
  | f + 1, B, hv, hs => by
    unfold dyTree
    cases hsp : splitAxis B with
    | none =>
      intro B' hB'
      simp only [GTree.leaves, List.mem_cons, List.not_mem_nil, or_false] at hB'
      subst hB'
      exact splitAxis_none hsp
    | some i =>
      have h2 := splitAxis_some hsp
      have hm := mid_inside hv h2
      have hc : Cut B i (mid B i) := ⟨Nat.le_of_lt hm.1, Nat.le_of_lt hm.2⟩
      intro B' hB'
      simp only [GTree.leaves, List.mem_append] at hB'
      rcases hB' with h | h
      · exact dyTree_unit f _ (left_valid hv hc)
          (by have := sumExt_left hv h2; omega) B' h
      · exact dyTree_unit f _ (right_valid hv hc)
          (by have := sumExt_right hv h2; omega) B' h

theorem cube_valid (W : Nat) : (cube W).Valid := by
  intro i; cases i <;> exact Nat.zero_le _

theorem cubeTree_box (W : Nat) : (cubeTree W).box = cube W := dyTree_box _ _

theorem cubeTree_valid (W : Nat) : ValidTree (cubeTree W) := dyTree_valid _ _ (cube_valid W)

/-- **Every leaf of the gluing tree of `(W,W,W)` has all extents `≤ 1`.** -/
theorem cubeTree_unitLeaves (W : Nat) : UnitLeaves (cubeTree W) :=
  dyTree_unit _ _ (cube_valid W) (by
    simp only [sumExt, cube, box, Box.ext, V3.get]; omega)

/-- The tree of `(2,2,2)` computed: 8 unit cubes. -/
theorem cubeTree_two_leaves : (cubeTree 2).leaves.length = 8 := by decide

end YMGap.RG.Box3

#check @YMGap.RG.Box3.lin_split
#check @YMGap.RG.Box3.lin_both
#check @YMGap.RG.Box3.pin_split
#check @YMGap.RG.Box3.pin_both
#check @YMGap.RG.Box3.plaqLinks_in
#check @YMGap.RG.Box3.plaqLinks_face
#check @YMGap.RG.Box3.pin_left_not_right
#check @YMGap.RG.Box3.cubeTree_box
#check @YMGap.RG.Box3.cubeTree_valid
#check @YMGap.RG.Box3.cubeTree_unitLeaves
#check @YMGap.RG.Box3.cubeTree_two_leaves
#print axioms YMGap.RG.Box3.lin_split
#print axioms YMGap.RG.Box3.lin_both
#print axioms YMGap.RG.Box3.pin_split
#print axioms YMGap.RG.Box3.pin_both
#print axioms YMGap.RG.Box3.plaqLinks_in
#print axioms YMGap.RG.Box3.plaqLinks_face
#print axioms YMGap.RG.Box3.pin_left_not_right
#print axioms YMGap.RG.Box3.cubeTree_box
#print axioms YMGap.RG.Box3.cubeTree_valid
#print axioms YMGap.RG.Box3.cubeTree_unitLeaves
#print axioms YMGap.RG.Box3.cubeTree_two_leaves
