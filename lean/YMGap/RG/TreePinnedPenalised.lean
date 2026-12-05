/-
**Penalised min-induction on a binary gluing tree (abstract).**

Plan `PLAN-BASE-IF-P2OPP-2026-12-01` §1.1 / §3.3 (ii): a bounded multiplicative
penalty per glue, in factor form (a larger factor is a weaker bound).  This is
the additive-penalty statement in log-rate coordinates.

`tree_pinned` in `PinnedHalfR1.lean` is the unpenalised special case (penalty
`= 1`).  This module is self-contained (order/arithmetic only) and does not
import the width ladder; it can be wired to `PinnedLadderModel` once R1-w is
fixed (the `step` field there has no penalty).

Mathlib-free; axioms ⊆ {propext, Quot.sound}; no `omega`/`simpa`/`sorry`/
`native_decide`/`Classical`.  Tag: U(1)-true as an implication (pure
order/arithmetic).  Wiring to a physical R1-w moment bound is future work and
would inherit that bound's U(1) tag.
-/

namespace YMGap.RG.TreePinnedPenalised

set_option autoImplicit false

/-- Nonnegative rational `n/d` with `0 < d`. -/
structure RN where
  n : Nat
  d : Nat
  dpos : 0 < d

namespace RN

@[inline] def le (p q : RN) : Prop := p.n * q.d ≤ q.n * p.d
@[inline] def mul (p q : RN) : RN := ⟨p.n * q.n, p.d * q.d, Nat.mul_pos p.dpos q.dpos⟩
@[inline] def one : RN := ⟨1, 1, Nat.succ_pos 0⟩

theorem le_refl (p : RN) : p.le p := Nat.le_refl _

theorem le_trans {p q r : RN} (hpq : p.le q) (hqr : q.le r) : p.le r := by
  have hd : 0 < q.d := q.dpos
  have h1 : (p.n * q.d) * r.d ≤ (q.n * p.d) * r.d := Nat.mul_le_mul_right r.d hpq
  have h2 : (q.n * r.d) * p.d ≤ (r.n * q.d) * p.d := Nat.mul_le_mul_right p.d hqr
  have h1' : p.n * r.d * q.d ≤ q.n * p.d * r.d := by
    simp only [Nat.mul_comm, Nat.mul_left_comm] at h1 ⊢
    exact h1
  have h2' : q.n * p.d * r.d ≤ r.n * p.d * q.d := by
    simp only [Nat.mul_comm, Nat.mul_left_comm] at h2 ⊢
    exact h2
  have h12 : p.n * r.d * q.d ≤ r.n * p.d * q.d := Nat.le_trans h1' h2'
  have h12' : (p.n * r.d) * q.d ≤ (r.n * p.d) * q.d := by
    simp only [Nat.mul_assoc] at h12 ⊢
    exact h12
  exact Nat.le_of_mul_le_mul_right h12' hd

theorem mul_le_mul_left (a p q : RN) (h : p.le q) : (a.mul p).le (a.mul q) := by
  have : p.n * q.d * (a.n * a.d) ≤ q.n * p.d * (a.n * a.d) :=
    Nat.mul_le_mul_right (a.n * a.d) h
  simp only [le, mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm] at this ⊢
  exact this

theorem mul_comm_le (p q : RN) : (p.mul q).le (q.mul p) := by
  simp only [le, mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.le_refl _

theorem mul_le_mul_right (p a b : RN) (h : a.le b) : (a.mul p).le (b.mul p) :=
  le_trans (mul_comm_le a p) (le_trans (mul_le_mul_left p a b h) (mul_comm_le p b))

theorem mul_le_mul (a b c d : RN) (hac : a.le c) (hbd : b.le d) :
    (a.mul b).le (c.mul d) :=
  le_trans (mul_le_mul_right b a c hac) (mul_le_mul_left c b d hbd)

theorem mul_one_le (p : RN) : (p.mul one).le p := by
  simp only [le, mul, one, Nat.mul_one]; exact Nat.le_refl _

theorem le_mul_one (p : RN) : p.le (p.mul one) := by
  simp only [le, mul, one, Nat.mul_one]; exact Nat.le_refl _

theorem le_mul_of_one_le (a π : RN) (h : one.le π) : a.le (a.mul π) := by
  have hπ : π.d ≤ π.n := by simp only [one, le, Nat.one_mul, Nat.mul_one] at h; exact h
  have h1 : a.n * π.d ≤ a.n * π.n := Nat.mul_le_mul_left a.n hπ
  have h2 : (a.n * π.d) * a.d ≤ (a.n * π.n) * a.d := Nat.mul_le_mul_right a.d h1
  simp only [le, mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm] at h2 ⊢
  exact h2

theorem one_le_one : one.le one := le_refl one

theorem one_mul_le_mul (p q : RN) (hp : one.le p) (hq : one.le q) : one.le (p.mul q) := by
  have h := mul_le_mul one one p q hp hq
  -- one.mul one = one
  have : (one.mul one).le one ∧ one.le (one.mul one) := ⟨mul_one_le one, le_mul_one one⟩
  exact le_trans this.2 (le_trans h (by
    -- (p.mul q) already the goal's rhs; h : (one.mul one).le (p.mul q)
    exact le_refl (p.mul q)))

theorem one_le_mul_of (p q : RN) (hp : one.le p) (hq : one.le q) : one.le (p.mul q) :=
  le_trans (le_mul_one one) (le_trans (by
    have h := mul_le_mul one one p q hp hq
    exact h) (le_refl _))

instance (p q : RN) : Decidable (p.le q) :=
  inferInstanceAs (Decidable (p.n * q.d ≤ q.n * p.d))

def max' (p q : RN) : RN := if p.le q then q else p

theorem le_max_left (p q : RN) : p.le (max' p q) := by
  unfold max'
  split
  · assumption
  · exact le_refl p

theorem le_max_right (p q : RN) : q.le (max' p q) := by
  unfold max'
  split
  · exact le_refl q
  · rename_i h
    exact Nat.le_of_lt (Nat.gt_of_not_le h)

end RN

inductive GlueTree where
  | leaf : GlueTree
  | glue : GlueTree → GlueTree → GlueTree

/-- Abstract penalised ladder.  `Fac t a` means tree `t` has factor `a`
    (a larger factor is a weaker bound).  `pen l r ≥ 1` is paid at the glue. -/
structure PenalisedModel where
  Fac : GlueTree → RN → Prop
  IFac : GlueTree → GlueTree → RN → Prop
  pen : GlueTree → GlueTree → RN
  pen_ge_one : ∀ l r, RN.one.le (pen l r)
  fac_mono : ∀ t a b, a.le b → Fac t a → Fac t b
  ifac_mono : ∀ l r a b, a.le b → IFac l r a → IFac l r b
  step : ∀ l r a, Fac l a → Fac r a → IFac l r a →
    Fac (GlueTree.glue l r) (a.mul (pen l r))

def OPEN_BASE (M : PenalisedModel) (a0 : RN) : Prop := M.Fac GlueTree.leaf a0
def OPEN_IF (M : PenalisedModel) (a0 : RN) : Prop := ∀ l r, M.IFac l r a0

/-- Accumulated penalty: `1` at a leaf, `max(accum l, accum r) * pen l r` at a glue. -/
def accum (M : PenalisedModel) : GlueTree → RN
  | GlueTree.leaf => RN.one
  | GlueTree.glue l r => (RN.max' (accum M l) (accum M r)).mul (M.pen l r)

theorem accum_ge_one (M : PenalisedModel) : ∀ t, RN.one.le (accum M t)
  | GlueTree.leaf => RN.le_refl RN.one
  | GlueTree.glue l r =>
      RN.one_le_mul_of _ _ (RN.le_trans (accum_ge_one M l) (RN.le_max_left _ _)) (M.pen_ge_one l r)

/-- **Penalised min-induction (PROVED, U(1)-true as an implication).**
    Every tree `t` has factor `a0 * accum t`.  The unpenalised `tree_pinned`
    is the special case `pen ≡ 1`, so `accum ≡ 1`. -/
theorem tree_pinned_penalised (M : PenalisedModel) (a0 : RN)
    (hb : OPEN_BASE M a0) (hi : OPEN_IF M a0) :
    ∀ t : GlueTree, M.Fac t (a0.mul (accum M t))
  | GlueTree.leaf =>
      M.fac_mono _ a0 (a0.mul RN.one) (RN.le_mul_one a0) hb
  | GlueTree.glue l r => by
      have hL := tree_pinned_penalised M a0 hb hi l
      have hR := tree_pinned_penalised M a0 hb hi r
      let π := RN.max' (accum M l) (accum M r)
      have hπL : (a0.mul (accum M l)).le (a0.mul π) := RN.mul_le_mul_left _ _ _ (RN.le_max_left _ _)
      have hπR : (a0.mul (accum M r)).le (a0.mul π) := RN.mul_le_mul_left _ _ _ (RN.le_max_right _ _)
      have hFL : M.Fac l (a0.mul π) := M.fac_mono _ _ _ hπL hL
      have hFR : M.Fac r (a0.mul π) := M.fac_mono _ _ _ hπR hR
      have hI0 : M.IFac l r a0 := hi l r
      have hIa : a0.le (a0.mul π) := RN.le_mul_of_one_le a0 π
        (RN.le_trans (accum_ge_one M l) (RN.le_max_left _ _))
      have hI : M.IFac l r (a0.mul π) := M.ifac_mono l r _ _ hIa hI0
      have hstep := M.step l r (a0.mul π) hFL hFR hI
      -- (a0 * π) * pen = a0 * (π * pen) = a0 * accum (glue l r)
      have hn : ((a0.mul π).mul (M.pen l r)).n = (a0.mul (accum M (GlueTree.glue l r))).n := by
        dsimp [π, accum, RN.mul]; exact Nat.mul_assoc _ _ _
      have hd : ((a0.mul π).mul (M.pen l r)).d = (a0.mul (accum M (GlueTree.glue l r))).d := by
        dsimp [π, accum, RN.mul]; exact Nat.mul_assoc _ _ _
      -- Fac is on RN, not just the value; transfer by fac_mono both ways (same value ⇒ le both ways)
      have hle : ((a0.mul π).mul (M.pen l r)).le (a0.mul (accum M (GlueTree.glue l r))) := by
        simp only [RN.le]; rw [hn, hd]; exact Nat.le_refl _
      exact M.fac_mono _ _ _ hle hstep

end YMGap.RG.TreePinnedPenalised

#check YMGap.RG.TreePinnedPenalised.tree_pinned_penalised
#print axioms YMGap.RG.TreePinnedPenalised.tree_pinned_penalised
#check YMGap.RG.TreePinnedPenalised.accum_ge_one
#print axioms YMGap.RG.TreePinnedPenalised.accum_ge_one
#check YMGap.RG.TreePinnedPenalised.OPEN_BASE
#check YMGap.RG.TreePinnedPenalised.OPEN_IF
