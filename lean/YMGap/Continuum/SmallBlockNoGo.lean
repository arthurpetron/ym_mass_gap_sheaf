/-
# Small-block / T1 / SAW path-sum no-go at u = 1/8

**Label: method no-go; U(1)-true; not gap evidence. No chart-closure claim.**

This module machine-checks the paper no-go of `audits/SMALL-BLOCK-W1-2026-11-27.md`
§5.1 and the n≤3 SAW arithmetic of `audits/POLYMER-SLICE-2026-11-28.md` §3, at
the kinetic coupling u = w³ = 1/8 (w = 1/2).

It shows that three sufficient methods for the target SLICE-AMP(1/2) bound
κ_* ≤ 216/793 all fail at this coupling:

* single-site Dobrushin row-sum: a spatial link has 12 plaquette-neighbours,
  and the aligned 1-link W₁ influence lower bound satisfies κ ≥ 9/100, so
  12κ = 108/100 > 1;
* T1 2-link tiling: a T1 block has 16 neighbouring blocks, so 16κ = 144/100 > 1;
* SAW / path-sum: with the exact n≤3 counts c = (1, 12, 132, 1412) on the
  degree-12 link graph, Σ_{n≤3} c_n κ^{n+1} ≥ 376/1000 > 216/793.

None of this is evidence for a mass gap, and none of it refutes SLICE-AMP(1/2)
itself (a crude row-sum or path-sum bound is sufficient, not necessary).
Typical-case slice Monte Carlo in the design note remains a probe, not a proof.
The no-go is also true of compact U(1) at matched activity: it is not
non-abelian evidence.  No node marker changes.

## What is proved, and what stays OPEN

(i) The rational comparison `trapLower ≥ 9/100` is a finite-sum GRID / trapezoid
certificate for the truncated 1D Weierstrass integrand of the aligned
single-link influence, on a net of M = 400 nodes in the algebraic coordinate
u ∈ [0,1], with explicit second-derivative majorants `LN2`, `LD2` and
outward-rounded rational node values (denominator 10⁹).  Rationals and finite
sums only; `decide` is used on the node inequalities, in chunks.

The following analytic steps are *not* proved here and are packaged as the
hypothesis `AlignedW1LowerOPEN`:

* the reduction of the SU(2) Haar 1-link score integral, in the aligned
  six-staple class-function sector, to the 1D class-function ratio
  I = ∫ φ'(c) f_w(c)^6 (1-c²)^{3/2} dc  /  3 ∫ f_w(c)^6 √(1-c²) dc
  (the audit's 1D integrand, equivalently in the ψ-variable);
* the Weierstrass substitution c = (1-u²)/(1+u²), which converts that
  ratio into I = (∫₀¹ gN) / (3 ∫₀¹ gD) with the rational weights
  written in this file (a Jacobian / improper-integral identity);
* the S = 4 truncation of the heat-kernel character sum f_w, whose tail
  on [-1,1] is < 2·10⁻⁹ in |f| and is absorbed in the slack of the
  certificate (true I ≈ 0.090193; `trapLower ≥ 9/100` has slack ≈ 1.17·10⁻⁴);
* the trapezoid remainder ∫₀¹ g ≥ T_M(g) − L/(12 M²) whenever |g''| ≤ L
  on [0,1], applied to the truncated integrands with the stated majorants
  `LN2`, `LD2` (those majorants are the explicit component-wise bounds
  |c'| ≤ 2, |c''| ≤ 4, WN ≤ 6/5, |WN'| ≤ 4, |WN''| ≤ 16,
  WD ≤ 4/3, |WD'| ≤ 4, |WD''| ≤ 16, and ℓ¹ coefficient bounds on the
  truncated polynomials P = f' f⁵, Q = f⁶).

(ii) The degree counts 12 and 16 are proved by an explicit finite
enumeration on the ℤ³ spatial-link lattice defined in this file (the
repository has no pre-existing 3D spatial plaquette-neighbour relation
that already records these numbers).  Deviation from the polymer / small-block
audit's parenthetical “12 touch one, 4 touch both”: the 20 unique external
neighbour links and 4 common links are confirmed, but they organise into
**8 one-touch and 8 both-touch** T1-blocks, still totalling 16.  The row-sum
degree used in the no-go is 16 in either classification.

(iii) The corollaries 12κ > 1, 16κ > 1, and the n≤3 SAW comparison are
rational inequalities, monotone in κ, from κ ≥ 9/100.  The counts
c₀ = 1 and c₁ = 12 are the trivial / degree-12 enumerations; c₂ = 132
and c₃ = 1412 are obtained from the same neighbour relation by a
kernel-reduced self-avoiding walk count (`sawCount`).

Additive.  Mathlib-free.  No `sorry`, `admit`, `Classical`, `native_decide`,
`omega`, `simpa`, `grind`, or `by_contra`.
-/

import YMGap.Constructive.RationalsMul
import YMGap.Constructive.Geometric
import YMGap.Constructive.RationalTail
import YMGap.Constructive.AbsQ
import YMGap.Constructive.Sqrt

namespace YMGap.Continuum.SmallBlockNoGo

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open YMGap.Constructive
open YMGap.Constructive.RationalTail (finSum)

/-! ## Spatial links of the 3D slice -/

/-- An unoriented spatial link of ℤ³: the edge from `(x,y,z)` in direction
`μ ∈ {0,1,2}`. -/
structure Link3 where
  x : Int
  y : Int
  z : Int
  μ : Nat
  hμ : μ < 3
deriving DecidableEq, BEq, Repr

def originLink : Link3 := ⟨0, 0, 0, 0, by decide⟩

def originLinkDir (μ : Nat) (hμ : μ < 3) : Link3 := ⟨0, 0, 0, μ, hμ⟩

def translate (dx dy dz : Int) (ℓ : Link3) : Link3 :=
  ⟨ℓ.x + dx, ℓ.y + dy, ℓ.z + dz, ℓ.μ, ℓ.hμ⟩

def shiftXYZ (x y z : Int) (ν : Nat) (s : Int) : Int × Int × Int :=
  match ν with
  | 0 => (x + s, y, z)
  | 1 => (x, y + s, z)
  | _ => (x, y, z + s)

/-- The two directions other than `μ`.  `a ∈ {0,1}`. -/
def otherDir (μ a : Nat) : Nat :=
  if μ = 0 then a + 1
  else if μ = 1 then (if a = 0 then 0 else 2)
  else a

theorem otherDir_lt {μ a : Nat} (_hμ : μ < 3) (ha : a < 2) :
    otherDir μ a < 3 := by
  unfold otherDir
  by_cases h0 : μ = 0
  · rw [if_pos h0]
    exact Nat.succ_lt_succ ha
  · rw [if_neg h0]
    by_cases h1 : μ = 1
    · rw [if_pos h1]
      by_cases ha0 : a = 0
      · rw [if_pos ha0]; exact (by decide : (0 : Nat) < 3)
      · rw [if_neg ha0]; exact (by decide : (2 : Nat) < 3)
    · rw [if_neg h1]
      exact Nat.lt_trans ha (by decide : (2 : Nat) < 3)

theorem div6_lt_two {j : Nat} (hj : j < 12) : j / 6 < 2 :=
  (Nat.div_lt_iff_lt_mul (by decide : (0 : Nat) < 6)).mpr hj

/-- Plaquette-neighbour of `ℓ` with slot `j < 12`.
The code is `j = 6 a + 3 sbit + w` with `a ∈ {0,1}` (which other direction),
`sbit ∈ {0,1}` (sign `+1` / `-1`), and `w ∈ {0,1,2}` (parallel translate,
near ν-link, far ν-link). -/
def neigh (ℓ : Link3) (j : Nat) (hj : j < 12) : Link3 :=
  let a := j / 6
  let sbit := (j % 6) / 3
  let w := j % 3
  let ν := otherDir ℓ.μ a
  let hν : ν < 3 := otherDir_lt ℓ.hμ (div6_lt_two hj)
  let σ : Int := if sbit = 0 then (1 : Int) else (-1 : Int)
  let far := shiftXYZ ℓ.x ℓ.y ℓ.z ℓ.μ (1 : Int)
  match w with
  | 0 =>
      let p := shiftXYZ ℓ.x ℓ.y ℓ.z ν σ
      ⟨p.1, p.2.1, p.2.2, ℓ.μ, ℓ.hμ⟩
  | 1 =>
      let p :=
        if σ = (1 : Int) then (ℓ.x, ℓ.y, ℓ.z)
        else shiftXYZ ℓ.x ℓ.y ℓ.z ν (-1 : Int)
      ⟨p.1, p.2.1, p.2.2, ν, hν⟩
  | _ =>
      let p :=
        if σ = (1 : Int) then far
        else shiftXYZ far.1 far.2.1 far.2.2 ν (-1 : Int)
      ⟨p.1, p.2.1, p.2.2, ν, hν⟩

def lt12 : (j : Nat) → j < 12 → j < 12 := fun _ h => h

def neighList (ℓ : Link3) : List Link3 :=
  [neigh ℓ 0 (by decide), neigh ℓ 1 (by decide), neigh ℓ 2 (by decide),
   neigh ℓ 3 (by decide), neigh ℓ 4 (by decide), neigh ℓ 5 (by decide),
   neigh ℓ 6 (by decide), neigh ℓ 7 (by decide), neigh ℓ 8 (by decide),
   neigh ℓ 9 (by decide), neigh ℓ 10 (by decide), neigh ℓ 11 (by decide)]

def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

theorem origin0_degree12 : allDistinct (neighList originLink) = true := by decide

theorem origin1_degree12 :
    allDistinct (neighList (originLinkDir 1 (by decide))) = true := by decide

theorem origin2_degree12 :
    allDistinct (neighList (originLinkDir 2 (by decide))) = true := by decide

theorem neighList_length (ℓ : Link3) : (neighList ℓ).length = 12 := rfl

/-- A spatial link of the 3D cubic lattice has 12 distinct spatial
plaquette-neighbours.  The count is translation-invariant; it is recorded
on the three origin directions, which represent every link up to
translation. -/
theorem plaquette_neighbours_twelve :
    allDistinct (neighList originLink) = true ∧
    allDistinct (neighList (originLinkDir 1 (by decide))) = true ∧
    allDistinct (neighList (originLinkDir 2 (by decide))) = true ∧
    (neighList originLink).length = 12 :=
  And.intro origin0_degree12
    (And.intro origin1_degree12
      (And.intro origin2_degree12 (neighList_length originLink)))

/-! ## T1 2-link tiling -/

def coordμ (ℓ : Link3) : Int :=
  match ℓ.μ with
  | 0 => ℓ.x
  | 1 => ℓ.y
  | _ => ℓ.z

def setCoordμ (ℓ : Link3) (v : Int) : Link3 :=
  match ℓ.μ with
  | 0 => { ℓ with x := v }
  | 1 => { ℓ with y := v }
  | _ => { ℓ with z := v }

/-- Partner in the even/odd T1 pairing along the link's own direction. -/
def partner (ℓ : Link3) : Link3 :=
  if coordμ ℓ % (2 : Int) = 0 then setCoordμ ℓ (coordμ ℓ + 1)
  else setCoordμ ℓ (coordμ ℓ - 1)

/-- Even representative of the T1 block containing `ℓ`. -/
def blockId (ℓ : Link3) : Link3 :=
  if coordμ ℓ % (2 : Int) = 0 then ℓ
  else setCoordμ ℓ (coordμ ℓ - 1)

def insertNew {α : Type} [BEq α] (x : α) : List α → List α
  | ys => if ys.contains x then ys else x :: ys

def uniqueList {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => insertNew x (uniqueList xs)

def t1RawBlocks (ℓ : Link3) : List Link3 :=
  (neighList ℓ ++ neighList (partner ℓ)).map blockId

def t1NeighBlocks (ℓ : Link3) : List Link3 :=
  uniqueList (t1RawBlocks ℓ)

theorem t1_degree_origin0 : (t1NeighBlocks originLink).length = 16 := by decide

theorem t1_degree_origin1 :
    (t1NeighBlocks (originLinkDir 1 (by decide))).length = 16 := by decide

theorem t1_degree_origin2 :
    (t1NeighBlocks (originLinkDir 2 (by decide))).length = 16 := by decide

theorem t1_unique_origin0 : allDistinct (t1NeighBlocks originLink) = true := by decide

/-- A T1 2-link block has 16 neighbouring T1-blocks in the spatial
plaquette-neighbour graph.  Checked on the three origin-direction even
blocks; every even-aligned block is a translate of one of these.  The 24
endpoint-neighbour incidences (12+12) fall on 20 distinct links, of which
4 are common to both partners, and on 16 blocks, of which 8 touch one
partner and 8 touch both (deviation from the audit's parenthetical 12+4
split; the degree 16 is unchanged). -/
theorem t1_neighbours_sixteen :
    (t1NeighBlocks originLink).length = 16 ∧
    (t1NeighBlocks (originLinkDir 1 (by decide))).length = 16 ∧
    (t1NeighBlocks (originLinkDir 2 (by decide))).length = 16 :=
  And.intro t1_degree_origin0
    (And.intro t1_degree_origin1 t1_degree_origin2)

/-! ## Self-avoiding walks on the degree-12 link graph -/

def sawFrom : Nat → List Link3 → Link3 → Nat
  | 0, _, _ => 1
  | n + 1, vis, cur =>
      (List.range 12).foldl
        (fun acc j =>
          if h : j < 12 then
            let nxt := neigh cur j h
            acc + (if vis.contains nxt then 0 else sawFrom n (nxt :: vis) nxt)
          else acc)
        0

/-- Number of self-avoiding walks of length `n` starting at the origin link. -/
def sawCount (n : Nat) : Nat := sawFrom n [originLink] originLink

theorem sawCount_zero : sawCount 0 = 1 := rfl

theorem sawCount_one : sawCount 1 = 12 := by decide

theorem sawCount_two : sawCount 2 = 132 := by decide

theorem sawCount_three : sawCount 3 = 1412 := by decide

def sawC0 : Nat := 1
def sawC1 : Nat := 12
def sawC2 : Nat := 132
def sawC3 : Nat := 1412

theorem sawC0_eq : sawC0 = sawCount 0 := sawCount_zero.symm
theorem sawC1_eq : sawC1 = sawCount 1 := sawCount_one.symm
theorem sawC2_eq : sawC2 = sawCount 2 := sawCount_two.symm
theorem sawC3_eq : sawC3 = sawCount 3 := sawCount_three.symm

/-! ## Rational arithmetic: 12κ > 1, 16κ > 1, and the n≤3 path-sum -/

def nineHundredths : Q' := Q'.mkPos 9 100 (by decide)
def budgetSliceAmp : Q' := Q'.mkPos 216 793 (by decide)
def sawFloor : Q' := Q'.mkPos 376 1000 (by decide)

theorem twelve_mul_nine_hundredths_gt_one :
    (1 : Q') < (12 : Q') * nineHundredths := by decide

theorem sixteen_mul_nine_hundredths_gt_one :
    (1 : Q') < (16 : Q') * nineHundredths := by decide

/-- Path-sum partial Σ_{n≤3} c_n κ^{n+1} = κ + 12 κ² + 132 κ³ + 1412 κ⁴. -/
def sawPartial (κ : Q') : Q' :=
  let κ2 := κ * κ
  let κ3 := κ2 * κ
  let κ4 := κ2 * κ2
  κ + (12 : Q') * κ2 + (132 : Q') * κ3 + (1412 : Q') * κ4

theorem sawPartial_at_lower :
    sawFloor ≤ sawPartial nineHundredths := by decide

theorem sawFloor_gt_budget :
    budgetSliceAmp < sawFloor := by decide


theorem neg_mul_neg' (a b : Q') : ((-a) * (-b)).eqv (a * b) := by
  refine Q'.eqv_trans _ _ _ (Q'.neg_mul_eqv a (-b)) ?_
  refine Q'.eqv_trans _ _ _ (Q'.neg_eqv_congr _ _ (Q'.mul_neg_eqv a b)) ?_
  exact Q'.neg_neg_eqv (a * b)

theorem mul_self_nonneg (q : Q') : (0 : Q') ≤ q * q := by
  by_cases h : (0 : Q') ≤ q
  · exact Q'.mul_nonneg q q h h
  · have hn : (0 : Q') ≤ -q := Q'.neg_nonneg_of_not_nonneg h
    have hs : (0 : Q') ≤ (-q) * (-q) := Q'.mul_nonneg (-q) (-q) hn hn
    exact Q'.le_trans' _ _ _ hs (Q'.le_of_eqv (neg_mul_neg' q q))

theorem pow_nonneg {κ : Q'} (hκ : (0 : Q') ≤ κ) : ∀ n : Nat, (0 : Q') ≤ κ ^ n
  | 0 => by
      rw [Q'.pow_zero]
      exact (by decide : (0 : Q') ≤ (1 : Q'))
  | n + 1 => by
      rw [Q'.pow_succ]
      exact Q'.mul_nonneg _ _ hκ (pow_nonneg hκ n)

theorem pow_mono_base {κ μ : Q'} (h0 : (0 : Q') ≤ κ) (hle : κ ≤ μ) :
    ∀ n : Nat, κ ^ n ≤ μ ^ n
  | 0 => Q'.le_refl' (1 : Q')
  | n + 1 => by
      have ih := pow_mono_base h0 hle n
      have hμ0 : (0 : Q') ≤ μ := Q'.le_trans' _ _ _ h0 hle
      have hkn : (0 : Q') ≤ κ ^ n := pow_nonneg h0 n
      rw [Q'.pow_succ, Q'.pow_succ]
      have h1 : κ * κ ^ n ≤ μ * κ ^ n :=
        Q'.mul_le_mul_of_nonneg_right _ _ _ hle hkn
      have h2 : μ * κ ^ n ≤ μ * μ ^ n :=
        Q'.mul_le_mul_of_nonneg_left _ _ _ ih hμ0
      exact Q'.le_trans' _ _ _ h1 h2

theorem mul_le_mul_nonneg {a b c d : Q'}
    (ha : (0 : Q') ≤ a) (hc : (0 : Q') ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  Q'.le_trans' _ _ _
    (Q'.mul_le_mul_of_nonneg_right _ _ _ hab hc)
    (Q'.mul_le_mul_of_nonneg_left _ _ _ hcd (Q'.le_trans' _ _ _ ha hab))

theorem le_of_lt' {a b : Q'} (h : a < b) : a ≤ b :=
  Int.le_of_lt h

theorem lt_of_lt_of_le' {a b c : Q'} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  by_cases hlt : a < c
  · exact hlt
  · have hca : c ≤ a := Int.not_lt.mp hlt
    have hba : b ≤ a := Q'.le_trans' _ _ _ h2 hca
    exact False.elim (Int.not_lt.mpr hba h1)

theorem sawPartial_mono {κ μ : Q'} (h0 : (0 : Q') ≤ κ) (hle : κ ≤ μ) :
    sawPartial κ ≤ sawPartial μ := by
  have hκ2 : κ * κ ≤ μ * μ := mul_le_mul_nonneg h0 h0 hle hle
  have hκ3 : (κ * κ) * κ ≤ (μ * μ) * μ :=
    mul_le_mul_nonneg (Q'.mul_nonneg _ _ h0 h0) h0 hκ2 hle
  have hκ4 : (κ * κ) * (κ * κ) ≤ (μ * μ) * (μ * μ) :=
    mul_le_mul_nonneg (Q'.mul_nonneg _ _ h0 h0) (Q'.mul_nonneg _ _ h0 h0) hκ2 hκ2
  have h12 : (0 : Q') ≤ (12 : Q') := by decide
  have h132 : (0 : Q') ≤ (132 : Q') := by decide
  have h1412 : (0 : Q') ≤ (1412 : Q') := by decide
  have t1 : (12 : Q') * (κ * κ) ≤ (12 : Q') * (μ * μ) :=
    Q'.mul_le_mul_of_nonneg_left _ _ _ hκ2 h12
  have t2 : (132 : Q') * ((κ * κ) * κ) ≤ (132 : Q') * ((μ * μ) * μ) :=
    Q'.mul_le_mul_of_nonneg_left _ _ _ hκ3 h132
  have t3 : (1412 : Q') * ((κ * κ) * (κ * κ)) ≤ (1412 : Q') * ((μ * μ) * (μ * μ)) :=
    Q'.mul_le_mul_of_nonneg_left _ _ _ hκ4 h1412
  unfold sawPartial
  have s0 : κ + (12 : Q') * (κ * κ) ≤ μ + (12 : Q') * (κ * κ) :=
    Q'.add_le_add_right _ _ _ hle
  have s1 : μ + (12 : Q') * (κ * κ) ≤ μ + (12 : Q') * (μ * μ) :=
    Q'.add_le_add_left _ _ _ t1
  have s01 := Q'.le_trans' _ _ _ s0 s1
  have s2 : κ + (12 : Q') * (κ * κ) + (132 : Q') * ((κ * κ) * κ)
      ≤ μ + (12 : Q') * (μ * μ) + (132 : Q') * ((κ * κ) * κ) :=
    Q'.add_le_add_right _ _ _ s01
  have s3 : μ + (12 : Q') * (μ * μ) + (132 : Q') * ((κ * κ) * κ)
      ≤ μ + (12 : Q') * (μ * μ) + (132 : Q') * ((μ * μ) * μ) :=
    Q'.add_le_add_left _ _ _ t2
  have s23 := Q'.le_trans' _ _ _ s2 s3
  have s4 : κ + (12 : Q') * (κ * κ) + (132 : Q') * ((κ * κ) * κ)
        + (1412 : Q') * ((κ * κ) * (κ * κ))
      ≤ μ + (12 : Q') * (μ * μ) + (132 : Q') * ((μ * μ) * μ)
        + (1412 : Q') * ((κ * κ) * (κ * κ)) :=
    Q'.add_le_add_right _ _ _ s23
  have s5 : μ + (12 : Q') * (μ * μ) + (132 : Q') * ((μ * μ) * μ)
        + (1412 : Q') * ((κ * κ) * (κ * κ))
      ≤ μ + (12 : Q') * (μ * μ) + (132 : Q') * ((μ * μ) * μ)
        + (1412 : Q') * ((μ * μ) * (μ * μ)) :=
    Q'.add_le_add_left _ _ _ t3
  exact Q'.le_trans' _ _ _ s4 s5

theorem nineHundredths_nonneg : (0 : Q') ≤ nineHundredths := by decide

/-! ## Truncated heat kernel at w = 1/2 (S = 4) and the 1D Weierstrass integrands -/

/-- Truncated character sum `f_{1/2}(c) = Σ_{s=0}^4 (s+1) (1/2)^{s(s+2)} U_s(c)`. -/
def heatF (c : Q') : Q' :=
  let a0 := Q'.mkPos 16580613 16777216 (by decide)
  let a1 := Q'.mkPos 1023 2048 (by decide)
  let a2 := Q'.mkPos 196593 4194304 (by decide)
  let a3 := Q'.mkPos 1 1024 (by decide)
  let a4 := Q'.mkPos 5 1048576 (by decide)
  a0 + a1 * c + a2 * c * c + a3 * c * c * c + a4 * c * c * c * c

def heatFp (c : Q') : Q' :=
  let b0 := Q'.mkPos 1023 2048 (by decide)
  let b1 := Q'.mkPos 196593 2097152 (by decide)
  let b2 := Q'.mkPos 3 1024 (by decide)
  let b3 := Q'.mkPos 5 262144 (by decide)
  b0 + b1 * c + b2 * c * c + b3 * c * c * c

def pow5 (x : Q') : Q' :=
  let x2 := x * x
  x2 * x2 * x

def pow6 (x : Q') : Q' := pow5 x * x

def Pof (c : Q') : Q' := heatFp c * pow5 (heatF c)
def Qof (c : Q') : Q' := pow6 (heatF c)

def gridM : Nat := 400
def gridDen : Nat := 1000000000

theorem gridM_pos : 0 < gridM := by decide
theorem gridDen_pos : 0 < gridDen := by decide

theorem add_sq_den_pos (k : Nat) : 0 < gridM * gridM + k * k :=
  Nat.lt_of_lt_of_le (by decide : 0 < gridM * gridM)
    (Nat.le_add_right (gridM * gridM) (k * k))

theorem pow_den_pos (k n : Nat) : 0 < (gridM * gridM + k * k) ^ n := by
  induction n with
  | zero =>
      rw [Nat.pow_zero]
      exact Nat.one_pos
  | succ n ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih (add_sq_den_pos k)

/-- `c(u) = (1 − u²)/(1 + u²)` at the rational node `u = k / M`. -/
def cOfK (k : Nat) : Q' :=
  Q'.mkPos (Int.ofNat (gridM * gridM) - Int.ofNat (k * k))
    (gridM * gridM + k * k) (add_sq_den_pos k)

/-- `32 u⁴ / (1+u²)⁵` at `u = k / M`. -/
def WNAt (k : Nat) : Q' :=
  Q'.mkPos (Int.ofNat (32 * k ^ 4 * gridM ^ 6))
    ((gridM * gridM + k * k) ^ 5) (pow_den_pos k 5)

/-- `8 u² / (1+u²)³` at `u = k / M`. -/
def WDAt (k : Nat) : Q' :=
  Q'.mkPos (Int.ofNat (8 * k ^ 2 * gridM ^ 4))
    ((gridM * gridM + k * k) ^ 3) (pow_den_pos k 3)

def gNAt (k : Nat) : Q' :=
  let c := cOfK k
  (Pof c + Pof (-c)) * WNAt k

def gDAt (k : Nat) : Q' :=
  let c := cOfK k
  (Qof c + Qof (-c)) * WDAt k

/-- Component-wise second-derivative majorant for the truncated numerator integrand
(see the module docstring). -/
def LN2 : Q' := Q'.mkPos 140237588929746438444024710795462467205824875 174224571863520493293247799005065324265472 (by decide)

/-- Component-wise second-derivative majorant for the truncated denominator integrand. -/
def LD2 : Q' := Q'.mkPos 1679613843986476198490877878006876550816590625 696898287454081973172991196020261297061888 (by decide)

def loNNums : Array Nat :=
  #[0, 6, 102, 517, 1633, 3986, 8260, 15291, 26064, 41709, 63502, 92862, 131347, 180654, 242614, 319189, 412470, 524672, 658132, 815302, 998749, 1211145, 1455268, 1733995, 2050295, 2407228, 2807938, 3255645, 3753644, 4305296, 4914025, 5583309, 6316679, 7117706, 7990003, 8937210, 9962997, 11071052, 12265076, 13548776, 14925862, 16400038, 17974995, 19654407, 21441925, 23341169, 25355722, 27489126, 29744875, 32126408, 34637107, 37280285, 40059188, 42976982, 46036754, 49241505, 52594141, 56097475, 59754216, 63566970, 67538231, 71670378, 75965673, 80426256, 85054139, 89851207, 94819210, 99959766, 105274350, 110764299, 116430804, 122274912, 128297522, 134499382, 140881090, 147443089, 154185672, 161108973, 168212974, 175497499, 182962216, 190606637, 198430117, 206431855, 214610897, 222966130, 231496290, 240199961, 249075573, 258121409, 267335602, 276716140, 286260865, 295967478, 305833542, 315856480, 326033583, 336362009, 346838788, 357460824, 368224901, 379127680, 390165712, 401335431, 412633166, 424055142, 435597482, 447256215, 459027275, 470906510, 482889682, 494972477, 507150501, 519419292, 531774322, 544210998, 556724672, 569310641, 581964155, 594680418, 607454596, 620281818, 633157184, 646075766, 659032617, 672022770, 685041247, 698083059, 711143216, 724216725, 737298599, 750383860, 763467540, 776544691, 789610382, 802659710, 815687797, 828689800, 841660909, 854596357, 867491415, 880341404, 893141694, 905887706, 918574918, 931198868, 943755154, 956239440, 968647456, 980975003, 993217955, 1005372260, 1017433942, 1029399108, 1041263942, 1053024714, 1064677779, 1076219579, 1087646643, 1098955593, 1110143139, 1121206087, 1132141335, 1142945878, 1153616805, 1164151302, 1174546656, 1184800248, 1194909561, 1204872177, 1214685777, 1224348143, 1233857156, 1243210799, 1252407155, 1261444407, 1270320839, 1279034833, 1287584872, 1295969540, 1304187515, 1312237577, 1320118603, 1327829565, 1335369533, 1342737670, 1349933235, 1356955579, 1363804146, 1370478472, 1376978179, 1383302984, 1389452685, 1395427171, 1401226414, 1406850469, 1412299473, 1417573646, 1422673285, 1427598764, 1432350534, 1436929121, 1441335124, 1445569211, 1449632122, 1453524663, 1457247708, 1460802193, 1464189119, 1467409546, 1470464596, 1473355446, 1476083329, 1478649532, 1481055396, 1483302309, 1485391712, 1487325088, 1489103969, 1490729929, 1492204582, 1493529584, 1494706629, 1495737446, 1496623800, 1497367488, 1497970338, 1498434210, 1498760989, 1498952588, 1499010944, 1498938019, 1498735793, 1498406270, 1497951470, 1497373429, 1496674202, 1495855856, 1494920469, 1493870133, 1492706948, 1491433023, 1490050475, 1488561425, 1486968000, 1485272329, 1483476543, 1481582777, 1479593160, 1477509825, 1475334899, 1473070507, 1470718768, 1468281796, 1465761699, 1463160575, 1460480517, 1457723604, 1454891908, 1451987488, 1449012391, 1445968653, 1442858293, 1439683318, 1436445720, 1433147473, 1429790537, 1426376853, 1422908345, 1419386920, 1415814463, 1412192842, 1408523905, 1404809479, 1401051371, 1397251365, 1393411226, 1389532694, 1385617489, 1381667306, 1377683821, 1373668681, 1369623515, 1365549924, 1361449486, 1357323757, 1353174265, 1349002516, 1344809991, 1340598143, 1336368405, 1332122180, 1327860850, 1323585768, 1319298264, 1314999643, 1310691182, 1306374135, 1302049730, 1297719169, 1293383630, 1289044266, 1284702202, 1280358540, 1276014359, 1271670708, 1267328616, 1262989085, 1258653094, 1254321594, 1249995517, 1245675767, 1241363226, 1237058751, 1232763177, 1228477314, 1224201951, 1219937852, 1215685759, 1211446392, 1207220449, 1203008604, 1198811512, 1194629805, 1190464094, 1186314968, 1182182997, 1178068730, 1173972694, 1169895399, 1165837332, 1161798964, 1157780745, 1153783106, 1149806460, 1145851201, 1141917706, 1138006335, 1134117427, 1130251308, 1126408284, 1122588648, 1118792673, 1115020618, 1111272726, 1107549225, 1103850327, 1100176230, 1096527116, 1092903156, 1089304503, 1085731300, 1082183673, 1078661739, 1075165599, 1071695343, 1068251047, 1064832779, 1061440590, 1058074524, 1054734612, 1051420874, 1048133319, 1044871948, 1041636749, 1038427702, 1035244777, 1032087934, 1028957126, 1025852295, 1022773376, 1019720295, 1016692969, 1013691310, 1010715218, 1007764591, 1004839316, 1001939275, 999064341, 996214384, 993389266, 990588842, 987812963, 985061474, 982334213, 979631016, 976951711, 974296122, 971664070, 969055370, 966469834, 963907268, 961367477, 958850259, 956355411, 953882726, 951431995, 949003003, 946595535, 944209372, 941844294]

def hiDNums : Array Nat :=
  #[0, 656855, 2627041, 5909432, 10502149, 16402563, 23607300, 32112240, 41912524, 53002555, 65376004, 79025816, 93944216, 110122714, 127552112, 146222514, 166123334, 187243301, 209570474, 233092247, 257795362, 283665920, 310689393, 338850632, 368133886, 398522809, 430000477, 462549398, 496151532, 530788301, 566440604, 603088836, 640712899, 679292223, 718805776, 759232089, 800549264, 842734999, 885766600, 929621001, 974274781, 1019704183, 1065885132, 1112793251, 1160403885, 1208692112, 1257632768, 1307200463, 1357369600, 1408114394, 1459408890, 1511226983, 1563542436, 1616328900, 1669559931, 1723209009, 1777249557, 1831654957, 1886398574, 1941453769, 1996793915, 2052392423, 2108222751, 2164258427, 2220473061, 2276840369, 2333334180, 2389928463, 2446597334, 2503315078, 2560056159, 2616795241, 2673507197, 2730167129, 2786750378, 2843232539, 2899589475, 2955797330, 3011832539, 3067671846, 3123292309, 3178671318, 3233786599, 3288616231, 3343138655, 3397332679, 3451177493, 3504652675, 3557738202, 3610414455, 3662662228, 3714462736, 3765797622, 3816648961, 3866999268, 3916831505, 3966129081, 4014875862, 4063056173, 4110654801, 4157657000, 4204048494, 4249815477, 4294944620, 4339423068, 4383238443, 4426378847, 4468832860, 4510589541, 4551638430, 4591969543, 4631573377, 4670440903, 4708563569, 4745933295, 4782542474, 4818383965, 4853451096, 4887737656, 4921237894, 4953946514, 4985858674, 5016969977, 5047276471, 5076774642, 5105461409, 5133334120, 5160390547, 5186628877, 5212047711, 5236646053, 5260423310, 5283379278, 5305514144, 5326828471, 5347323198, 5366999627, 5385859424, 5403904601, 5421137521, 5437560878, 5453177701, 5467991337, 5482005451, 5495224014, 5507651293, 5519291851, 5530150530, 5540232452, 5549543002, 5558087827, 5565872826, 5572904142, 5579188150, 5584731458, 5589540889, 5593623483, 5596986478, 5599637313, 5601583614, 5602833186, 5603394007, 5603274222, 5602482132, 5601026188, 5598914984, 5596157247, 5592761834, 5588737721, 5584093998, 5578839860, 5572984602, 5566537611, 5559508360, 5551906397, 5543741348, 5535022900, 5525760801, 5515964852, 5505644899, 5494810830, 5483472570, 5471640068, 5459323300, 5446532258, 5433276948, 5419567380, 5405413569, 5390825524, 5375813246, 5360386725, 5344555930, 5328330810, 5311721286, 5294737247, 5277388549, 5259685005, 5241636387, 5223252420, 5204542777, 5185517075, 5166184875, 5146555677, 5126638914, 5106443954, 5085980092, 5065256550, 5044282475, 5023066935, 5001618914, 4979947314, 4958060952, 4935968554, 4913678757, 4891200107, 4868541053, 4845709950, 4822715053, 4799564521, 4776266409, 4752828673, 4729259162, 4705565624, 4681755699, 4657836921, 4633816717, 4609702404, 4585501191, 4561220176, 4536866349, 4512446585, 4487967652, 4463436202, 4438858777, 4414241807, 4389591608, 4364914384, 4340216227, 4315503114, 4290780913, 4266055377, 4241332146, 4216616750, 4191914606, 4167231021, 4142571188, 4117940194, 4093343012, 4068784506, 4044269434, 4019802442, 3995388071, 3971030753, 3946734815, 3922504478, 3898343859, 3874256970, 3850247721, 3826319920, 3802477272, 3778723383, 3755061761, 3731495813, 3708028850, 3684664087, 3661404643, 3638253542, 3615213718, 3592288010, 3569479166, 3546789846, 3524222619, 3501779970, 3479464293, 3457277900, 3435223019, 3413301792, 3391516283, 3369868473, 3348360264, 3326993482, 3305769872, 3284691107, 3263758783, 3242974424, 3222339481, 3201855336, 3181523298, 3161344609, 3141320444, 3121451912, 3101740057, 3082185857, 3062790230, 3043554031, 3024478057, 3005563042, 2986809665, 2968218548, 2949790256, 2931525300, 2913424138, 2895487175, 2877714765, 2860107211, 2842664770, 2825387648, 2808276005, 2791329955, 2774549568, 2757934869, 2741485842, 2725202428, 2709084527, 2693132001, 2677344671, 2661722323, 2646264703, 2630971523, 2615842462, 2600877160, 2586075230, 2571436247, 2556959758, 2542645281, 2528492300, 2514500274, 2500668632, 2486996778, 2473484088, 2460129914, 2446933581, 2433894394, 2421011631, 2408284549, 2395712385, 2383294354, 2371029649, 2358917447, 2346956903, 2335147157, 2323487330, 2311976524, 2300613830, 2289398319, 2278329049, 2267405064, 2256625394, 2245989055, 2235495052, 2225142378, 2214930013, 2204856929, 2194922084, 2185124429, 2175462905, 2165936444, 2156543970, 2147284400, 2138156642, 2129159597, 2120292163, 2111553227, 2102941674, 2094456384, 2086096230, 2077860082, 2069746805, 2061755264, 2053884316, 2046132818, 2038499625, 2030983588, 2023583557, 2016298382, 2009126909, 2002067986, 1995120459, 1988283175, 1981554979, 1974934720, 1968421243, 1962013398, 1955710034, 1949510002, 1943412155, 1937415348, 1931518438, 1925720284, 1920019748, 1914415695, 1908906993, 1903492513, 1898171129, 1892941721, 1887803170, 1882754362, 1877794188, 1872921542, 1868135323, 1863434435]

def loN (k : Nat) : Q' :=
  Q'.mkPos (Int.ofNat (loNNums.getD k 0)) gridDen gridDen_pos

def hiD (k : Nat) : Q' :=
  Q'.mkPos (Int.ofNat (hiDNums.getD k 0)) gridDen gridDen_pos

/-! ### Node inequalities, checked in chunks of 10. -/

theorem loN_le_gN_chunk_0 :
    loN 0 ≤ gNAt 0 ∧
    loN 1 ≤ gNAt 1 ∧
    loN 2 ≤ gNAt 2 ∧
    loN 3 ≤ gNAt 3 ∧
    loN 4 ≤ gNAt 4 ∧
    loN 5 ≤ gNAt 5 ∧
    loN 6 ≤ gNAt 6 ∧
    loN 7 ≤ gNAt 7 ∧
    loN 8 ≤ gNAt 8 ∧
    loN 9 ≤ gNAt 9 := by decide

theorem gD_le_hiD_chunk_0 :
    gDAt 0 ≤ hiD 0 ∧
    gDAt 1 ≤ hiD 1 ∧
    gDAt 2 ≤ hiD 2 ∧
    gDAt 3 ≤ hiD 3 ∧
    gDAt 4 ≤ hiD 4 ∧
    gDAt 5 ≤ hiD 5 ∧
    gDAt 6 ≤ hiD 6 ∧
    gDAt 7 ≤ hiD 7 ∧
    gDAt 8 ≤ hiD 8 ∧
    gDAt 9 ≤ hiD 9 := by decide

theorem loN_le_gN_chunk_1 :
    loN 10 ≤ gNAt 10 ∧
    loN 11 ≤ gNAt 11 ∧
    loN 12 ≤ gNAt 12 ∧
    loN 13 ≤ gNAt 13 ∧
    loN 14 ≤ gNAt 14 ∧
    loN 15 ≤ gNAt 15 ∧
    loN 16 ≤ gNAt 16 ∧
    loN 17 ≤ gNAt 17 ∧
    loN 18 ≤ gNAt 18 ∧
    loN 19 ≤ gNAt 19 := by decide

theorem gD_le_hiD_chunk_1 :
    gDAt 10 ≤ hiD 10 ∧
    gDAt 11 ≤ hiD 11 ∧
    gDAt 12 ≤ hiD 12 ∧
    gDAt 13 ≤ hiD 13 ∧
    gDAt 14 ≤ hiD 14 ∧
    gDAt 15 ≤ hiD 15 ∧
    gDAt 16 ≤ hiD 16 ∧
    gDAt 17 ≤ hiD 17 ∧
    gDAt 18 ≤ hiD 18 ∧
    gDAt 19 ≤ hiD 19 := by decide

theorem loN_le_gN_chunk_2 :
    loN 20 ≤ gNAt 20 ∧
    loN 21 ≤ gNAt 21 ∧
    loN 22 ≤ gNAt 22 ∧
    loN 23 ≤ gNAt 23 ∧
    loN 24 ≤ gNAt 24 ∧
    loN 25 ≤ gNAt 25 ∧
    loN 26 ≤ gNAt 26 ∧
    loN 27 ≤ gNAt 27 ∧
    loN 28 ≤ gNAt 28 ∧
    loN 29 ≤ gNAt 29 := by decide

theorem gD_le_hiD_chunk_2 :
    gDAt 20 ≤ hiD 20 ∧
    gDAt 21 ≤ hiD 21 ∧
    gDAt 22 ≤ hiD 22 ∧
    gDAt 23 ≤ hiD 23 ∧
    gDAt 24 ≤ hiD 24 ∧
    gDAt 25 ≤ hiD 25 ∧
    gDAt 26 ≤ hiD 26 ∧
    gDAt 27 ≤ hiD 27 ∧
    gDAt 28 ≤ hiD 28 ∧
    gDAt 29 ≤ hiD 29 := by decide

theorem loN_le_gN_chunk_3 :
    loN 30 ≤ gNAt 30 ∧
    loN 31 ≤ gNAt 31 ∧
    loN 32 ≤ gNAt 32 ∧
    loN 33 ≤ gNAt 33 ∧
    loN 34 ≤ gNAt 34 ∧
    loN 35 ≤ gNAt 35 ∧
    loN 36 ≤ gNAt 36 ∧
    loN 37 ≤ gNAt 37 ∧
    loN 38 ≤ gNAt 38 ∧
    loN 39 ≤ gNAt 39 := by decide

theorem gD_le_hiD_chunk_3 :
    gDAt 30 ≤ hiD 30 ∧
    gDAt 31 ≤ hiD 31 ∧
    gDAt 32 ≤ hiD 32 ∧
    gDAt 33 ≤ hiD 33 ∧
    gDAt 34 ≤ hiD 34 ∧
    gDAt 35 ≤ hiD 35 ∧
    gDAt 36 ≤ hiD 36 ∧
    gDAt 37 ≤ hiD 37 ∧
    gDAt 38 ≤ hiD 38 ∧
    gDAt 39 ≤ hiD 39 := by decide

theorem loN_le_gN_chunk_4 :
    loN 40 ≤ gNAt 40 ∧
    loN 41 ≤ gNAt 41 ∧
    loN 42 ≤ gNAt 42 ∧
    loN 43 ≤ gNAt 43 ∧
    loN 44 ≤ gNAt 44 ∧
    loN 45 ≤ gNAt 45 ∧
    loN 46 ≤ gNAt 46 ∧
    loN 47 ≤ gNAt 47 ∧
    loN 48 ≤ gNAt 48 ∧
    loN 49 ≤ gNAt 49 := by decide

theorem gD_le_hiD_chunk_4 :
    gDAt 40 ≤ hiD 40 ∧
    gDAt 41 ≤ hiD 41 ∧
    gDAt 42 ≤ hiD 42 ∧
    gDAt 43 ≤ hiD 43 ∧
    gDAt 44 ≤ hiD 44 ∧
    gDAt 45 ≤ hiD 45 ∧
    gDAt 46 ≤ hiD 46 ∧
    gDAt 47 ≤ hiD 47 ∧
    gDAt 48 ≤ hiD 48 ∧
    gDAt 49 ≤ hiD 49 := by decide

theorem loN_le_gN_chunk_5 :
    loN 50 ≤ gNAt 50 ∧
    loN 51 ≤ gNAt 51 ∧
    loN 52 ≤ gNAt 52 ∧
    loN 53 ≤ gNAt 53 ∧
    loN 54 ≤ gNAt 54 ∧
    loN 55 ≤ gNAt 55 ∧
    loN 56 ≤ gNAt 56 ∧
    loN 57 ≤ gNAt 57 ∧
    loN 58 ≤ gNAt 58 ∧
    loN 59 ≤ gNAt 59 := by decide

theorem gD_le_hiD_chunk_5 :
    gDAt 50 ≤ hiD 50 ∧
    gDAt 51 ≤ hiD 51 ∧
    gDAt 52 ≤ hiD 52 ∧
    gDAt 53 ≤ hiD 53 ∧
    gDAt 54 ≤ hiD 54 ∧
    gDAt 55 ≤ hiD 55 ∧
    gDAt 56 ≤ hiD 56 ∧
    gDAt 57 ≤ hiD 57 ∧
    gDAt 58 ≤ hiD 58 ∧
    gDAt 59 ≤ hiD 59 := by decide

theorem loN_le_gN_chunk_6 :
    loN 60 ≤ gNAt 60 ∧
    loN 61 ≤ gNAt 61 ∧
    loN 62 ≤ gNAt 62 ∧
    loN 63 ≤ gNAt 63 ∧
    loN 64 ≤ gNAt 64 ∧
    loN 65 ≤ gNAt 65 ∧
    loN 66 ≤ gNAt 66 ∧
    loN 67 ≤ gNAt 67 ∧
    loN 68 ≤ gNAt 68 ∧
    loN 69 ≤ gNAt 69 := by decide

theorem gD_le_hiD_chunk_6 :
    gDAt 60 ≤ hiD 60 ∧
    gDAt 61 ≤ hiD 61 ∧
    gDAt 62 ≤ hiD 62 ∧
    gDAt 63 ≤ hiD 63 ∧
    gDAt 64 ≤ hiD 64 ∧
    gDAt 65 ≤ hiD 65 ∧
    gDAt 66 ≤ hiD 66 ∧
    gDAt 67 ≤ hiD 67 ∧
    gDAt 68 ≤ hiD 68 ∧
    gDAt 69 ≤ hiD 69 := by decide

theorem loN_le_gN_chunk_7 :
    loN 70 ≤ gNAt 70 ∧
    loN 71 ≤ gNAt 71 ∧
    loN 72 ≤ gNAt 72 ∧
    loN 73 ≤ gNAt 73 ∧
    loN 74 ≤ gNAt 74 ∧
    loN 75 ≤ gNAt 75 ∧
    loN 76 ≤ gNAt 76 ∧
    loN 77 ≤ gNAt 77 ∧
    loN 78 ≤ gNAt 78 ∧
    loN 79 ≤ gNAt 79 := by decide

theorem gD_le_hiD_chunk_7 :
    gDAt 70 ≤ hiD 70 ∧
    gDAt 71 ≤ hiD 71 ∧
    gDAt 72 ≤ hiD 72 ∧
    gDAt 73 ≤ hiD 73 ∧
    gDAt 74 ≤ hiD 74 ∧
    gDAt 75 ≤ hiD 75 ∧
    gDAt 76 ≤ hiD 76 ∧
    gDAt 77 ≤ hiD 77 ∧
    gDAt 78 ≤ hiD 78 ∧
    gDAt 79 ≤ hiD 79 := by decide

theorem loN_le_gN_chunk_8 :
    loN 80 ≤ gNAt 80 ∧
    loN 81 ≤ gNAt 81 ∧
    loN 82 ≤ gNAt 82 ∧
    loN 83 ≤ gNAt 83 ∧
    loN 84 ≤ gNAt 84 ∧
    loN 85 ≤ gNAt 85 ∧
    loN 86 ≤ gNAt 86 ∧
    loN 87 ≤ gNAt 87 ∧
    loN 88 ≤ gNAt 88 ∧
    loN 89 ≤ gNAt 89 := by decide

theorem gD_le_hiD_chunk_8 :
    gDAt 80 ≤ hiD 80 ∧
    gDAt 81 ≤ hiD 81 ∧
    gDAt 82 ≤ hiD 82 ∧
    gDAt 83 ≤ hiD 83 ∧
    gDAt 84 ≤ hiD 84 ∧
    gDAt 85 ≤ hiD 85 ∧
    gDAt 86 ≤ hiD 86 ∧
    gDAt 87 ≤ hiD 87 ∧
    gDAt 88 ≤ hiD 88 ∧
    gDAt 89 ≤ hiD 89 := by decide

theorem loN_le_gN_chunk_9 :
    loN 90 ≤ gNAt 90 ∧
    loN 91 ≤ gNAt 91 ∧
    loN 92 ≤ gNAt 92 ∧
    loN 93 ≤ gNAt 93 ∧
    loN 94 ≤ gNAt 94 ∧
    loN 95 ≤ gNAt 95 ∧
    loN 96 ≤ gNAt 96 ∧
    loN 97 ≤ gNAt 97 ∧
    loN 98 ≤ gNAt 98 ∧
    loN 99 ≤ gNAt 99 := by decide

theorem gD_le_hiD_chunk_9 :
    gDAt 90 ≤ hiD 90 ∧
    gDAt 91 ≤ hiD 91 ∧
    gDAt 92 ≤ hiD 92 ∧
    gDAt 93 ≤ hiD 93 ∧
    gDAt 94 ≤ hiD 94 ∧
    gDAt 95 ≤ hiD 95 ∧
    gDAt 96 ≤ hiD 96 ∧
    gDAt 97 ≤ hiD 97 ∧
    gDAt 98 ≤ hiD 98 ∧
    gDAt 99 ≤ hiD 99 := by decide

theorem loN_le_gN_chunk_10 :
    loN 100 ≤ gNAt 100 ∧
    loN 101 ≤ gNAt 101 ∧
    loN 102 ≤ gNAt 102 ∧
    loN 103 ≤ gNAt 103 ∧
    loN 104 ≤ gNAt 104 ∧
    loN 105 ≤ gNAt 105 ∧
    loN 106 ≤ gNAt 106 ∧
    loN 107 ≤ gNAt 107 ∧
    loN 108 ≤ gNAt 108 ∧
    loN 109 ≤ gNAt 109 := by decide

theorem gD_le_hiD_chunk_10 :
    gDAt 100 ≤ hiD 100 ∧
    gDAt 101 ≤ hiD 101 ∧
    gDAt 102 ≤ hiD 102 ∧
    gDAt 103 ≤ hiD 103 ∧
    gDAt 104 ≤ hiD 104 ∧
    gDAt 105 ≤ hiD 105 ∧
    gDAt 106 ≤ hiD 106 ∧
    gDAt 107 ≤ hiD 107 ∧
    gDAt 108 ≤ hiD 108 ∧
    gDAt 109 ≤ hiD 109 := by decide

theorem loN_le_gN_chunk_11 :
    loN 110 ≤ gNAt 110 ∧
    loN 111 ≤ gNAt 111 ∧
    loN 112 ≤ gNAt 112 ∧
    loN 113 ≤ gNAt 113 ∧
    loN 114 ≤ gNAt 114 ∧
    loN 115 ≤ gNAt 115 ∧
    loN 116 ≤ gNAt 116 ∧
    loN 117 ≤ gNAt 117 ∧
    loN 118 ≤ gNAt 118 ∧
    loN 119 ≤ gNAt 119 := by decide

theorem gD_le_hiD_chunk_11 :
    gDAt 110 ≤ hiD 110 ∧
    gDAt 111 ≤ hiD 111 ∧
    gDAt 112 ≤ hiD 112 ∧
    gDAt 113 ≤ hiD 113 ∧
    gDAt 114 ≤ hiD 114 ∧
    gDAt 115 ≤ hiD 115 ∧
    gDAt 116 ≤ hiD 116 ∧
    gDAt 117 ≤ hiD 117 ∧
    gDAt 118 ≤ hiD 118 ∧
    gDAt 119 ≤ hiD 119 := by decide

theorem loN_le_gN_chunk_12 :
    loN 120 ≤ gNAt 120 ∧
    loN 121 ≤ gNAt 121 ∧
    loN 122 ≤ gNAt 122 ∧
    loN 123 ≤ gNAt 123 ∧
    loN 124 ≤ gNAt 124 ∧
    loN 125 ≤ gNAt 125 ∧
    loN 126 ≤ gNAt 126 ∧
    loN 127 ≤ gNAt 127 ∧
    loN 128 ≤ gNAt 128 ∧
    loN 129 ≤ gNAt 129 := by decide

theorem gD_le_hiD_chunk_12 :
    gDAt 120 ≤ hiD 120 ∧
    gDAt 121 ≤ hiD 121 ∧
    gDAt 122 ≤ hiD 122 ∧
    gDAt 123 ≤ hiD 123 ∧
    gDAt 124 ≤ hiD 124 ∧
    gDAt 125 ≤ hiD 125 ∧
    gDAt 126 ≤ hiD 126 ∧
    gDAt 127 ≤ hiD 127 ∧
    gDAt 128 ≤ hiD 128 ∧
    gDAt 129 ≤ hiD 129 := by decide

theorem loN_le_gN_chunk_13 :
    loN 130 ≤ gNAt 130 ∧
    loN 131 ≤ gNAt 131 ∧
    loN 132 ≤ gNAt 132 ∧
    loN 133 ≤ gNAt 133 ∧
    loN 134 ≤ gNAt 134 ∧
    loN 135 ≤ gNAt 135 ∧
    loN 136 ≤ gNAt 136 ∧
    loN 137 ≤ gNAt 137 ∧
    loN 138 ≤ gNAt 138 ∧
    loN 139 ≤ gNAt 139 := by decide

theorem gD_le_hiD_chunk_13 :
    gDAt 130 ≤ hiD 130 ∧
    gDAt 131 ≤ hiD 131 ∧
    gDAt 132 ≤ hiD 132 ∧
    gDAt 133 ≤ hiD 133 ∧
    gDAt 134 ≤ hiD 134 ∧
    gDAt 135 ≤ hiD 135 ∧
    gDAt 136 ≤ hiD 136 ∧
    gDAt 137 ≤ hiD 137 ∧
    gDAt 138 ≤ hiD 138 ∧
    gDAt 139 ≤ hiD 139 := by decide

theorem loN_le_gN_chunk_14 :
    loN 140 ≤ gNAt 140 ∧
    loN 141 ≤ gNAt 141 ∧
    loN 142 ≤ gNAt 142 ∧
    loN 143 ≤ gNAt 143 ∧
    loN 144 ≤ gNAt 144 ∧
    loN 145 ≤ gNAt 145 ∧
    loN 146 ≤ gNAt 146 ∧
    loN 147 ≤ gNAt 147 ∧
    loN 148 ≤ gNAt 148 ∧
    loN 149 ≤ gNAt 149 := by decide

theorem gD_le_hiD_chunk_14 :
    gDAt 140 ≤ hiD 140 ∧
    gDAt 141 ≤ hiD 141 ∧
    gDAt 142 ≤ hiD 142 ∧
    gDAt 143 ≤ hiD 143 ∧
    gDAt 144 ≤ hiD 144 ∧
    gDAt 145 ≤ hiD 145 ∧
    gDAt 146 ≤ hiD 146 ∧
    gDAt 147 ≤ hiD 147 ∧
    gDAt 148 ≤ hiD 148 ∧
    gDAt 149 ≤ hiD 149 := by decide

theorem loN_le_gN_chunk_15 :
    loN 150 ≤ gNAt 150 ∧
    loN 151 ≤ gNAt 151 ∧
    loN 152 ≤ gNAt 152 ∧
    loN 153 ≤ gNAt 153 ∧
    loN 154 ≤ gNAt 154 ∧
    loN 155 ≤ gNAt 155 ∧
    loN 156 ≤ gNAt 156 ∧
    loN 157 ≤ gNAt 157 ∧
    loN 158 ≤ gNAt 158 ∧
    loN 159 ≤ gNAt 159 := by decide

theorem gD_le_hiD_chunk_15 :
    gDAt 150 ≤ hiD 150 ∧
    gDAt 151 ≤ hiD 151 ∧
    gDAt 152 ≤ hiD 152 ∧
    gDAt 153 ≤ hiD 153 ∧
    gDAt 154 ≤ hiD 154 ∧
    gDAt 155 ≤ hiD 155 ∧
    gDAt 156 ≤ hiD 156 ∧
    gDAt 157 ≤ hiD 157 ∧
    gDAt 158 ≤ hiD 158 ∧
    gDAt 159 ≤ hiD 159 := by decide

theorem loN_le_gN_chunk_16 :
    loN 160 ≤ gNAt 160 ∧
    loN 161 ≤ gNAt 161 ∧
    loN 162 ≤ gNAt 162 ∧
    loN 163 ≤ gNAt 163 ∧
    loN 164 ≤ gNAt 164 ∧
    loN 165 ≤ gNAt 165 ∧
    loN 166 ≤ gNAt 166 ∧
    loN 167 ≤ gNAt 167 ∧
    loN 168 ≤ gNAt 168 ∧
    loN 169 ≤ gNAt 169 := by decide

theorem gD_le_hiD_chunk_16 :
    gDAt 160 ≤ hiD 160 ∧
    gDAt 161 ≤ hiD 161 ∧
    gDAt 162 ≤ hiD 162 ∧
    gDAt 163 ≤ hiD 163 ∧
    gDAt 164 ≤ hiD 164 ∧
    gDAt 165 ≤ hiD 165 ∧
    gDAt 166 ≤ hiD 166 ∧
    gDAt 167 ≤ hiD 167 ∧
    gDAt 168 ≤ hiD 168 ∧
    gDAt 169 ≤ hiD 169 := by decide

theorem loN_le_gN_chunk_17 :
    loN 170 ≤ gNAt 170 ∧
    loN 171 ≤ gNAt 171 ∧
    loN 172 ≤ gNAt 172 ∧
    loN 173 ≤ gNAt 173 ∧
    loN 174 ≤ gNAt 174 ∧
    loN 175 ≤ gNAt 175 ∧
    loN 176 ≤ gNAt 176 ∧
    loN 177 ≤ gNAt 177 ∧
    loN 178 ≤ gNAt 178 ∧
    loN 179 ≤ gNAt 179 := by decide

theorem gD_le_hiD_chunk_17 :
    gDAt 170 ≤ hiD 170 ∧
    gDAt 171 ≤ hiD 171 ∧
    gDAt 172 ≤ hiD 172 ∧
    gDAt 173 ≤ hiD 173 ∧
    gDAt 174 ≤ hiD 174 ∧
    gDAt 175 ≤ hiD 175 ∧
    gDAt 176 ≤ hiD 176 ∧
    gDAt 177 ≤ hiD 177 ∧
    gDAt 178 ≤ hiD 178 ∧
    gDAt 179 ≤ hiD 179 := by decide

theorem loN_le_gN_chunk_18 :
    loN 180 ≤ gNAt 180 ∧
    loN 181 ≤ gNAt 181 ∧
    loN 182 ≤ gNAt 182 ∧
    loN 183 ≤ gNAt 183 ∧
    loN 184 ≤ gNAt 184 ∧
    loN 185 ≤ gNAt 185 ∧
    loN 186 ≤ gNAt 186 ∧
    loN 187 ≤ gNAt 187 ∧
    loN 188 ≤ gNAt 188 ∧
    loN 189 ≤ gNAt 189 := by decide

theorem gD_le_hiD_chunk_18 :
    gDAt 180 ≤ hiD 180 ∧
    gDAt 181 ≤ hiD 181 ∧
    gDAt 182 ≤ hiD 182 ∧
    gDAt 183 ≤ hiD 183 ∧
    gDAt 184 ≤ hiD 184 ∧
    gDAt 185 ≤ hiD 185 ∧
    gDAt 186 ≤ hiD 186 ∧
    gDAt 187 ≤ hiD 187 ∧
    gDAt 188 ≤ hiD 188 ∧
    gDAt 189 ≤ hiD 189 := by decide

theorem loN_le_gN_chunk_19 :
    loN 190 ≤ gNAt 190 ∧
    loN 191 ≤ gNAt 191 ∧
    loN 192 ≤ gNAt 192 ∧
    loN 193 ≤ gNAt 193 ∧
    loN 194 ≤ gNAt 194 ∧
    loN 195 ≤ gNAt 195 ∧
    loN 196 ≤ gNAt 196 ∧
    loN 197 ≤ gNAt 197 ∧
    loN 198 ≤ gNAt 198 ∧
    loN 199 ≤ gNAt 199 := by decide

theorem gD_le_hiD_chunk_19 :
    gDAt 190 ≤ hiD 190 ∧
    gDAt 191 ≤ hiD 191 ∧
    gDAt 192 ≤ hiD 192 ∧
    gDAt 193 ≤ hiD 193 ∧
    gDAt 194 ≤ hiD 194 ∧
    gDAt 195 ≤ hiD 195 ∧
    gDAt 196 ≤ hiD 196 ∧
    gDAt 197 ≤ hiD 197 ∧
    gDAt 198 ≤ hiD 198 ∧
    gDAt 199 ≤ hiD 199 := by decide

theorem loN_le_gN_chunk_20 :
    loN 200 ≤ gNAt 200 ∧
    loN 201 ≤ gNAt 201 ∧
    loN 202 ≤ gNAt 202 ∧
    loN 203 ≤ gNAt 203 ∧
    loN 204 ≤ gNAt 204 ∧
    loN 205 ≤ gNAt 205 ∧
    loN 206 ≤ gNAt 206 ∧
    loN 207 ≤ gNAt 207 ∧
    loN 208 ≤ gNAt 208 ∧
    loN 209 ≤ gNAt 209 := by decide

theorem gD_le_hiD_chunk_20 :
    gDAt 200 ≤ hiD 200 ∧
    gDAt 201 ≤ hiD 201 ∧
    gDAt 202 ≤ hiD 202 ∧
    gDAt 203 ≤ hiD 203 ∧
    gDAt 204 ≤ hiD 204 ∧
    gDAt 205 ≤ hiD 205 ∧
    gDAt 206 ≤ hiD 206 ∧
    gDAt 207 ≤ hiD 207 ∧
    gDAt 208 ≤ hiD 208 ∧
    gDAt 209 ≤ hiD 209 := by decide

theorem loN_le_gN_chunk_21 :
    loN 210 ≤ gNAt 210 ∧
    loN 211 ≤ gNAt 211 ∧
    loN 212 ≤ gNAt 212 ∧
    loN 213 ≤ gNAt 213 ∧
    loN 214 ≤ gNAt 214 ∧
    loN 215 ≤ gNAt 215 ∧
    loN 216 ≤ gNAt 216 ∧
    loN 217 ≤ gNAt 217 ∧
    loN 218 ≤ gNAt 218 ∧
    loN 219 ≤ gNAt 219 := by decide

theorem gD_le_hiD_chunk_21 :
    gDAt 210 ≤ hiD 210 ∧
    gDAt 211 ≤ hiD 211 ∧
    gDAt 212 ≤ hiD 212 ∧
    gDAt 213 ≤ hiD 213 ∧
    gDAt 214 ≤ hiD 214 ∧
    gDAt 215 ≤ hiD 215 ∧
    gDAt 216 ≤ hiD 216 ∧
    gDAt 217 ≤ hiD 217 ∧
    gDAt 218 ≤ hiD 218 ∧
    gDAt 219 ≤ hiD 219 := by decide

theorem loN_le_gN_chunk_22 :
    loN 220 ≤ gNAt 220 ∧
    loN 221 ≤ gNAt 221 ∧
    loN 222 ≤ gNAt 222 ∧
    loN 223 ≤ gNAt 223 ∧
    loN 224 ≤ gNAt 224 ∧
    loN 225 ≤ gNAt 225 ∧
    loN 226 ≤ gNAt 226 ∧
    loN 227 ≤ gNAt 227 ∧
    loN 228 ≤ gNAt 228 ∧
    loN 229 ≤ gNAt 229 := by decide

theorem gD_le_hiD_chunk_22 :
    gDAt 220 ≤ hiD 220 ∧
    gDAt 221 ≤ hiD 221 ∧
    gDAt 222 ≤ hiD 222 ∧
    gDAt 223 ≤ hiD 223 ∧
    gDAt 224 ≤ hiD 224 ∧
    gDAt 225 ≤ hiD 225 ∧
    gDAt 226 ≤ hiD 226 ∧
    gDAt 227 ≤ hiD 227 ∧
    gDAt 228 ≤ hiD 228 ∧
    gDAt 229 ≤ hiD 229 := by decide

theorem loN_le_gN_chunk_23 :
    loN 230 ≤ gNAt 230 ∧
    loN 231 ≤ gNAt 231 ∧
    loN 232 ≤ gNAt 232 ∧
    loN 233 ≤ gNAt 233 ∧
    loN 234 ≤ gNAt 234 ∧
    loN 235 ≤ gNAt 235 ∧
    loN 236 ≤ gNAt 236 ∧
    loN 237 ≤ gNAt 237 ∧
    loN 238 ≤ gNAt 238 ∧
    loN 239 ≤ gNAt 239 := by decide

theorem gD_le_hiD_chunk_23 :
    gDAt 230 ≤ hiD 230 ∧
    gDAt 231 ≤ hiD 231 ∧
    gDAt 232 ≤ hiD 232 ∧
    gDAt 233 ≤ hiD 233 ∧
    gDAt 234 ≤ hiD 234 ∧
    gDAt 235 ≤ hiD 235 ∧
    gDAt 236 ≤ hiD 236 ∧
    gDAt 237 ≤ hiD 237 ∧
    gDAt 238 ≤ hiD 238 ∧
    gDAt 239 ≤ hiD 239 := by decide

theorem loN_le_gN_chunk_24 :
    loN 240 ≤ gNAt 240 ∧
    loN 241 ≤ gNAt 241 ∧
    loN 242 ≤ gNAt 242 ∧
    loN 243 ≤ gNAt 243 ∧
    loN 244 ≤ gNAt 244 ∧
    loN 245 ≤ gNAt 245 ∧
    loN 246 ≤ gNAt 246 ∧
    loN 247 ≤ gNAt 247 ∧
    loN 248 ≤ gNAt 248 ∧
    loN 249 ≤ gNAt 249 := by decide

theorem gD_le_hiD_chunk_24 :
    gDAt 240 ≤ hiD 240 ∧
    gDAt 241 ≤ hiD 241 ∧
    gDAt 242 ≤ hiD 242 ∧
    gDAt 243 ≤ hiD 243 ∧
    gDAt 244 ≤ hiD 244 ∧
    gDAt 245 ≤ hiD 245 ∧
    gDAt 246 ≤ hiD 246 ∧
    gDAt 247 ≤ hiD 247 ∧
    gDAt 248 ≤ hiD 248 ∧
    gDAt 249 ≤ hiD 249 := by decide

theorem loN_le_gN_chunk_25 :
    loN 250 ≤ gNAt 250 ∧
    loN 251 ≤ gNAt 251 ∧
    loN 252 ≤ gNAt 252 ∧
    loN 253 ≤ gNAt 253 ∧
    loN 254 ≤ gNAt 254 ∧
    loN 255 ≤ gNAt 255 ∧
    loN 256 ≤ gNAt 256 ∧
    loN 257 ≤ gNAt 257 ∧
    loN 258 ≤ gNAt 258 ∧
    loN 259 ≤ gNAt 259 := by decide

theorem gD_le_hiD_chunk_25 :
    gDAt 250 ≤ hiD 250 ∧
    gDAt 251 ≤ hiD 251 ∧
    gDAt 252 ≤ hiD 252 ∧
    gDAt 253 ≤ hiD 253 ∧
    gDAt 254 ≤ hiD 254 ∧
    gDAt 255 ≤ hiD 255 ∧
    gDAt 256 ≤ hiD 256 ∧
    gDAt 257 ≤ hiD 257 ∧
    gDAt 258 ≤ hiD 258 ∧
    gDAt 259 ≤ hiD 259 := by decide

theorem loN_le_gN_chunk_26 :
    loN 260 ≤ gNAt 260 ∧
    loN 261 ≤ gNAt 261 ∧
    loN 262 ≤ gNAt 262 ∧
    loN 263 ≤ gNAt 263 ∧
    loN 264 ≤ gNAt 264 ∧
    loN 265 ≤ gNAt 265 ∧
    loN 266 ≤ gNAt 266 ∧
    loN 267 ≤ gNAt 267 ∧
    loN 268 ≤ gNAt 268 ∧
    loN 269 ≤ gNAt 269 := by decide

theorem gD_le_hiD_chunk_26 :
    gDAt 260 ≤ hiD 260 ∧
    gDAt 261 ≤ hiD 261 ∧
    gDAt 262 ≤ hiD 262 ∧
    gDAt 263 ≤ hiD 263 ∧
    gDAt 264 ≤ hiD 264 ∧
    gDAt 265 ≤ hiD 265 ∧
    gDAt 266 ≤ hiD 266 ∧
    gDAt 267 ≤ hiD 267 ∧
    gDAt 268 ≤ hiD 268 ∧
    gDAt 269 ≤ hiD 269 := by decide

theorem loN_le_gN_chunk_27 :
    loN 270 ≤ gNAt 270 ∧
    loN 271 ≤ gNAt 271 ∧
    loN 272 ≤ gNAt 272 ∧
    loN 273 ≤ gNAt 273 ∧
    loN 274 ≤ gNAt 274 ∧
    loN 275 ≤ gNAt 275 ∧
    loN 276 ≤ gNAt 276 ∧
    loN 277 ≤ gNAt 277 ∧
    loN 278 ≤ gNAt 278 ∧
    loN 279 ≤ gNAt 279 := by decide

theorem gD_le_hiD_chunk_27 :
    gDAt 270 ≤ hiD 270 ∧
    gDAt 271 ≤ hiD 271 ∧
    gDAt 272 ≤ hiD 272 ∧
    gDAt 273 ≤ hiD 273 ∧
    gDAt 274 ≤ hiD 274 ∧
    gDAt 275 ≤ hiD 275 ∧
    gDAt 276 ≤ hiD 276 ∧
    gDAt 277 ≤ hiD 277 ∧
    gDAt 278 ≤ hiD 278 ∧
    gDAt 279 ≤ hiD 279 := by decide

theorem loN_le_gN_chunk_28 :
    loN 280 ≤ gNAt 280 ∧
    loN 281 ≤ gNAt 281 ∧
    loN 282 ≤ gNAt 282 ∧
    loN 283 ≤ gNAt 283 ∧
    loN 284 ≤ gNAt 284 ∧
    loN 285 ≤ gNAt 285 ∧
    loN 286 ≤ gNAt 286 ∧
    loN 287 ≤ gNAt 287 ∧
    loN 288 ≤ gNAt 288 ∧
    loN 289 ≤ gNAt 289 := by decide

theorem gD_le_hiD_chunk_28 :
    gDAt 280 ≤ hiD 280 ∧
    gDAt 281 ≤ hiD 281 ∧
    gDAt 282 ≤ hiD 282 ∧
    gDAt 283 ≤ hiD 283 ∧
    gDAt 284 ≤ hiD 284 ∧
    gDAt 285 ≤ hiD 285 ∧
    gDAt 286 ≤ hiD 286 ∧
    gDAt 287 ≤ hiD 287 ∧
    gDAt 288 ≤ hiD 288 ∧
    gDAt 289 ≤ hiD 289 := by decide

theorem loN_le_gN_chunk_29 :
    loN 290 ≤ gNAt 290 ∧
    loN 291 ≤ gNAt 291 ∧
    loN 292 ≤ gNAt 292 ∧
    loN 293 ≤ gNAt 293 ∧
    loN 294 ≤ gNAt 294 ∧
    loN 295 ≤ gNAt 295 ∧
    loN 296 ≤ gNAt 296 ∧
    loN 297 ≤ gNAt 297 ∧
    loN 298 ≤ gNAt 298 ∧
    loN 299 ≤ gNAt 299 := by decide

theorem gD_le_hiD_chunk_29 :
    gDAt 290 ≤ hiD 290 ∧
    gDAt 291 ≤ hiD 291 ∧
    gDAt 292 ≤ hiD 292 ∧
    gDAt 293 ≤ hiD 293 ∧
    gDAt 294 ≤ hiD 294 ∧
    gDAt 295 ≤ hiD 295 ∧
    gDAt 296 ≤ hiD 296 ∧
    gDAt 297 ≤ hiD 297 ∧
    gDAt 298 ≤ hiD 298 ∧
    gDAt 299 ≤ hiD 299 := by decide

theorem loN_le_gN_chunk_30 :
    loN 300 ≤ gNAt 300 ∧
    loN 301 ≤ gNAt 301 ∧
    loN 302 ≤ gNAt 302 ∧
    loN 303 ≤ gNAt 303 ∧
    loN 304 ≤ gNAt 304 ∧
    loN 305 ≤ gNAt 305 ∧
    loN 306 ≤ gNAt 306 ∧
    loN 307 ≤ gNAt 307 ∧
    loN 308 ≤ gNAt 308 ∧
    loN 309 ≤ gNAt 309 := by decide

theorem gD_le_hiD_chunk_30 :
    gDAt 300 ≤ hiD 300 ∧
    gDAt 301 ≤ hiD 301 ∧
    gDAt 302 ≤ hiD 302 ∧
    gDAt 303 ≤ hiD 303 ∧
    gDAt 304 ≤ hiD 304 ∧
    gDAt 305 ≤ hiD 305 ∧
    gDAt 306 ≤ hiD 306 ∧
    gDAt 307 ≤ hiD 307 ∧
    gDAt 308 ≤ hiD 308 ∧
    gDAt 309 ≤ hiD 309 := by decide

theorem loN_le_gN_chunk_31 :
    loN 310 ≤ gNAt 310 ∧
    loN 311 ≤ gNAt 311 ∧
    loN 312 ≤ gNAt 312 ∧
    loN 313 ≤ gNAt 313 ∧
    loN 314 ≤ gNAt 314 ∧
    loN 315 ≤ gNAt 315 ∧
    loN 316 ≤ gNAt 316 ∧
    loN 317 ≤ gNAt 317 ∧
    loN 318 ≤ gNAt 318 ∧
    loN 319 ≤ gNAt 319 := by decide

theorem gD_le_hiD_chunk_31 :
    gDAt 310 ≤ hiD 310 ∧
    gDAt 311 ≤ hiD 311 ∧
    gDAt 312 ≤ hiD 312 ∧
    gDAt 313 ≤ hiD 313 ∧
    gDAt 314 ≤ hiD 314 ∧
    gDAt 315 ≤ hiD 315 ∧
    gDAt 316 ≤ hiD 316 ∧
    gDAt 317 ≤ hiD 317 ∧
    gDAt 318 ≤ hiD 318 ∧
    gDAt 319 ≤ hiD 319 := by decide

theorem loN_le_gN_chunk_32 :
    loN 320 ≤ gNAt 320 ∧
    loN 321 ≤ gNAt 321 ∧
    loN 322 ≤ gNAt 322 ∧
    loN 323 ≤ gNAt 323 ∧
    loN 324 ≤ gNAt 324 ∧
    loN 325 ≤ gNAt 325 ∧
    loN 326 ≤ gNAt 326 ∧
    loN 327 ≤ gNAt 327 ∧
    loN 328 ≤ gNAt 328 ∧
    loN 329 ≤ gNAt 329 := by decide

theorem gD_le_hiD_chunk_32 :
    gDAt 320 ≤ hiD 320 ∧
    gDAt 321 ≤ hiD 321 ∧
    gDAt 322 ≤ hiD 322 ∧
    gDAt 323 ≤ hiD 323 ∧
    gDAt 324 ≤ hiD 324 ∧
    gDAt 325 ≤ hiD 325 ∧
    gDAt 326 ≤ hiD 326 ∧
    gDAt 327 ≤ hiD 327 ∧
    gDAt 328 ≤ hiD 328 ∧
    gDAt 329 ≤ hiD 329 := by decide

theorem loN_le_gN_chunk_33 :
    loN 330 ≤ gNAt 330 ∧
    loN 331 ≤ gNAt 331 ∧
    loN 332 ≤ gNAt 332 ∧
    loN 333 ≤ gNAt 333 ∧
    loN 334 ≤ gNAt 334 ∧
    loN 335 ≤ gNAt 335 ∧
    loN 336 ≤ gNAt 336 ∧
    loN 337 ≤ gNAt 337 ∧
    loN 338 ≤ gNAt 338 ∧
    loN 339 ≤ gNAt 339 := by decide

theorem gD_le_hiD_chunk_33 :
    gDAt 330 ≤ hiD 330 ∧
    gDAt 331 ≤ hiD 331 ∧
    gDAt 332 ≤ hiD 332 ∧
    gDAt 333 ≤ hiD 333 ∧
    gDAt 334 ≤ hiD 334 ∧
    gDAt 335 ≤ hiD 335 ∧
    gDAt 336 ≤ hiD 336 ∧
    gDAt 337 ≤ hiD 337 ∧
    gDAt 338 ≤ hiD 338 ∧
    gDAt 339 ≤ hiD 339 := by decide

theorem loN_le_gN_chunk_34 :
    loN 340 ≤ gNAt 340 ∧
    loN 341 ≤ gNAt 341 ∧
    loN 342 ≤ gNAt 342 ∧
    loN 343 ≤ gNAt 343 ∧
    loN 344 ≤ gNAt 344 ∧
    loN 345 ≤ gNAt 345 ∧
    loN 346 ≤ gNAt 346 ∧
    loN 347 ≤ gNAt 347 ∧
    loN 348 ≤ gNAt 348 ∧
    loN 349 ≤ gNAt 349 := by decide

theorem gD_le_hiD_chunk_34 :
    gDAt 340 ≤ hiD 340 ∧
    gDAt 341 ≤ hiD 341 ∧
    gDAt 342 ≤ hiD 342 ∧
    gDAt 343 ≤ hiD 343 ∧
    gDAt 344 ≤ hiD 344 ∧
    gDAt 345 ≤ hiD 345 ∧
    gDAt 346 ≤ hiD 346 ∧
    gDAt 347 ≤ hiD 347 ∧
    gDAt 348 ≤ hiD 348 ∧
    gDAt 349 ≤ hiD 349 := by decide

theorem loN_le_gN_chunk_35 :
    loN 350 ≤ gNAt 350 ∧
    loN 351 ≤ gNAt 351 ∧
    loN 352 ≤ gNAt 352 ∧
    loN 353 ≤ gNAt 353 ∧
    loN 354 ≤ gNAt 354 ∧
    loN 355 ≤ gNAt 355 ∧
    loN 356 ≤ gNAt 356 ∧
    loN 357 ≤ gNAt 357 ∧
    loN 358 ≤ gNAt 358 ∧
    loN 359 ≤ gNAt 359 := by decide

theorem gD_le_hiD_chunk_35 :
    gDAt 350 ≤ hiD 350 ∧
    gDAt 351 ≤ hiD 351 ∧
    gDAt 352 ≤ hiD 352 ∧
    gDAt 353 ≤ hiD 353 ∧
    gDAt 354 ≤ hiD 354 ∧
    gDAt 355 ≤ hiD 355 ∧
    gDAt 356 ≤ hiD 356 ∧
    gDAt 357 ≤ hiD 357 ∧
    gDAt 358 ≤ hiD 358 ∧
    gDAt 359 ≤ hiD 359 := by decide

theorem loN_le_gN_chunk_36 :
    loN 360 ≤ gNAt 360 ∧
    loN 361 ≤ gNAt 361 ∧
    loN 362 ≤ gNAt 362 ∧
    loN 363 ≤ gNAt 363 ∧
    loN 364 ≤ gNAt 364 ∧
    loN 365 ≤ gNAt 365 ∧
    loN 366 ≤ gNAt 366 ∧
    loN 367 ≤ gNAt 367 ∧
    loN 368 ≤ gNAt 368 ∧
    loN 369 ≤ gNAt 369 := by decide

theorem gD_le_hiD_chunk_36 :
    gDAt 360 ≤ hiD 360 ∧
    gDAt 361 ≤ hiD 361 ∧
    gDAt 362 ≤ hiD 362 ∧
    gDAt 363 ≤ hiD 363 ∧
    gDAt 364 ≤ hiD 364 ∧
    gDAt 365 ≤ hiD 365 ∧
    gDAt 366 ≤ hiD 366 ∧
    gDAt 367 ≤ hiD 367 ∧
    gDAt 368 ≤ hiD 368 ∧
    gDAt 369 ≤ hiD 369 := by decide

theorem loN_le_gN_chunk_37 :
    loN 370 ≤ gNAt 370 ∧
    loN 371 ≤ gNAt 371 ∧
    loN 372 ≤ gNAt 372 ∧
    loN 373 ≤ gNAt 373 ∧
    loN 374 ≤ gNAt 374 ∧
    loN 375 ≤ gNAt 375 ∧
    loN 376 ≤ gNAt 376 ∧
    loN 377 ≤ gNAt 377 ∧
    loN 378 ≤ gNAt 378 ∧
    loN 379 ≤ gNAt 379 := by decide

theorem gD_le_hiD_chunk_37 :
    gDAt 370 ≤ hiD 370 ∧
    gDAt 371 ≤ hiD 371 ∧
    gDAt 372 ≤ hiD 372 ∧
    gDAt 373 ≤ hiD 373 ∧
    gDAt 374 ≤ hiD 374 ∧
    gDAt 375 ≤ hiD 375 ∧
    gDAt 376 ≤ hiD 376 ∧
    gDAt 377 ≤ hiD 377 ∧
    gDAt 378 ≤ hiD 378 ∧
    gDAt 379 ≤ hiD 379 := by decide

theorem loN_le_gN_chunk_38 :
    loN 380 ≤ gNAt 380 ∧
    loN 381 ≤ gNAt 381 ∧
    loN 382 ≤ gNAt 382 ∧
    loN 383 ≤ gNAt 383 ∧
    loN 384 ≤ gNAt 384 ∧
    loN 385 ≤ gNAt 385 ∧
    loN 386 ≤ gNAt 386 ∧
    loN 387 ≤ gNAt 387 ∧
    loN 388 ≤ gNAt 388 ∧
    loN 389 ≤ gNAt 389 := by decide

theorem gD_le_hiD_chunk_38 :
    gDAt 380 ≤ hiD 380 ∧
    gDAt 381 ≤ hiD 381 ∧
    gDAt 382 ≤ hiD 382 ∧
    gDAt 383 ≤ hiD 383 ∧
    gDAt 384 ≤ hiD 384 ∧
    gDAt 385 ≤ hiD 385 ∧
    gDAt 386 ≤ hiD 386 ∧
    gDAt 387 ≤ hiD 387 ∧
    gDAt 388 ≤ hiD 388 ∧
    gDAt 389 ≤ hiD 389 := by decide

theorem loN_le_gN_chunk_39 :
    loN 390 ≤ gNAt 390 ∧
    loN 391 ≤ gNAt 391 ∧
    loN 392 ≤ gNAt 392 ∧
    loN 393 ≤ gNAt 393 ∧
    loN 394 ≤ gNAt 394 ∧
    loN 395 ≤ gNAt 395 ∧
    loN 396 ≤ gNAt 396 ∧
    loN 397 ≤ gNAt 397 ∧
    loN 398 ≤ gNAt 398 ∧
    loN 399 ≤ gNAt 399 := by decide

theorem gD_le_hiD_chunk_39 :
    gDAt 390 ≤ hiD 390 ∧
    gDAt 391 ≤ hiD 391 ∧
    gDAt 392 ≤ hiD 392 ∧
    gDAt 393 ≤ hiD 393 ∧
    gDAt 394 ≤ hiD 394 ∧
    gDAt 395 ≤ hiD 395 ∧
    gDAt 396 ≤ hiD 396 ∧
    gDAt 397 ≤ hiD 397 ∧
    gDAt 398 ≤ hiD 398 ∧
    gDAt 399 ≤ hiD 399 := by decide

theorem loN_le_gN_chunk_40 :
    loN 400 ≤ gNAt 400 := by decide

theorem gD_le_hiD_chunk_40 :
    gDAt 400 ≤ hiD 400 := by decide

/-! ## Trapezoid lower / upper sums and the rational certificate -/

def trapW (k : Nat) : Q' :=
  if k = 0 ∨ k = gridM then Q'.mkPos 1 (2 * gridM) (by decide)
  else Q'.mkPos 1 gridM gridM_pos

def trapNLo : Q' := finSum (fun k => loN k * trapW k) (gridM + 1)

def trapDHi : Q' := finSum (fun k => hiD k * trapW k) (gridM + 1)

def remN : Q' := LN2 * Q'.mkPos 1 (12 * gridM * gridM) (by decide)

def remD : Q' := LD2 * Q'.mkPos 1 (12 * gridM * gridM) (by decide)

/-- Closed value of the outward-rounded trapezoid numerator sum. -/
def trapNLoVal : Q' := Q'.mkPos 358357106323 400000000000 (by decide)

/-- Closed value of the outward-rounded trapezoid denominator sum. -/
def trapDHiVal : Q' := Q'.mkPos 2648807068133 800000000000 (by decide)

theorem trapNLo_val : trapNLo.eqv trapNLoVal := by decide

theorem trapDHi_val : trapDHi.eqv trapDHiVal := by decide

def trapLower : Q' :=
  Q'.mkPos 31202698629507201909417652388980770004680503933077228 346246677877465604994894294050266054218358418705130957 (by decide)

theorem trapLower_ge_nine_hundredths : nineHundredths ≤ trapLower := by decide

/-- OPEN: the aligned single-link W₁ influence at u = 1/8 is at least the
rational `trapLower` constructed above.  This packages the Haar 1D
class-function reduction, the Weierstrass substitution, the S = 4 heat-kernel
tail, and the trapezoid remainder with the majorants `LN2`, `LD2`, together
with the comparison of the true integrals against the outward-rounded node
values `loN` / `hiD` (those node inequalities are proved).  See the module
docstring.  Not a formal axiom: it is an explicit hypothesis of the no-go
theorems below. -/
def AlignedW1LowerOPEN (κ : Q') : Prop := trapLower ≤ κ

theorem aligned_kappa_ge_nine_hundredths
    (κ : Q') (h : AlignedW1LowerOPEN κ) : nineHundredths ≤ κ :=
  Q'.le_trans' _ _ _ trapLower_ge_nine_hundredths h

theorem twelve_kappa_gt_one (κ : Q') (_h0 : (0 : Q') ≤ κ)
    (h : AlignedW1LowerOPEN κ) : (1 : Q') < (12 : Q') * κ :=
  lt_of_lt_of_le' twelve_mul_nine_hundredths_gt_one
    (Q'.mul_le_mul_of_nonneg_left _ _ _
      (aligned_kappa_ge_nine_hundredths κ h) (by decide : (0 : Q') ≤ (12 : Q')))

theorem sixteen_kappa_gt_one (κ : Q') (_h0 : (0 : Q') ≤ κ)
    (h : AlignedW1LowerOPEN κ) : (1 : Q') < (16 : Q') * κ :=
  lt_of_lt_of_le' sixteen_mul_nine_hundredths_gt_one
    (Q'.mul_le_mul_of_nonneg_left _ _ _
      (aligned_kappa_ge_nine_hundredths κ h) (by decide : (0 : Q') ≤ (16 : Q')))

theorem saw_path_sum_misses_budget (κ : Q') (_h0 : (0 : Q') ≤ κ)
    (h : AlignedW1LowerOPEN κ) :
    budgetSliceAmp < sawPartial κ :=
  lt_of_lt_of_le' sawFloor_gt_budget
    (Q'.le_trans' _ _ _ sawPartial_at_lower
      (sawPartial_mono nineHundredths_nonneg
        (aligned_kappa_ge_nine_hundredths κ h)))

/-! ## Axiom audit -/

#print axioms origin0_degree12
#print axioms origin1_degree12
#print axioms origin2_degree12
#print axioms plaquette_neighbours_twelve
#print axioms t1_degree_origin0
#print axioms t1_degree_origin1
#print axioms t1_degree_origin2
#print axioms t1_unique_origin0
#print axioms t1_neighbours_sixteen
#print axioms sawCount_zero
#print axioms sawCount_one
#print axioms sawCount_two
#print axioms sawCount_three
#print axioms sawC0_eq
#print axioms sawC1_eq
#print axioms sawC2_eq
#print axioms sawC3_eq
#print axioms twelve_mul_nine_hundredths_gt_one
#print axioms sixteen_mul_nine_hundredths_gt_one
#print axioms sawPartial_at_lower
#print axioms sawFloor_gt_budget
#print axioms mul_self_nonneg
#print axioms sawPartial_mono
#print axioms trapNLo_val
#print axioms trapDHi_val
#print axioms trapLower_ge_nine_hundredths
#print axioms aligned_kappa_ge_nine_hundredths
#print axioms twelve_kappa_gt_one
#print axioms sixteen_kappa_gt_one
#print axioms saw_path_sum_misses_budget
#print axioms loN_le_gN_chunk_0
#print axioms gD_le_hiD_chunk_0
#print axioms loN_le_gN_chunk_40
#print axioms gD_le_hiD_chunk_40

end YMGap.Continuum.SmallBlockNoGo
