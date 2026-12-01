/-
**G9 — `f ≥ fmin` on `[−1,1]` as a kernel-checked rational Bernstein certificate.**

`f(U) = Σ_t (t+1) w^{t(t+2)} χ_t(U)` with `w = 779/1000`; in `x = cos θ`,
`χ_t = U_t(x)` (Chebyshev, second kind, the `CentreFlip.cheb` recurrence).  The
degree-6 truncation (`t ≤ t0 = 6`, the same `t0` as `W1Cert.epsT0`) is

  `fT x = (1/D)·Σ_{t≤6} (t+1)·779^{t(t+2)}·1000^{48−t(t+2)}·U_t(x)`,   `D = 1000^48`,

so `fT x = Σ_{t≤6} (t+1)·w^{t(t+2)}·U_t(x)` exactly (`fT_coeff_ok`).

**Certificate.**  With `c = fmin + epsT0 = cnum/cden` (the two `W1Cert` constants),
the polynomial identity (in the indeterminate `x`)

  `64·cden·F(x) = 64·cnum·D + Σ_{i≤6} B_i (x+1)^i (1−x)^{6−i}`,   all `B_i ≥ 0`,

(`F = D·fT`) is checked by the repo's reflective ring normaliser
(`RingNormaliser.poly_identity_of_normal_eq`, `decide` on canonical forms).  One
Bernstein patch on the whole of `[−1,1]` suffices (no subdivision).  Hence
`fmin + epsT0 ≤ fT x` for every rational `x ∈ [−1,1]` (`fmin_add_epsT0_le_fT`).
The minimum is at `x = −1` (θ = π), margin `fT(−1) − c ≈ 1.87·10⁻⁵`; the value at
`x = −1` is computed through the centre flip `U_t(−1) = (−1)^t U_t(1)`
(`F_neg_one_via_CF`).

**What stays OPEN.**  Only the character tail `f − fT` (t ≥ 7), stated as
`CharTailLower_OPEN f`: `fT x ≤ f x + epsT0` on `[−1,1]`.  That is the same tail
input W1Cert's face truncation already needs (`epsT0 ≥ Σ_{t>6}(t+1)² w^{t(t+2)}`:
finite part `epsT0_ge_tail` kernel-checked there, infinite part analytic, plus
`|U_t| ≤ t+1`).  Under it, `fmin ≤ f x` (`fmin_le_f_of_tail`).  This replaces the
Python 3·10⁶-point grid + Lipschitz check behind `W1Cert.fmin`.

Mathlib-free; axioms ⊆ {propext, Quot.sound}; no sorry.  U(1)-true (pure arithmetic).
-/
import YMGap.Continuum.RingNormaliser
import YMGap.RG.W1CertRational
import YMGap.RG.CentreFlipChebyshev

set_option maxRecDepth 200000

namespace YMGap.RG.Fmin

open YMGap.Constructive
open YMGap.Continuum.RingNormaliser

/-- `U_n(x)` as reflective syntax in the variable `x = var 0`. -/
def Uexpr : Nat → PolyExpr
  | 0 => .const 1
  | 1 => .mul (.const 2) (.var 0)
  | n + 2 => .add (.mul (.mul (.const 2) (.var 0)) (Uexpr (n + 1))) (.neg (Uexpr n))

/-- `U_n(x)` over `Q'`: `U_0 = 1`, `U_1 = 2x`, `U_{n+2} = 2x·U_{n+1} − U_n`. -/
def chebQ : Nat → Q' → Q'
  | 0, _ => Q'.ofInt 1
  | 1, x => Q'.ofInt 2 * x
  | n + 2, x => Q'.ofInt 2 * x * chebQ (n + 1) x + -(chebQ n x)

theorem eval_Uexpr : ∀ (n : Nat) (x : Q'), eval (fun _ => x) (Uexpr n) = chebQ n x
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, x => by
    show eval (fun _ => x) (.mul (.mul (.const 2) (.var 0)) (Uexpr (n + 1)))
        + -(eval (fun _ => x) (Uexpr n)) = _
    show Q'.ofInt 2 * x * eval (fun _ => x) (Uexpr (n + 1)) + -(eval (fun _ => x) (Uexpr n)) = _
    rw [eval_Uexpr (n + 1) x, eval_Uexpr n x]
    rfl

/-- Scaled coefficient `s_t = (t+1)·779^{t(t+2)}·1000^{48−t(t+2)}` (for `t ≤ 6`). -/
def sc (t : Nat) : Int := (((t + 1) * 779 ^ (t * (t + 2)) * 1000 ^ (48 - t * (t + 2)) : Nat) : Int)

/-- `D = 1000^48`. -/
def Dsc : Nat := 1000 ^ 48

/-- `F = Σ_{t≤n} s_t U_t`. -/
def Fpart : Nat → PolyExpr
  | 0 => .mul (.const (sc 0)) (Uexpr 0)
  | n + 1 => .add (Fpart n) (.mul (.const (sc (n + 1))) (Uexpr (n + 1)))

def Fexpr : PolyExpr := Fpart 6

/-- `F(x) = D·fT(x)`. -/
def Fval (x : Q') : Q' := eval (fun _ => x) Fexpr

/-- The degree-6 truncation `fT(x) = Σ_{t≤6} (t+1) w^{t(t+2)} U_t(x)`. -/
def fT (x : Q') : Q' := Q'.mkPos 1 Dsc (by decide) * Fval x

/-- `s_t / D = (t+1)·w^{t(t+2)}` exactly, `t ≤ 6`. -/
theorem fT_coeff_ok : (List.range 7).all (fun t =>
    decide ((Q'.mkPos 1 Dsc (by decide) * Q'.ofInt (sc t)).eqv
      (Q'.ofNat (t + 1) * W1Cert.wQ ^ (t * (t + 2))))) = true := by decide

/-- `c = fmin + epsT0 = cnum / cden`. -/
def cnum : Int := 8746025079280382598685077607
def cden : Nat := 1000000000000000000000000000000

theorem c_eqv : (W1Cert.fmin + W1Cert.epsT0).eqv (Q'.mkPos cnum cden (by decide)) := by decide

/-- Bernstein coefficients on `[−1,1]` (scaled by `64 = 2^6`). -/
def Bc : Nat → Int
  | 0 => 18672520590460208967804967408481929386015728019931331181650015656489053428520403463640692874223736122366647366093671046478317314678401842289000000000000000000000000000000
  | 1 => 176794735331291279453467563928993830662129018327106467358508209570320209271853234069842297243831799639530467168481564552791563749818361552100486000000000000000000000000000000
  | 2 => 1745739316365120125956963179952550851667981856153381035511484246657879043369336007536434111236836209699666430573351394959646399375999011463447327000000000000000000000000000000
  | 3 => 6750265213096965945162126937446410823313332486918428574327747171218059683884803195787998530317576027285570690445683322926320458212573123205518868000000000000000000000000000000
  | 4 => 12893567299975850931941657103812459111791961074633521317920194557757997272098393597377567603392658425133834430573351394959646399375999011463447327000000000000000000000000000000
  | 5 => 12082746620223070706373559111795646581076700903970691819209886278261186307915832292309430118278078266754378467168481564552791563749818361552100486000000000000000000000000000000
  | 6 => 4548824233963438002711307079985828748994137920787043853339755992206568060285506651658872035633206158325650366647366093671046478317314678401842289000000000000000000000000000000
  | _ => 0

theorem Bc_nonneg : (List.range 7).all (fun i => decide (0 ≤ Bc i)) = true := by decide

/-- `Σ_{i≤n} B_i (x+1)^i (1−x)^{6−i}`. -/
def bernPart : Nat → PolyExpr
  | 0 => .mul (.const (Bc 0)) (.mul (.pow (.add (.var 0) (.const 1)) 0)
            (.pow (.add (.const 1) (.neg (.var 0))) 6))
  | n + 1 => .add (bernPart n) (.mul (.const (Bc (n + 1)))
            (.mul (.pow (.add (.var 0) (.const 1)) (n + 1))
              (.pow (.add (.const 1) (.neg (.var 0))) (6 - (n + 1)))))

def certL : PolyExpr := .mul (.const (64 * (cden : Int))) Fexpr
def certR : PolyExpr := .add (.const (64 * cnum * (Dsc : Int))) (bernPart 6)

/-- **The certificate identity**, checked by the reflective normaliser. -/
theorem cert_normal_eq : normalize certL = normalize certR := by decide

theorem cert_identity (x : Q') :
    (Q'.ofInt (64 * (cden : Int)) * Fval x).eqv
      (Q'.ofInt (64 * cnum * (Dsc : Int)) + eval (fun _ => x) (bernPart 6)) :=
  poly_identity_of_normal_eq certL certR cert_normal_eq (fun _ => x)

theorem qpow_nonneg (a : Q') (ha : (0 : Q') ≤ a) : ∀ n, (0 : Q') ≤ qpow a n
  | 0 => (by decide : (0 : Q') ≤ 1)
  | n + 1 => Q'.mul_nonneg _ _ (qpow_nonneg a ha n) ha

theorem sub_nonneg' {c d : Q'} (h : c ≤ d) : (0 : Q') ≤ d + -c := by
  have h1 : c + -c ≤ d + -c := Q'.add_le_add_right c d (-c) h
  have e : (c + -c).eqv 0 :=
    Q'.eqv_trans _ _ _ (Q'.add_comm_eqv c (-c)) (Q'.neg_add_self_eqv c)
  exact Q'.le_trans' 0 (c + -c) (d + -c) (Q'.ge_of_eqv e) h1

theorem bern_nonneg (x : Q') (h1 : Q'.ofInt (-1) ≤ x) (h2 : x ≤ Q'.ofInt 1) :
    ∀ n, n ≤ 6 → (0 : Q') ≤ eval (fun _ => x) (bernPart n) := by
  have hp : (0 : Q') ≤ x + Q'.ofInt 1 := sub_nonneg' h1
  have hm : (0 : Q') ≤ Q'.ofInt 1 + -x := sub_nonneg' h2
  have hB : ∀ i, i ≤ 6 → (0 : Q') ≤ Q'.ofInt (Bc i) := by
    intro i hi
    have : (List.range 7).all (fun i => decide (0 ≤ Bc i)) = true := Bc_nonneg
    have hi' : i < 7 := Nat.lt_succ_of_le hi
    have hmem : i ∈ List.range 7 := List.mem_range.mpr hi'
    have := List.all_eq_true.mp this i hmem
    have hb : 0 ≤ Bc i := of_decide_eq_true this
    show (0 : Int) * 1 ≤ Bc i * 1
    exact Int.mul_le_mul_of_nonneg_right hb (by decide)
  intro n hn
  induction n with
  | zero =>
    exact Q'.mul_nonneg _ _ (hB 0 (by decide))
      (Q'.mul_nonneg _ _ (qpow_nonneg _ hp 0) (qpow_nonneg _ hm 6))
  | succ k ih =>
    exact Q'.zero_le_add _ _ (ih (Nat.le_of_succ_le hn))
      (Q'.mul_nonneg _ _ (hB (k + 1) hn)
        (Q'.mul_nonneg _ _ (qpow_nonneg _ hp (k + 1)) (qpow_nonneg _ hm (6 - (k + 1)))))

/-- Scaled form: `64·cnum·D ≤ 64·cden·F(x)` on `[−1,1]`. -/
theorem scaled_bound (x : Q') (h1 : Q'.ofInt (-1) ≤ x) (h2 : x ≤ Q'.ofInt 1) :
    Q'.ofInt (64 * cnum * (Dsc : Int)) ≤ Q'.ofInt (64 * (cden : Int)) * Fval x := by
  have hb := bern_nonneg x h1 h2 6 (Nat.le_refl 6)
  have h3 : Q'.ofInt (64 * cnum * (Dsc : Int)) + 0 ≤
      Q'.ofInt (64 * cnum * (Dsc : Int)) + eval (fun _ => x) (bernPart 6) :=
    Q'.add_le_add_left _ _ _ hb
  rw [Q'.add_zero'] at h3
  exact Q'.le_trans' _ _ _ h3 (Q'.ge_of_eqv (cert_identity x))

/-- **G9 main theorem.**  `fmin + epsT0 ≤ fT x` for every rational `x ∈ [−1,1]`. -/
theorem fmin_add_epsT0_le_fT (x : Q') (h1 : Q'.ofInt (-1) ≤ x) (h2 : x ≤ Q'.ofInt 1) :
    W1Cert.fmin + W1Cert.epsT0 ≤ fT x := by
  let s : Q' := Q'.mkPos 1 (64 * cden * Dsc) (by decide)
  have hs : (0 : Q') ≤ s := by decide
  have h := Q'.mul_le_mul_of_nonneg_left _ _ s (scaled_bound x h1 h2) hs
  have eL : (W1Cert.fmin + W1Cert.epsT0).eqv (s * Q'.ofInt (64 * cnum * (Dsc : Int))) := by
    decide
  have eS : (s * Q'.ofInt (64 * (cden : Int))).eqv (Q'.mkPos 1 Dsc (by decide)) := by decide
  have eR : (s * (Q'.ofInt (64 * (cden : Int)) * Fval x)).eqv (fT x) :=
    Q'.eqv_trans _ _ _ (Q'.eqv_symm (Q'.mul_assoc_eqv _ _ _))
      (Q'.mul_eqv_congr_right _ _ _ eS)
  exact Q'.le_trans' _ _ _ (Q'.le_of_eqv eL) (Q'.le_trans' _ _ _ h (Q'.le_of_eqv eR))

/-- `fmin + epsT0 ≤ fT x` with the minimum attained at `x = −1`; margin check. -/
theorem fT_neg_one_margin :
    W1Cert.fmin + W1Cert.epsT0 + Q'.mkPos 18 1000000 (by decide) ≤ fT (Q'.ofInt (-1)) := by
  decide

/-- Integer form of `F` via `CentreFlip.cheb`. -/
def Fint (x : Int) : Int :=
  sc 0 * CentreFlip.cheb 0 x + sc 1 * CentreFlip.cheb 1 x + sc 2 * CentreFlip.cheb 2 x +
  sc 3 * CentreFlip.cheb 3 x + sc 4 * CentreFlip.cheb 4 x + sc 5 * CentreFlip.cheb 5 x +
  sc 6 * CentreFlip.cheb 6 x

/-- The value at the minimiser through the centre flip `U_t(−1) = (−1)^t U_t(1)`. -/
theorem F_neg_one_via_CF :
    Fint (-1) = sc 0 * ((-1) ^ 0 * CentreFlip.cheb 0 1) + sc 1 * ((-1) ^ 1 * CentreFlip.cheb 1 1) +
      sc 2 * ((-1) ^ 2 * CentreFlip.cheb 2 1) + sc 3 * ((-1) ^ 3 * CentreFlip.cheb 3 1) +
      sc 4 * ((-1) ^ 4 * CentreFlip.cheb 4 1) + sc 5 * ((-1) ^ 5 * CentreFlip.cheb 5 1) +
      sc 6 * ((-1) ^ 6 * CentreFlip.cheb 6 1) := by
  unfold Fint
  rw [CentreFlip.cheb_neg 0 1, CentreFlip.cheb_neg 1 1, CentreFlip.cheb_neg 2 1,
    CentreFlip.cheb_neg 3 1, CentreFlip.cheb_neg 4 1, CentreFlip.cheb_neg 5 1,
    CentreFlip.cheb_neg 6 1]

/-- `Fval (−1) = Fint (−1)` and `cheb t 1 = t+1`: the minimum value is
`Σ (−1)^t (t+1)² 779^{t(t+2)} 1000^{48−t(t+2)}`. -/
theorem Fval_neg_one : (Fval (Q'.ofInt (-1))).eqv (Q'.ofInt (Fint (-1))) := by decide

theorem cheb_one_values : (List.range 7).all (fun t => CentreFlip.cheb t 1 == (t + 1 : Int)) = true := by
  decide

/-- **OPEN (character tail, U(1)-true).**  For the class function `f` written in
`x = cos θ` (restricted to rational `x`): `fT x ≤ f x + epsT0` on `[−1,1]`, i.e. the
tail `Σ_{t≥7} (t+1) w^{t(t+2)} U_t(x) ≥ −epsT0`.  Same input as W1Cert `trunc`. -/
def CharTailLower_OPEN (f : Q' → Q') : Prop :=
  ∀ x : Q', Q'.ofInt (-1) ≤ x → x ≤ Q'.ofInt 1 → fT x ≤ f x + W1Cert.epsT0

theorem add_cancel_le {a b e : Q'} (h : a + e ≤ b + e) : a ≤ b := by
  have h1 := Q'.add_le_add_right _ _ (-e) h
  have k : ∀ y : Q', ((y + e) + -e).eqv y := fun y =>
    Q'.eqv_trans _ _ _ (Q'.add_assoc_eqv y e (-e))
      (Q'.eqv_trans _ _ _ (Q'.add_eqv_congr_left y _ _
        (Q'.eqv_trans _ _ _ (Q'.add_comm_eqv e (-e)) (Q'.neg_add_self_eqv e)))
        (by rw [Q'.add_zero']; exact Q'.eqv_refl y))
  exact Q'.le_trans' _ _ _ (Q'.ge_of_eqv (k a)) (Q'.le_trans' _ _ _ h1 (Q'.le_of_eqv (k b)))

/-- **`f ≥ fmin` from the tail input alone.** -/
theorem fmin_le_f_of_tail (f : Q' → Q') (ht : CharTailLower_OPEN f)
    (x : Q') (h1 : Q'.ofInt (-1) ≤ x) (h2 : x ≤ Q'.ofInt 1) : W1Cert.fmin ≤ f x :=
  add_cancel_le (Q'.le_trans' _ _ _ (fmin_add_epsT0_le_fT x h1 h2) (ht x h1 h2))

theorem fmin_pos' : (0 : Q') < W1Cert.fmin := W1Cert.fmin_pos

end YMGap.RG.Fmin

#check @YMGap.RG.Fmin.eval_Uexpr
#check @YMGap.RG.Fmin.fT_coeff_ok
#check @YMGap.RG.Fmin.c_eqv
#check @YMGap.RG.Fmin.cert_normal_eq
#check @YMGap.RG.Fmin.cert_identity
#check @YMGap.RG.Fmin.scaled_bound
#check @YMGap.RG.Fmin.fmin_add_epsT0_le_fT
#check @YMGap.RG.Fmin.fT_neg_one_margin
#check @YMGap.RG.Fmin.F_neg_one_via_CF
#check @YMGap.RG.Fmin.Fval_neg_one
#check @YMGap.RG.Fmin.fmin_le_f_of_tail
#print axioms YMGap.RG.Fmin.eval_Uexpr
#print axioms YMGap.RG.Fmin.fT_coeff_ok
#print axioms YMGap.RG.Fmin.c_eqv
#print axioms YMGap.RG.Fmin.cert_normal_eq
#print axioms YMGap.RG.Fmin.cert_identity
#print axioms YMGap.RG.Fmin.scaled_bound
#print axioms YMGap.RG.Fmin.fmin_add_epsT0_le_fT
#print axioms YMGap.RG.Fmin.fT_neg_one_margin
#print axioms YMGap.RG.Fmin.F_neg_one_via_CF
#print axioms YMGap.RG.Fmin.Fval_neg_one
#print axioms YMGap.RG.Fmin.fmin_le_f_of_tail
