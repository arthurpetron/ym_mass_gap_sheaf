import YMGap.RG.W1Psd.Defs
/-
# W1Psd.Check.Frob — kernel check: `Σ_{i,j<322} ErUp_ij² ≤ ε_M²` (`ErUp = ⌈2^90 Er⌉ / 2^90`), i.e. the
Frobenius norm of the entrywise float-error bounds is at most `epsM`.  U(1)-true.
-/
namespace YMGap.RG.W1Psd
open YMGap.Constructive YMGap.RG.W1Cert

theorem erUp_frob_le : (⟨frobUp, 2 ^ 180 - 1⟩ : Q') ≤ epsM * epsM := by decide +kernel

end YMGap.RG.W1Psd
