import YMGap.RG.W1Psd.Defs
/-
# W1Psd.Check.Rayleigh — kernel check of the certificate's Rayleigh bound at the certificate's own
vector `zStar = K y` (`y = fl(v0/d)`, integer-scaled; the quotient is scale invariant):
`l0 · zᵀK⁻¹z ≤ zᵀM~z − ε_M zᵀz` and `zᵀK⁻¹z > 0`.  U(1)-true.
-/
namespace YMGap.RG.W1Psd
open YMGap.Constructive YMGap.RG.W1Cert

theorem rayDen_pos : 0 < DKnum zStar := by decide +kernel

theorem rayleigh_l0 : l0 * rayDen zStar ≤ rayNum zStar := by decide +kernel

end YMGap.RG.W1Psd
