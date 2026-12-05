import YMGap.RG.W1Psd.Defs
/-
# W1Psd.Check.Diag — kernel checks (by `decide +kernel`): diagonal domination of `gz/2^62` by
`Gmat mu1 4 uTil` with `e_i ≤ 8`, and `c_i ≤ 44`, for all 322 rows.  U(1)-true.
-/
namespace YMGap.RG.W1Psd
open YMGap.Constructive YMGap.RG.W1Cert

theorem diag_all : allR 0 322 diagOK = true := by decide +kernel

theorem cc_le_44 : allR 0 322 (fun i => decide (cc i ≤ 44)) = true := by decide +kernel

end YMGap.RG.W1Psd
