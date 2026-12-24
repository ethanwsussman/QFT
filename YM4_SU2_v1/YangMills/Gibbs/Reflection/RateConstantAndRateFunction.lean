import Mathlib
noncomputable section
namespace YangMills.Construction.SmearingFilter
def spectralRateConst : ℝ := 10^16
def spectralRateFn (u : ℝ) : ℝ := spectralRateConst * u ^ 2
end YangMills.Construction.SmearingFilter
end
