import Mathlib
open MeasureTheory
namespace YangMills.Construction.Probability
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def complexExpectation (μ : Measure Ω) (f : Ω → ℂ) : ℂ := ∫ ω, f ω ∂μ
end YangMills.Construction.Probability
