import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
open MeasureTheory Set
open scoped ContDiff Topology

namespace YangMills.Construction
theorem exists_normalized_bump_in_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {c : E} {U : Set E} (hU : U ∈ 𝓝 c) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x ∂μ = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let b : ContDiffBump c := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨b.normed μ, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.nonneg_normed, b.integral_normed⟩
  simpa only [b.tsupport_normed_eq] using! (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
end YangMills.Construction
