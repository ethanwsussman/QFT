import Mathlib
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace YangMills.Construction.WeakIntegralConvergence
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {l : Filter ι} {μ : ι → Measure X} {ν : Measure X}
theorem rclike_of_real [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ f : X →ᵇ ℝ, Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)))
    {𝕜 : Type*} [RCLike 𝕜] (F : X →ᵇ 𝕜) : Tendsto (fun i => ∫ x, F x ∂μ i) l (𝓝 (∫ x, F x ∂ν)) := by
  let ρ : ι → FiniteMeasure X := fun i => ⟨μ i, inferInstance⟩
  have hρ : Tendsto ρ l (𝓝 (⟨ν, inferInstance⟩ : FiniteMeasure X)) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr h
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp hρ F
theorem continuous_probability_integral {𝕜 : Type*} [RCLike 𝕜] (f : X →ᵇ 𝕜) :
    Continuous fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X) := by
  refine continuous_iff_continuousAt.mpr fun μ => ?_
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) f
end YangMills.Construction.WeakIntegralConvergence
