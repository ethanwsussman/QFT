import YangMills.Gibbs.Fields.ResamplingAndCylinderFunctions
open MeasureTheory Filter
open scoped Topology
namespace YangMills.Construction.InfiniteLattice
theorem GaugeField.tendsto_subseq {a : ℝ} (P : ℕ → ProbabilityMeasure (GaugeField a)) :
    ∃ (ν : ProbabilityMeasure (GaugeField a)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 ν) := by
  exact CompactSpace.tendsto_subseq P
end YangMills.Construction.InfiniteLattice
