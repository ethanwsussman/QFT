import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
open MeasureTheory Set
namespace YangMills.Construction.PeriodicLattice
namespace WilsonWeightGaugeInvariance
structure MeasureProperties (L m K : ℕ) (β : ℝ) : Prop where
  integrable : Integrable (boltzmannWeight β) (productHaarMeasure L m (K : ℤ))
  partition_pos : 0 < partitionFunction L m K β
  haar_probability : IsProbabilityMeasure (productHaarMeasure L m (K : ℤ))
  probability : IsProbabilityMeasure (wilsonGibbsMeasure L m K β)
  supported : wilsonGibbsMeasure L m K β (compactGaugeFields L m (K : ℤ))ᶜ = 0
def statement : Prop := ∀ (L m K : ℕ) (β : ℝ), 1 < L → 0 < m → 0 < K → MeasureProperties L m K β
end WilsonWeightGaugeInvariance
end YangMills.Construction.PeriodicLattice
