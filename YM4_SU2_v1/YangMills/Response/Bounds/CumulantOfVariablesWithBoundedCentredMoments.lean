import YangMills.Lattice.Analysis.BoundedRealRandomVariable
import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
open MeasureTheory
namespace YangMills.Construction.AdmissibleConstants
def CumulantBoundByCentredMoments : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ)
    (Z : Fin n → Ω → ℝ) (G : Fin n → ℝ), 2 ≤ n → (∀ i, Probability.IsBoundedRealRV (Z i)) → (∀ i, 0 ≤ G i) →
    (∀ J : Finset (Fin n), J.Nonempty → |∫ ω, ∏ i ∈ J, (Z i ω - ∫ ω', Z i ω' ∂ν) ∂ν| ≤ ∏ i ∈ J, G i) →
    ‖Cumulants.mixedCumulant ν Z‖ ≤ 2 ^ n * (n.factorial : ℝ) * ∏ i, G i
end YangMills.Construction.AdmissibleConstants
