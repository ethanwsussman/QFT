import YangMills.Foundations.Analysis.IntegralsOfScaledDensities
import YangMills.Lattice.Coordinates.WilsonGibbsMeasure

open MeasureTheory
namespace YangMills.Construction.WilsonIntegration
open PeriodicLattice
variable {L m K : ℕ} {β : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral (hd : AEMeasurable (fun U => ENNReal.ofReal (boltzmannWeight β U)) (productHaarMeasure L m (K : ℤ)))
    (F : (Bond L m (K : ℤ) → Matrices.ComplexMatrix2) → E) : ∫ U, F U ∂wilsonGibbsMeasure L m K β =
    (partitionFunction L m K β)⁻¹ • ∫ U, boltzmannWeight β U • F U ∂productHaarMeasure L m (K : ℤ) := by
  exact DensityIntegration.normalized hd (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (integral_nonneg fun _ => (Real.exp_pos _).le) F


end YangMills.Construction.WilsonIntegration
