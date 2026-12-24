import YangMills.Lattice.Coordinates.IntegralsOfTheWilsonMeasure
import YangMills.Gibbs.Coordinates.BondsOfTheTorusLatticeAndThePeriodicExtension

open MeasureTheory
namespace YangMills.Construction.WilsonIntegration
open PeriodicLattice InfiniteLattice
variable {L m K : ℕ} {β : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lifted (hd : AEMeasurable (fun U => ENNReal.ofReal (boltzmannWeight β U)) (productHaarMeasure L m (K : ℤ)))
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {G : GaugeField (meshSize L (K : ℤ)) → E}
    (hG : Measurable G) : ∫ x, G x ∂liftedWilsonMeasure L m K β = (partitionFunction L m K β)⁻¹ •
    ∫ U, boltzmannWeight β U • G (liftField L m (K : ℤ) U) ∂productHaarMeasure L m (K : ℤ) := by
  rw [liftedWilsonMeasure, integral_map (measurable_liftField L m (K : ℤ)).aemeasurable hG.aestronglyMeasurable]
  exact integral hd _

end YangMills.Construction.WilsonIntegration
