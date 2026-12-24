import YangMills.Lattice.GaugeGroup.LogarithmicChartsOfASpaceOfConfigurationsProof
import YangMills.Lattice.Kernel.AveragingMapRealAnalyticAtSmallRadiiProof
import YangMills.Gibbs.MeanInAPeriodicExtensionProof
open Set
open scoped Topology Matrix.Norms.L2Operator
namespace YangMills.Construction.PeriodicLattice.BlockAverageContinuity
variable {L m : ℕ} {j j' : ℤ}
theorem pathHolonomy_mem_compactGaugeGroup {U : Bond L m j' → Matrices.ComplexMatrix2}
    (hU : U ∈ compactGaugeFields L m j') (Γ : List (Bond L m j')) : pathHolonomy U Γ ∈ compactGaugeGroup :=
  pathHolonomy_mem_submonoid Matrices.ComplexMatrix2.specialUnitary (fun b _ => hU.1 b (mem_univ b))
theorem inv_mem_compactGaugeGroup {X : Matrices.ComplexMatrix2} (hX : X ∈ compactGaugeGroup) :
    X⁻¹ ∈ compactGaugeGroup := by apply _root_.YangMills.Construction.Matrices.ConfigurationLogCharts.inv_mem_specialUnitary <;> assumption
end YangMills.Construction.PeriodicLattice.BlockAverageContinuity
