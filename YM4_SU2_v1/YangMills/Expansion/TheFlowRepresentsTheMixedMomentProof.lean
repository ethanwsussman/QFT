import YangMills.Expansion.Coupling.FlowOfTheTotalDensities
open Filter
open scoped Quaternion
noncomputable section
namespace YangMills.Construction.TopAux
open BlockAverages WeightedResponses TorusLumps SlopeCoefficient TotalDensityFlow
private instance sideFilter_neBot (L : ℕ) : (TotalDensityFlow.sideFilter L).NeBot := by
  unfold TotalDensityFlow.sideFilter; infer_instance
theorem inner_quaternionUnitI_self : inner ℝ (quaternionI : ℍ[ℝ]) (quaternionI : ℍ[ℝ]) = 1 := by
  rw [Quaternion.inner_self, Quaternion.normSq_def']; norm_num [quaternionI]
end YangMills.Construction.TopAux
end
