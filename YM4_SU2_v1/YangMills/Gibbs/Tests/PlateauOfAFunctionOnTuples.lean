import YangMills.Gibbs.Reflection.LatticeRepresentatives
open Filter Topology
noncomputable section
namespace YangMills.Construction.SeparatedTuples
open YangMills.Construction.InfiniteLattice (AmbientSpace)
open YangMills.Construction.TorusMetric (euclidNormVec)
def atInfinity : Filter AmbientSpace := comap euclidNormVec atTop
instance atInfinity_neBot : atInfinity.NeBot := by
  refine NeBot.comap_of_range_mem inferInstance (mem_of_superset (Ici_mem_atTop (0 : ℝ)) ?_)
  refine @fun r hr => ⟨fun _ => r / 2, ?_⟩
  have hsum : (∑ _i : Fin 4, (r / 2) ^ 2) = r ^ 2 := by simp; ring
  simp only [euclidNormVec]; exact hsum.symm ▸ Real.sqrt_sq hr
theorem continuous_euclidNormVec : Continuous euclidNormVec := by unfold euclidNormVec; fun_prop
end YangMills.Construction.SeparatedTuples
