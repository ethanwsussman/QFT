import YangMills.Continuum.Tests.ShellsAndScaledNorms
import YangMills.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof
import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
import YangMills.Polymers.Observables.ExpansionWeightsAndMeans
namespace YangMills.Construction.StateLaws
open TorusFields WeightedResponses TorusMetric
open InfiniteLattice (AmbientSpace)
namespace BlockMeanKernelProof
theorem euclidNormVec_le {v : AmbientSpace} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, |v i| ≤ s) :
    euclidNormVec v ≤ 2 * s := by apply ConfigSpace.BoxGeometry.sqrt_sum_sq_le_two_mul <;> assumption
end BlockMeanKernelProof
end YangMills.Construction.StateLaws
