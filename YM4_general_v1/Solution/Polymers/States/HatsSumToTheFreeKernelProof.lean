import Solution.Lattice.LogMomentGeneratingFunction  import Solution.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof  import Solution.Polymers.Observables.ExpansionOfTheResponse  set_option autoImplicit false
namespace YangMills.Construction.StateLaws  open TorusMetric InfiniteLattice  namespace BlockMeanKernelProof
theorem euclidNormVec_le {v : AmbientSpace} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, |v i| ≤ s) :
    euclidNormVec v ≤ 2 * s := by apply ConfigSpace.BoxGeometry.sqrt_sum_sq_le_two_mul <;> assumption
