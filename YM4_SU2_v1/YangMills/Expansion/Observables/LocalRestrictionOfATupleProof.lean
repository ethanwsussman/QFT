import YangMills.Expansion.Observables.LocalChainAboveALevel
import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof
set_option linter.unusedSectionVars false
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages WeightedResponses TorusFields TorusLumps RenormalizationStepParameters LinearResponse
open Classical MeasureTheory
-- Kernels
variable {S : ℕ} [NeZero S]
theorem sum_plaquettesIn_eq (f : TorusPlaquette S → ℝ) :
    ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite S)), f p = ∑ a : OrientedPlaquette S, f a.1 := by
  exact Finset.sum_subtype _ (fun p => by simp [plaquettesIn]) f
end YangMills.Construction.ResponseInTheExpansion
