import YangMills.Response.Contours.ThreeFactsOfAnExpansionProof
import YangMills.Response.Coupling.LogarithmOfTheChain
namespace YangMills.Construction.RunningCouplingSlope
open BlockAverages TorusFields TorusLumps RenormalizationStepParameters ReferenceDensity
theorem _root_.YangMills.SharedProofs.trivialField_isCold {s : ℝ} (hs : 0 < s) (n : ℕ) : IsCold s (trivialField n) :=
  _root_.YangMills.Construction.TorusFields.isCold_trivialField_of_pos hs _
end YangMills.Construction.RunningCouplingSlope
