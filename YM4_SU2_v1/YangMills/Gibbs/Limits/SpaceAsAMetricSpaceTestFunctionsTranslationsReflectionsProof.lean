import YangMills.Gibbs.DerivativesAlongAListProof
import YangMills.Gibbs.Tests.TuplesOfDisjointSupports
import YangMills.Gibbs.Geometry.SeparatedTuplesAndIsometries
open scoped ENNReal Topology
open Set YangMills.Construction.TorusMetric
namespace YangMills.Construction.LimitSpaces.AmbientMetric
theorem euclidNormVec_zero : euclidNormVec 0 = 0 := by simp [euclidNormVec]

section Calculus
variable {F G : (Fin 4 → ℝ) → ℝ}
theorem partialDerivR4_eq_fderiv (hF : ContDiff ℝ 1 F) (i : Fin 4) (y : Fin 4 → ℝ) :
    TestFunctions.partialDerivR4 i F y = fderiv ℝ F y (Pi.single i 1) :=
  ((hF.differentiable one_ne_zero) y).lineDeriv_eq_fderiv
end Calculus
end YangMills.Construction.LimitSpaces.AmbientMetric
