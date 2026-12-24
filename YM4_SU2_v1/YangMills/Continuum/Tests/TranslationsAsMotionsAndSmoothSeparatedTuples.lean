import YangMills.Continuum.Tests.EuclideanMotionsAndOperationsOnFunctionsAndTuples
import YangMills.Continuum.Tests.PositiveTimeTests
import YangMills.Gibbs.Reflection.LatticeRepresentatives
open scoped ComplexConjugate ContDiff
namespace YangMills.Construction.UpperHalfTensors
theorem translateMotion_toFun (v : Fin 4 → ℝ) :
    (translateMotion v).toFun = SeparatedTuples.translate v := funext fun u => by
  simp [Motions.RigidMotion.toFun, translateMotion, SeparatedTuples.translate]
end YangMills.Construction.UpperHalfTensors
