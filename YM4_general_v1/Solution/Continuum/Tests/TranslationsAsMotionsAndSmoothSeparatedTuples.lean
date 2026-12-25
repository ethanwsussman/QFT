import Solution.Moments.Correlations.FactsOfAReflectionProof  import Solution.Gibbs.Tests.RegularityAndSupportsOfTheUnitKernelsProof  set_option autoImplicit false
open scoped ComplexConjugate ContDiff  namespace YangMills.Construction.UpperHalfTensors
theorem translateMotion_toFun (v : Fin 4 → ℝ) : (translateMotion v).toFun = SeparatedTuples.translate v := funext fun u => by simp [Motions.RigidMotion.toFun, translateMotion, SeparatedTuples.translate]
