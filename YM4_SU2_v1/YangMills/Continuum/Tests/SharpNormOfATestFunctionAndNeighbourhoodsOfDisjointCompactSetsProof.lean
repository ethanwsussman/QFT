import YangMills.Gibbs.Reflection.ApproximationWithALimitOnEveryTupleIsBoundedProof
import YangMills.Continuum.Tests.SeparatedTupleFunctionals
import YangMills.Gibbs.Reflection.SeparatedTuples
open YangMills.Construction.TestFunctions
namespace YangMills.Construction.Continuum.SeparatedFourTuples.SharpNormAndThickenings
theorem isLipschitzFor_of_contDiff {g : (Fin 4 → ℝ) → ℝ} (hc : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) : IsLipschitzFor euclidDistR4 g := ⟨2 * c1NormR4 g,
    ReflectionPositivity.ApproximatingSequences.BoundedOfLimits.two_mul_c1NormR4_mem_lipSet (f := g) ⟨hc, hs⟩⟩
end YangMills.Construction.Continuum.SeparatedFourTuples.SharpNormAndThickenings
