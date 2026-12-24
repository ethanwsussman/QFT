import YangMills.Gibbs.ContinuumLimitsOfLatticeApproximationsDefs
import YangMills.Gibbs.Reflection.ReconstructionOfAFunctional
open scoped NNReal ComplexOrder
namespace YangMills.Construction.ReflectionPositivity.FivePointLimit
open LimitConventions (ApproxTriple)
open SeparatedTuples (TupleFunctional posAdicGridPoints)
def FivePointInequalityInLimit : Prop := ∀ (D : ReflectionPositivity.AxisMirror.MirrorData) (T : ApproxTriple D.L)
    (σ : TupleFunctional), ApproxTriple.IsReflPos T → ApproxTriple.ConvergesTo T σ → ∀ (i : Fin 3) (t : ℝ≥0),
    (t : ℝ) ∈ posAdicGridPoints D.L → ∀ Z : TupleForm.PositiveSpan, 0 ≤ Reconstruction.fivePointCombination σ Z t i
end YangMills.Construction.ReflectionPositivity.FivePointLimit
