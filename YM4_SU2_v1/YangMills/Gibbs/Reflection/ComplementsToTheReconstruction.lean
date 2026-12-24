import YangMills.Gibbs.Tests.CubicGroupAndHypercubicMapsKeepingTheTimeAxis
import YangMills.Gibbs.Reflection.ReconstructionOfAFunctional
open scoped NNReal
namespace YangMills.Construction.ReflectionPositivity.ReconstructionComplements
open YangMills.Construction.SeparatedTuples YangMills.Construction.ReflectionPositivity.TupleForm YangMills.Construction.LimitConventions
open YangMills.Construction.HilbertSpaceBasics (IsPosSemidef)
def ComplementsTheorem : Prop := ∀ (D : ReflectionPositivity.AxisMirror.MirrorData)
    (T : LimitConventions.ApproxTriple D.L) (σ : TupleFunctional), σ.IsAdmissiblyContinuous →
    LimitConventions.ApproxTriple.IsReflPos T → LimitConventions.ApproxTriple.ConvergesTo T σ →
    ∃ (hσ : IsPosSemidef (reflectionForm σ)), ∃ C, Reconstruction.Reconstructed σ hσ C
end YangMills.Construction.ReflectionPositivity.ReconstructionComplements
