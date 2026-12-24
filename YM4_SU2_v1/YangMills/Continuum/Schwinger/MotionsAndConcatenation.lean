import YangMills.Continuum.Symmetry.DiscsMotionsAndComplexPositionsOfThePlane
import YangMills.Continuum.Schwinger.PlateVectorsAndInsertionBounds
noncomputable section
open scoped Pointwise

namespace YangMills.Construction
namespace EuclideanFunctionals.MotionMulRules
abbrev shiftFn (z : R4) (f : R4 → ℂ) : R4 → ℂ := (EuclidMotion.transl z).actFn f
abbrev shiftFree (z : R4) : FreeSep →ₗ[ℂ] FreeSep := (EuclidMotion.transl z).actFree
end EuclideanFunctionals.MotionMulRules

namespace EuclideanFunctionals.MomentSymmetry
def PermInvariant (S : ConnFamily) : Prop := ∀ n : ℕ, 2 ≤ n → ∀ (ς : Equiv.Perm (Fin n)) (h : Fin n → R4 → ℂ),
    ComplexComponents h → centeredFnFree S (complexTuple (h ∘ ς)) = centeredFnFree S (complexTuple h)
def ReductionHolds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (_σ : EuclidFunctionalWithRecon m S),
    PermInvariant S ∧ MotionInvariant S
end EuclideanFunctionals.MomentSymmetry
end YangMills.Construction
