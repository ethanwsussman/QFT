import YangMills.Response.Bounds.TheFinerExpansionReturns
namespace YangMills.Construction.FamilyNorms
open YangMills.Construction.TorusLumps YangMills.Construction.RenormalizationStepParameters
def stepPiecesStatement : Prop := ∃ Q : ColdStepAtMirrorFrames.StepParameters →
    Prop, ColdStepAtMirrorFrames.EventuallyInParameters Q ∧ ∃ rt₀ : ChainParameters → ℝ, (∀ c, 0 < rt₀ c) ∧
    ∀ T : RenormalizationStepParameters.ParameterAssignment, T.Admissible → T.rt ≤
    rt₀ T.toChainParameters → T.HoldsFrom Q → ∃ y₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ y : ℝ, y₀ ≤ y →
    StepReturn.ExpansionReturnsAt (T.stepParameters y) → StepEstimate T y (max y X) ε
end YangMills.Construction.FamilyNorms
