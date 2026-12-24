import YangMills.Polymers.Contours.StepVariablesAtParameters
import YangMills.Polymers.Contours.TheExpansionReturns
import YangMills.Polymers.Contours.FlowOfTheExpansion
import YangMills.Polymers.Bounds.ScaledVariablesOfTheStep
noncomputable section
namespace YangMills.Construction
open TorusLumps RenormalizationStepParameters StepReturn ReferenceDensity ScaledVariables
namespace FamilyNorms
def ParameterAssignment.oneLoop (T : RenormalizationStepParameters.ParameterAssignment) (t : ℕ) : ℝ :=
  oneLoopCoefficient T.coupling T.ρA T.lam T.side t
def StepEstimate (T : RenormalizationStepParameters.ParameterAssignment) (y X ε : ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (D : TorusFunctional), X ≤ x → HasExpansion (T.stepParameters y) t x D →
    ∀ x' : ℝ, HasExpansion (T.stepParameters y) (t+1) x' (kernelImage (T.stepParameters y) x D) →
      |x' - (x - ParameterAssignment.oneLoop T t)| ≤ ε
structure RefinedExpansionHolds (T : RenormalizationStepParameters.ParameterAssignment) (y C₁ : ℝ) : Prop where
  admissible : (T.stepParameters y).Admissible
  returns : ExpansionReturnsAt (T.stepParameters y)
  C₁_pos : 0 < C₁
  small : StepEstimate T y y C₁
  refined : ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, StepEstimate T y X ε
  wilson : ∀ β : ℝ, y ≤ β → HasExpansion (T.stepParameters y) 0 β (wilsonWeight β)
def RefinedExpansionReturns : Prop :=
  ∃ Q : ColdStepAtMirrorFrames.StepParameters → Prop, ColdStepAtMirrorFrames.EventuallyInParameters Q ∧
    ∃ (floorL : ℝ → ℕ) (ceilRt : ChainParameters → ℝ) (ceilσ : ChainParameters → ℝ → ℝ)
      (floorN : ChainParameters → ℝ → ℝ → ℕ) (floorCs : ChainParameters → ℝ → ℝ → ℝ) (C₀ : ℝ),
      (∀ D, 0 < ceilRt D) ∧ (∀ D r, 0 < ceilσ D r) ∧
      ∀ T : RenormalizationStepParameters.ParameterAssignment, T.Admissible → floorL T.coupling ≤ T.side → T.rt ≤ ceilRt T.toChainParameters →
        T.threshold ≤ ceilσ T.toChainParameters T.rt → floorN T.toChainParameters T.rt T.threshold ≤ T.n₀ →
        floorCs T.toChainParameters T.rt T.threshold ≤ T.Cs → C₀ ≤ T.derivBound → T.HoldsFrom Q →
        ∀ C₁ : ℝ, 0 < C₁ → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → RefinedExpansionHolds T y C₁
end FamilyNorms
end YangMills.Construction
end
