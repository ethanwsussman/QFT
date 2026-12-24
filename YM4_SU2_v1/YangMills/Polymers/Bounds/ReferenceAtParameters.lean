import YangMills.Polymers.Frames.ParametersOfTheColdStep
import YangMills.Polymers.Bounds.LawsAndDerivativesAboveFrames
import YangMills.Polymers.Bounds.FamiliesOfANorm
import YangMills.Polymers.Bounds.ScaledVariablesOfTheStep
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
def StepParameters.ρA (T : StepParameters) : ℝ := T.chainParams.ρA
def StepParameters.lam (T : StepParameters) : ℝ := T.chainParams.lam
def StepParameters.stepDensity (T : StepParameters) (t : ℕ) : TorusLumps.LocalDensity :=
  ReferenceDensity.stepDensityFamily T.a T.ρA T.lam T.L t
def StepParameters.oneLoopCoeff (T : StepParameters) (t : ℕ) : ℝ :=
  ReferenceDensity.oneLoopCoefficient T.a T.ρA T.lam T.L t
structure StepParameters.Compatible (T : StepParameters) (ℓ : TorusLumps.StepParameters) : Prop where
  side_eq : ℓ.side = T.L
  threshold_eq : ℓ.threshold = T.σ
  n₀_eq : ℓ.n₀ = T.n₀
def EventuallyOrdered (P : StepParameters → Prop) : Prop := EventuallyInParameters fun T => T.IsOrdered → 1 ≤ T.n₀ → P T
variable {c₁ c₂ : StepParameters → Prop}
theorem EventuallyInParameters.mono (h₁ : EventuallyInParameters c₁) (h : ∀ T, c₁ T → c₂ T) :
    EventuallyInParameters c₂ := eventuallyInParameters_iff.mpr ((eventuallyInParameters_iff.mp h₁).mono h)
theorem EventuallyInParameters.and (h₁ : EventuallyInParameters c₁) (h₂ : EventuallyInParameters c₂) :
    EventuallyInParameters fun T => c₁ T ∧ c₂ T :=
  eventuallyInParameters_iff.mpr ((eventuallyInParameters_iff.mp h₁).and (eventuallyInParameters_iff.mp h₂))
theorem EventuallyOrdered.mono (h₁ : EventuallyOrdered c₁) (h : ∀ T, T.IsOrdered → 1 ≤ T.n₀ → c₁ T → c₂ T) :
    EventuallyOrdered c₂ := EventuallyInParameters.mono h₁ fun T g hT hn => h T hT hn (g hT hn)
theorem EventuallyOrdered.and (h₁ : EventuallyOrdered c₁)
    (h₂ : EventuallyOrdered c₂) : EventuallyOrdered fun T => c₁ T ∧ c₂ T :=
  EventuallyInParameters.mono (EventuallyInParameters.and h₁ h₂) fun _ g hT hn => ⟨g.1 hT hn, g.2 hT hn⟩
end YangMills.Construction.ColdStepAtMirrorFrames
end
