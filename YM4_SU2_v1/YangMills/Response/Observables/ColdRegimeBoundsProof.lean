import YangMills.Response.Observables.ColdRegimeBounds
namespace YangMills.Construction.ResponseInTheExpansion
open ColdStepAtMirrorFrames WeightedResponses BlockMeans
theorem coldRegimeEstimates_holds (h₁ : SmoothIncrementExpectations) (h₄ : conditionalMeanStatement)
    (h₅ : EventuallyInParameters RawWeightedShareAt) (hMean : blockRemainderMeanStatement)
    (h₆ : blockRemainderStatement) (hSm : remainderExpansionAboveFramesStatement) (h₇ : dilationIdentity)
    (h₈ : dilationRemainderSecondOrderStatement) (h₁₁ : ResponseInTheExpansion.framesEquivariantStatement)
    (hNorm : EventuallyInParameters GaussianNormMomentAt) (h₁₃ : ResponseInTheExpansion.smoothIncrementBounds) (h₁₄ : blockSumExpectationNearValueStatement) :
    coldRegimeEstimatesStatement := by
  obtain ⟨_, -, hb⟩ := h₁₃
  obtain ⟨_, _, hs⟩ := hSm
  have blocks := (h₅.and hMean).and (EventuallyInParameters.and h₆ hs)
  have changes := EventuallyInParameters.and h₇ (EventuallyInParameters.and h₈ h₁₁)
  have increments := hb.and (hNorm.and h₁₄)
  refine EventuallyInParameters.mono
    (EventuallyInParameters.and h₁ (EventuallyInParameters.and h₄ (blocks.and (changes.and increments)))) ?_
  rintro T ⟨a, d, ⟨⟨e, p⟩, f, s⟩, ⟨g, i, l⟩, o, n, q⟩; exact ⟨a, d, e, p, f, ⟨_, s⟩, g, i, l, ⟨_, o⟩, n, q⟩
end YangMills.Construction.ResponseInTheExpansion
