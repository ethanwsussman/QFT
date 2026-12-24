import YangMills.Response.Observables.BoundsOfTheSmoothMoves
import YangMills.Response.Observables.FramesMoveWithTheTop
import YangMills.Response.Observables.ExpansionOfARemainderAboveTheFrame
import YangMills.Response.Observables.OneStepToSecondOrder
import YangMills.Response.Observables.RestHasTwoDerivatives
import YangMills.Response.Observables.SharesAtTheFrame
import YangMills.Response.Observables.StepNearItsHessian
import YangMills.Response.Bounds.MeanComparison
import YangMills.Response.Bounds.ThePiecesOfTheStep
noncomputable section
namespace YangMills.Construction.WeightedResponses
structure ColdRegimeEstimatesAt (T : ColdStepAtMirrorFrames.StepParameters) : Prop where
  smoothIncrements : SmoothIncrementExpectationsAt T
  conditionalMean : BlockMeans.ConditionalMeanBoundsAt T.a T.chainParams.ρA T.κ T.decayRate T.η₃ T.σ T.E T.CE
    T.coupling T.L T.n₀ T.p
  rawFrameShares : RawWeightedShareAt T
  blockRemainder : blockRemainderMeanBound T
  rawBlockRemainder : blockRemainderStatementAt T
  smoothBlockRemainder : ∃ C : ℝ, remainderExpansionAboveFramesAt T C
  dilation : dilationIdentityAt T
  secondOrder : dilationRemainderSecondOrderBound T
  equivariance : ResponseInTheExpansion.FramesEquivariantAt T
  incrementBounds : ∃ C : ℝ, ResponseInTheExpansion.smoothIncrementBoundsAt T C
  normMoments : ResponseInTheExpansion.GaussianNormMomentAt T
  nearValue : blockSumExpectationNearValueAt T
def coldRegimeEstimatesStatement : Prop := ColdStepAtMirrorFrames.EventuallyInParameters ColdRegimeEstimatesAt
/-- The finite collection of response estimates and the eventual predicate for the step expansion
are imposed together when the continuum parameters are selected. -/
structure SelectedColdRegimeAt (T : ColdStepAtMirrorFrames.StepParameters) : Prop extends ColdRegimeEstimatesAt T where
  stepPieces : ∀ h : FamilyNorms.stepPiecesStatement, h.choose T
  nearHessian : ResponseInTheExpansion.StepNearHessianAt T

theorem basicColdRegime_of_selected {T : RenormalizationStepParameters.ParameterAssignment}
    (H : T.HoldsFrom SelectedColdRegimeAt) : T.HoldsFrom ColdRegimeEstimatesAt := by
  obtain ⟨c, k, hc, H⟩ := H; exact ⟨c, k, hc, fun y hy => (H y hy).toColdRegimeEstimatesAt⟩

instance {T : RenormalizationStepParameters.ParameterAssignment} :
    Coe (T.HoldsFrom SelectedColdRegimeAt) (T.HoldsFrom ColdRegimeEstimatesAt) := ⟨basicColdRegime_of_selected⟩

open ColdStepAtMirrorFrames in
theorem selectedColdRegime_eventually (h : coldRegimeEstimatesStatement) (hP : FamilyNorms.stepPiecesStatement)
    (hN : ResponseInTheExpansion.StepNearHessian) : EventuallyInParameters SelectedColdRegimeAt := by
  exact EventuallyInParameters.mono (EventuallyInParameters.and (EventuallyInParameters.and h hP.choose_spec.1) hN)
    fun S H => ⟨H.1.1, fun _ => H.1.2, H.2⟩

theorem selectedColdRegime_pieces {T : RenormalizationStepParameters.ParameterAssignment}
    (H : T.HoldsFrom SelectedColdRegimeAt) (hP : FamilyNorms.stepPiecesStatement) : T.HoldsFrom hP.choose := by
  obtain ⟨c, k, hc, H⟩ := H; exact ⟨c, k, hc, fun y hy => (H y hy).stepPieces hP⟩

end YangMills.Construction.WeightedResponses
end
