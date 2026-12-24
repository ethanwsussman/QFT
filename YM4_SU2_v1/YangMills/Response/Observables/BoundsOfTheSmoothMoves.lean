import YangMills.Response.Observables.ComparisonFromBoundsOfAMove
import YangMills.Response.Observables.MeansOfTheSmoothMoves
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames Interpolation WeightedResponses
def smoothIncrementBoundsAt (P : StepParameters) (C : ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell),
    IsAdmissibleAt P t x f F V → IsRegularFamily P.L t P.n₀ P.σ P.decayRate P.E P.energyRatio f →
    IsMoveWithGradient P.ballRadius x P.κ C 0 Y (fun η => (coldHalfLawAt P x f).blockIncrement Y η V) ∧
    IsMoveWithGradient P.ballRadius x P.κ C C Y (fun η => (coldHalfLawAt P x f).linearBlockPart Y η V) ∧
    (∀ (i : Fin 4) (back : Bool), IsMoveWithGradient P.ballRadius x P.κ C 0 Y
      (fun η => (coldHalfLawAt P x f).scoreRemainderAt (cellBond Y i back) η V))
def smoothIncrementBounds : Prop := ∃ C : StepParameters → ℝ, (∀ P, 0 ≤ C P) ∧
    EventuallyInParameters fun P => smoothIncrementBoundsAt P (C (parametersBeforeSide P))
end YangMills.Construction.ResponseInTheExpansion
