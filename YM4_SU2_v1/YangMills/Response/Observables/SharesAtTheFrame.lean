import YangMills.Response.Observables.BlockRemainderAboveTheFrame
noncomputable section
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames Interpolation
namespace WeightedResponses
variable {F : BlockFrame}
open Classical in
def ColdHalfLaw.weightedFrameShares (Q : ColdHalfLaw) (w : F.Site F.depth → ℝ) (Y : F.Cell) (V : F.GaugeField F.top) :
    ℝ := ∑ y ∈ (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y),
    w y * minimalSiteShare Q.a y (interpolatedField 1 Q.a Q.chartRadius Q.mirrorRadius V 0)
def combinedShareDecayCost (T : ColdStepAtMirrorFrames.StepParameters) : ℝ :=
  max (2⁻¹ ^ 7 * ((T.L : ℝ) * T.η₃⁻¹)) (2⁻¹ ^ 5 * (T.L : ℝ))

def combinedShareScale (T : ColdStepAtMirrorFrames.StepParameters) : ℝ := T.Cs / combinedShareDecayCost T

def RawWeightedShareAt (T : ColdStepAtMirrorFrames.StepParameters) : Prop :=
  ∀ (t : ℕ) (F : BlockFrame) (B : ℝ) (w : F.Site F.depth → ℝ),
    IsCubicTopTorus T.L t T.n₀ F → 0 ≤ B → (∀ z, |w z| ≤ B) →
      IsTorusRemainder T.L T.σ T.decayRate (combinedShareScale T * B)
        (combinedShareScale T * B / T.η₃) (fun y W => w y * minimalSiteShare T.a y W)

end WeightedResponses
end YangMills.Construction
end
