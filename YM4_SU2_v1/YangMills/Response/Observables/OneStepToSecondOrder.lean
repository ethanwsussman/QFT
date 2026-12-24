import YangMills.Polymers.Frames.ParametersOfTheColdStep
import YangMills.Polymers.Frames.CutoffsAtAColdStep
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.ResponseInTheExpansion
variable {F : BlockFrame}
noncomputable def GaussianNormMomentAt (T : StepParameters) : Prop := ∀ q : ℕ,
    ∃ C : ℝ, ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (b : FrameChordBond F), T.coupling ≤ x → IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
    IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (9 / 8 * T.σ) V → cutoffMean T.ballRadius T.p
    (stepExponent false T.a T.chainParams.ρA x (frameRadius x) f 1 V) (fun η => ‖η b‖ ^ (2 * q)) ≤ C * (x ^ q)⁻¹
end YangMills.Construction.ResponseInTheExpansion
