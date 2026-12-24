import YangMills.Response.Observables.DilationOfTheColdLaw
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps
noncomputable def dilationRemainderDensity (P : YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) (t : ℕ) (x : ℝ)
    (f : LocalFamily) : LocalDensity :=
  densityOfTopFamily P.L t fun _ Y V => (coldHalfLawAt P x f).dilationRemainder Y V
end YangMills.Construction.WeightedResponses
