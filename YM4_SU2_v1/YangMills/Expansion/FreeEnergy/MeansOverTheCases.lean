import YangMills.Response.Observables.ResponseOfAStep
namespace YangMills.Construction.FreeEnergies
open YangMills.Construction.TorusLumps YangMills.Construction.TorusFields YangMills.Construction.StepSettings
open YangMills.Construction.WeightedResponses
variable {R : StepSetup} {n : ℕ}
noncomputable def truncateCases (r : ℝ) (F : CaseFunction R n) : CaseFunction R n :=
  fun W Yt ωt bad b => max (-r) (min r (F W Yt ωt bad b))
end YangMills.Construction.FreeEnergies
