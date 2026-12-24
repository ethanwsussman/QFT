import YangMills.Polymers.Frames.MeansOverContoursOfAFormForm
import YangMills.Response.Observables.MaxwellFormOfTheChain
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps StepCosts WeightedResponses
namespace TwoLevelMixtures
variable {n : ℕ}
noncomputable def bondSiteDist (L : ℕ) (b : TorusBond (n * L)) (Y : TorusSite n) : ℕ := supDist (parentBlock L b.1) Y
end TwoLevelMixtures
end YangMills.Construction
