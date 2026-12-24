import YangMills.Polymers.Frames.ParametersOfTheColdStep
import YangMills.Polymers.Frames.CutoffsAtAColdStep
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames
namespace Estimates
noncomputable def conditionalExpansionMean (star : Bool) (a ρA ρ x : ℝ) (m : ℕ) (p : ℝ → ℝ) (φ h : LocalFamily) :
    TopLevelFamily :=
  fun _ Y V => cutoffMean ρ p (stepExponent star a ρA x m φ 1 V) fun η => cellCentredExpansion star a ρA m h Y η V
end Estimates
end YangMills.Construction
