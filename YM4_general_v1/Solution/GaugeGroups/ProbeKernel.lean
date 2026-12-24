import YangMills.Polymers.Contours.ImageStateKeepsTranslationsProof  import Solution.GaugeGroups.ColourAlgebra  import Solution.GaugeGroups.StepTorus  import YangMills.Expansion.Coupling.CoefficientOfALocalDensityProof  import YangMills.Expansion.Coupling.DensityOfTheStepIsLocalProof
namespace YangMills.GaugeGroups.MinimizerMoment  open Construction TorusFields SlopeCoefficient
/-- Average over base sites so the finite-volume kernel need not be translation invariant. -/
noncomputable def kernelProbe {n : ℕ} [NeZero n] (kn : TorusBond n → TorusBond n → ℝ) := let t := 4*Real.pi/n
  (∑ z : TorusSite n, ∑ x : TorusSite n, kn (z,secondAxis) (x+z,secondAxis) * ((Real.cos (t * ((x 0).valMinAbs : ℝ)) - 1) / t^2)) / (n:ℝ)^4
