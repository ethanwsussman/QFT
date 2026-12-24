import YangMills.Continuum.Tests.SeparatedGrowthConditions  import YangMills.Response.Model.SystemWithFiveBounds  import YangMills.Response.MultilinearityAndInversionOfTheConnectedFunctionsProof  import YangMills.Continuum.MultilinearityOfALimitFunctional  import YangMills.Continuum.Limits.BoundsAndRotationAtFixedConstants
noncomputable section  open Filter  open scoped Topology  namespace YangMills.Construction.SystemsWithFiveBounds
abbrev powerConst (N : BoundConstants) : ℝ := N.aStar * N.ballConst 1
end YangMills.Construction.SystemsWithFiveBounds  namespace YangMills.Construction  open MeasureTheory Filter Set  noncomputable section  namespace SystemsWithFiveBounds  open TestFunctions
/-- A single normalized test measures the constant one-point distribution. -/ def unitBump : ContDiffBump (0 : Fin 4 → ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
def unitBallBound (M : ℝ) (N : BoundConstants) : ℝ := powerConst N * sharpNormR4 M (unitBump.normed volume)
abbrev momentWeight (N : BoundConstants) := N.momentBound
def BoundConstants.separationWeightAt (N : BoundConstants) (d : ℝ) : ℝ := max 1 (d ^ (-(N.sepExponent : ℤ)))
