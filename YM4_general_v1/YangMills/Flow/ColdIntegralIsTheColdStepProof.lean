import YangMills.Polymers.Contours.WeightOfTheGasIsBorelProof  import YangMills.Polymers.Contours.ZonesOfAFamily  import YangMills.Polymers.Defects.WhatAHoleSavesOnToriProof  import YangMills.Response.Contours.ColdIntegralIsTheMarkedIntegralOfAllBlocksProof  import YangMills.Flow.Coupling.LeastChainsAndExcessAction  import YangMills.Response.Frames.ExpansionTermsOfTheExponentProof  import Mathlib.Analysis.SpecialFunctions.SmoothTransition  import Mathlib.MeasureTheory.Function.JacobianOneDim  import YangMills.Response.Observables.StepNearItsHessian
open scoped Classical  noncomputable section  open MeasureTheory  namespace YangMills.Construction  open BlockAverages TorusFields StepSettings  namespace ColdImage.EvaluationMaps  variable {R : StepSetup} {n : ℕ} [NeZero n]
abbrev stepTorusFrame (R : StepSetup) (n : ℕ) : BlockFrame := torusFrame R.params.side R.depth n
abbrev topField (V : TorusField n) : (stepTorusFrame R n).GaugeField (stepTorusFrame R n).top := readAtLevel (stepTorusFrame R n) (stepTorusFrame R n).top V
end ColdImage.EvaluationMaps  namespace ColdImage  namespace EvaluationMaps
-- Exponent
-- Slope
-- Means
end EvaluationMaps  end ColdImage  end YangMills.Construction  end  namespace YangMills.Construction.ColdChartFields
