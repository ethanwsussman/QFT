import Solution.Lattice.GaugeGroup.DeterminantDerivative  import Solution.GaugeGroups.Gradient  import Solution.BlockAverages.ContourMeans
open scoped Topology  namespace YangMills.GaugeGroups.SimpleModel  open Construction GaugeDatum  variable (S : SimpleModel)
theorem linkCorrection_recentred (M : S.D.TraceMatrix) : S.linkCorrection M = S.linkCorrection (S.D.recentredMatrix M) := congrArg (Filter.limUnder (Filter.atTop : Filter ℝ)) (funext fun s => S.D.normalizingRemainder_recentred s M)
