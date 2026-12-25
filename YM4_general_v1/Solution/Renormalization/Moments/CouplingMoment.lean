import Solution.Ultraviolet.Response.UVSignedProjection  import Solution.Ultraviolet.Response.UVResponse  import Solution.GaugeFixing.TreePinEstimate
/-! Evaluate an incoming density at the minimizer of the cold action. -/  namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction Filter  variable {S : SimpleModel} {p : Construction.TorusLumps.StepParameters}
noncomputable def densityAtMinimizer (hp : p.Admissible) (k : ℕ) (f : LocalDensity S) (n : ℕ) [NeZero n] (V : S.Links n) : ℝ := let W := ((optimal_near_lift S p hp).choose_spec.2 k V).choose
  densityTotal f (n*p.side) (gaugeTransform S (treeGauge S p.side W) W)
