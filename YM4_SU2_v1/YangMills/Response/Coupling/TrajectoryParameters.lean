import YangMills.Response.Bounds.SummabilityBoundsProof
import YangMills.Response.Observables.TorusBoundOfTheFlow
noncomputable section
namespace YangMills.Construction.TrajectoryData
structure TrajectoryParameters (T : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) where
  cH : ℝ
  X₀ : ℝ
def logSlope : ℝ := 11 / (3 * Real.pi ^ 2)
theorem logSlope_pos : 0 < logSlope := by unfold logSlope; positivity
namespace TrajectoryParameters
variable {T : RenormalizationStepParameters.ParameterAssignment} {y : ℝ} (D : TrajectoryParameters T y)
def c₀ (_ : TrajectoryParameters T y) : ℝ := CouplingFlow.slopeConst T.side
def coupling (_ : TrajectoryParameters T y) (β : ℝ) (k : ℕ) : ℝ := CouplingFlow.couplingAt (T.stepParameters y) β k
def threshold (_ : TrajectoryParameters T y) (g : ℝ) : ℝ := WeightedResponses.terminalCap (2 * T.B) g
def floorStar : ℝ := max (max D.X₀ (2 ^ 10 * T.B)) (16 * D.cH)
def boundedRuns (K : ℕ) (g : ℝ) : Set ℝ :=
  {β | WeightedResponses.IsBoundedFlow (T.stepParameters y) (D.threshold g) β K}
structure Admissible : Prop where
  errorMargin : CouplingFlow.FlowEstimateAt T y D.cH D.X₀
end TrajectoryParameters
end YangMills.Construction.TrajectoryData
end
