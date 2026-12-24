import YangMills.Lattice.StandingParameters
import YangMills.Gibbs.Fields.GaugeFieldsAndStates
namespace YangMills.Construction.ReflectionPositivity.AxisMirror
structure MirrorData extends Conventions.StandingParameters where
  β : ℝ
  β_pos : 0 < β
namespace MirrorData
variable (D : MirrorData)
noncomputable def mesh : ℝ := PeriodicLattice.meshSize D.L (D.K : ℕ)
end MirrorData
end YangMills.Construction.ReflectionPositivity.AxisMirror
