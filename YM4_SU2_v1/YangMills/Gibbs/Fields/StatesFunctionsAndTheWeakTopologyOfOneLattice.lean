import YangMills.Gibbs.Fields.CylinderKernels
import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
open MeasureTheory Filter YangMills.Construction.GibbsAtFixedSpacing
namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
noncomputable def asProbabilityMeasures (S : Set (Measure (GaugeField a))) : Set (ProbabilityMeasure (GaugeField a)) :=
  {ν | (ν : Measure (GaugeField a)) ∈ S}
def IsWeakCompact (S : Set (Measure (GaugeField a))) : Prop :=
  (∀ ρ ∈ S, IsLatticeState ρ) ∧ IsCompact (asProbabilityMeasures S)
end YangMills.Construction.InfiniteLattice
