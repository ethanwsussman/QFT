import YangMills.Foundations.Analysis.ResamplingProductCoordinates
import YangMills.Foundations.Analysis.ReweightingByADensity
import YangMills.Gibbs.Fields.ActionOfTheLatticeIsometriesOnObservables
import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Fields.PeriodicGibbsStatesAndDilation
import YangMills.Lattice.Coordinates.HolomorphyInCoordinates
open MeasureTheory Set
namespace YangMills.Construction.InfiniteLattice.PeriodicGibbsInvariance
variable {a : ℝ}
theorem gaugeField_ext {V W : GaugeField a} (h : ∀ b : Link a, b.IsPositivelyOriented → V b = W b) : V = W :=
  GaugeField.ext_of_positive h
end YangMills.Construction.InfiniteLattice.PeriodicGibbsInvariance
