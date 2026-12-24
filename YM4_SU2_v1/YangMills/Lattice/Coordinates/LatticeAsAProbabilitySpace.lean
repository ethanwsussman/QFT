import YangMills.Lattice.StandingParameters
import YangMills.Lattice.LogMomentGeneratingFunction
import YangMills.Lattice.Analysis.BoundedRealRandomVariable
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.LatticeProbability
variable (s : Conventions.StandingParameters)
abbrev GaugeConfig : Type := ↥(PeriodicLattice.compactGaugeFields s.L s.m ((s.K : ℕ) : ℤ))
def gibbsMeasureOn (β : ℝ) : Measure (GaugeConfig s) :=
  (PeriodicLattice.wilsonGibbsMeasure s.L s.m s.K β).comap Subtype.val
def observableOn (f : s.Torus → ℝ) : GaugeConfig s → ℝ := fun U => PeriodicLattice.smearedObservable f U.1
variable {n : ℕ}
def observableVector (f : Fin n → s.Torus → ℝ) : Fin n → GaugeConfig s → ℝ := fun i => observableOn s (f i)
def cumulantOfObservables (β : ℝ) (f : Fin n → s.Torus → ℝ) : ℂ :=
  PeriodicLattice.gibbsCumulant s.L s.m s.K β fun i => PeriodicLattice.smearedObservable (f i)
end YangMills.Construction.LatticeProbability
end
