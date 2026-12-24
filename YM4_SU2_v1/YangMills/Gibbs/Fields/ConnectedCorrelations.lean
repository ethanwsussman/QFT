import YangMills.Gibbs.NonSingletonPartitions
import YangMills.Lattice.LogMomentGeneratingFunction
import YangMills.Gibbs.Fields.GaugeFieldsAndStates
open MeasureTheory
noncomputable section
namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
def compactTestFunctions : Set (AmbientSpace → ℝ) := {f | IsBoundedBorelCompactlySupported f}
def ursellFunction (ν : Measure (GaugeField a)) (n : ℕ) (f : Fin n → AmbientSpace → ℝ) : ℂ :=
  Cumulants.mixedCumulant ν fun i U => smearedEnergy (f i) U
def centeredMoment (ν : Measure (GaugeField a)) {q : ℕ} (h : Fin q → AmbientSpace → ℝ) : ℂ :=
  Probability.complexExpectation ν fun U => ∏ l, (((smearedEnergy (h l) U : ℝ) : ℂ) -
    Probability.complexExpectation ν fun V => ((smearedEnergy (h l) V : ℝ) : ℂ))
end YangMills.Construction.InfiniteLattice
end
