import Solution.ChallengeDefinitions
import Solution.Foundations.TorusMetric
import Solution.Lattice.Coordinates.GaugeConfigurations  set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction
instance : MeasurableSpace Matrices.ComplexMatrix2 := borel Matrices.ComplexMatrix2
instance : BorelSpace Matrices.ComplexMatrix2 := ⟨rfl⟩
namespace PeriodicLattice
variable {L m : ℕ} {j : ℤ}
def plaquetteCost (U : Bond L m j → Matrices.ComplexMatrix2) (p : Plaquette L m j) : ℝ :=
  1 - (1 / 2) * (Matrices.ComplexMatrix2.fullTrace (plaquetteHolonomy U p)).re
def wilsonAction (U : Bond L m j → Matrices.ComplexMatrix2) : ℝ := ∑ᶠ p : Plaquette L m j, plaquetteCost U p

end PeriodicLattice
namespace Cumulants
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
def momentGeneratingFunction (ν : Measure Ω) (X : Fin n → Ω → ℝ) (t : Fin n → ℂ) : ℂ :=
  ∫ ω, Complex.exp (∑ i, t i * (X i ω : ℂ)) ∂ν
end Cumulants
namespace PeriodicLattice
