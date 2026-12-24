import YangMills.Foundations.TorusMetric
import YangMills.Lattice.Coordinates.GaugeConfigurations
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
def boltzmannWeight (β : ℝ) (U : Bond L m j → Matrices.ComplexMatrix2) : ℝ := Real.exp (-β * wilsonAction U)
def productHaarMeasure (L m : ℕ) (j : ℤ) : Measure (Bond L m j → Matrices.ComplexMatrix2) :=
  (gaugeFieldHaar L m j).map gaugeFieldOfPositive
namespace HaarWilsonInvarianceProof
open Matrices
theorem coe_inv (g : ComplexMatrix2.specialUnitary) : ((g⁻¹ : ComplexMatrix2.specialUnitary) : ComplexMatrix2) =
    (g : ComplexMatrix2)⁻¹ := (Matrix.inv_eq_right_inv (congrArg Subtype.val (mul_inv_cancel g))).symm
theorem continuous_gaugeFieldOfPositive : Continuous (gaugeFieldOfPositive :
      (PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary) → Bond L m j → ComplexMatrix2) := by
  refine continuous_pi fun b => ?_; by_cases h : b.IsPositivelyOriented
  · simp only [gaugeFieldOfPositive, dif_pos h]; exact continuous_subtype_val.comp (continuous_apply _)
  · simp only [gaugeFieldOfPositive, dif_neg h, dif_pos (Bond.opposite_isPositivelyOriented h), ← coe_inv]
    exact continuous_subtype_val.comp (continuous_apply _).inv
end HaarWilsonInvarianceProof
namespace IsometryInvariance
open Matrices
theorem measurable_gaugeFieldOfPositive : Measurable (gaugeFieldOfPositive :
      (PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary) → Bond L m j → ComplexMatrix2) := by
  exact HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive.measurable
end IsometryInvariance
def partitionFunction (L m K : ℕ) (β : ℝ) : ℝ :=
  ∫ U : Bond L m (K : ℤ) → Matrices.ComplexMatrix2, boltzmannWeight β U ∂productHaarMeasure L m (K : ℤ)
def wilsonGibbsMeasure (L m K : ℕ) (β : ℝ) : Measure (Bond L m (K : ℤ) → Matrices.ComplexMatrix2) :=
  (ENNReal.ofReal (partitionFunction L m K β))⁻¹ •
    (productHaarMeasure L m (K : ℤ)).withDensity fun U => ENNReal.ofReal (boltzmannWeight β U)
def gibbsExpectation (L m K : ℕ) (β : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (Bond L m (K : ℤ) → Matrices.ComplexMatrix2) → E) : E := ∫ U, F U ∂wilsonGibbsMeasure L m K β
end PeriodicLattice
namespace Cumulants
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
def momentGeneratingFunction (ν : Measure Ω) (X : Fin n → Ω → ℝ) (t : Fin n → ℂ) : ℂ :=
  ∫ ω, Complex.exp (∑ i, t i * (X i ω : ℂ)) ∂ν
def mixedCumulant (ν : Measure Ω) (X : Fin n → Ω → ℝ) : ℂ := iteratedFDeriv ℂ n
    (fun t => Complex.log (momentGeneratingFunction ν X t)) 0 fun i => Pi.single i 1
end Cumulants
namespace PeriodicLattice
def gibbsCumulant (L m K : ℕ) (β : ℝ) {n : ℕ} (X : Fin n → (Bond L m (K : ℤ) → Matrices.ComplexMatrix2) → ℝ) : ℂ :=
  Cumulants.mixedCumulant (wilsonGibbsMeasure L m K β) X
end PeriodicLattice
end YangMills.Construction
