import YangMills.Foundations.Analysis.ReweightingByADensity
import YangMills.Lattice.GaugeGroup.HaarCoordinatesAndInversion
import YangMills.Lattice.Coordinates.HaarAndGaugeInvarianceProof
import YangMills.Lattice.Coordinates.CovariantAdjointsBySummationByParts
import YangMills.Gibbs.Geometry.SeparatedTuplesAndIsometries
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.PeriodicLattice.IsometryInvariance
open TorusMetric Matrices
theorem abs_single_one_le (a : Fin 4) (μ : Fin 4) : |(Pi.single a 1 : Fin 4 → ℤ) μ| ≤ 1 := by
  rcases (open Classical in Decidable.em (μ = a)) with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]
theorem single_one_bounds (a α : Fin 4) : 0 ≤ (Pi.single a 1 : Fin 4 → ℤ) α ∧ (Pi.single a 1 : Fin 4 → ℤ) α ≤ 1 := by
  revert a α; decide
end YangMills.Construction.PeriodicLattice.IsometryInvariance
