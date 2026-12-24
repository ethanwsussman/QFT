import YangMills.Gibbs.Coordinates.GaugeCovarianceOfHolonomyProof
import YangMills.Expansion.Towers.LatticesIsometriesDilationsAndQuotientsOfATower
import YangMills.Polymers.Chains.SecondDifferencesAsLimits
import YangMills.Lattice.Coordinates.FirstDerivativeOfTheContourVariablesProof
import YangMills.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts
open Set Filter
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.Tower.ActionFacts
open YangMills.Construction.Matrices
variable {L m k : ℕ}
theorem totalAction_trivial : plaquetteAction L m k PeriodicLattice.trivialGaugeField = 0 := by
  have h (p : Face L m k 0) : PeriodicLattice.plaquetteCost PeriodicLattice.trivialGaugeField p = 0 := by
    simp [PeriodicLattice.plaquetteCost, PeriodicLattice.plaquetteHolonomy, PeriodicLattice.pathHolonomy,
      PeriodicLattice.Plaquette.boundaryBonds, PeriodicLattice.trivialGaugeField, ComplexMatrix2.fullTrace]
  simp only [plaquetteAction, PeriodicLattice.wilsonAction, h, finsum_zero]
theorem statement_holds : Statement := by
  intro L k m _ _ U _ u hu
  have hdet : ∀ {X : ComplexMatrix2}, X ∈ ComplexMatrix2.specialUnitary → X.det = 1 := fun hX =>
    (Matrix.mem_specialUnitaryGroup_iff.mp hX).2
  have hcu : PeriodicLattice.IsGaugeMap PeriodicLattice.complexGaugeGroup u := fun x => hdet (hu x)
  have h (p : Face L m k 0) : PeriodicLattice.plaquetteCost (PeriodicLattice.gaugeTransform u U) p =
        PeriodicLattice.plaquetteCost U p := by
    simp only [PeriodicLattice.plaquetteCost,
      PeriodicLattice.plaquetteHolonomy_gaugeTransform U u hcu p, ComplexMatrix2.fullTrace]
    rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul _ (by simp [hdet (hu _)]), one_mul]
  simp only [plaquetteAction, PeriodicLattice.wilsonAction, h]
end YangMills.Construction.Tower.ActionFacts
