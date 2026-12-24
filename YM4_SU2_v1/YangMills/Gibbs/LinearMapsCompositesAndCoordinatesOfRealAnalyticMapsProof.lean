import YangMills.Lattice.GaugeGroup.UnitaryLogarithmClosedFormProof
import YangMills.Gibbs.Coordinates.CommutationOfTheDifferenceWithTheLaplaciansProof
import YangMills.Gibbs.Fields.ReconstructionAtALatticeMirrorProof
import YangMills.Gibbs.Fields.PeriodicFieldDescent
import YangMills.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts
import YangMills.Gibbs.Coordinates.PeriodicIndexSetsOperatorsAndSymbols
import YangMills.Gibbs.Towers.WilsonActionOnTowers
import YangMills.Lattice.Coordinates.HolomorphyAndPowerSeries
open Set Filter YangMills.Construction.Coordinates YangMills.Construction.Coordinates.ComplexCoordinates YangMills.Construction.Matrices.PowerExpCharts
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.Matrices.GroupLieProduct.Subspaces.AnalyticCalculus
theorem inv_mul_of_mem_specialUnitary {W : ComplexMatrix2}
    (h : W ∈ ComplexMatrix2.specialUnitary) : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W (by
  rw [(Matrix.mem_specialUnitaryGroup_iff.1 h).2]
  exact isUnit_one)
end YangMills.Construction.Matrices.GroupLieProduct.Subspaces.AnalyticCalculus
