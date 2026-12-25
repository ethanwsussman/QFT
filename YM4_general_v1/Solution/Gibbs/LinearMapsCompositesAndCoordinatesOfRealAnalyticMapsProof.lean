import Solution.Lattice.GaugeGroup.UnitaryLogarithmClosedFormProof  import Solution.Expansion.Coupling.SoftChainOnATower  import Solution.Gibbs.Fields.ReconstructionAtALatticeMirrorProof  set_option autoImplicit false
open Set Filter YangMills.Construction.Coordinates  open scoped Matrix.Norms.L2Operator  namespace YangMills.Construction.Matrices.GroupLieProduct.Subspaces.AnalyticCalculus
theorem inv_mul_of_mem_specialUnitary {W : ComplexMatrix2} (h : W ∈ ComplexMatrix2.specialUnitary) : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W (by
  rw [(Matrix.mem_specialUnitaryGroup_iff.1 h).2]
  exact isUnit_one)
