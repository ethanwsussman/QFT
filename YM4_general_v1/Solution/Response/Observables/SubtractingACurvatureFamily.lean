import Solution.Polymers.Contours.WilsonWeightHasTheExpansionProof  import Solution.Polymers.Defects.CostOnWholeCellsIsTheLeastAction  set_option autoImplicit false
open scoped Topology  namespace YangMills.Construction.TorusLumps.DensityExpansion  end YangMills.Construction.TorusLumps.DensityExpansion  namespace YangMills.Construction.ResponseInTheExpansion  open TorusLumps  namespace TermCalculus  attribute [local irreducible] YangMills.Construction.TorusLumps.StepParameters.weight
-- Weight
theorem weight_pos (ℓ : TorusLumps.StepParameters) (m : ℕ) : 0 < ℓ.weight m := WilsonExpansion.weight_pos ℓ m
end TermCalculus  end YangMills.Construction.ResponseInTheExpansion  namespace YangMills.Construction.WeightedResponses
-- Bounds
