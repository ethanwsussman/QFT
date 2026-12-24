import YangMills.Expansion.Observables.FieldsOfOneColour
import YangMills.Expansion.Bounds.MeanAlongATiltProof

namespace YangMills.Construction.MomentMethod
open TorusFields WeightedResponses ResponseInTheExpansion.SingleColourFields
theorem bareMaxwellForm_holds : bareMaxwellFormStatement := by
  intro a L m _ A A'
  have hC : ContDiffAt ℝ 2 (fun θ : TorusBond m → ℝ => actionAtLevel a L 0 Finset.univ (singleColourField θ)) 0 := by
    rw [bareColourAction_eq]; exact (contDiff_weightedCosineAction _).contDiffAt
  rw [maxwellForm_singleColour_hessian hC, bareColourAction_eq, hessianAtZero_weightedCosineAction]
  simp only [one_mul]
end YangMills.Construction.MomentMethod
