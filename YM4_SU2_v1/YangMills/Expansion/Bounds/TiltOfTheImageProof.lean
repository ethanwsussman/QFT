import YangMills.Expansion.Contours.SecondOrderOnMultiplesOfASideProof
open scoped Quaternion
namespace YangMills.Construction.FamilyNorms
open TorusLumps TorusFields BlockAverages
theorem unitPlaneCurvature_antisymm (μ ν : Fin 4) : unitPlaneCurvature μ ν = - unitPlaneCurvature ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [unitPlaneCurvature, planeCurvature]
theorem curvaturePairing_unitPlane : curvaturePairing unitPlaneCurvature unitPlaneCurvature = 1 := by
  have hq : ‖((quaternionI : imaginaryQuaternions) : ℍ[ℝ])‖ = 1 := FamilyNorms.norm_quaternionI
  simp [curvaturePairing, Fin.sum_univ_four, unitPlaneCurvature, planeCurvature, hq]
end YangMills.Construction.FamilyNorms
