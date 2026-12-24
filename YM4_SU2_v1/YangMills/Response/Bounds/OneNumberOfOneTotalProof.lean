import YangMills.Polymers.Contours.WrittenFieldHasItsCurvatureProof
open scoped Quaternion
namespace YangMills.Construction.FamilyNorms
open TorusLumps TorusFields BlockAverages
theorem norm_quaternionI : ‖quaternionI‖ = 1 := by
  change ‖((quaternionI : imaginaryQuaternions) : ℍ[ℝ])‖ = 1
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']; simp [quaternionI]
end YangMills.Construction.FamilyNorms
