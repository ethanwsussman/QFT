import YangMills.Lattice.GaugeGroup.SpecialUnitaryTwo
open scoped Quaternion Matrix.Norms.L2Operator
namespace YangMills.Construction.SoftAverages
noncomputable def quaternionToMatrix (q : ℍ[ℝ]) : Matrices.ComplexMatrix2 :=
  !![(q.re : ℂ) + Complex.I * q.imI, (q.imJ : ℂ) + Complex.I * q.imK;
    -(q.imJ : ℂ) + Complex.I * q.imK, (q.re : ℂ) - Complex.I * q.imI]
theorem quaternionToMatrix_one : quaternionToMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionToMatrix]
theorem quaternionToMatrix_add (p q : ℍ[ℝ]) :
    quaternionToMatrix (p + q) = quaternionToMatrix p + quaternionToMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionToMatrix] <;> ring
theorem quaternionToMatrix_mul (p q : ℍ[ℝ]) :
    quaternionToMatrix (p * q) = quaternionToMatrix p * quaternionToMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionToMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring
noncomputable def quaternionToMatrixRingHom : ℍ[ℝ] →+* Matrices.ComplexMatrix2 := RingHom.mk'
    { toFun := quaternionToMatrix
      map_one' := quaternionToMatrix_one
      map_mul' := quaternionToMatrix_mul }
    quaternionToMatrix_add
attribute [local fun_prop] Quaternion.continuous_re Quaternion.continuous_imI
  Quaternion.continuous_imJ Quaternion.continuous_imK
theorem continuous_quaternionToMatrix : Continuous quaternionToMatrix := continuous_matrix fun i j => by
  fin_cases i <;> fin_cases j <;> simp [quaternionToMatrix] <;> fun_prop
end YangMills.Construction.SoftAverages
