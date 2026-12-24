import Solution.GaugeGroups.ColourAlgebra  import YangMills.Polymers.Contours.AMoveReadAtZero
open scoped RealInnerProductSpace Quaternion Matrix  noncomputable section  namespace YangMills.GaugeGroups.SpecialUnitaryTwo  open GaugeGroup Construction BlockAverages SoftAverages ClusterExpansionOfAStep Matrices
abbrev gaugeGroup : GaugeGroup := ⟨specialUnitaryDatum 2 le_rfl⟩
attribute [scoped instance] gaugeGroup
def toMatrixTwo : Mat ≃L[ℝ] ComplexMatrix2 := matrixEquiv
theorem mem_G_iff_mem_specialUnitary (A : Mat) : A ∈ G ↔ toMatrixTwo A ∈ ComplexMatrix2.specialUnitary := by rw [mem_G, Matrix.mem_specialUnitaryGroup_iff]; exact ⟨(by rintro ⟨u,rfl⟩; exact ⟨u.val.property, u.property⟩), (by rintro ⟨hu,hd⟩; exact ⟨⟨⟨_,hu⟩,hd⟩,rfl⟩)⟩
theorem toMatrixTwo_symm_mem_G_iff (M : ComplexMatrix2) : toMatrixTwo.symm M ∈ G ↔ M ∈ ComplexMatrix2.specialUnitary := by rw [mem_G_iff_mem_specialUnitary, ContinuousLinearEquiv.apply_symm_apply]
def toSpecialUnitary : G ≃ₜ* ComplexMatrix2.specialUnitary where
  toFun g := ⟨toMatrixTwo g, (mem_G_iff_mem_specialUnitary _).1 g.2⟩
  invFun U := ⟨toMatrixTwo.symm U, (toMatrixTwo_symm_mem_G_iff _).2 U.2⟩
  left_inv _ := Subtype.ext (ContinuousLinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (ContinuousLinearEquiv.apply_symm_apply _ _)
  map_mul' _ _ := rfl
  continuous_toFun := (toMatrixTwo.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (toMatrixTwo.symm.continuous.comp continuous_subtypeVal).subtype_mk _
@[simp] theorem coe_toSpecialUnitary (g : G) : (toSpecialUnitary g : ComplexMatrix2) = toMatrixTwo g := rfl
@[simp] theorem coe_toSpecialUnitary_symm (U : ComplexMatrix2.specialUnitary) : ((toSpecialUnitary.symm U : G) : Mat) = toMatrixTwo.symm U := rfl
def toUnitQuaternion : G ≃ₜ* UnitQuaternion := toSpecialUnitary.trans unitQuaternionEquivSpecialUnitary.symm
def quaternionMatrix : ℍ[ℝ] →⋆ₐ[ℝ] Mat where
  toFun x := toMatrixTwo.symm (quaternionToMatrix x)
  map_one' := by exact show toMatrixTwo.symm (quaternionToMatrix 1) = 1 by rw [quaternionToMatrix_one]; rfl
  map_mul' x y := by exact show toMatrixTwo.symm (quaternionToMatrix (x * y)) = toMatrixTwo.symm (quaternionToMatrix x) * toMatrixTwo.symm (quaternionToMatrix y) by rw [quaternionToMatrix_mul]; rfl
  map_zero' := by exact show toMatrixTwo.symm (quaternionToMatrixRingHom 0) = 0 by rw [map_zero, map_zero]
  map_add' x y := by
    show toMatrixTwo.symm (quaternionToMatrix (x + y)) = toMatrixTwo.symm (quaternionToMatrix x) + toMatrixTwo.symm (quaternionToMatrix y)
    rw [quaternionToMatrix_add, map_add]
  commutes' r := by
    show toMatrixTwo.symm (quaternionToMatrix (algebraMap ℝ ℍ[ℝ] r)) = algebraMap ℝ Mat r
    apply toMatrixTwo.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, show algebraMap ℝ Mat r = r • (1 : Mat) from Algebra.algebraMap_eq_smul_one r, map_smul, show toMatrixTwo (1 : Mat) = 1 from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionToMatrix, Quaternion.algebraMap_def]
  map_star' x := by
    show toMatrixTwo.symm (quaternionToMatrix (star x)) = star (toMatrixTwo.symm (quaternionToMatrix x))
    rw [show quaternionToMatrix (star x) = star (quaternionToMatrix x) from quaternionToMatrix_star x]; rfl
@[simp] theorem toMatrixTwo_quaternionMatrix (x : ℍ[ℝ]) : toMatrixTwo (quaternionMatrix x) = quaternionToMatrix x := ContinuousLinearEquiv.apply_symm_apply _ _
theorem quaternionMatrix_injective : Function.Injective quaternionMatrix := by intro x y h; apply quaternionToMatrix_injective; rw [← toMatrixTwo_quaternionMatrix, h, toMatrixTwo_quaternionMatrix]
theorem continuous_quaternionMatrix : Continuous quaternionMatrix := (toMatrixTwo.symm.continuous.comp continuous_quaternionToMatrix).congr fun _ => rfl
theorem trace_quaternionToMatrix (x : ℍ[ℝ]) : Matrix.trace (quaternionToMatrix x) = ((2 * x.re : ℝ) : ℂ) := by rw [Matrix.trace_fin_two, quaternionToMatrix]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]; push_cast; ring
theorem re_quaternionMatrix (x : ℍ[ℝ]) : re (quaternionMatrix x) = x.re := by change ((2 : ℕ) : ℝ)⁻¹ * (Matrix.trace (star (toMatrixTwo (1 : Mat)) * toMatrixTwo (quaternionMatrix x))).re = _; rw [show toMatrixTwo (1 : Mat) = 1 from rfl,star_one,one_mul, toMatrixTwo_quaternionMatrix, trace_quaternionToMatrix, Complex.ofReal_re]; push_cast; ring
theorem inner_quaternionMatrix (x y : ℍ[ℝ]) : ⟪quaternionMatrix x, quaternionMatrix y⟫ = ⟪x, y⟫ := by rw [inner_eq_re_mul_star, ← map_star, ← map_mul, re_quaternionMatrix, Quaternion.inner_def]
theorem norm_quaternionMatrix (x : ℍ[ℝ]) : ‖quaternionMatrix x‖ = ‖x‖ := by have h := inner_quaternionMatrix x x; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
def quaternionIsometry : ℍ[ℝ] →ₗᵢ[ℝ] Mat where
  toLinearMap := quaternionMatrix.toAlgHom.toLinearMap
  norm_map' := norm_quaternionMatrix
@[simp] theorem quaternionIsometry_apply (x : ℍ[ℝ]) : quaternionIsometry x = quaternionMatrix x := rfl
theorem star_quaternionMatrix_mul_self (x : ℍ[ℝ]) : star (quaternionMatrix x) * quaternionMatrix x = (‖x‖ ^ 2 : ℝ) • (1 : Mat) := by have h : ((Quaternion.normSq x : ℝ) : ℍ[ℝ]) = algebraMap ℝ ℍ[ℝ] (‖x‖ ^ 2) := (by rw [Quaternion.normSq_eq_norm_mul_self, ← sq]; rfl); rw [← map_star, ← map_mul, Quaternion.star_mul_self, h, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
theorem coe_eq_quaternionMatrix (g : G) : (g : Mat) = quaternionMatrix (toUnitQuaternion g : ℍ[ℝ]) := by have hu : unitQuaternionEquivSpecialUnitary (toUnitQuaternion g) = toSpecialUnitary g := unitQuaternionEquivSpecialUnitary.apply_symm_apply _; apply toMatrixTwo.injective; rw [toMatrixTwo_quaternionMatrix, ← coe_unitQuaternionEquivSpecialUnitary,hu]; rfl
theorem quaternionMatrix_mem_G (u : UnitQuaternion) : quaternionMatrix (u : ℍ[ℝ]) ∈ G := (toUnitQuaternion.symm u).2
open scoped Matrix.Norms.L2Operator in
theorem quaternionToMatrix_exp (x : ℍ[ℝ]) : quaternionToMatrix (NormedSpace.exp x) = NormedSpace.exp (quaternionToMatrix x) := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (𝔸 := ℍ[ℝ]) (𝔹 := ComplexMatrix2) quaternionToMatrixRingHom continuous_quaternionToMatrix x (by rw [NormedSpace.expSeries_radius_eq_top]; simp)
theorem exp_quaternionMatrix (x : ℍ[ℝ]) : NormedSpace.exp (quaternionMatrix x) = quaternionMatrix (NormedSpace.exp x) := by apply toMatrixTwo.injective; rw [toMatrixTwo_quaternionMatrix, quaternionToMatrix_exp, ← toMatrixTwo_quaternionMatrix x]; exact toMatrix_exp (quaternionMatrix x)
