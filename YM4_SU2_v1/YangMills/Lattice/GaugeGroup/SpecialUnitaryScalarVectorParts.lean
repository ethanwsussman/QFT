import YangMills.Lattice.Coordinates.TriplesOnFiniteBondSets
namespace YangMills.Construction.Matrices.ComplexMatrix2
noncomputable def pauliFamily : Fin 3 → ComplexMatrix2 := ![OneLoop.pauliX, OneLoop.pauliY, OneLoop.pauliZ]
theorem pauliFamily_apply :
    pauliFamily 0 = !![0, 1; 1, 0] ∧ pauliFamily 1 = !![0, -Complex.I; Complex.I, 0] ∧
      pauliFamily 2 = !![1, 0; 0, -1] :=
  ⟨rfl, rfl, rfl⟩
theorem sum_smul_pauliFamily (x : Fin 3 → ℂ) : ∑ γ, x γ • pauliFamily γ =
      !![x 2, x 0 - Complex.I * x 1; x 0 + Complex.I * x 1, -x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, pauliFamily, OneLoop.pauliX, OneLoop.pauliY,
      OneLoop.pauliZ] <;> ring
theorem coe_symm_pauliCoordinateEquiv (x : Fin 3 → ℂ) :
    (OneLoop.pauliCoordinateEquiv.symm x : ComplexMatrix2) = ∑ a, x a • pauliFamily a := by
  rw [Fin.sum_univ_three]; rfl

theorem halfTrace_mul_pauliSums (x y : Fin 3 → ℂ) :
    halfTrace ((∑ a, x a • pauliFamily a) * ∑ a, y a • pauliFamily a) = ∑ a, x a * y a := by
  rw [sum_smul_pauliFamily, sum_smul_pauliFamily, Fin.sum_univ_three]
  simp [halfTrace, fullTrace, Matrix.trace_fin_two]; linear_combination (-(x 1 * y 1)) * Complex.I_sq

theorem existsUnique_traceless_eq_sum_pauliFamily {A : ComplexMatrix2} (hA : A ∈ traceless) :
    ∃! x : Fin 3 → ℂ, A = ∑ γ, x γ • pauliFamily γ := by
  let X : traceless := ⟨A, hA⟩
  simp only [← coe_symm_pauliCoordinateEquiv]; refine ⟨OneLoop.pauliCoordinateEquiv X, ?_, fun y hy => ?_⟩
  · exact congrArg Subtype.val (OneLoop.pauliCoordinateEquiv.symm_apply_apply X).symm
  · apply OneLoop.pauliCoordinateEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]; exact Subtype.ext hy.symm
end YangMills.Construction.Matrices.ComplexMatrix2
