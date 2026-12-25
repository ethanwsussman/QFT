import Solution.Lattice.GaugeGroup.SpecialUnitaryTwo  set_option autoImplicit false
section  open scoped Quaternion Matrix.Norms.L2Operator  namespace YangMills.Construction.SoftAverages
noncomputable def quaternionToMatrix (q : ℍ[ℝ]) : Matrices.ComplexMatrix2 := !![(q.re : ℂ) + Complex.I * q.imI, (q.imJ : ℂ) + Complex.I * q.imK;
    -(q.imJ : ℂ) + Complex.I * q.imK, (q.re : ℂ) - Complex.I * q.imI]
theorem quaternionToMatrix_one : quaternionToMatrix 1 = 1 := Matrix.ext (by simp [Fin.forall_fin_two,quaternionToMatrix])
theorem quaternionToMatrix_add (p q : ℍ[ℝ]) : quaternionToMatrix (p + q) = quaternionToMatrix p + quaternionToMatrix q := Matrix.ext (by simp [Fin.forall_fin_two, quaternionToMatrix] <;> (repeat' apply And.intro) <;> ring)
theorem quaternionToMatrix_mul (p q : ℍ[ℝ]) : quaternionToMatrix (p * q) = quaternionToMatrix p * quaternionToMatrix q := by
  apply Matrix.ext
  simp [Fin.forall_fin_two, Complex.ext_iff, quaternionToMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> (repeat' apply And.intro) <;> ring
noncomputable def quaternionToMatrixRingHom : ℍ[ℝ] →+* Matrices.ComplexMatrix2 := RingHom.mk' { toFun := quaternionToMatrix, map_one' := quaternionToMatrix_one, map_mul' := quaternionToMatrix_mul }
    quaternionToMatrix_add
attribute [local fun_prop] Quaternion.continuous_re Quaternion.continuous_imI
  Quaternion.continuous_imJ Quaternion.continuous_imK
theorem continuous_quaternionToMatrix : Continuous quaternionToMatrix := continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp [quaternionToMatrix] <;> fun_prop
end YangMills.Construction.SoftAverages  end  noncomputable section  open scoped Matrix.Norms.L2Operator Pointwise  namespace YangMills.Construction.Matrices.ComplexMatrix2
noncomputable def adjugateLinear : ComplexMatrix2 →ₗ[ℂ] ComplexMatrix2 where
  toFun := Matrix.adjugate
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
noncomputable def adjugateContinuousLinear : ComplexMatrix2 →L[ℂ] ComplexMatrix2 := adjugateLinear.toContinuousLinearMap
section  variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem analyticAt_matrix_entry {f : E → ComplexMatrix2} {x : E} (hf : AnalyticAt ℂ f x) (a b : Fin 2) : AnalyticAt ℂ (fun y => f y a b) x := ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b : ComplexMatrix2 →ₗ[ℂ] ℂ)).analyticAt _).comp hf
theorem analyticAt_matrix_det {f : E → ComplexMatrix2} {x : E} (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (fun y => Matrix.det (f y)) x := by simp only [Matrix.det_fin_two]; exact ((analyticAt_matrix_entry hf 0 0).mul (analyticAt_matrix_entry hf 1 1)).sub ((analyticAt_matrix_entry hf 0 1).mul (analyticAt_matrix_entry hf 1 0))
end
theorem analyticAt_matrix_inverse {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ComplexMatrix2] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → ComplexMatrix2} {x : E} (hf : AnalyticAt 𝕜 f x) (hu : IsUnit (Matrix.det (f x))) : AnalyticAt 𝕜 (fun y => (f y)⁻¹) x := by simp only [Matrix.nonsing_inv_eq_ringInverse]; have h : IsUnit (f x) := (Matrix.isUnit_iff_isUnit_det _).2 hu; exact (analyticAt_inverse (𝕜 := 𝕜) h.unit).comp_of_eq hf h.unit_spec.symm
theorem analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ComplexMatrix2} {x : E} (hf : AnalyticAt ℂ f x) (hu : IsUnit (Matrix.det (f x))) : AnalyticAt ℂ (fun y => (f y)⁻¹) x := analyticAt_matrix_inverse hf hu
theorem hasFDerivAt_matrix_det_one : HasFDerivAt (fun X : ComplexMatrix2 => X.det) (Matrix.traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap (1 : ComplexMatrix2) := by
  let entry (i j : Fin 2) : ComplexMatrix2 →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap; have h (i j : Fin 2) : HasFDerivAt (fun X : ComplexMatrix2 => X i j) (entry i j) 1 := (entry i j).hasFDerivAt; simp only [Matrix.det_fin_two, (show (Matrix.traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap = entry 0 0 + entry 1 1 from ContinuousLinearMap.ext fun X => by simp [entry, Matrix.trace_fin_two])]
  simpa [Matrix.one_apply, add_comm, (fun (i j : Fin 2) => show (0 : ℂ) • entry i j = 0 by
    apply ContinuousLinearMap.ext
    exact fun X => by simp only [_root_.smul_apply, _root_.zero_apply, smul_eq_mul, zero_mul]), Pi.mul_def, Pi.sub_def] using ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
theorem hasDerivAt_matrix_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ComplexMatrix2] {f : 𝕜 → ComplexMatrix2} {f' : ComplexMatrix2} (hf : HasDerivAt f f' 0) (hu : IsUnit (f 0).det) : HasDerivAt (fun t => (f t)⁻¹) (-((f 0)⁻¹ * f' * (f 0)⁻¹)) 0 := by simp only [Matrix.nonsing_inv_eq_ringInverse]; exact Determinant.hasDerivAt_ringInverse_comp hf ((Matrix.isUnit_iff_isUnit_det _).2 hu)
def conjugateByLinear (V : ComplexMatrix2) : ComplexMatrix2 →ₗ[ℂ] ComplexMatrix2 := LinearMap.mulLeftRight ℂ (V, V⁻¹)
private def conjugationAlgEquiv (t : ComplexMatrix2) (ht : IsUnit t.det) : ComplexMatrix2 ≃ₐ[ℂ] ComplexMatrix2 := let u : ComplexMatrix2ˣ := ⟨t, t⁻¹, Matrix.mul_nonsing_inv t ht, Matrix.nonsing_inv_mul t ht⟩
  letI : SMulCommClass ComplexMatrix2 ℂ ComplexMatrix2 := SMulCommClass.symm _ _ _
  MulSemiringAction.toAlgEquiv ℂ ComplexMatrix2 (ConjAct.toConjAct u)
def conjugationEquivOfIsUnitDet (t : ComplexMatrix2) (ht : IsUnit t.det) : ComplexMatrix2 ≃ₗ[ℂ] ComplexMatrix2 := (conjugationAlgEquiv t ht).toLinearEquiv
theorem conjugateBy_finsum_mem {α : Type*} (V : ComplexMatrix2) (s : Set α) (f : α → ComplexMatrix2) : conjugateBy V (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, conjugateBy V (f x) := by open Classical in exact if hV : IsUnit V.det then (by let e := (conjugationEquivOfIsUnitDet V hV).toAddEquiv; change e (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, e (f x); exact (AddEquiv.map_finsum e _).trans (finsum_congr fun _ => AddEquiv.map_finsum e _)) else (by simp [conjugateBy, Matrix.nonsing_inv_apply_not_isUnit V hV])
theorem trace_conjugateBy {g : ComplexMatrix2} (hg : IsUnit g.det) (X : ComplexMatrix2) : Matrix.trace (conjugateBy g X) = Matrix.trace X := by rw [conjugateBy, Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul g hg, one_mul]
theorem conjugateBy_mul_of_isUnit {g : ComplexMatrix2} (hg : IsUnit g.det) (X Y : ComplexMatrix2) : conjugateBy g X * conjugateBy g Y = conjugateBy g (X * Y) := (map_mul (conjugationAlgEquiv g hg) X Y).symm
theorem halfTrace_conjugateBy_mul {g : ComplexMatrix2} (hg : IsUnit g.det) (X Y : ComplexMatrix2) : halfTrace (conjugateBy g X * conjugateBy g Y) = halfTrace (X * Y) := by rw [conjugateBy_mul_of_isUnit hg, halfTrace, fullTrace, trace_conjugateBy hg]
theorem conjugateBy_conjugateBy_inv_of_isUnit {g : ComplexMatrix2} (hg : IsUnit g.det) (X : ComplexMatrix2) : conjugateBy g (conjugateBy g⁻¹ X) = X := by simp only [conjugateBy, Matrix.nonsing_inv_nonsing_inv g hg, mul_assoc, Matrix.mul_nonsing_inv g hg, mul_one]; rw [← mul_assoc, Matrix.mul_nonsing_inv g hg, one_mul]
theorem conjugateByLinear_mem_traceless (V : ComplexMatrix2) : ∀ A ∈ traceless, conjugateByLinear V A ∈ traceless := fun A hA => by change Matrix.trace (V * A * V⁻¹) = 0; have hA' : Matrix.trace A = 0 := hA; open Classical in exact if hV : IsUnit V.det then (trace_conjugateBy hV A).trans hA' else (by rw [Matrix.nonsing_inv_apply_not_isUnit V hV]; simp)
theorem inv_eq_star_of_mem_specialUnitary {g : ComplexMatrix2} (hg : g ∈ specialUnitary) : g⁻¹ = star g := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup hg))
theorem conjugateBy_conjTranspose {g : ComplexMatrix2} (hg : g ∈ specialUnitary) (X : ComplexMatrix2) : (conjugateBy g X).conjTranspose = conjugateBy g X.conjTranspose := by simp only [conjugateBy, inv_eq_star_of_mem_specialUnitary hg, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
theorem conjugateBy_mem_hermitianTraceless {g : ComplexMatrix2} (hg : g ∈ specialUnitary) : ∀ A ∈ hermitianTraceless, conjugateBy g A ∈ hermitianTraceless := fun A hA => ⟨(congrArg (conjugateBy g) hA.1).trans (conjugateBy_conjTranspose hg A).symm, conjugateByLinear_mem_traceless g A hA.2⟩
end YangMills.Construction.Matrices.ComplexMatrix2  namespace YangMills.Construction.Matrices.ComplexMatrix2.ExpSurjective
theorem matExp_unitary_conj_diagonal {W : ComplexMatrix2} (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (d : Fin 2 → ℂ) : matExp (W * Matrix.diagonal d * star W) = W * Matrix.diagonal (fun i => Complex.exp (d i)) * star W := by refine (Matrix.exp_units_conj (Unitary.toUnits (⟨W, hW⟩ : unitary ComplexMatrix2)) (Matrix.diagonal d)).trans ?_; rw [Matrix.exp_diagonal]; congr 3; funext i; rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
theorem exists_unitary_diagonalization {A : ComplexMatrix2} (hA : A.IsHermitian) : ∃ W ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ l : Fin 2 → ℝ, A = W * Matrix.diagonal (fun i => (l i : ℂ)) * star W ∧ fullTrace A = l 0 + l 1 := by refine ⟨hA.eigenvectorUnitary, hA.eigenvectorUnitary.2, hA.eigenvalues, ?_, ?_⟩; · { have h := hA.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h }; · { have h := hA.trace_eq_sum_eigenvalues; rwa [Fin.sum_univ_two] at h }
theorem I_smul_conj_diagonal (W : ComplexMatrix2) (l : Fin 2 → ℂ) : Complex.I • (W * Matrix.diagonal l * star W) = W * Matrix.diagonal (fun i => Complex.I * l i) * star W := by have h : Matrix.diagonal (fun i => Complex.I * l i) = Complex.I • Matrix.diagonal l := Matrix.diagonal_smul Complex.I l; rw [h, Matrix.mul_smul, Matrix.smul_mul]
theorem matExp_I_smul_mem_specialUnitary {Y : ComplexMatrix2} (hY : Y ∈ hermitianTraceless) : matExp (Complex.I • Y) ∈ specialUnitary := by refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩; · { let : NormedAlgebra ℚ ComplexMatrix2 := NormedAlgebra.restrictScalars ℚ ℝ ComplexMatrix2; apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint; rw [skewAdjoint.mem_iff, star_smul, Complex.star_def, Complex.conj_I, Matrix.star_eq_conjTranspose, ← hY.1, neg_smul] }; · { apply SpinHarmonics.det_matExp_of_trace_eq_zero; rw [fullTrace, Matrix.trace_smul, show Matrix.trace Y = 0 from hY.2, smul_zero] }
