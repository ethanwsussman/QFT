import Solution.GaugeGroups.LinkHessian  set_option autoImplicit false
open scoped RealInnerProductSpace Matrix  namespace YangMills.GaugeGroups.GaugeDatum  variable (D : GaugeDatum)
noncomputable def scoreForm (H : D.TraceMatrix) : D.TraceMatrix →L[ℝ] D.TraceMatrix →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ D.TraceMatrix D.TraceMatrix ℝ (innerSL ℝ H)).comp (D.mulBilinear.comp D.starLinear)
theorem scoreForm_apply (H X Y : D.TraceMatrix) : D.scoreForm H X Y = ⟪H, star X * Y⟫ := rfl
theorem inner_star_swap (X Y : D.TraceMatrix) : ⟪star X, Y⟫ = ⟪X, star Y⟫ := by rw [real_inner_comm, inner_def, inner_def, toMatrix_star, toMatrix_star, Matrix.trace_mul_comm]
theorem inner_star_left_of_hermitian {H : D.TraceMatrix} (hH : star H = H) (X : D.TraceMatrix) : ⟪star X, H⟫ = ⟪X, H⟫ := by rw [inner_star_swap, hH]
theorem inner_star_right_of_hermitian {H : D.TraceMatrix} (hH : star H = H) (X : D.TraceMatrix) : ⟪H, star X⟫ = ⟪H, X⟫ := by rw [← inner_star_swap, hH]
theorem scoreForm_unitary {H : D.TraceMatrix} (hH : star H = H) (g : D.G) : ⟪H, 1 - D.toSpace g⟫ = (1/2:ℝ) * D.scoreForm H (D.toSpace g - 1) (D.toSpace g - 1) := by have hu : star (D.toSpace g) * D.toSpace g = 1 := Unitary.star_mul_self_of_mem (g : Matrix.unitaryGroup (Fin D.d) ℂ).2; simp only [scoreForm_apply, star_sub, star_one, sub_mul, mul_sub, hu, mul_one, one_mul, inner_sub_right, D.inner_star_right_of_hermitian hH]; ring
open MeasureTheory NormalizingIntegral
theorem normalizingRemainder_star (s : ℝ) (M : D.TraceMatrix) : D.normalizingRemainder s (star M) = D.normalizingRemainder s M := by
  have : D.haar.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _; have := isInvInvariant_of_isProbabilityMeasure D.haar; have hi : (∫ g, Real.exp (s * ⟪star M, D.toSpace g⟫) ∂D.haar) = ∫ g, Real.exp (s * ⟪M, D.toSpace g⟫) ∂D.haar := by simp_rw [D.inner_star_swap]; exact integral_inv_eq_self (fun g => Real.exp (s * ⟪M, D.toSpace g⟫)) D.haar
  rw [normalizingRemainder, normalizingRemainder, (show D.supportFunction (s • star M) = D.supportFunction (s • M) by
    simp only [supportFunction, real_inner_smul_left, D.inner_star_swap]
    exact (Equiv.inv D.G).surjective.iSup_comp (fun g => s * ⟪M, D.toSpace g⟫)), hi]
theorem derivative_eq_star {s : ℝ} (hs : 1 ≤ s) (H : D.TraceMatrix) : fderiv ℝ (D.normalizingRemainder s) 1 (star H) = fderiv ℝ (D.normalizingRemainder s) 1 H := by
  have h1 : D.starLinear 1 = 1 := star_one _
  have hd := ((D.contDiffOn_normalizingRemainder hs).contDiffAt (isOpen_tube.mem_nhds (show D.starLinear 1 ∈ tube D by
    rw [h1]; change Metric.infDist (1 : D.TraceMatrix) D.groupSet < D.reach
    rw [Metric.infDist_zero_of_mem (show (1 : D.TraceMatrix) ∈ D.groupSet from ⟨1,rfl⟩)]; exact D.reach_pos))).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp 1 D.starLinear.hasFDerivAt
  rw [(show D.normalizingRemainder s ∘ D.starLinear = D.normalizingRemainder s from funext (D.normalizingRemainder_star s)), h1] at h; exact DFunLike.congr_fun h.fderiv.symm H
end YangMills.GaugeGroups.GaugeDatum  set_option autoImplicit false  open MeasureTheory  open scoped RealInnerProductSpace  namespace YangMills.GaugeGroups.GaugeDatum  open NormalizingIntegral  variable (D : GaugeDatum)
/-- Both the supremum and the integral are invariant under the same left translation. This applies at every mean and every scale. -/ theorem normalizingRemainder_left (s : ℝ) (M : D.TraceMatrix) (g : D.G) : D.normalizingRemainder s (D.toSpace g * M) = D.normalizingRemainder s M := by
  have : D.haar.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _; have he (u : D.G) : ⟪D.toSpace g * M, D.toSpace u⟫ = ⟪M, D.toSpace (g⁻¹ * u)⟫ := (by simpa only [star_star] using! inner_star_mul_left (star (D.toSpace g)) M (D.toSpace u)); have hi : (∫ u, Real.exp (s * ⟪D.toSpace g * M, D.toSpace u⟫) ∂D.haar) = ∫ u, Real.exp (s * ⟪M, D.toSpace u⟫) ∂D.haar := by simp_rw [he]; exact integral_mul_left_eq_self (fun u => Real.exp (s * ⟪M, D.toSpace u⟫)) g⁻¹
  rw [normalizingRemainder, normalizingRemainder, (show D.supportFunction (s • (D.toSpace g * M)) = D.supportFunction (s • M) by
    simp only [supportFunction, real_inner_smul_left, he]
    exact (Equiv.mulLeft g⁻¹).surjective.iSup_comp (fun u => s * ⟪M, D.toSpace u⟫)), hi]
theorem normalizingRemainder_recentred (s : ℝ) (M : D.TraceMatrix) : D.normalizingRemainder s M = D.normalizingRemainder s (D.recentredMatrix M) := by obtain ⟨u, hu⟩ := nearestPoint_mem_groupSet M; rw [recentredMatrix, ← hu]; exact (D.normalizingRemainder_left s M u⁻¹).symm
