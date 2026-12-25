import Solution.GaugeGroups.Datum  set_option autoImplicit false
open Filter Topology Asymptotics  namespace YangMills.GaugeGroups  namespace GaugeDatum
set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem isLittleO_exp_sub_one_sub_self (D : GaugeDatum) : (fun w : D.TraceMatrix => D.exp w - 1 - w) =o[𝓝 0] fun w => w := by
  let L : D.TraceMatrix →ₗ[ℝ] Matrix (Fin D.d) (Fin D.d) ℂ := { toFun := D.toMatrix, map_add' := toMatrix_add, map_smul' := toMatrix_smul }; let K : Matrix (Fin D.d) (Fin D.d) ℂ →ₗ[ℝ] D.TraceMatrix := { toFun := D.toMatrix.symm, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }; let T : D.TraceMatrix →L[ℝ] Matrix (Fin D.d) (Fin D.d) ℂ := LinearMap.toContinuousLinearMap L; let S : Matrix (Fin D.d) (Fin D.d) ℂ →L[ℝ] D.TraceMatrix := LinearMap.toContinuousLinearMap K
  have hexp : (fun A : Matrix (Fin D.d) (Fin D.d) ℂ => NormedSpace.exp A - 1 - A) =o[𝓝 0]
      fun A => A := by simpa [NormedSpace.exp_zero] using (hasFDerivAt_iff_isLittleO_nhds_zero.1 (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin D.d) (Fin D.d) ℂ)))
  have hT : Tendsto T (𝓝 0) (𝓝 0) := (by simpa using T.continuous.tendsto 0); exact (((S.isBigO_comp _ (𝓝 0)).trans_isLittleO (hexp.comp_tendsto hT)).trans_isBigO (T.isBigO_id (𝓝 0))).congr_left fun _ => rfl
private theorem continuous_opNorm (D : GaugeDatum) : Continuous D.opNorm := by let L : D.TraceMatrix →ₗ[ℝ] Matrix (Fin D.d) (Fin D.d) ℂ := { toFun := D.toMatrix, map_add' := toMatrix_add, map_smul' := toMatrix_smul }; have hL : Continuous L := L.continuous_of_finiteDimensional; have hE : Continuous (Matrix.toEuclideanCLM (n := Fin D.d) (𝕜 := ℂ)) := (Matrix.toEuclideanCLM (n := Fin D.d) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional; exact show Continuous fun M => ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D.toMatrix M)‖ from continuous_norm.comp (hE.comp hL)
theorem exists_pos_norm_exp_sub_one_le_and_opNorm_lt_pi (D : GaugeDatum) : ∃ ε > 0, ∀ w : D.TraceMatrix, ‖w‖ < ε → ‖D.exp w - 1‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * ‖D.exp w - 1‖ ∧ D.opNorm w < Real.pi := by
  have h1 : ∀ᶠ w in 𝓝 (0 : D.TraceMatrix), ‖D.exp w - 1 - w‖ ≤ 1 / 2 * ‖w‖ := (isLittleO_exp_sub_one_sub_self D).def (by norm_num)
  have h0 : D.opNorm 0 = 0 := by simp [GaugeDatum.opNorm]
  have h2 : ∀ᶠ w in 𝓝 (0 : D.TraceMatrix), D.opNorm w < Real.pi := Tendsto.eventually_lt_const (by rw [h0]; exact Real.pi_pos) ((continuous_opNorm D).tendsto 0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and h2); refine ⟨ε, hε, fun w hw => ?_⟩; have hmem : w ∈ Metric.ball (0 : D.TraceMatrix) ε := (by rwa [mem_ball_zero_iff]); obtain ⟨hw1, hw2⟩ := hball w hmem; refine ⟨?_, ?_, hw2⟩
  · calc ‖D.exp w - 1‖ = ‖(D.exp w - 1 - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖D.exp w - 1 - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 * ‖w‖ := by linarith [norm_nonneg w]
  · suffices h3 : ‖w‖ ≤ ‖D.exp w - 1‖ + ‖D.exp w - 1 - w‖ by linarith [norm_nonneg w]
    calc ‖w‖ = ‖(D.exp w - 1) - (D.exp w - 1 - w)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖D.exp w - 1‖ + ‖D.exp w - 1 - w‖ := norm_sub_le _ _
