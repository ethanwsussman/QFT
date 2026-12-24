import YangMills.Expansion.Coupling.HaarDensityAtTheLeastFieldHasKernelsProof
open YangMills.Construction.BlockAverages Filter
namespace YangMills.Construction.ColdStepAtMirrorFrames.HaarLogRatio
theorem haarLogRatioNearZero_holds : HaarLogRatioNearZero := by
  obtain ⟨C, hC, hb⟩ := HaarDensityKernels.exists_uniform_iteratedFDeriv_bound 2
  refine ⟨C + 1, by positivity, fun v hv => ?_⟩
  have hπ : ‖v‖ < Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨HaarDensityKernels.haarLogRatio_contDiffAt hπ, fun e => ?_, fun e e' => ?_⟩
  · have h1 := hb 1 (by decide) v hv; rw [norm_iteratedFDeriv_one] at h1
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg e))
  · have h2 : ContDiffAt ℝ 2 haarLogRatio v := HaarDensityKernels.haarLogRatio_contDiffAt hπ
    have he : fderiv ℝ (fun z => fderiv ℝ haarLogRatio z e) v e' = iteratedFDeriv ℝ 2 haarLogRatio v ![e', e] := by
      rw [LineCalculus.second_fderiv_apply_const h2, iteratedFDeriv_two_apply]; rfl
    rw [he, ← Real.norm_eq_abs]; refine ((iteratedFDeriv ℝ 2 haarLogRatio v).le_opNorm ![e', e]).trans ?_
    rw [Fin.prod_univ_two, mul_assoc, mul_comm ‖e‖ ‖e'‖]
    exact mul_le_mul_of_nonneg_right (by linarith [hb 2 le_rfl v hv]) (by positivity)
end YangMills.Construction.ColdStepAtMirrorFrames.HaarLogRatio
