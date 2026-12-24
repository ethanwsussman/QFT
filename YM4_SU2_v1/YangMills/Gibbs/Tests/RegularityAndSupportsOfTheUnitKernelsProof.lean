import YangMills.Gibbs.Tests.PlateauOfAFunctionOnTuples
open scoped ContDiff Topology
namespace YangMills.Construction.Parametrix
namespace UnitKernelSupport
open TorusMetric TestFunctions Filter
noncomputable def sumSq (x : Fin 4 → ℝ) : ℝ := ∑ μ, x μ ^ 2
theorem euclidNormVec_sq (x : Fin 4 → ℝ) : euclidNormVec x ^ 2 = sumSq x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem abs_apply_le_euclidNormVec (x : Fin 4 → ℝ) (μ : Fin 4) : |x μ| ≤ euclidNormVec x :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun ν => x ν ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ μ))
theorem euclidNormVec_le_two_mul_norm (x : Fin 4 → ℝ) : euclidNormVec x ≤ 2 * ‖x‖ := by
  suffices hs : sumSq x ≤ (2 * ‖x‖) ^ 2 from Real.sqrt_le_iff.2 ⟨by positivity, hs⟩
  · calc sumSq x ≤ ∑ _μ : Fin 4, ‖x‖ ^ 2 := Finset.sum_le_sum fun μ _ => by
          simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x μ) 2
      _ = (2 * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
theorem continuous_of_isLipschitzFor_r4 {f : (Fin 4 → ℝ) → ℝ} (hf : IsLipschitzFor euclidDistR4 f) : Continuous f := by
  obtain ⟨C, hC, H⟩ := hf
  refine (show LipschitzWith (Real.toNNReal (C * 2)) f from LipschitzWith.of_dist_le_mul fun x y => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), mul_assoc]
  exact (H x y).trans (mul_le_mul_of_nonneg_left (euclidNormVec_le_two_mul_norm _) hC)

theorem isBounded_closedBallR4 (x : Fin 4 → ℝ) {r : ℝ} (hr : 0 ≤ r) : Bornology.IsBounded (closedBallR4 x r) := by
  refine (Metric.isBounded_closedBall (x := x) (r := r)).subset fun y hy =>
    Metric.mem_closedBall.2 ((dist_pi_le_iff hr).2 fun i => ?_)
  simpa only [Real.dist_eq] using! (abs_apply_le_euclidNormVec (y - x) i).trans hy
end UnitKernelSupport
end YangMills.Construction.Parametrix
