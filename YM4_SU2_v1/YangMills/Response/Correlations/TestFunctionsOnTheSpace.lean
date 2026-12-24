import Mathlib
namespace YangMills.Construction.TestFunctions
abbrev EuclideanFourSpace : Type := EuclideanSpace ℝ (Fin 4)
theorem norm_le_two_mul_of_abs_le (x : EuclideanFourSpace) (R : ℝ) (h : ∀ a, |x a| ≤ R) : ‖x‖ ≤ 2 * R := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq]; apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩; rw [Fin.sum_univ_four]; simp only [Real.norm_eq_abs]
  have h1 : ∀ a, |x a| ^ 2 ≤ R ^ 2 := fun a => pow_le_pow_left₀ (abs_nonneg _) (h a) 2
  nlinarith [h1 0, h1 1, h1 2, h1 3]
structure IsSeparatedLipschitzFamily {k : ℕ} (R d : ℝ) (f : Fin k → EuclideanFourSpace → ℝ) : Prop where
  lipschitzWith_one : ∀ i, LipschitzWith 1 (f i)
  abs_le_one : ∀ i x, |f i x| ≤ 1
  tsupport_subset_closedBall : ∀ i, tsupport (f i) ⊆ Metric.closedBall 0 R
  le_dist_of_ne : ∀ i j, i ≠ j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), d ≤ dist x y
end YangMills.Construction.TestFunctions
