import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace YangMills.Construction.Quadratic

theorem linearCoeff_eq_zero {a b : ℝ} (h : ∀ x : ℝ, 0 ≤ 2 * x * b + x ^ 2 * a) : b = 0 := by
  have hd : discrim a (2 * b) 0 ≤ 0 := discrim_le_zero fun x => by nlinarith [h x]
  unfold discrim at hd; nlinarith [sq_nonneg b]

end YangMills.Construction.Quadratic
