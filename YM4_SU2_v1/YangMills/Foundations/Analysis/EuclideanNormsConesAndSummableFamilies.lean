import Mathlib
namespace YangMills.Construction.Euclidean
noncomputable def euclidNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ j, x j ^ 2)
end YangMills.Construction.Euclidean
