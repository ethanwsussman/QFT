import Mathlib
noncomputable section
namespace YangMills.Construction.AdmissibleConstants
def truncatedDist (d : ℝ) : ℝ := min d 1
def cumulantConstant (L : ℕ) (A b : ℝ) : ℝ :=
  2 * max (10 * 2 ^ 53 * (L : ℝ) ^ 5 * A * Real.exp (b + b ^ ((20 : ℝ) / 19))) (24 * 2 ^ 40 * (L : ℝ) ^ 12)
def momentBound (L : ℕ) (A b : ℝ) (n : ℕ) (d R : ℝ) : ℝ :=
  (cumulantConstant L A b * (1 + R) ^ 4 * ((n : ℝ) / truncatedDist d) ^ 5) ^ n
end YangMills.Construction.AdmissibleConstants
end
