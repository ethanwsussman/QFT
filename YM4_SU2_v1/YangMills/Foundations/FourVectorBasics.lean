import YangMills.Foundations.TorusMetric
open MeasureTheory
noncomputable section
namespace YangMills.Construction.FourVector
def inner4 (v w : Fin 4 → ℝ) : ℝ := ∑ μ, v μ * w μ
def euclidNorm (v : Fin 4 → ℝ) : ℝ := Real.sqrt (inner4 v v)
theorem exists_coordinate_sq_ge_average (v : Fin 4 → ℝ) : ∃ i, (∑ j, v j ^ 2) / 4 ≤ v i ^ 2 := by
  have h : (∑ _i : Fin 4, (∑ j, v j ^ 2) / 4) ≤ ∑ j, v j ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
    <;> linarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h; exact ⟨i, hi⟩

open Classical in
def propIndicator (P : Prop) : ℝ := if P then 1 else 0
def kronecker (ν ν' : Fin 4) : ℝ := propIndicator (ν = ν')
end YangMills.Construction.FourVector
