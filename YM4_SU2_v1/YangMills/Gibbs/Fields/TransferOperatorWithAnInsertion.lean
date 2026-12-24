import YangMills.Gibbs.Fields.HalfSpaceAlgebraAndReflectionForm
noncomputable section
namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
def positiveMultiples (a : ℝ) : Set ℝ := {u | ∃ n : ℕ, 0 < n ∧ u = (n : ℝ) * a}
def timeStep (u : positiveMultiples a) : LatticePoint a :=
  ⟨Pi.single timeAxis (u : ℝ), by
    obtain ⟨n, -, hn⟩ := u.2; refine ⟨Pi.single timeAxis (n : ℤ), fun k => ?_⟩
    open Classical in rcases Decidable.em (k = timeAxis) with rfl | h
    · simp [hn]
    · simp [Pi.single_eq_of_ne h]⟩
end YangMills.Construction.InfiniteLattice
