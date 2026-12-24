import YangMills.Continuum.Tests.DiagonalFlatSchwartz
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
noncomputable section
namespace YangMills.Construction.ConfigSpace
variable {n : ℕ}
def lastCoord (u : Fin 4 → ℝ) : ℝ := u 3
def argTime (x : Config n) (i : Fin n) : ℝ := lastCoord (x i)
def distinctArgs (n : ℕ) : Set (Config n) := TestFunctions.injectiveTuples (Fin 4 → ℝ) n
theorem compl_distinctArgs : (distinctArgs n)ᶜ = diagonalSet n := by
  ext x
  simp only [distinctArgs, TestFunctions.injectiveTuples, Set.mem_compl_iff, Set.mem_ofPred_eq,
    diagonalSet, Set.mem_iUnion, exists_prop]
  refine ⟨fun hx => ?_, ?_⟩
  · simp only [Function.Injective, not_forall] at hx; obtain ⟨i, j, e, hij⟩ := hx
    exact (lt_or_gt_of_ne hij).elim (fun h => ⟨i, j, h, e⟩) (fun h => ⟨j, i, h, e.symm⟩)
  · rintro ⟨i, j, h, e⟩ hx; exact h.ne (hx e)
def posTimeSet (n : ℕ) : Set (Config n) :=
  {x | x ∈ TestFunctions.injectiveTuples (Fin 4 → ℝ) n ∧ ∀ i, argTime x i > 0}
def negTimeSet (n : ℕ) : Set (Config n) :=
  {x | x ∈ TestFunctions.injectiveTuples (Fin 4 → ℝ) n ∧ ∀ i, -argTime x i > 0}
def zeroTimeHyperplane : Set (Fin 4 → ℝ) := {v | lastCoord v = 0}
theorem euclidNorm_sq_eq_sum_sq (x : Config n) : euclidNorm x ^ 2 = ∑ i, TorusMetric.euclidNormVec (x i) ^ 2 := by
  unfold euclidNorm TorusMetric.euclidNormVec; rw [Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (by positivity)).symm
end YangMills.Construction.ConfigSpace
end
