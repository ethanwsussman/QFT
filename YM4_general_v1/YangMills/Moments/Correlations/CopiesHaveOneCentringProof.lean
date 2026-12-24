import YangMills.Response.Contours.ColdExpansionOfFourDensitiesProofForm  import YangMills.Polymers.Contours.CostsOfTwoSettings  import YangMills.Response.Correlations.ResponsesAreCarriedByAnIsometry  import YangMills.Flow.Towers.TheLowerWindowLiesInTheHullProof
open MeasureTheory  namespace YangMills.Construction.SmallTorusCopies  open TorusFields TestFunctions
noncomputable def cellReflection (c : ℕ) (k : Fin 4 → ℕ) (hk : ∀ i, k i = 0 ∨ k i = 1) : TorusIsometry where
  axisPerm := 1
  axisSign := fun i => (-1) ^ k i
  offset := fun i => (k i : ℤ) * (c : ℤ)
  axisSign_unit := fun i => by
    rcases hk i with h | h <;> simp [h]
theorem reflectedWeight_transported (a₀ : ℝ) (M m : ℕ) (k : Fin 4 → ℕ) (hk : ∀ i, k i = 0 ∨ k i = 1) (h : EuclideanFourSpace → ℝ) : WeightTransported (cellReflection M k hk) (reflectedWeight (m := m) a₀ M 0 h) (reflectedWeight a₀ M k h) := by intro p p' hp; unfold reflectedWeight; apply congrArg h; unfold reflectedPoint; congr 1; funext μ; rw [hp]; rcases hk μ with e | e <;> simp [doubledSiteImage, cellReflection, e]
