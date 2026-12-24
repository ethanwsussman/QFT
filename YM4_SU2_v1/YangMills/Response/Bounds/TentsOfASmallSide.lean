import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
noncomputable section
namespace YangMills.Construction.SystemOfAdmissibleConstants
open YangMills.Construction.TestFunctions YangMills.Construction.TorusMetric
def scaledIntLattice (ε : ℝ) : Set (Fin 4 → ℝ) := {α | ∀ μ, ∃ k : ℤ, α μ = ε * k}
def hatFunction (ε : ℝ) (α x : Fin 4 → ℝ) : ℝ := ∏ μ, max 0 (1 - |x μ - α μ| / ε)
def hatPartitionOfUnity_prop : Prop := ∀ ε : ℝ, 0 < ε → (∀ x, ∑ᶠ α : scaledIntLattice ε, hatFunction ε α x = 1) ∧
    (∀ α x, hatFunction ε α x ≠ 0 → ∀ μ, |x μ - α μ| < ε) ∧
    (∀ (M : ℝ), 1 ≤ M → 2 * ε ≤ 1 → ∀ f : (Fin 4 → ℝ) → ℝ, IsBoundedFun f → IsLipschitzFor euclidDistR4 f →
      ∀ α, IsLipschitzFor euclidDistR4 (fun x => hatFunction ε α x * f x) ∧
        max (uniformNorm fun x => hatFunction ε α x * f x)
          (2 * ε * lipConstR4 fun x => hatFunction ε α x * f x) ≤ 5 * sharpNormR4 M f) ∧
    (∀ (R : ℝ), 0 < R → ∀ f : (Fin 4 → ℝ) → ℝ, (∃ y, tsupport f ⊆ closedBallR4 y R) →
      {α | α ∈ scaledIntLattice ε ∧ ∃ x, hatFunction ε α x * f x ≠ 0}.Finite ∧
      ({α | α ∈ scaledIntLattice ε ∧ ∃ x, hatFunction ε α x * f x ≠ 0}.ncard : ℝ) ≤ (2 * R / ε + 3) ^ 4)
end YangMills.Construction.SystemOfAdmissibleConstants
end
