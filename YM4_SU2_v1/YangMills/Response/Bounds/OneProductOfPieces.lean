import YangMills.Gibbs.Chessboard.ChessboardComparisonOnTori
namespace YangMills.Construction.AdmissibleConstants
open MeasureTheory TestFunctions ChessboardTori ReflectedCopies
open InfiniteLattice (AmbientSpace periodicGibbsSet smearedEnergy)
def CenteredProductBound : Prop :=
  ∀ (D : ChessboardSetup) (A b l ε : ℝ) (n k : ℕ), 0 ≤ A → 0 ≤ b → k ≤ n → 1 ≤ n → CopyInequality D A b →
    (∃ j : ℤ, l = (D.L : ℝ) ^ j) → max (2 ^ 6 * (n : ℝ)) ((D.L : ℝ) ^ 2) ≤ l / D.mesh →
    ε = l / (2 ^ 7 * (n : ℝ)) → ∀ (p : Fin k → AmbientSpace → ℝ) (α : Fin k → AmbientSpace),
      (∀ i, IsLipschitzFor euclidDistR4 (p i)) → (∀ i x, p i x ≠ 0 → ∀ μ, |x μ - α i μ| ≤ ε) →
      (∀ i i', i ≠ i' → ∀ x z, p i x ≠ 0 → p i' z ≠ 0 → 8 * l ≤ euclidDistR4 x z) →
      ∀ ν ∈ periodicGibbsSet D.L D.K D.β, ∀ ρ ∈ periodicGibbsSet D.L D.K D.β,
        |∫ U, ∏ i, (smearedEnergy (p i) U - ∫ V, smearedEnergy (p i) V ∂ρ) ∂ν| ≤ ∏ i, 2 * copyBound A b l (2 * ε) (p i)
end YangMills.Construction.AdmissibleConstants
