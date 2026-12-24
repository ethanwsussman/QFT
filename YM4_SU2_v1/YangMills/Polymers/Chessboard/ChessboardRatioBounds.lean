import YangMills.Polymers.FreeEnergyDefs
import YangMills.Gibbs.Chessboard.ChessboardComparisonOnTori

namespace YangMills.Construction.ReflectedCopies
def IsAdmissibleSetup (P : TorusLumps.StepParameters) (Ξ : ℝ) (D : ChessboardTori.ChessboardSetup) : Prop :=
  D.L = P.side ∧ (∀ n : ℕ, n ≤ (D.K : ℕ) → P.y₁ ≤ (TorusLumps.couplingFlow P D.β n).1) ∧
    (TorusLumps.couplingFlow P D.β (D.K : ℕ)).1 ≤ Ξ

def TorusRatioBoundedStatement : Prop := FreeEnergies.HoldsForAdmissibleParameters fun T y => ∀ Ξ : ℝ, ∃ b₁ : ℝ,
    0 ≤ b₁ ∧ ∀ D : ChessboardTori.ChessboardSetup, IsAdmissibleSetup (T.stepParameters y) Ξ D → TorusRatioBound D b₁
end YangMills.Construction.ReflectedCopies
