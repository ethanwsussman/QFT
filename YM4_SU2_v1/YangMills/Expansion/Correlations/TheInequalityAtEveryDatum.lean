import YangMills.Gibbs.Chessboard.ChessboardComparisonOnTori
import YangMills.Expansion.Correlations.SixteenPointsDefs
open MeasureTheory
namespace YangMills.Construction.SmallTorusCopies
noncomputable def gridCellCentre {D : ChessboardTori.ChessboardSetup} (c : ChessboardTori.GridCell D) : Fin 4 → ℝ :=
  fun μ => c.grid.origin μ + c.side * (c.index μ : ℝ) + c.side / 2
noncomputable def recentredAt {D : ChessboardTori.ChessboardSetup} (c : ChessboardTori.GridCell D)
    (f : InfiniteLattice.AmbientSpace → ℝ) : TestFunctions.EuclideanFourSpace → ℝ :=
  fun x => f fun μ => gridCellCentre c μ + x μ
def tiledMeanEqReflectedMeanStatement : Prop :=
  ∀ (L : ℕ) [NeZero L] (D : ChessboardTori.ChessboardSetup) (c : ChessboardTori.GridCell D) (κ j : ℕ)
    (f : InfiniteLattice.AmbientSpace → ℝ) (e : ℝ)
    (z : TorusFields.TorusSite (twoCellSide L j 0 * L ^ κ)), D.L = L → (κ : ℤ) = c.grid.q + ((D.K : ℕ) : ℤ) →
    (∀ x, f x ≠ 0 → x ∈ interior c.cell) →
    (∀ μ, ∃ i : ℤ, z μ = (i : ZMod (twoCellSide L j 0 * L ^ κ)) ∧ D.mesh * (i : ℝ) = gridCellCentre c μ) →
    ReflectedCopies.tiledMean c.grid (ReflectedCopies.cubicCounts D j) c.cell (ReflectedCopies.centredSmeared D f e) =
      ((reflectedProductMean D.β D.mesh (L ^ κ) (twoCellSide L j 0) z (recentredAt c f) e : ℝ) : ℂ)
def sixteenCopyBoundForAdmissibleFlows : Prop := ResponseInTheExpansion.HoldsOnParameterFamilies fun Tb y =>
    ∀ Ξ : ℝ, y + 2 * Tb.B ≤ Ξ → ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ D : ChessboardTori.ChessboardSetup, D.L = Tb.side →
    IsAdmissibleFlow (Tb.stepParameters y) Ξ D.β (D.K : ℕ) → ReflectedCopies.SixteenCopyBound D A₀ 1

def reflectedMeanBoundOnTwoCellTorus : Prop := ForAllCeilings fun P Ξ => ∃ A₀ : ℝ, 1 ≤
    A₀ ∧ ForAllSources P Ξ fun β K κ ρ H Λ f => ∃ c : ℝ, ∀ z : TorusFields.TorusSite (2 * P.side ^ κ),
    ReflectedMeanBounded P β K κ 2 z f c (ReflectedCopies.copySize A₀ 1 (cellLength P.side K κ) ρ * sourceNorm ρ H Λ)

def copyInequalityForAdmissibleFlows : Prop := ResponseInTheExpansion.HoldsOnParameterFamilies fun Tb y =>
    ∀ Ξ : ℝ, y + 2 * Tb.B ≤ Ξ → ∃ A b : ℝ, 1 ≤ A ∧ 1 ≤ b ∧ ∀ D : ChessboardTori.ChessboardSetup, D.L =
    Tb.side → IsAdmissibleFlow (Tb.stepParameters y) Ξ D.β (D.K : ℕ) → ReflectedCopies.CopyInequality D A b
end YangMills.Construction.SmallTorusCopies
