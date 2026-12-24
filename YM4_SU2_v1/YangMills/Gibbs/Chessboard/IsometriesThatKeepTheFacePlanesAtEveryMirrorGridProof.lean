import YangMills.Gibbs.Chessboard.MirrorGroupAndPeriodicWeights
import YangMills.Gibbs.Chessboard.MirrorGridEstimates
import YangMills.Lattice.Coordinates.AxialGauges
import YangMills.Gibbs.Reflection.IsometriesCentringTuplesAndTheTwoFunctionals
namespace YangMills.Construction
open Set
section
open ChessboardTori (ReflectionGrid orientationSign)
namespace MirrorGridsAllSides.WallPreserving
-- Cells
variable {D : GridSetup} (g : ReflectionGrid D)
theorem interior_cell (k : Fin 4 → ℤ) : interior (g.cell k) = Set.pi univ fun μ =>
    Ioo (g.origin μ + g.cellSide * k μ) (g.origin μ + g.cellSide * k μ + g.cellSide) := by
  rw [ChessboardTori.ReflectionPeriodicWeightsAsCellFunctions.cell_eq_pi, interior_pi_set finite_univ]
  simp only [interior_Icc]
end MirrorGridsAllSides.WallPreserving
end

namespace MirrorGridsAllSides.TransportLaws
theorem signedConj_starRingEnd (σ : ℤˣ) (z : ℂ) :
    Conventions.signedConj σ (starRingEnd ℂ z) = starRingEnd ℂ (Conventions.signedConj σ z) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Conventions.signedConj]
end MirrorGridsAllSides.TransportLaws
end YangMills.Construction
