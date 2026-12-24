import YangMills.Gibbs.Chessboard.ChessboardFunctional
import YangMills.Gibbs.Tests.FormsOfTheSeparatedTuplesOfFourSpaceTheirSpanAndFunctionals
import YangMills.Gibbs.Fields.HypercubicActions
import YangMills.Gibbs.Reflection.PeriodicGibbsLimitStandingDefs
namespace YangMills.Construction
open Set
open InfiniteLattice (AmbientSpace halfSpacingTimes timeAxis)
open ChessboardTori (ReflectionGrid GridCell)
noncomputable section
namespace ReflectionsAndOneInsertion
def timeUnitVec : AmbientSpace := ChessboardTori.coordVec timeAxis
end ReflectionsAndOneInsertion
namespace ChessboardTori.GridCell
open ReflectionsAndOneInsertion
variable {D : ChessboardSetup} (c : GridCell D)
def baseTime : halfSpacingTimes D.mesh :=
  ⟨c.bottomTime, by
    obtain ⟨i, hi⟩ := c.grid.origin_mem timeAxis
    refine ⟨2 * i + 1 + 2 * c.grid.cellRatio * c.index timeAxis, ?_⟩
    simp only [bottomTime, centre, side, ReflectionGrid.cellCentre, hi, c.grid.cellSide_eq]; push_cast
    ring⟩
def timeStep (i : ℤ) : InfiniteLattice.LatticePoint D.mesh :=
  ⟨((i : ℝ) * c.side) • timeUnitVec, Pi.single timeAxis (i * c.grid.cellRatio), fun μ => by
    open Classical in rcases Decidable.em (μ = timeAxis) with rfl | h
    · simp [timeUnitVec, ChessboardTori.coordVec, side, c.grid.cellSide_eq]; ring
    · simp [timeUnitVec, ChessboardTori.coordVec, Pi.single_eq_of_ne h]⟩
def timeShift (i : ℤ) : D.LatticeSym := InfiniteLattice.shift (c.timeStep i)
end ChessboardTori.GridCell
end
end YangMills.Construction
