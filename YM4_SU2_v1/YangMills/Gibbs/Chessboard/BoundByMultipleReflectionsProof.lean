import YangMills.Gibbs.Chessboard.MirrorGridEstimates
import YangMills.Gibbs.Fields.HypercubicActions
import YangMills.Gibbs.Fields.ColumnOverACell
noncomputable section
namespace YangMills.Construction
open InfiniteLattice (timeAxis halfSpacingTimes positiveMultiples timeStep)
namespace ChessboardTori
namespace GridCell
variable {D : ChessboardSetup} (c : GridCell D)
def baseLevel : halfSpacingTimes D.mesh := c.grid.wallTimeHalf c.index 0
theorem baseLevel_coe : (c.baseLevel : ℝ) = c.bottomTime := by
  refine (c.grid.wallTimeHalf_zero c.index).trans ?_
  change c.origin timeAxis + c.index timeAxis * c.side =
    c.origin timeAxis + c.side * c.index timeAxis + c.side / 2 - c.side / 2
  ring
def sideMultiple : positiveMultiples D.mesh := c.grid.edgeMultiple
end GridCell
end ChessboardTori
end YangMills.Construction
end
namespace YangMills.Construction.ChessboardTori.MultipleReflectionBound
open Filter
variable {D : ChessboardSetup}
open InfiniteLattice (localObsAbove reflectionSeminorm timeConj timeStep)
theorem insertion_of_uniform_bound (hcol : MultipleReflections.CellObservableBetweenHalfSpaces)
    {ν : MeasureTheory.Measure D.GaugeField} (hν : ν ∈ InfiniteLattice.periodicGibbsSet D.L D.K D.β)
    (c : GridCell D) (hs : c.side ≤ 1)
    (F : D.GaugeField → ℂ) (hF : F ∈ ReflectionGrid.cellObservables (D := D) c.cell)
    {C : ℝ} (hC : ∀ m : ℕ+, 2 * c.side ≤ PeriodicLattice.torusSide D.L m →
      (c.grid.withExponent m).chessboardNormOfCell c.cell F ≤ C)
    (A : D.GaugeField → ℂ) (hA : A ∈ localObsAbove c.baseLevel)
    (B : D.GaugeField → ℂ) (hB : B ∈ localObsAbove c.baseLevel) :
    ‖∫ U, timeConj c.baseLevel B U * F U * (InfiniteLattice.shift (timeStep c.sideMultiple)).actOn A U ∂ν‖ ≤
      C * reflectionSeminorm ν c.baseLevel B * reflectionSeminorm ν c.baseLevel A := by
  have hb := hcol D ν hν c.grid c.index F hF A hA B hB C fun k =>
    hC k (mul_le_mul_of_nonneg_left (hs.trans (one_le_pow₀ D.one_lt_factor.le)) zero_le_two)
  rwa [ReflectionGrid.stackShift, one_zsmul] at hb
end YangMills.Construction.ChessboardTori.MultipleReflectionBound
