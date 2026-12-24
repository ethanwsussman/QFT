import YangMills.Gibbs.Chessboard.QuotientMapOnLinksAndPlaquettes
open MeasureTheory
namespace YangMills.Construction.ChessboardTori
noncomputable def PeriodSubgroup.partitionFunction {D : ChessboardSetup} (P : PeriodSubgroup D) : ℝ :=
  ∫ U, Real.exp (-D.β * P.wilsonAction U) ∂P.haarMeasure
def PeriodExpectation.Statement : Prop := ∀ (D : ChessboardSetup) (P : PeriodSubgroup D), P = D.cubicPeriod →
    0 < P.partitionFunction ∧ ∀ H : D.GaugeField → ℂ, InfiniteLattice.IsBoundedObservable H →
      D.liftedExpectation H = (∫ U, H (P.liftGaugeField U) *
            Complex.exp (-(D.β : ℂ) * (P.wilsonAction U : ℂ)) ∂P.haarMeasure) / (P.partitionFunction : ℂ)
end YangMills.Construction.ChessboardTori
