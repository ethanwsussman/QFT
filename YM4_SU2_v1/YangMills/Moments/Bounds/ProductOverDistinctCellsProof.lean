import YangMills.Gibbs.Chessboard.CentreOfACopyProof
namespace YangMills.Construction.AdmissibleConstants
open Filter Set MeasureTheory ChessboardTori ReflectedCopies
open MirrorGridsAllSides.ChessboardDomination
theorem distinctCellProductBound_holds (hdom : MirrorGridsAllSides.ChessboardDomination.Statement) :
    DistinctCellProductBound := fun D g _ n k hk F q hF hq ν hν => hdom D ν hν g (Fin n) k hk F q hF hq
end YangMills.Construction.AdmissibleConstants
