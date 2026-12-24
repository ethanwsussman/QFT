import YangMills.Gibbs.Chessboard.ChessboardEstimateAndSubadditivityProof
import YangMills.Gibbs.Chessboard.SignsOfPeriodicStatesAgainstTheTori
import YangMills.Polymers.Chessboard.ChessboardRatioBounds
open MeasureTheory Filter
namespace YangMills.Construction.LawInAState.LeastTorusDomination
open ChessboardTori ReflectedCopies
open InfiniteLattice (AmbientSpace)
variable {D : ChessboardSetup}
theorem tiledIntegral_const_one (g : ReflectionGrid D) (n : EvenIndexVector) (S : Set AmbientSpace) :
    tiledIntegral g n S (fun _ => 1) = (torusPartition g n : ℂ) := by
  rw [tiledIntegral, torusPartition, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp [ReflectionGrid.transportTo, ReflectionGrid.transport,
    Conventions.signedConjFun, InfiniteLattice.LatticeSymmetry.actOn, Conventions.signedConj]
theorem cellCount_cubicCounts (D : ChessboardSetup) (e : ℕ) :
    ((cellCount (cubicCounts D e) : ℕ) : ℝ) = (2 * (D.L : ℝ) ^ e) ^ 4 := by
  have h : ((cubicCounts D e).indexBox).card = ((2 * D.L ^ e) ^ 4 : ℕ) := by
    rw [EvenIndexVector.indexBox, Fintype.card_piFinset]
    simp only [Int.card_Ico, sub_zero, cubicCounts, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
  rw [cellCount, h]; push_cast; rfl
end YangMills.Construction.LawInAState.LeastTorusDomination
