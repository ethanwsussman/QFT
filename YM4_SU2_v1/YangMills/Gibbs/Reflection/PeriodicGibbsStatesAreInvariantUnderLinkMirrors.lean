import YangMills.Gibbs.Fields.PeriodicGibbsStatesAndDilation
import YangMills.Gibbs.Coordinates.BondsOfTheTorusLatticeAndThePeriodicExtension
import YangMills.Gibbs.Fields.SixteenFamiliesHeightsPositionsAndSides
namespace YangMills.Construction.TransferOperators
open MeasureTheory InfiniteLattice
open PeriodicLattice (coordVec)
theorem normSq_coordVec (μ : Fin 4) : NormalFamilies.normSq (coordVec μ) = 1 := by
  rw [NormalFamilies.normSq_eq_dotProduct]; simp [coordVec]
end YangMills.Construction.TransferOperators
