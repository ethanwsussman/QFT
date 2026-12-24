import YangMills.Gibbs.Fields.GeneratingFunctionsAndConnectedFunctionsOfAMeasureAndOfATorus
import YangMills.Gibbs.Fields.PeriodicFieldDescent
import YangMills.Gibbs.TheLeastTorusLawUnderLatticeIsometriesProof
import YangMills.Gibbs.Fields.FactsOfTheBondsConfigurationsAndMotionsAtOneSpacing
import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentativesProof
open MeasureTheory
open YangMills.Construction.InfiniteLattice YangMills.Construction.GibbsAtFixedSpacing
open YangMills.Construction.Matrices
noncomputable section
namespace YangMills.Construction.InfiniteLattice.OneSpacing
variable {a : ℝ}
theorem axisStep_ne_zero (ha : 0 < a) (μ : Fin 4) : axisStep a μ ≠ 0 := fun h => by
  have h' := congrFun (congrArg Subtype.val h) μ; simp [axisStep] at h'; exact ha.ne' h'
end YangMills.Construction.InfiniteLattice.OneSpacing
end
