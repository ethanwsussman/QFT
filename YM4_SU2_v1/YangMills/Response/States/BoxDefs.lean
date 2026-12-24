import YangMills.Minimizers.Chains.CriticalChainsOfTurnedTops
import YangMills.Response.Observables.LawOfTheDrawsBelow
noncomputable section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.BoxGaussian
instance : MeasurableSpace BlockAverages.imaginaryQuaternions := borel BlockAverages.imaginaryQuaternions
instance : BorelSpace BlockAverages.imaginaryQuaternions := ⟨rfl⟩
end YangMills.Construction.BoxGaussian
end
