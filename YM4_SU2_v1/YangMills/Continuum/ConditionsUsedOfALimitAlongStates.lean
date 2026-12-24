import YangMills.Gibbs.Fields.GaugeFieldsAndStates
import YangMills.Lattice.Analysis.BoundedRealRandomVariable
namespace YangMills.Construction.SystemsWithFiveBounds
open InfiniteLattice

def SmearedObservablesWellDefined : Prop := ∀ a : ℝ, 0 < a → ∀ f : AmbientSpace →
    ℝ, IsBoundedBorelCompactlySupported f → Probability.IsBoundedRealRV (smearedEnergy f : GaugeField a → ℝ)
end YangMills.Construction.SystemsWithFiveBounds
