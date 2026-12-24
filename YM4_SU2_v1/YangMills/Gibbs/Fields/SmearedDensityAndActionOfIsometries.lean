import YangMills.Gibbs.Fields.GaugeFieldsAndStates
open MeasureTheory Set
namespace YangMills.Construction.InfiniteLattice.SmearedEnergyAndSymmetryAction
def SmearedEnergyReal (a : ℝ) : Prop := ∀ f : AmbientSpace → ℝ, IsBoundedBorelCompactlySupported f →
    ∃ h : {p : ElementaryPlaquette a | f p.center ≠ 0}.Finite,
      (∀ U : GaugeField a, smearedEnergy f U = ∑ p ∈ h.toFinset, faceEnergy U p • f p.center) ∧
      IsBoundedObservable (fun U : GaugeField a => ((smearedEnergy f U : ℝ) : ℂ))
def Main : Prop := ∀ a : ℝ, 0 < a → SmearedEnergyReal a
end YangMills.Construction.InfiniteLattice.SmearedEnergyAndSymmetryAction
