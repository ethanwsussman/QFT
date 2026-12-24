import YangMills.Gibbs.Tests.RegularityAndSupportsOfTheUnitKernelsProof
open MeasureTheory
namespace YangMills.Construction.AdmissibleConstants
open YangMills.Construction.TestFunctions
open YangMills.Construction.InfiniteLattice (GaugeField AmbientSpace smearedEnergy)
theorem isBoundedBorelCompactlySupported_of_lipschitz {f : AmbientSpace → ℝ}
    (hf : IsLipschitzFor euclidDistR4 f) {x : AmbientSpace} {R : ℝ} (hR : 0 < R) (hx : tsupport f ⊆ closedBallR4 x R) :
    InfiniteLattice.IsBoundedBorelCompactlySupported f := by
  have hc := Parametrix.UnitKernelSupport.continuous_of_isLipschitzFor_r4 hf
  have hs : HasCompactSupport f := Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f)
    ((Parametrix.UnitKernelSupport.isBounded_closedBallR4 x hR.le).subset hx)
  exact ⟨hc.measurable, hs.exists_bound_of_continuous hc, hs⟩
def SmearedObservableBound : Prop := ∀ (a R : ℝ), 0 < a → 0 < R → ∀ f : AmbientSpace → ℝ, IsBoundedFun f →
    (∃ x, tsupport f ⊆ closedBallR4 x R) → ∀ U : GaugeField a,
      |smearedEnergy f U| ≤ 12 * (2 * R / a + 1) ^ 4 * uniformNorm f
end YangMills.Construction.AdmissibleConstants
