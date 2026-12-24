import YangMills.Expansion.Observables.StoredScoresOfAGround
namespace YangMills.Construction.FreeEnergies
open Dobrushin StepSettings StepGas RenormalizationStepParameters TorusLumps TorusFields BlockPlaces WeightedResponses ResponseInTheExpansion ClusterExpansionOfAStep BlockAverages
variable {R : StepSetup} {n : ℕ} [NeZero n]

theorem meanSiteScoresStepBound_of_gas (hP : gasMeanScoreProductBound) (hM : caseMeanEqGasMeanStatement) :
    meanSiteScoresStepBound := by
  classical
  refine AtSmallStepRate.mono (AtSmallStepRate.and hP hM) ?_
  rintro T hT ⟨H₁, ⟨y₂, h₂⟩⟩ K; obtain ⟨y₁, h₁⟩ := H₁ K
  refine ⟨max y₁ (max y₂ (200 * T.B)), fun y hy R A hK hAt n _ G hG ι I B hne hdis => ?_⟩
  obtain ⟨hint, _, hscore⟩ := h₁ y ((le_max_left _ _).trans hy) R A hK hAt n G hG ι I B hne hdis
  refine ⟨hint, ?_⟩
  have hyB : 200 * T.B ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have hx := hAt.nextCoupling_le (hyB.trans hAt.onFamily.le_coupling)
  have hcase := h₂ y (((le_max_left _ _).trans (le_max_right _ _)).trans hy) R hAt.onFamily hx n G hG
  simpa only [caseMean_prod_meanSiteScore_eq_gas hAt hcase I B hint] using hscore
end YangMills.Construction.FreeEnergies
