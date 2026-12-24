import YangMills.Polymers.Contours.LawsOnProductsOfBalls
open MeasureTheory
namespace YangMills.Construction.ConvexObservables
open ColdStepAtMirrorFrames
variable {ρ : ℝ} {p : ℝ → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ψ : BondField ι → ℝ}
theorem integral_ballDensity_pos (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hΨ : Continuous Ψ) :
    0 < ∫ ζ, ballDensity (cutoffFactor ρ p) Ψ ζ :=
  ConvexMeasures.LocalCovariance.integral_ballDensity_pos hρ (cutoffFactor_isRadialCutoff ρ p hρ hp) hΨ
theorem normalizedBallLaw_isProbability : normalizedBallLawIsProbabilityStatement := by
  intro ι _ _ ρ p Ψ hρ hp hΨ; have hZ := integral_ballDensity_pos hρ hp hΨ
  have hC := ConvexMeasures.LocalCovariance.continuous_ballDensity (cutoffFactor_isRadialCutoff ρ p hρ hp) hΨ
  have hint : Integrable (ballDensity (cutoffFactor ρ p) Ψ) :=
    hC.integrable_of_hasCompactSupport (ConvexMeasures.LocalCovariance.hasCompactSupport_ballDensity hρ Ψ)
  have hnonneg := CutoffExpectation.density_nonneg ρ p Ψ
  obtain ⟨hprob, hmean, hint', hs⟩ := normalizedBallLaw_of_integrable_ballDensity
    (U := {η | ∀ b, ‖η b‖ < ρ}) hnonneg hint hZ
    (fun _ h => CutoffExpectation.norm_lt_of_density_ne_zero h)
  exact ⟨hprob, hmean, hint', hs, hC.measurable, hnonneg, hint, hZ, hC.continuousOn, fun η =>
    ⟨CutoffExpectation.norm_lt_of_density_ne_zero, fun h => (CutoffExpectation.density_pos (p := p) (Ψ := Ψ) h).ne'⟩,
    fun u v hu0 huv => cutoffFactor_antitone hρ hp hu0 huv⟩
end YangMills.Construction.ConvexObservables
