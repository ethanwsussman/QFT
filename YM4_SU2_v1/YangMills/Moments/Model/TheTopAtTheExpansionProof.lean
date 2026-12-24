import YangMills.Moments.Model.RotationsAtTheChosenConstantsProof
import YangMills.Moments.Model.TheTotalDensitiesGiveASystemProof
open Filter MeasureTheory Set
namespace YangMills.Construction.TotalDensities
open YangMills.Construction.SystemsWithFiveBounds
theorem volumeLimitsAndConstants_of_bounds (P : WindowLimitInputs) (hB : HoldsAtAdmissibleParameters BoundsOnRuns)
    (hMore : TotalDensitySystem.ShortDistanceLawAtFewPoints.Statement)
    (hNot : ShortDistanceLimitNonGaussian) : VolumeLimitsAndConstants := by
  refine HoldsAtAdmissibleParameters.mono (HoldsAtAdmissibleParameters.and hB hMore)
    fun T y _ ⟨⟨u, hu⟩, v, hv⟩ => ⟨max u v, fun g hg h => ?_⟩
  obtain ⟨hL, hpos, hmem, N, B⟩ := hu g hg (max_le_iff.mp h).1
  obtain ⟨hPair, hMix⟩ := hv g hg (max_le_iff.mp h).2
  exact ⟨subsequentialLimit_of_momentHull B P.approximation P.inherit,
    windowLimitConstants 1 N, windowConstants_valid le_rfl B.admissible_constants,
    hMix, hNot, hPair, fun Q S hQ => P.decompose B Q S hQ (hMix Q S hQ)⟩
end YangMills.Construction.TotalDensities
