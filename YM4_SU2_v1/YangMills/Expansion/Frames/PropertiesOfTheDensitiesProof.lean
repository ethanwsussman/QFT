import YangMills.Expansion.Bounds.BlockExpansionIsAdmittedProof
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages FamilyNorms BlockMeans Interpolation
variable {F : BlockFrame}

private theorem segment_from_zero (T : StepParameters) (x : ℝ) (f : LocalFamily) :
    segmentAveragedMean false T.a T.chainParams.ρA T.ballRadius x (frameRadius x) T.p 0 f = T.expansionFamily x f := by
  funext G Y V
  have h (v : ℝ) : stepExponent false T.a T.chainParams.ρA x (frameRadius x) (v • f) 1 V =
      stepExponent false T.a T.chainParams.ρA x (frameRadius x) f v V :=
    funext fun η => by
      simp only [stepExponent, centredExpansion, FlatLimitOfFamily.subtractTrivial_smul, one_mul, ← Finset.mul_sum]
  simp only [segmentAveragedMean, Estimates.conditionalExpansionMean, zero_add, h,
    StepParameters.expansionFamily, expansionFamily, expansionDensity]

private theorem birth_at_ordinary_frame (T : StepParameters) (x : ℝ) (f : LocalFamily) :
    interpolatedBirthAt T x 1 = T.interactionFamily x f := by
  funext G Y
  exact InterpolatedBirths.birth_at_endpoint false T.a T.chainParams.ρA T.ballRadius
    T.chainParams.lam x (frameRadius x) T.p f Y

/-- The ordinary frame lies at the right endpoint of the interpolation. Its
interaction is the birth term, and its expansion is the segment from zero to
the input family. Both estimates thus follow from the same bounds as for the
minimizing frame. -/
theorem stepDensityBounds_of_components (hR : stepMeasuresRegularStatement) (hT : frameDensityBoundsEventually)
    (hB : interpolatedBirthBoundsStatement) (hM : segmentMeanStatement) : stepDensityBoundsStatement := by
  have hS : EventuallyInParameters fun T => SegmentMeanBoundsAt { T with CE := T.CE / T.E } := by
    refine EventuallyInParameters.of_CE_rescaling (fun _ E => E) (fun _ _ hE => one_pos.trans_le hE) (fun _ _ h => h) hM
  apply eventuallyInParameters_iff.mpr
  filter_upwards [stepParameters_eventually_ordered, eventuallyInParameters_iff.mp hR,
    eventuallyInParameters_iff.mp hT, eventuallyInParameters_iff.mp hB, eventuallyInParameters_iff.mp hS]
    with T hO hR hT hB hS
  intro t x hx f hf; have hσ : 9 / 8 * T.σ ≤ 5 / 4 * T.σ := by linarith [hO.σ_pos]
  have hE := one_pos.trans_le hO.one_le_E
  obtain ⟨_, hu, hd, hl⟩ := hB t x 1 hx zero_le_one le_rfl; rw [birth_at_ordinary_frame T x f] at hu hd hl
  have hM := hS t x 0 f T.E hx hE (fun v hv hv' => by
    rw [zero_add]
    simpa only [one_mul] using! FlatLimitOfFamily.isRegularFamily_scaleFamily hv hv' hf) hf
  change SegmentMeanBounds false T.a T.chainParams.ρA T.σ x T.κ T.decayRate T.E T.energyRatio
    (T.CE / T.E) T.L t T.n₀ (frameRadius x) T.p 0 f at hM
  obtain ⟨hs, hds, hls, hq⟩ := hM
  rw [show T.σ / 64 = T.ballRadius from rfl, segment_from_zero] at hs hds hls hq
  rw [div_mul_cancel₀ _ hE.ne'] at hds hq
  obtain ⟨hdt, hdct, hlt⟩ := hT t x hx
  refine ⟨hR t x hx f hf, hu.restrict hσ, hs.restrict hσ, hdt, ?_, hl, ?_, hls, hdct, hlt, hq⟩
  · exact fun G hG Y V k c X hV => hd G hG Y V k c X (hV.mono hσ)
  · exact fun G hG Y V k c X hV => hds G hG Y V k c X (hV.mono hσ)
end YangMills.Construction.ColdStepAtMirrorFrames
