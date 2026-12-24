import YangMills.Response.Frames.HaarMeasureInLogarithmicCoordinatesProof
import YangMills.Expansion.Frames.GroupGapIsSmoothProof

namespace YangMills.Construction.TorusLumps
open Set ColdStepAtMirrorFrames

/-- Weyl's formula reduces the gap to a radial integral. Above unit scale
the logarithmic tail formula puts its remainder back on the unit interval. -/
theorem logPartitionGap_logGrowth : LogPartitionGapLogGrowth := by
  obtain ⟨h, hh, hp, ht⟩ := HaarGapTailRegularity.haarGapTail_smooth
  have hc : ContinuousOn (fun u => max (haarGap u) (-Real.log (h u))) (Icc 0 1) :=
    HaarGap.haarGap_contDiff.continuous.continuousOn.sup
      (hh.continuous.continuousOn.log (fun u (hu : u ∈ Icc (0 : ℝ) 1) => (hp u hu.1).ne')).neg
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  have hbound (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : haarGap u ≤ C ∧ ScaledVariables.haarGapTail u ≤ C := by
    rw [ht u hu.1]; exact max_le_iff.mp (hC ⟨u, hu, rfl⟩)
  refine ⟨2 * |C| + 2, by positivity, fun s hs => ?_⟩; rw [weylIntegrationFormula_holds.2.2]
  have hl : 1 / 2 ≤ Real.log (2 + s) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2 + s)]
  have hscale : C ≤ 2 * |C| * Real.log (2 + s) := by
    linarith [le_abs_self C, mul_le_mul_of_nonneg_left hl (abs_nonneg C)]
  rcases le_total s 1 with hsmall | hlarge
  · linarith [(hbound s ⟨hs, hsmall⟩).1]
  · have hs' : 0 < s := by linarith
    rw [ScaledVariables.haarGapLogTail_holds s hs']
    have hu : 1 / s ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hs').mpr hlarge⟩
    linarith [(hbound _ hu).2, Real.log_le_log hs' (by linarith : s ≤ 2 + s)]
end YangMills.Construction.TorusLumps
