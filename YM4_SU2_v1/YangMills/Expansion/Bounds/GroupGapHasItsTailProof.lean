import YangMills.Response.Contours.CountsOnATorus
import YangMills.Response.Bounds.GroupGapHasItsTail
open MeasureTheory Set
namespace YangMills.Construction.ScaledVariables
open YangMills.Construction.ColdStepAtMirrorFrames
private theorem haarLaplace_eq_integral_Ioi (s : ℝ) :
    haarLaplace s = 2 / Real.pi * ∫ w in Ioi (0 : ℝ), Real.exp (-(s * w)) * (Real.sqrt w * Real.sqrt (2 - w)) := by
  rw [haarLaplace, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_const_mul,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc (0 : ℝ) 2) (t := Ioi 0) measurableSet_Ioi (fun _ h => h.1)]
  · refine setIntegral_congr_fun measurableSet_Ioc (fun ⦃w⦄ hw => ?_)
    rw [haarRealPartDensity, ← Real.sqrt_mul hw.1.le, show w * (2 - w) = 2 * w - w ^ 2 by ring, mul_left_comm]
  · intro w hw; have h : 2 - w ≤ 0 := sub_nonpos.mpr (le_of_not_ge fun h => hw.2 ⟨hw.1, h⟩)
    simp [Real.sqrt_eq_zero_of_nonpos h]
theorem haarGapLogTail_holds : HaarGapLogTail := fun s hs => by
  have hZ := HaarRadial.haarLaplace_pos s
  have htail : (2 / Real.pi * ∫ v in Ioi (0 : ℝ), Real.exp (-v) * Real.sqrt v * Real.sqrt (2 - 1 / s * v)) =
      s ^ ((3 : ℝ) / 2) * haarLaplace s := by
    have hsub := integral_comp_mul_left_Ioi' (fun v : ℝ => Real.exp (-v) * Real.sqrt v * Real.sqrt (2 - 1 / s * v)) 0 hs
    rw [mul_zero, smul_eq_mul] at hsub
    have hroot : (∫ w in Ioi (0 : ℝ), Real.exp (-(s * w)) * Real.sqrt (s * w) * Real.sqrt (2 - 1 / s * (s * w))) =
        Real.sqrt s * ∫ w in Ioi (0 : ℝ), Real.exp (-(s * w)) * (Real.sqrt w * Real.sqrt (2 - w)) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
      rw [(show 1 / s * (s * w) = w from by field_simp), Real.sqrt_mul hs.le]; ring
    rw [← hsub, hroot, haarLaplace_eq_integral_Ioi, (show s ^ ((3 : ℝ) / 2) = s * Real.sqrt s from by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hs.le (by norm_num)]
      norm_num)]
    ring
  unfold haarGapTail haarGap haarCharacterMean
  rw [htail, Real.log_mul (Real.exp_pos s).ne' hZ.ne', Real.log_exp,
    Real.log_mul (Real.rpow_pos_of_pos hs _).ne' hZ.ne', Real.log_rpow hs]
  ring
end YangMills.Construction.ScaledVariables
