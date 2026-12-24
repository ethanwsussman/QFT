import YangMills.Polymers.HaarExpChartDensityProof
import YangMills.Polymers.Contours.CutOnTheQuaternionsProof
namespace YangMills.Construction.HaarDensity
open ColdStepAtMirrorFrames
theorem logHaarDensityContDiffOnBall_holds : logHaarDensityContDiffOnBall := fun v hv => by
  have hnear : (fun w => Real.log (haarLogDensity w)) =ᶠ[nhds v]
      fun w => Real.log (Real.sinc ‖w‖ ^ 2 / (2 * Real.pi ^ 2)) := by
    filter_upwards [(show ∀ᶠ w in nhds v, ‖w‖ < Real.pi from
      continuous_norm.continuousAt.eventually_lt continuousAt_const hv)] with w hw
    unfold haarLogDensity; rw [if_pos hw]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hnear
  have hinner : ContDiffAt ℝ 3 (fun w : EuclideanSpace ℝ (Fin 3) => Real.sinc ‖w‖) v :=
    Matrices.ComplexMatrix2.HaarExpChart.contDiff_sinc_norm.contDiffAt
  refine ContDiffAt.log ((hinner.pow 2).div_const _) ?_
  have hsinc := Matrices.ComplexMatrix2.sinc_pos_of_lt_pi (norm_nonneg v) hv; positivity
end YangMills.Construction.HaarDensity
