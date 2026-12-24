import YangMills.Polymers.Frames.CutoffsAtAColdStep
import YangMills.Polymers.Frames.ParametersOfTheColdStep
namespace YangMills.Construction.ScaledVariables
open BlockAverages ColdStepAtMirrorFrames
def HaarGapExcessBounded : Prop :=
  ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (F : BlockFrame) (a x : ℝ) (W : F.GaugeField F.depth) (V : F.GaugeField F.top)
    (c : F.Site F.top × Fin 4),
    Odd F.blockSide → 1 ≤ a → 2 ≤ x → (∀ (h : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)), h ∈ centredCube F.blockSide →
      ‖contourHolonomyDefect W V c h σ - 1‖ ≤ 1 / 2) →
    |haarGapExcess a x W c| ≤ Cg
end YangMills.Construction.ScaledVariables

namespace YangMills.Construction.Estimates
open BlockAverages ColdStepAtMirrorFrames
def haarLogRatioBoundStatement : Prop := ∀ w : imaginaryQuaternions, ‖w‖ ≤ 1 → |haarLogRatio w| ≤ 1
theorem HaarLogRatio.sinc_bounds_of_le_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    3 / 4 ≤ Real.sinc u ∧ Real.sinc u ≤ 1 := by
  refine ⟨?_, Real.sinc_le_one _⟩; rcases h0.eq_or_lt with rfl | hpos
  · rw [Real.sinc_zero]; norm_num
  rw [Real.sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
  nlinarith [Real.sin_gt_sub_cube hpos, mul_nonneg h0 (mul_nonneg h0 h0), mul_le_mul h1 h1 h0 zero_le_one]
open HaarLogRatio in
theorem haarLogRatio_bound : haarLogRatioBoundStatement := fun w hw => by
  obtain ⟨h1, h2⟩ := sinc_bounds_of_le_one (norm_nonneg w) hw
  have hu : ‖w‖ < Real.pi := lt_of_le_of_lt hw (by linarith [Real.pi_gt_three])
  have e : haarRadialDensity ‖w‖ / haarRadialDensity 0 = Real.sinc ‖w‖ ^ 2 := by
    simp only [haarRadialDensity]; rw [if_pos hu, if_pos Real.pi_pos]
    simp only [Real.sinc_zero]; field_simp
  unfold haarLogRatio; rw [e]
  have hl := (show (2 : ℝ)⁻¹ ≤ (3 / 4 : ℝ) ^ 2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h1 2)
  have hp : 0 < Real.sinc ‖w‖ ^ 2 := lt_of_lt_of_le (by norm_num) hl
  rw [abs_of_nonpos (Real.log_nonpos hp.le (pow_le_one₀ (show 0 ≤ Real.sinc ‖w‖ by linarith) h2 (n := 2)))]
  linarith only [Real.one_sub_inv_le_log_of_pos hp, (inv_le_comm₀ hp (by norm_num : (0 : ℝ) < 2)).2 hl]
end YangMills.Construction.Estimates
