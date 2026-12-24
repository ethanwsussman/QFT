import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
import YangMills.Response.Frames.WeylFormulaOfTheGroup
open scoped Quaternion
namespace YangMills.Construction.HaarBalls
open TorusFields BlockAverages
noncomputable def closedBallAtOne (e : ℝ) : Set UnitQuaternion := {g | ‖((g : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ e}
def HaarMassCubicLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → c * e ^ 3 ≤ (haarUnit (closedBallAtOne e)).toReal
end YangMills.Construction.HaarBalls
open MeasureTheory
namespace YangMills.Construction.HaarBalls
open BlockAverages ColdStepAtMirrorFrames TorusFields
theorem haarMassCubicLowerBound_of_weylIntegrationFormula (hW : WeylIntegrationFormula) : HaarMassCubicLowerBound := by
  refine ⟨1 / (32 * Real.pi), by positivity, fun r hr hr1 => ?_⟩
  set t : ℝ := r ^ 2 / 2 with ht; have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by nlinarith
  let ψ : ℝ → ℝ := fun v => max 0 (1 - v / t); have hψc : Continuous ψ := by fun_prop
  have hψ0 (v) : 0 ≤ ψ v := le_max_left _ _
  have hle : ∫ g : UnitQuaternion, ψ (1 - (g : ℍ[ℝ]).re) ∂haarUnit ≤ (haarUnit (closedBallAtOne r)).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    refine integral_le_measure (fun g _ => ?_) (fun g hg => ?_)
    · have hge : 0 ≤ 1 - (g : ℍ[ℝ]).re := by linarith [sq_norm_unitQuaternion_sub_one g, sq_nonneg ‖(g : ℍ[ℝ]) - 1‖]
      exact max_le zero_le_one (sub_le_self _ (div_nonneg hge ht0.le))
    · have hlt : r < ‖(g : ℍ[ℝ]) - 1‖ := not_le.mp hg
      refine max_le le_rfl (sub_nonpos.mpr ((one_le_div ht0).2 ?_)); nlinarith [sq_norm_unitQuaternion_sub_one g]
  rw [hW.1 ψ hψc] at hle
  let f := fun v => ψ v * haarRealPartDensity v
  have hc : Continuous f := hψc.mul HaarRadial.continuous_haarRealPartDensity
  have hf (v) : 0 ≤ f v := mul_nonneg (hψ0 v) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hsub : ∫ v in (t / 4)..(t / 2), f v ≤ ∫ v in (0 : ℝ)..2, f v :=
    intervalIntegral.integral_mono_interval (by positivity) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hf) (hc.intervalIntegrable _ _)
  have hlow (v) (hv : v ∈ Set.Icc (t / 4) (t / 2)) : r / (4 * Real.pi) ≤ f v := by
    have hp : 1 / 2 ≤ ψ v := by
      have : v / t ≤ 1 / 2 := (div_le_iff₀ ht0).mpr (by linarith [hv.2])
      exact le_trans (by linarith : 1 / 2 ≤ 1 - v / t) (le_max_right _ _)
    have hs : r / 4 ≤ Real.sqrt (2 * v - v ^ 2) := Real.le_sqrt_of_sq_le (by
      have : v ≤ 2 * v - v ^ 2 := by nlinarith [hv.1, hv.2]
      nlinarith [hv.1])
    calc
      _ = 1 / 2 * (2 / Real.pi * (r / 4)) := by ring
      _ ≤ f v := mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
        (by positivity) (hψ0 v)
  have hconst := intervalIntegral.integral_mono_on (by linarith : t / 4 ≤ t / 2)
    (by simp : IntervalIntegrable (fun _ => r / (4 * Real.pi)) volume (t / 4) (t / 2))
    (hc.intervalIntegrable _ _) hlow
  refine le_trans ?_ (hconst.trans (hsub.trans hle))
  rw [intervalIntegral.integral_const, smul_eq_mul, ht]; exact le_of_eq (by ring)
end YangMills.Construction.HaarBalls
