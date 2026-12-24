import YangMills.Polymers.Contours.TheKernelOfABond
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
open scoped Quaternion
open MeasureTheory
namespace YangMills.Construction.TorusLumps
open BlockAverages LumpContours TorusFields
theorem integrable_of_continuous_unitQuaternion {f : UnitQuaternion → ℝ} (hf : Continuous f) :
    Integrable f haarUnit := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
theorem partitionFn_le_exp {s : ℝ} (hs : 0 ≤ s) : partitionFn s ≤ Real.exp s := by
  suffices hbound : partitionFn s ≤ ∫ _ : UnitQuaternion, Real.exp s ∂haarUnit by simpa using hbound
  refine integral_mono (integrable_of_continuous_unitQuaternion
      (Real.continuous_exp.comp (continuous_const.mul KernelMass.continuous_re_coe_unitQuaternion)))
    (integrable_const _) fun g => ?_
  exact Real.exp_le_exp.mpr (by nlinarith [_root_.YangMills.Construction.BlockAverages.re_coe_le_one g])
theorem logPartitionGap_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ logPartitionGap s := by
  unfold logPartitionGap
  have hlog := Real.log_le_log (KernelMass.zero_lt_partitionFn s) (partitionFn_le_exp hs)
  rw [Real.log_exp] at hlog; linarith
theorem integral_exp_re_mul_inv (q : ℍ[ℝ]) (t : ℝ) : ∫ g : UnitQuaternion,
    Real.exp (t * (q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re) ∂haarUnit = partitionFn (t * ‖q‖) := by
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := haarUnit)
    (fun g : UnitQuaternion => Real.exp (t * ‖q‖ * (g : ℍ[ℝ]).re)) (polarUnit q)⁻¹)
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  beta_reduce
  have hr := re_star_mul_inv_inv (polarUnit q : ℍ[ℝ]) g; rw [inv_inv] at hr
  rw [ChartFits.re_mul_unit_inv q g, mul_assoc t ‖q‖]
  exact congrArg (fun r : ℝ => Real.exp (t * (‖q‖ * r))) hr.symm
end YangMills.Construction.TorusLumps
