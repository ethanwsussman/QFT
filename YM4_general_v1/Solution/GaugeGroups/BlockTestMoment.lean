import Mathlib.MeasureTheory.Integral.Bochner.Basic  import Mathlib.Analysis.Calculus.ContDiff.Operations  import Mathlib.Tactic.Linarith  import Mathlib.Tactic.Ring
/-! Translate a clipped, centred estimate back to the original expectation. The bounded approximation and both moments of the error envelope are taken under the same probability law. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.ResponseStage  open MeasureTheory
theorem block_window_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {η v : E} {x a w z : ℝ} (ha : 0 < a) (hg : DifferentiableAt ℝ g η) (h : |fderiv ℝ g η v| ≤ x * a * w * z) : |fderiv ℝ (fun ξ => (g ξ - g 0) / a) η v| ≤ x * 1 * w * z := by rw [show (fun ξ => (g ξ - g 0) / a) = (fun ξ => a⁻¹ • (g ξ - g 0)) by funext ξ; rw [smul_eq_mul,div_eq_inv_mul]]; rw [fderiv_fun_const_smul (show DifferentiableAt ℝ (fun ξ => g ξ - g 0) η from hg.sub_const _),fderiv_sub_const]; change |a⁻¹ * fderiv ℝ g η v| ≤ _; rw [← div_eq_inv_mul,abs_div,abs_of_pos ha,div_le_iff₀ ha]; exact h.trans_eq (by ring)
theorem block_window_shift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F G : Ω → ℝ} {a d : ℝ} (ha : 0 < a) (hF : AEStronglyMeasurable (fun x => (F x - d)/a) μ) (hG : Integrable (fun x => |G x|) μ) (h : ∀ᵐ x ∂μ, |(F x - d)/a| ≤ 1 * G x) : (∫ x, F x ∂μ) = d + a * (∫ x, (F x - d)/a ∂μ) := by
  have hi : Integrable (fun x => (F x - d)/a) μ := hG.mono' hF (h.mono fun x hx => by
      rw [Real.norm_eq_abs]; rw [one_mul] at hx
      exact hx.trans (le_abs_self _))
  have he : F = fun x => d + a * ((F x - d)/a) := by funext x; rw [mul_div_cancel₀ _ ha.ne',add_sub_cancel]
  conv_lhs => rw [he]
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ, one_smul,integral_const_mul]
