import Mathlib

open MeasureTheory
open scoped ENNReal
namespace YangMills.Construction.DensityIntegration
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scaled {μ : Measure Ω} {w : Ω → ℝ} (hw : AEMeasurable (fun x => ENNReal.ofReal (w x)) μ)
    (hn : 0 ≤ᵐ[μ] w) (c : ℝ≥0∞) (F : Ω → E) :
    ∫ x, F x ∂(c • μ.withDensity (fun x => ENNReal.ofReal (w x))) = c.toReal • ∫ x, w x • F x ∂μ := by
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul₀ hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; exact integral_congr_ae (hn.mono fun x hx => by simp only [ENNReal.toReal_ofReal hx])

theorem normalized {μ : Measure Ω} {w : Ω → ℝ} (hw : AEMeasurable (fun x => ENNReal.ofReal (w x)) μ)
    (hn : 0 ≤ᵐ[μ] w) {Z : ℝ} (hZ : 0 ≤ Z) (F : Ω → E) :
    ∫ x, F x ∂((ENNReal.ofReal Z)⁻¹ • μ.withDensity (fun x => ENNReal.ofReal (w x))) =
      Z⁻¹ • ∫ x, w x • F x ∂μ := by rw [scaled hw hn, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ]

theorem isProbabilityMeasure_normalized {μ : Measure Ω} {w : Ω → ℝ} (hw : Integrable w μ)
    (hn : 0 ≤ᵐ[μ] w) (hZ : 0 < ∫ x, w x ∂μ) : IsProbabilityMeasure ((ENNReal.ofReal (∫ x, w x ∂μ))⁻¹ •
      μ.withDensity fun x => ENNReal.ofReal (w x)) := ⟨by
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw hn, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top⟩

end YangMills.Construction.DensityIntegration
