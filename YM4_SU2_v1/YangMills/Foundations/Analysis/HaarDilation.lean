import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace YangMills.Construction.HaarDilation
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integral_rescale (g : E → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ u, (ε ^ Module.finrank ℝ E)⁻¹ * g (ε⁻¹ • u) ∂μ = ∫ u, g u ∂μ := by
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ g hε.le, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (pow_pos hε _).ne', one_mul]

end YangMills.Construction.HaarDilation
