import Mathlib

open MeasureTheory

namespace YangMills.Construction.SignedProductIntegrals

private theorem enorm_eq_ofReal_add_ofReal_neg (a : ℝ) : ‖a‖ₑ = ENNReal.ofReal a + ENNReal.ofReal (-a) := by
  rw [Real.enorm_eq_ofReal_abs]; rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (by linarith : -a ≤ 0), add_zero]
  · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
theorem integrable_of_finite_parts_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hm : AEStronglyMeasurable f μ) (hp : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤) (hn : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ⊤) :
    Integrable f μ := by
  refine ⟨hm, ?_⟩; rw [HasFiniteIntegral]; simp_rw [enorm_eq_ofReal_add_ofReal_neg]
  rw [lintegral_add_left' hm.aemeasurable.ennreal_ofReal]; exact ENNReal.add_lt_top.mpr ⟨hp.lt_top, hn.lt_top⟩

theorem integrable_of_finite_parts {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hm : Measurable f) (hp : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤) (hn : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ⊤) :
    Integrable f μ := integrable_of_finite_parts_ae hm.aestronglyMeasurable hp hn

end YangMills.Construction.SignedProductIntegrals
