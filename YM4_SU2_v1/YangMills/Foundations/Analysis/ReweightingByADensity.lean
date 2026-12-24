import Mathlib

open MeasureTheory
open scoped ENNReal
namespace YangMills.Construction.DensityReweighting

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A density times an observable equal to the difference of two finite masses determines both
its integrability under the weighted measure and the value of its integral. -/
theorem integrable_and_integral_of_signed_parts {μ : Measure Ω} {d P N : Ω → ℝ≥0∞} {H : Ω → ℝ}
    (hd : Measurable d) (hlt : ∀ᵐ x ∂μ, d x < ⊤) (hP : Measurable P) (hN : Measurable N) (hp : ∫⁻ x, P x ∂μ ≠ ⊤)
    (hn : ∫⁻ x, N x ∂μ ≠ ⊤) (he : (fun x => (d x).toReal • H x) =ᵐ[μ] fun x => (P x).toReal - (N x).toReal) :
    Integrable H (μ.withDensity d) ∧ ∫ x, H x ∂μ.withDensity d = (∫⁻ x, P x ∂μ).toReal - (∫⁻ x, N x ∂μ).toReal := by
  have hip := integrable_toReal_of_lintegral_ne_top hP.aemeasurable hp
  have hin := integrable_toReal_of_lintegral_ne_top hN.aemeasurable hn
  refine ⟨(integrable_withDensity_iff_integrable_smul' hd hlt).mpr ((hip.sub hin).congr he.symm), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hd hlt, integral_congr_ae he, integral_sub hip hin,
    integral_toReal hP.aemeasurable (ae_lt_top hP hp), integral_toReal hN.aemeasurable (ae_lt_top hN hn)]
end YangMills.Construction.DensityReweighting
