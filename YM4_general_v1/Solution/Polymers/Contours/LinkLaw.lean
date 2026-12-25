import Mathlib.Probability.Moments.MGFAnalytic  import Mathlib.MeasureTheory.Function.LocallyIntegrable  set_option autoImplicit false
noncomputable section  open MeasureTheory  namespace YangMills.Construction
/- The group enters the conditional law of a coarse link through a real
function on the group. For a matrix mean M this is Re tr(M g*) / N.
Normalization makes sense even if M has several closest points. -/
namespace LinkLaw  variable {G : Type} [MeasurableSpace G] (μ : Measure G) (f : G → ℝ) (s : ℝ)
def partition : ℝ := ∫ g, Real.exp (s * f g) ∂μ
def density (g : G) : ℝ := Real.exp (s * f g) / partition μ f s
/-- Negative log integral of exp(t (f − m)), where m is a reference score. -/ def gap (m t : ℝ) : ℝ := t * m - Real.log (partition μ f t)
variable [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G] [IsProbabilityMeasure μ]
theorem partition_pos (hf : Continuous f) : 0 < partition μ f s := integral_exp_pos ((continuous_const.mul hf).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
open ProbabilityTheory in
theorem mem_interior (hf : Continuous f) : s ∈ interior (integrableExpSet f μ) := mem_interior_iff_mem_nhds.mpr (Filter.Eventually.of_forall fun _ => (continuous_const.mul hf).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
theorem density_pos_log (hf : Continuous f) (m : ℝ) (g : G) : 0 < density μ f s g ∧ Real.log (density μ f s g) = -s * (m - f g) + gap μ f m s := by have hz := partition_pos μ f s hf; exact ⟨div_pos (Real.exp_pos _) hz, by rw [density, gap, Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp]; ring⟩
theorem integral_density (hf : Continuous f) : ∫ g, density μ f s g ∂μ = 1 := by unfold density; rw [integral_div]; exact div_self (partition_pos μ f s hf).ne'
theorem density_le (hf : Continuous f) (h : ∀ g, |f g| ≤ 1) (v : G) : density μ f s v ≤ Real.exp (2 * |s|) := by have bound (g) : |s * f g| ≤ |s| := (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (h g)); have low : Real.exp (-|s|) ≤ partition μ f s := (by have hc : Continuous fun g => Real.exp (s * f g) := (continuous_const.mul hf).rexp; simpa [partition] using integral_mono (μ := μ) (integrable_const (Real.exp (-|s|))) (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun g => Real.exp_le_exp.mpr (abs_le.mp (bound g)).1)); rw [density, div_le_iff₀ (partition_pos μ f s hf)]; exact le_trans (by rw [← Real.exp_add, Real.exp_le_exp]; linarith [(abs_le.mp (bound v)).2]) (mul_le_mul_of_nonneg_left low (Real.exp_pos _).le)
end LinkLaw  end YangMills.Construction  namespace YangMills.Construction.LinkLaw  variable {G : Type} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (φ : G → ℝ) (hφ : Continuous φ) (y : ℝ)  include hφ
theorem hasDerivAt_partition : HasDerivAt (partition μ φ) (∫ g, φ g * Real.exp (y * φ g) ∂μ) y := by exact ProbabilityTheory.hasDerivAt_mgf (mem_interior μ φ y hφ)
/-- The derivative of the log normalizer is the conditional mean of the score. -/ theorem hasDerivAt_logPartition : HasDerivAt (fun t => Real.log (partition μ φ t)) (∫ g, φ g * density μ φ y g ∂μ) y := by simp only [density, ← mul_div_assoc, integral_div]; exact (hasDerivAt_partition μ φ hφ y).log (partition_pos μ φ y hφ).ne'
theorem hasDerivAt_fit (h : ℝ) : HasDerivAt (gap μ φ h) (∫ g, (h - φ g) * density μ φ y g ∂μ) y := by have hc : Continuous (density μ φ y) := (continuous_const.mul hφ).rexp.div_const _; simp only [sub_mul]; erw [integral_sub ((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul h) ((hφ.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), integral_const_mul, integral_density μ φ y hφ, mul_one]; exact (hasDerivAt_mul_const h).sub (hasDerivAt_logPartition μ φ hφ y)
