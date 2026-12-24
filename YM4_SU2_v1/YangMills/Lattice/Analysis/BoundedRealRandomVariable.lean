import Mathlib
namespace YangMills.Construction.Probability
variable {Ω : Type*} [MeasurableSpace Ω]
structure IsBoundedRealRV (x : Ω → ℝ) : Prop where
  measurable : Measurable x
  bounded : ∃ C : ℝ, ∀ ω, |x ω| ≤ C
namespace IsBoundedRealRV
open MeasureTheory
theorem mul_pointwise {X Y : Ω → ℝ} (hX : IsBoundedRealRV X) (hY : IsBoundedRealRV Y) :
    IsBoundedRealRV fun ω => X ω * Y ω := by
  obtain ⟨C, hC⟩ := hX.bounded; obtain ⟨D, hD⟩ := hY.bounded
  refine ⟨hX.measurable.mul hY.measurable, C * D, fun ω => ?_⟩
  rw [abs_mul]; exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
theorem sub_const {X : Ω → ℝ} (hX : IsBoundedRealRV X) (c : ℝ) : IsBoundedRealRV fun ω => X ω - c := by
  obtain ⟨C, hC⟩ := hX.bounded
  exact ⟨hX.measurable.sub_const c, C + |c|, fun ω =>
    (abs_sub _ _).trans (add_le_add (hC ω) le_rfl)⟩
theorem finset_prod {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, IsBoundedRealRV (X i)) : IsBoundedRealRV fun ω => ∏ i ∈ s, X i ω := by
  have one : IsBoundedRealRV (fun _ : Ω => 1) := ⟨measurable_const, 1, by simp⟩
  simpa only [Finset.prod_fn] using
    Finset.prod_induction X IsBoundedRealRV (fun _ _ ha hb => ha.mul_pointwise hb) one hX
theorem integrable {X : Ω → ℝ} (hX : IsBoundedRealRV X) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable X μ := by
  obtain ⟨C, hC⟩ := hX.bounded
  exact Integrable.of_bound hX.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by simpa using hC ω)
end IsBoundedRealRV
end YangMills.Construction.Probability
