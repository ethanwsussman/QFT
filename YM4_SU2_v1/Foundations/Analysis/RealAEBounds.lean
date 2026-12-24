import Mathlib

open MeasureTheory Filter
namespace YangMills.Construction.ClusterExpansionOfAStep
-- Bounded
variable {α : Type} [MeasurableSpace α] {μ : Measure α}
def AEBounded (μ : Measure α) (h : α → ℝ) : Prop := AEStronglyMeasurable h μ ∧ ∃ K : ℝ, ∀ᵐ a ∂μ, |h a| ≤ K
theorem AEBounded.add {h k : α → ℝ} (h1 : AEBounded μ h) (h2 : AEBounded μ k) : AEBounded μ fun a => h a + k a := by
  obtain ⟨⟨m1, K1, b1⟩, ⟨m2, K2, b2⟩⟩ := h1, h2
  refine ⟨m1.add m2, K1 + K2, ?_⟩
  filter_upwards [b1, b2] with a x y using (abs_add_le _ _).trans (add_le_add x y)
theorem AEBounded.neg {h : α → ℝ} (h1 : AEBounded μ h) : AEBounded μ fun a => - h a := by
  obtain ⟨m1, K1, b1⟩ := h1; refine ⟨m1.neg, K1, ?_⟩
  filter_upwards [b1] with a x
  simpa using x
theorem AEBounded.sub {h k : α → ℝ} (h1 : AEBounded μ h) (h2 : AEBounded μ k) : AEBounded μ fun a => h a - k a := by
  simpa [sub_eq_add_neg] using h1.add h2.neg
theorem AEBounded.const (c : ℝ) : AEBounded μ fun _ => c := ⟨aestronglyMeasurable_const, |c|, by simp⟩
theorem AEBounded.sum {ι : Type} (s : Finset ι) {h : ι → α → ℝ} (h1 : ∀ i ∈ s, AEBounded μ (h i)) :
    AEBounded μ fun a => ∑ i ∈ s, h i a := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction h (AEBounded μ) (fun _ _ ha hb => ha.add hb) (AEBounded.const 0) h1
theorem AEBounded.congr {h k : α → ℝ} (h1 : AEBounded μ h) (e : h =ᵐ[μ] k) : AEBounded μ k := by
  obtain ⟨m1, K1, b1⟩ := h1; refine ⟨m1.congr e, K1, ?_⟩
  filter_upwards [b1, e] with a x y
  rwa [← y]
theorem AEBounded.exists_common_bound {h k : α → ℝ} (h1 : AEBounded μ h) (h2 : AEBounded μ k) :
    ∃ M : ℝ, (∀ᵐ a ∂μ, |h a| ≤ M) ∧ ∀ᵐ a ∂μ, |k a| ≤ M := by
  obtain ⟨_, K1, b1⟩ := h1
  exact match h2 with | ⟨_, K2, b2⟩ => ⟨max K1 K2, b1.mono fun a x => x.trans (le_max_left _ _), b2.mono fun a x => x.trans (le_max_right _ _)⟩
end YangMills.Construction.ClusterExpansionOfAStep
