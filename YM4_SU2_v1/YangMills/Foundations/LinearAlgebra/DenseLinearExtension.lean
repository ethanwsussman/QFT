import Mathlib

namespace YangMills.Construction.DenseLinearExtension

variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Extend a prescribed action along a dense family of vectors. -/
noncomputable def extend (e f : V →ₗ[ℂ] E) : E →L[ℂ] E := f.extendOfNorm e

theorem contraction (e f : V →ₗ[ℂ] E) (hd : DenseRange e) (hb : ∀ v, ‖f v‖ ≤ ‖e v‖) :
    (∀ v, extend e f (e v) = f v) ∧ ‖extend e f‖ ≤ 1 := by
  have h (v) : ‖f v‖ ≤ 1 * ‖e v‖ := by rw [one_mul]; exact hb v
  exact ⟨LinearMap.extendOfNorm_eq hd ⟨1, h⟩, LinearMap.opNorm_extendOfNorm_le hd zero_le_one h⟩

end YangMills.Construction.DenseLinearExtension
