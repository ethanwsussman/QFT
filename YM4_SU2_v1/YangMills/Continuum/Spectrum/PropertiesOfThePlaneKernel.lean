import Mathlib.Analysis.Complex.Basic
namespace YangMills.Construction.TwoPoints
structure PositiveDefinite (f : ℝ → ℂ) : Prop where
  gram_nonneg : ∀ {ι : Type} [Fintype ι], ∀ x : ι → ℝ, ∀ c : ι → ℂ,
    0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * f (x j - x i)).re
end YangMills.Construction.TwoPoints
