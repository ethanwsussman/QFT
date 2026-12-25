import Mathlib.Analysis.Complex.Basic  set_option autoImplicit false
namespace YangMills.Construction.TwoPoints
structure PositiveDefinite (f : ℝ → ℂ) : Prop where
  gram_nonneg : ∀ {ι : Type} [Fintype ι], ∀ x : ι → ℝ, ∀ c : ι → ℂ, 0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * f (x j - x i)).re
