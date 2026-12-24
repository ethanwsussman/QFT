import YangMills.Polymers.Observables.ExpansionOfTheResponse
namespace YangMills.Construction.WeightedResponses
open TorusLumps

theorem PriceBoundsScore.zero_of_hull {ℓ t x D f Λ Dq Φ φ} (h : HullExpansion ℓ t x D f Λ Dq Φ φ) :
    PriceBoundsScore ℓ x Λ Φ φ (fun _ => 0) where
  nonneg := fun _ => le_rfl
  borel := measurable_const
  gauge := fun _ _ _ _ _ _ => rfl
  price := fun m _ hm W Y ω P hY hP hrest => by
    simpa only [Finset.sum_const_zero, Real.exp_zero, mul_one] using h.price m hm W Y ω P hY hP hrest

end YangMills.Construction.WeightedResponses

open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields TorusLumps StepCosts BlockAverages WeightedResponses
def ScoredMassStatement : Prop :=
  ∀ (ℓ : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) (f : LocalDensity) (Λ : LabelSpace)
    (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) (s : Λ.Ω → ℝ),
    ℓ.Admissible → 1 ≤ ℓ.E → 0 < x → 4 * ℓ.n₀ + 2 ^ 16 ≤ clusterRange x → ColdExpansion ℓ t x D f →
    HullExpansion ℓ t x D f Λ Dq Φ φ → PriceBoundsScore ℓ x Λ Φ φ s →
    ∀ (n : ℕ) [NeZero n], IsBlockTorusSide ℓ n → ∀ W : TorusField n,
      (open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState ℓ (clusterRange x) W),
        ∫⁻ ω, ENNReal.ofReal (Dq n W Y ω * Real.exp (∑ y : Y, s (ω y)))
          ∂(Measure.pi fun _ : Y => Λ.μ)) ≤
      ENNReal.ofReal (D n (trivialField n) * 2 ^ Fintype.card (TorusSite n) *
        Real.exp (2 * ℓ.E * Fintype.card (TorusSite n)))
end YangMills.Construction.ResponseInTheExpansion
