import YangMills.Expansion.Correlations.PointOfTheLaw
namespace YangMills.Construction.MomentLaw
def momentPointsExistStatement : Prop :=
  HullTrees.EventuallyInParameters fun Tb Kr y =>
    ∀ g : ℝ, 0 < g → y ≤ (g ^ 2)⁻¹ → ∀ (k : ℕ) [NeZero k], 2 ≤ k → k ≤ 8 → ∀ R d : ℝ, 0 < d →
      ∀ (P : LevelTestFunctions.LevelData k) (β : ℝ), P.SupAdmissible (Tb.stepParameters y).side R d →
        (Tb.stepParameters y).side * (Tb.stepParameters y).n₀ ≤ P.period (Tb.stepParameters y).side →
        WeightedResponses.IsBoundedFlow (Tb.stepParameters y)
          (WeightedResponses.couplingWindowTop (Tb.stepParameters y) g) β P.windowLevel →
        ∃ S : MomentPoint ⟨Tb, Kr, y, g, k, R, d⟩, S.data = P ∧ S.β = β

open ProbabilityTheory
def ForAllHullParameters (Q : MomentParameters → Prop) : Prop :=
  HullTrees.EventuallyInParameters fun Tb Kr y =>
    ∀ g : ℝ, 0 < g → y ≤ (g ^ 2)⁻¹ → ∀ (k : ℕ) [NeZero k], 2 ≤ k → k ≤ 8 → ∀ R d : ℝ, 0 < d → Q ⟨Tb, Kr, y, g, k, R, d⟩
def ForAllHullPoints (Q : ∀ Λ : MomentParameters, (ℕ → ℝ) → ℝ → ℝ → MomentPoint Λ → Prop) : Prop :=
  ForAllHullParameters fun Λ => ∃ (C : ℕ → ℝ) (c X₀ : ℝ), 0 < c ∧ Λ.floor ≤ X₀ ∧ ∀ S : MomentPoint Λ, Q Λ C c X₀ S
end YangMills.Construction.MomentLaw
