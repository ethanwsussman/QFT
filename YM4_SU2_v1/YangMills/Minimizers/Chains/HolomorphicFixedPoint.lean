import Mathlib
namespace YangMills.Construction.Analytic
def HolomorphicFixedPointProperty : Prop :=
  ∀ (m k : ℕ) (N : Seminorm ℝ (Fin m → ℂ)) (Φ : (Fin m → ℂ) × (Fin k → ℂ) → (Fin m → ℂ))
    (U : Set (Fin k → ℂ)) (R : ℝ), 0 < R → IsOpen U → (∀ t, N t = 0 → t = 0) →
    (∀ z ∈ U, ∀ t, N t ≤ R → AnalyticAt ℂ Φ (t, z)) → (∀ z ∈ U, N (Φ (0, z)) ≤ R / 4) →
    (∀ z ∈ U, ∀ t t', N t ≤ R → N t' ≤ R → N (Φ (t, z) - Φ (t', z)) ≤ (1 / 2) * N (t - t')) →
    ∃ p : (Fin k → ℂ) → (Fin m → ℂ), ∀ z ∈ U, AnalyticAt ℂ p z ∧ Φ (p z, z) = p z ∧ N (p z) ≤ R ∧
        ∀ C : Set (Fin m → ℂ), IsClosed C → 0 ∈ C → (∀ t ∈ C, N t ≤ R → Φ (t, z) ∈ C) → p z ∈ C
end YangMills.Construction.Analytic
