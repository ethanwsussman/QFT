import YangMills.Polymers.Bounds.FamiliesOfANorm
import YangMills.Polymers.Frames.FamiliesOnFramesAndTori
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.TorusLumps
def ColdExpansionRegular : Prop := ∀ (ℓ : TorusLumps.StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional)
    (f : LocalDensity), ℓ.Admissible → ℓ.n₁ = (ℓ.side : ℝ) ^ (1 / 640 : ℝ) → ColdExpansion ℓ t x D f →
    IsRegularFamily ℓ.side t ℓ.n₀ ℓ.threshold ℓ.weightRate ℓ.E ℓ.E₃ (localFamilyOfDensity f)

theorem symmetricLinearPotential_isLinearPotential {A : Fin 4 → Fin 4 → imaginaryQuaternions}
    (hA : IsAntisymmetricCurvature A) : IsLinearPotential A (TorusLumps.linearPotential A) := by
  refine ⟨fun μ ν => (1 / 2 : ℝ) • A ν μ, 0, @fun x μ => ?_, @fun μ ν => ?_⟩
  · simp only [Pi.zero_apply, add_zero, TorusLumps.linearPotential]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun ν _ => smul_comm _ _ _
  · show (1 / 2 : ℝ) • A μ ν - (1 / 2 : ℝ) • A ν μ = A μ ν; rw [hA ν μ]; module

open scoped Topology
open TorusFields
def VanishingCurvature (f : LocalDensity) : Prop := ∀ A A' : Fin 4 → Fin 4 → imaginaryQuaternions,
    IsAntisymmetricCurvature A → IsAntisymmetricCurvature A' → ∑' cc : ((Fin 4 → ℤ) × Fin 4) ×
    ((Fin 4 → ℤ) × Fin 4), secondDerivLimit f cc.1 cc.2 (linearPotential A cc.1) (linearPotential A' cc.2) = 0

def LimitFormVanishesOnLinearPotentials : Prop := ∀ (P : StepParameters) (ε ε₃ : ℝ) (f : LocalDensity), P.Admissible →
    FamilyNorms.IsNormBoundedFamily P ε ε₃ f → VanishingCurvature f → ∃ q : BondBilinearForm,
      (∀ b b' X X', Filter.Tendsto
        (fun n => mixedDeriv (f n 0) (trivialField n) ![bondFrom 0 b, bondFrom 0 b'] ![X, X']) Filter.atTop
        (𝓝 (q b b' X X'))) ∧
      ∀ Fm Fm' A A', IsAntisymmetricCurvature Fm → IsAntisymmetricCurvature Fm' → IsLinearPotential Fm A →
        IsLinearPotential Fm' A' → HasSum (fun p : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
          q p.1 p.2 (A p.1) (A' p.2)) 0
end YangMills.Construction.ColdStepAtMirrorFrames
