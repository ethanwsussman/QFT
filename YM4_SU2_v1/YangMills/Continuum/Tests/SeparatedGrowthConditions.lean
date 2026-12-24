import YangMills.Continuum.Tests.ExtensionConstants
noncomputable section

namespace YangMills.Construction.SeparatedBound
def SupportedSeparated {n : ℕ} (R d : ℝ) (X : TestSpaces.SepTupleOfCard n) : Prop :=
  SmoothSepR4.SupportedInBalls R X.1 ∧ ENNReal.ofReal d ≤ SmoothSepR4.sepDist X.1
def sharpNormProd (M : ℝ) {n : ℕ} (X : TestSpaces.SepTupleOfCard n) : ℝ := ∏ i, TestFunctions.sharpNormR4 M (X.1 i)
end YangMills.Construction.SeparatedBound

namespace YangMills.Construction
def TestSpaces.onePointConst (k : ℕ) (C cBar : ℝ) : ℝ := C + cBar * (TestSpaces.weightIntegral k).toReal
namespace SeparatedPowerBound
open YangMills.Construction.TestSpaces hiding flatSchwartzSet weightedSeminorm
open YangMills.Construction.SeparatedBound
def powerBase (M : ℝ) (a : ℕ) (C : ℝ) : ℝ := 160 * M * ExtensionConstants.extBase * 2 ^ a * C
/-- Extend the full moments, treating the scalar one-point function separately. -/
def GrowthFromPowerSepBound : Prop := ∀ (M : ℝ) (a : ℕ) (C k cBar c : ℝ) (σ : SepTuple → ℝ),
    1 ≤ M → 0 ≤ C → 0 ≤ k → |c| ≤ cBar → IsSepFunctional σ → (∀ X : SepTupleOfCard 1, σ ⟨1, X⟩ = c * ∫ u, X.1 0 u) →
    (∀ (n : ℕ), 2 ≤ n → ∀ d : ℝ, 0 < d → ∀ X : SepTupleOfCard n, SupportedSeparated 1 d X →
      |σ ⟨n, X⟩| ≤ (C * max 1 (d ^ (-(a : ℤ)))) ^ n * (n.factorial : ℝ) ^ k * sharpNormProd M X) →
    GrowthBound (max 12 (6 + a)) 8 (onePointConst (max 12 (6 + a)) (powerBase M a C) cBar)
      k σ
end SeparatedPowerBound
end YangMills.Construction
