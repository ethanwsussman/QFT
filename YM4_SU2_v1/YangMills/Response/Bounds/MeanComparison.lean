import YangMills.Polymers.Frames.StepDensityAndItsFrame
import YangMills.Response.Bounds.MeanInTheLaw

namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames
namespace BlockMeans
structure MeanBounds (σ x κ δ ε ε₃ CE : ℝ) (L t n₀ : ℕ) (G : TopLevelFamily) : Prop where
  density : IsLocalDensity L t n₀ (5 / 4 * σ) G
  decay : DerivDecay L t n₀ (5 / 4 * σ) G fun k n =>
    2⁻¹ ^ 6 * (if k = 3 then ε₃ else ε) / torusDecayFactor L δ n +
      CE * ε * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ / 2 ^ 6 * n))
  locality : IsLocalOnTori L t n₀ (9 / 8 * σ) (centredFamily G)
    fun r => 2⁻¹ ^ 4 * ε / torusDecayFactor L δ r
  flat_form : HasBoundedFlatLimitForm L t G (CE * ε * x ^ (-(1 / 2 : ℝ)))
end BlockMeans
namespace SummableBounds
/-- A point evaluation or an average of conditional means preserves every
uniform bound on the finite-torus second derivative. -/
def PreservesHessianBounds (T : StepParameters) (t : ℕ) (x : ℝ) (h : LocalFamily) (G : TopLevelFamily) : Prop :=
  ∀ n, T.n₀ ≤ n → ∀ b b' X, ‖X‖ = 1 → ∀ u C : ℝ, (∀ φ, IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E (T.E / T.η₃) φ →
      |secondDerivAtUniform
        (Estimates.conditionalExpansionMean false T.a T.chainParams.ρA (T.σ / 64) x (frameRadius x) T.p φ h)
        T.L t n b b' X X - u| ≤ C) →
    |secondDerivAtUniform G T.L t n b b' X X - u| ≤ C
def MeanHessianAtUniform (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (h : LocalFamily) (ε : ℝ) (G : TopLevelFamily), T.coupling ≤ x → 0 < ε →
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate ε (ε / T.η₃) h → PreservesHessianBounds T t x h G →
    IsLocalDensity T.L t T.n₀ (5 / 4 * T.σ) G →
    DerivDecay T.L t T.n₀ (5 / 4 * T.σ) G (fun k n =>
      2⁻¹ ^ 6 * (if k = 3 then ε / T.η₃ else ε) / torusDecayFactor T.L T.decayRate n +
        T.CE * ε * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(T.κ / 2 ^ 6 * n))) →
    IsLocalOnTori T.L t T.n₀ (9 / 8 * T.σ) (centredFamily G)
      (fun r => 2⁻¹ ^ 4 * ε / torusDecayFactor T.L T.decayRate r) →
    BlockMeans.MeanBounds T.σ x T.κ T.decayRate ε (ε / T.η₃) T.CE T.L t T.n₀ G
def meanHessianAtUniformStatement : Prop := EventuallyInParameters MeanHessianAtUniform
end SummableBounds

open BlockAverages ColdStepAtMirrorFrames FamilyNorms Estimates MeasureTheory
namespace BlockMeans
abbrev ConditionalMeanBounds (star : Bool) (a ρA σ x κ δ ε ε₃ CE : ℝ) (L t n₀ m : ℕ) (p : ℝ → ℝ) (φ h : LocalFamily) :
    Prop := MeanBounds σ x κ δ ε ε₃ CE L t n₀ (conditionalExpansionMean star a ρA (σ / 64) x m p φ h)
def ConditionalMeanBoundsAt (a ρA κ δ η₃ σ E CE y₁ : ℝ) (L n₀ : ℕ) (p : ℝ → ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (φ h : LocalFamily) (ε : ℝ), y₁ ≤ x → 0 < ε →
    IsRegularFamily L t n₀ σ δ E (E / η₃) φ → IsRegularFamily L t n₀ σ δ ε (ε / η₃) h →
    ConditionalMeanBounds false a ρA σ x κ δ ε (ε / η₃) CE L t n₀ (frameRadius x) p φ h
def conditionalMeanStatement : Prop := EventuallyInParameters fun T =>
    ConditionalMeanBoundsAt T.a T.chainParams.ρA T.κ T.decayRate T.η₃ T.σ T.E T.CE T.coupling T.L T.n₀ T.p
end BlockMeans
end YangMills.Construction
