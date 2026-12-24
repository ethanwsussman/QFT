import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
import YangMills.Response.Bounds.MeanComparison
noncomputable section
namespace YangMills.Construction.BlockMeans
section
open BlockAverages ColdStepAtMirrorFrames FamilyNorms Estimates
def segmentAveragedMean (star : Bool) (a ρA ρ x : ℝ) (m : ℕ) (p : ℝ → ℝ) (φ h : LocalFamily) : TopLevelFamily :=
  fun F Y V => ∫ θ in (0 : ℝ)..1, conditionalExpansionMean star a ρA ρ x m p (φ + θ • h) h F Y V
abbrev SegmentMeanBounds (star : Bool) (a ρA σ x κ δ ε ε₃ CE : ℝ) (L t n₀ m : ℕ) (p : ℝ → ℝ)
    (φ h : LocalFamily) : Prop := MeanBounds σ x κ δ ε ε₃ CE L t n₀ (segmentAveragedMean star a ρA (σ / 64) x m p φ h)
def SegmentMeanBoundsAt (T : StepParameters) : Prop := ∀ (t : ℕ) (x : ℝ) (φ h : LocalFamily) (ε : ℝ),
    T.coupling ≤ x → 0 < ε → (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E
    (T.E / T.η₃) (φ + θ • h)) → IsRegularFamily T.L t T.n₀ T.σ T.decayRate ε (ε / T.η₃) h →
    SegmentMeanBounds false T.a T.chainParams.ρA T.σ x T.κ T.decayRate ε
    (ε / T.η₃) T.CE T.L t T.n₀ (frameRadius x) T.p φ h
def segmentMeanStatement : Prop := EventuallyInParameters SegmentMeanBoundsAt
end
section
open MeasureTheory BlockAverages ColdStepAtMirrorFrames
structure SingleTorusMeanBounds (star : Bool) (a ρA σ x κ δ ε ε₃ CE : ℝ) (L t n₀ m : ℕ) (p : ℝ → ℝ)
    (φ h : LocalFamily) : Prop where
  density : IsLocalDensity L t n₀ (5 / 4 * σ) (Estimates.conditionalExpansionMean star a ρA (σ / 64) x m p φ h)
  near_block : ∀ F, IsCubicTopTorus L t n₀ F → ∀ (Y : F.Cell) (V : F.GaugeField F.top) (k : ℕ)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), IsSmallCurvature (5 / 4 * σ) V → k ≤ 2 →
    AreUnitVectors X → |bondDeriv (Estimates.conditionalExpansionMean star a ρA (σ / 64) x m p φ h F Y) V c X -
        bondDeriv (cellCentredExpansion star a ρA m h Y 0) V c X| ≤
      CE * ε * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ / 2 ^ 6 * bondSpan Y c))
  decay : ColdStepAtMirrorFrames.DerivDecay L t n₀ (5 / 4 * σ) (Estimates.conditionalExpansionMean star a ρA (σ / 64) x m p φ h) fun k n =>
    2⁻¹ ^ 6 * (if k = 3 then ε₃ else ε) / torusDecayFactor L δ n +
      CE * ε * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ / 2 ^ 6 * n))
def SingleTorusMeanBoundsAt (P : StepParameters) : Prop := ∀ (t : ℕ) (x : ℝ) (φ h : LocalFamily)
    (ε : ℝ), P.coupling ≤ x → 0 < ε → IsRegularFamily P.L t P.n₀ P.σ P.decayRate P.E
    (P.E / P.η₃) φ → IsRegularFamily P.L t P.n₀ P.σ P.decayRate ε (ε / P.η₃) h →
    SingleTorusMeanBounds false P.a P.chainParams.ρA P.σ x P.κ P.decayRate ε
    (ε / P.η₃) P.CE P.L t P.n₀ (frameRadius x) P.p φ h
def singleTorusMeanStatement : Prop := EventuallyInParameters SingleTorusMeanBoundsAt
end
section
open BlockAverages ColdStepAtMirrorFrames
def TwoTorusMeanBoundsAt (P : StepParameters) : Prop := ∀ (t : ℕ) (x : ℝ) (φ h : LocalFamily) (ε : ℝ),
    P.coupling ≤ x → 0 < ε → IsRegularFamily P.L t P.n₀ P.σ P.decayRate P.E (P.E / P.η₃) φ →
    IsRegularFamily P.L t P.n₀ P.σ P.decayRate ε (ε / P.η₃) h → IsLocalOnTori P.L t P.n₀ (9 / 8 * P.σ) (centredFamily
    (Estimates.conditionalExpansionMean false P.a P.chainParams.ρA (P.σ / 64) x (frameRadius x) P.p φ h)) fun r =>
    2⁻¹ ^ 4 * ε / torusDecayFactor P.L P.decayRate r
def twoTorusMeanStatement : Prop := EventuallyInParameters TwoTorusMeanBoundsAt
end
open ColdStepAtMirrorFrames in
theorem conditionalMean (hone : BlockMeans.singleTorusMeanStatement) (htwo : BlockMeans.twoTorusMeanStatement)
    (hfl : SummableBounds.meanHessianAtUniformStatement) : BlockMeans.conditionalMeanStatement := by
  refine EventuallyInParameters.mono (EventuallyInParameters.and hone (EventuallyInParameters.and htwo hfl)) ?_
  rintro T ⟨h1, h2, h3⟩ t x φ h ε hx hε hφ hh
  have one := h1 t x φ h ε hx hε hφ hh; have two := h2 t x φ h ε hx hε hφ hh
  exact h3 t x h ε _ hx hε hh (fun _ _ _ _ _ _ _ _ bound => bound φ hφ) one.density one.decay two
end YangMills.Construction.BlockMeans
end
