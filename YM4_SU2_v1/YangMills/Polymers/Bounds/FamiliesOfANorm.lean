import YangMills.Polymers.Contours.EffectiveDensityOfAStep
import YangMills.Polymers.Frames.ExpansionOfAFamilyOnTori
namespace YangMills.Construction.FamilyNorms
open BlockAverages ColdStepAtMirrorFrames
structure IsNormBoundedFamily (P : TorusLumps.StepParameters) (ε ε₃ : ℝ) (h : TorusLumps.LocalDensity) : Prop where
  admissible : TorusLumps.IsAdmissibleDensity P h
  decay : TorusLumps.DerivDecay P h fun k m => (if k = 3 then ε₃ else ε) / P.weight m
  comparison : TorusLumps.LocalComparison P (TorusLumps.centeredFamily h) fun m => ε / P.weight m
theorem IsNormBoundedFamily.ofColdExpansion {P : TorusLumps.StepParameters} {t : ℕ} {x : ℝ}
    {D : TorusLumps.TorusFunctional} {f : TorusLumps.LocalDensity} (h : TorusLumps.ColdExpansion P t x D f) :
    IsNormBoundedFamily P P.E P.E₃ f := ⟨⟨h.smooth, h.gauge, h.translation⟩, h.decay, h.local_density⟩
structure IsNormBoundedLocalFamily (L t n₀ : ℕ) (σ δ ε ε₃ : ℝ) (f : LocalFamily) : Prop where
  smooth : LocalFamilySmooth L t n₀ σ f
  gauge_invariant : ∀ F, IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth)
    (g : F.Site F.depth → UnitQuaternion), IsSmallCurvature σ W → f F y (gaugeTransform g W) = f F y W
  translation_invariant : ∀ F, IsCubicTorusAbove L t n₀ F → ∀ (y v : F.Site F.depth) (W : F.GaugeField F.depth),
    IsSmallCurvature σ W → f F (y + v) (translateField v W) = f F y W
  decay : LocalFamilyDecay L t n₀ σ δ ε ε₃ f
  locality : LocalFamilyComparison L t n₀ σ δ ε f
theorem IsNormBoundedLocalFamily.of_regular {L t n₀ : ℕ} {σ δ E E₃ : ℝ} {f : LocalFamily}
    (h : IsRegularFamily L t n₀ σ δ E E₃ f) : IsNormBoundedLocalFamily L t n₀ σ δ E E₃ f :=
  ⟨h.smooth, h.gauge_invariant, h.translation_invariant, h.decay, h.locality⟩
end YangMills.Construction.FamilyNorms
