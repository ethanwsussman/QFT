import YangMills.Polymers.Bounds.ReferenceAtParameters
namespace YangMills.Construction.TorusLumps
open TorusFields BlockAverages
def FlatDecay (p : StepParameters) (h : LocalDensity) (e : ℕ → ℝ) : Prop :=
  ∀ n [NeZero n], p.n₀ ≤ n → ∀ (c : Fin 2 → TorusBond n) (X : Fin 2 → imaginaryQuaternions),
    AreUnitVectors X → |mixedDeriv (h n 0) (trivialField n) c X| ≤ e (supportDiam 0 c)
def stepDensityLowOrderStatement : Prop := ColdStepAtMirrorFrames.EventuallyOrdered fun T =>
    ∀ ℓ : TorusLumps.StepParameters, T.Compatible ℓ → ℓ.Admissible → ∀ t, IsAdmissibleDensity ℓ
    (T.stepDensity t) ∧ FlatDecay ℓ (T.stepDensity t) (fun m => T.Cs * Real.exp (-(T.κ / 2 ^ 6 * m))) ∧
    LocalComparison ℓ (T.stepDensity t) fun m => T.Cs * Real.exp (-(T.κ / 2 ^ 9 * m))
end YangMills.Construction.TorusLumps
