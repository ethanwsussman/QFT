import YangMills.Response.Observables.ColdPartAtTheParameters
noncomputable section
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Interpolation
namespace YangMills.Construction.WeightedResponses
variable {F : BlockFrame}
/-- Through order two the full derivative is regular. At order three only the
site sum needs the separate integration-by-parts estimate. -/
def regularExponentDeriv (Q : ColdHalfLaw) (V : F.GaugeField F.top) {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (η : StepVariable (finiteCells F)) : ℝ :=
  if k ≤ 2 then bondDeriv (fun W => Q.exponent W η) V c X else
    ∑ Y ∈ finiteCells F, bondDeriv (fun W => cellExponent false Q.a Q.chartRadius Q.coupling Q.mirrorRadius Y W η) V c X
def IsLocalExponentAt (P : StepParameters) (Cq : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (i₀ : Fin k), IsAdmissibleAt P t x f F V →
    IsRegularFamily P.L t P.n₀ P.σ P.decayRate P.E P.energyRatio f → k ≤ 3 → AreUnitVectors X →
    ContDiffOn ℝ 1 (regularExponentDeriv (coldHalfLawAt P x f) V c X)
        {η : StepVariable (finiteCells F) | ∀ b, ‖η b‖ < P.ballRadius} ∧
      (coldHalfLawAt P x f).HasSize Cq V (A * Real.exp (-(2 ^ 3 * P.κ * bondListDiameter c))) (c i₀).1
        (regularExponentDeriv (coldHalfLawAt P x f) V c X)
def sizeParameters (P : StepParameters) : StepParameters :=
  { P with Cs := 0, E := 0, n₀ := 0, CE := 0, coupling := 0 }
def parametersBeforeSide (P : StepParameters) : StepParameters := { P with n₀ := 0, CE := 0, coupling := 0 }
def exponentLocalityStatement : Prop :=
  ∃ (Cq : StepParameters → ℕ → ℝ) (A : StepParameters → ℝ), (∀ P q, 0 < Cq P q) ∧ (∀ P, 0 ≤ A P) ∧
    EventuallyInParameters fun P => IsLocalExponentAt P (Cq (sizeParameters P)) (A (parametersBeforeSide P))
end YangMills.Construction.WeightedResponses
end
