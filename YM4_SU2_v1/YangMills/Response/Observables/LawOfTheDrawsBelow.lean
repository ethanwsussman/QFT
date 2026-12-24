import YangMills.Polymers.Contours.MarksAndHulls
import YangMills.Response.Observables.MaxwellFormOfTheChain
import YangMills.Polymers.Observables.ChainStatesAndDensities
import YangMills.Foundations.Analysis.ConditionalLawAfterADraw
namespace YangMills.Construction.ResponseInTheExpansion
noncomputable section
open Classical
variable {ℓ : TorusLumps.StepParameters}
def sampleBelow (ℓ : TorusLumps.StepParameters) (s : ℕ) : (d n : ℕ) → WeightedResponses.MarkedSample ℓ (s + d) n →
      WeightedResponses.MarkedSample ℓ s (WeightedResponses.fineSide ℓ.side d n)
  | 0, _, u => u
  | d + 1, n, u => sampleBelow ℓ s d (n * ℓ.side) u.1
def supBall {n : ℕ} [NeZero n] (o : TorusFields.TorusSite n) (r : ℝ) : Finset (TorusFields.TorusSite n) :=
  Finset.univ.filter fun z => (TorusFields.supDist z o : ℝ) ≤ r
def responseOfLieForm (a ρA : ℝ) (L u : ℕ) [NeZero L] {n : ℕ} [NeZero n] (B : TorusFields.TorusBond n →
    BlockAverages.imaginaryQuaternions) : TorusFields.TorusBond (n * L) → BlockAverages.imaginaryQuaternions :=
  fun b => ∑ c : TorusFields.TorusBond n, WeightedResponses.responseKernel a ρA L u b c • B c
def lieFormCurl {m : ℕ} (B : TorusFields.TorusBond m → BlockAverages.imaginaryQuaternions)
    (p : TorusFields.TorusPlaquette m) : BlockAverages.imaginaryQuaternions := B (p.1, p.2.1) +
    B (p.1 + TorusFields.unitStep m p.2.1, p.2.2) - B (p.1 + TorusFields.unitStep m p.2.2, p.2.1) - B (p.1, p.2.2)
def axialGaugeAt (ℓ : TorusLumps.StepParameters) {n : ℕ} (V : TorusFields.TorusField n)
    (o z : TorusFields.TorusSite n) : BlockAverages.UnitQuaternion := ColdStepAtMirrorFrames.axialGaugeHolonomy
    (F := TorusLumps.stepBlockFrame ℓ.side n) (TorusFields.readAtLevel (TorusLumps.stepBlockFrame ℓ.side n) 1 V)
    (StepCosts.torusSiteInFrame (TorusLumps.stepBlockFrame ℓ.side n) 1 o)
    (StepCosts.torusSiteInFrame (TorusLumps.stepBlockFrame ℓ.side n) 1 z)
def gaugeTransform {n : ℕ} (g : TorusFields.TorusSite n → BlockAverages.UnitQuaternion)
    (V : TorusFields.TorusField n) (b : TorusFields.TorusBond n) : BlockAverages.UnitQuaternion :=
  g b.1 * V b.1 b.2 * (g (b.1 + TorusFields.unitStep n b.2))⁻¹
end

open MeasureTheory ColdStepAtMirrorFrames TorusLumps WeightedResponses
def sampleBelowLawStatement : Prop := ∀ (ℓ : TorusLumps.StepParameters), ℓ.Admissible → 11 *
    2 ^ 12 * ℓ.baseDepth < ℓ.side → ∀ T : StageTower ℓ, IsCutoff (ℓ.threshold / 64) T.base.barrierFn →
    T.MarksMeasurable → ∀ (β : ℝ), ∀ (s d n : ℕ) [NeZero n], Measurable (sampleBelow ℓ s d n) ∧
    Measure.map (sampleBelow ℓ s d n) (markedSampleLaw T β (s + d) n) = markedSampleLaw T β s (fineSide ℓ.side d n)
namespace SampleRestriction
open TorusFields StepCosts
instance (ℓ : TorusLumps.StepParameters) (n : ℕ) [NeZero n] : IsFiniteMeasure (stepReferenceMeasure ℓ n) := by
  unfold stepReferenceMeasure; infer_instance
theorem measurePreserving_sampleBelow_of_stepMassOne {ℓ : TorusLumps.StepParameters} (T : StageTower ℓ) (β : ℝ)
    (hMeas : ∀ (s n : ℕ) [NeZero n], Measurable fun p : MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n =>
      stepOutcomeDensity (T.stage s).toStepSetup (topField ℓ s (n * ℓ.side) p.1) p.2)
    (hMass : ∀ (s n : ℕ) [NeZero n] (u : MarkedSample ℓ s (n * ℓ.side)),
      ∫⁻ d, ENNReal.ofReal (stepOutcomeDensity (T.stage s).toStepSetup (topField ℓ s (n * ℓ.side) u) d)
        ∂(stepReferenceMeasure ℓ n) = 1)
    (s : ℕ) : ∀ (d n : ℕ) [NeZero n], MeasurePreserving (sampleBelow ℓ s d n) (markedSampleLaw T β (s + d) n)
      (markedSampleLaw T β s (fineSide ℓ.side d n)) := fun d => by
  induction d with
  | zero => intro n _; exact MeasurePreserving.id _
  | succ d ih =>
    intro n _
    exact (ih (n * ℓ.side)).comp (ConditionalLawAfterADraw.measurePreserving_fst (hMeas (s + d) n) (hMass (s + d) n))
end SampleRestriction
end YangMills.Construction.ResponseInTheExpansion
