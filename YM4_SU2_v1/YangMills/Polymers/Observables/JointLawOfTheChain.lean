import YangMills.Polymers.Contours.FlowOfTheExpansion
import YangMills.Polymers.Observables.ScoresOfABond
import YangMills.Polymers.Observables.ExpansionWeightsAndMeans
noncomputable section
open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open TorusLumps TorusFields StepCosts BlockAverages LumpContours
instance (L n : ℕ) : MeasurableSpace (BaseChoice L n) := ⊤
instance (L n : ℕ) : DiscreteMeasurableSpace (BaseChoice L n) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
def ChainSample (p : StepParameters) : ℕ → ℕ → Type
  | 0, n => TorusField n
  | s + 1, n => ChainSample p s (n * p.side) × BaseChoice p.side n × TorusField n
instance chainSampleMeasurableSpace (p : StepParameters) : (s n : ℕ) → MeasurableSpace (ChainSample p s n)
  | 0, n => inferInstanceAs (MeasurableSpace (TorusField n))
  | s + 1, n =>
    letI := chainSampleMeasurableSpace p s (n * p.side)
    inferInstanceAs (MeasurableSpace (ChainSample p s (n * p.side) × BaseChoice p.side n × TorusField n))
def stepTransitionDensity (p : StepParameters) (x : ℝ) {n : ℕ} [NeZero n] (W : TorusField (n * p.side))
    (b : BaseChoice p.side n) (V : TorusField n) : ℝ :=
  open Classical in
  if b ∈ baseChoices p (readAtLevel (stepBlockFrame p.side n) 0 W) then
    (1 / ((baseChoices p (readAtLevel (stepBlockFrame p.side n) 0 W)).card : ℝ)) *
      ∏ c : (stepBlockFrame p.side n).Cell × Fin 4,
        bondKernel p x (readAtLevel (stepBlockFrame p.side n) 0 W) (readAtLevel (stepBlockFrame p.side n) 1 V) b c
  else 0
def chainFunctional (p : StepParameters) (β : ℝ) (x : ℕ → ℝ) : ℕ → TorusFunctional
  | 0 => wilsonWeight β
  | s + 1 => kernelImage p (x s) (chainFunctional p β x s)
end YangMills.Construction.WeightedResponses
end
