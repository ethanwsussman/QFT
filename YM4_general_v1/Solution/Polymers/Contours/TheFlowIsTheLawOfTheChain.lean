import Solution.Polymers.Observables.ExpansionOfTheResponse  set_option autoImplicit false
noncomputable section  open MeasureTheory  namespace YangMills.Construction.WeightedResponses  open TorusLumps TorusFields StepCosts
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
end YangMills.Construction.WeightedResponses  end  section  open MeasureTheory  namespace YangMills.Construction.ClusterExpansionOfAStep  open TorusLumps
noncomputable def flowCoupling (ℓ : StepParameters) (β : ℝ) (j : ℕ) : ℝ := (couplingFlow ℓ β j).1
noncomputable def flowFunctional (ℓ : StepParameters) (β : ℝ) (j : ℕ) : TorusFunctional := (couplingFlow ℓ β j).2
