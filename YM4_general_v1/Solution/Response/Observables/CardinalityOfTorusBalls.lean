import Solution.Polymers.Contours.GroundsAndGas  import Solution.Response.Observables.MaxwellFormOfTheChain  import Solution.Polymers.Observables.ChainStatesAndDensities  set_option autoImplicit false
namespace YangMills.Construction.ResponseInTheExpansion  section  section  open Classical  variable {ℓ : TorusLumps.StepParameters}
noncomputable def supBall {n : ℕ} [NeZero n] (o : TorusFields.TorusSite n) (r : ℝ) : Finset (TorusFields.TorusSite n) := Finset.univ.filter fun z => (TorusFields.supDist z o : ℝ) ≤ r
end  open MeasureTheory ColdStepAtMirrorFrames TorusLumps WeightedResponses  namespace SampleRestriction  open TorusFields
instance (ℓ : TorusLumps.StepParameters) (n : ℕ) [NeZero n] : IsFiniteMeasure (stepReferenceMeasure ℓ n) := by unfold stepReferenceMeasure; infer_instance
end SampleRestriction  end  section  open TorusFields  variable {n : ℕ} [NeZero n]
theorem card_sites_le_of_supDist_le (o : TorusSite n) (m : ℕ) {S : Finset (TorusSite n)} (hS : ∀ z ∈ S, supDist z o ≤ m) : S.card ≤ (2 * m + 1) ^ 4 := by exact (Finset.card_le_card (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS z hz⟩)).trans (TorusFields.card_supDist_ball_le o m)
