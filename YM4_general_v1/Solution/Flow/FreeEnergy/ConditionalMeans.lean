import Solution.Expansion.FreeEnergy.FittedResponsesAreMeansProof  set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology  namespace YangMills.Construction.FreeEnergies  open StepCosts
theorem abs_clip_le (k a : ℝ) (hk : 0 ≤ k) : |max (-k) (min k a)| ≤ k := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
theorem clip_eq_self {k a : ℝ} (h : |a| ≤ k) : max (-k) (min k a) = a := by have hab := abs_le.1 h; rw [min_eq_right hab.2, max_eq_right hab.1]
end YangMills.Construction.FreeEnergies  namespace YangMills.Construction.FreeEnergiesOfTheFlow  open StepCosts
private noncomputable instance (L n : ℕ) : DiscreteMeasurableSpace (BaseChoice L n) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
