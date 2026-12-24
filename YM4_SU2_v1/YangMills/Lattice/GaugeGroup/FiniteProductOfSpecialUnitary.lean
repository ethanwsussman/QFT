import YangMills.Lattice.StandingParameters
open MeasureTheory
namespace YangMills.Construction.Matrices.ComplexMatrix2
theorem pi_haar (I : Type) [Countable I] : (haarPi I).IsHaarMeasure := by
  have : (haarPi I).IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    have h := Measure.infinitePi_map_pi (fun _ : I => haarProb)
      (f := fun i => (g i * ·)) (fun i => measurable_const_mul _)
    simp only [map_mul_left_eq_self] at h; exact h
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ (by simp) (by simp) (by simp)

theorem eq_haarPi_of_probability {I : Type} [Countable I] (μ : Measure (I → specialUnitary))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ = haarPi I := by
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ
      isCompact_univ (by simp) (by simp) (by simp)
  have := pi_haar I
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem haarPi_isMulRightInvariant (I : Type) [Countable I] : (haarPi I).IsMulRightInvariant := by
  have := pi_haar I
  exact ⟨fun g => eq_haarPi_of_probability ((haarPi I).map (· * g))⟩

end YangMills.Construction.Matrices.ComplexMatrix2
