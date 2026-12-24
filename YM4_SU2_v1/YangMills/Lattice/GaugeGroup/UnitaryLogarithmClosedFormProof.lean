import YangMills.Lattice.GaugeGroup.SpecialUnitaryMatrixCalculus
import YangMills.Lattice.Coordinates.BlockPartition
import YangMills.Lattice.Coordinates.CovariantAdjointsBySummationByParts
import YangMills.Lattice.Coordinates.LevelBondOrientationDichotomy
import YangMills.Lattice.Coordinates.SiteAndPlaquetteCounts
namespace YangMills.Construction.PeriodicLattice.ElementaryStepFacts
theorem sinc_mul_self_eq_sin (r : ℝ) : Real.sinc r * r = Real.sin r := by
  if h : r = 0 then simp [h] else ?neg
  · rw [Real.sinc_of_ne_zero h]; field_simp
end YangMills.Construction.PeriodicLattice.ElementaryStepFacts

namespace YangMills.Construction.Matrices.ComplexMatrix2
theorem sinc_pos_of_lt_pi {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ < Real.pi) : 0 < Real.sinc θ := by
  rcases eq_or_lt_of_le h₀ with h | h
  · simp [← h]
  · simpa only [Real.sinc_of_ne_zero h.ne'] using! div_pos (Real.sin_pos_of_pos_of_lt_pi h h₁) h
end YangMills.Construction.Matrices.ComplexMatrix2
