import YangMills.Lattice.Coordinates.GaugeFieldSpacesAndRealAnalyticMaps
namespace YangMills.Construction.Matrices.ConfigurationLogCharts
open YangMills.Construction.Matrices.ComplexMatrix2

theorem inv_mem_specialUnitary {V : ComplexMatrix2} (hV : V ∈ (specialUnitary : Set ComplexMatrix2)) :
    V⁻¹ ∈ (specialUnitary : Set ComplexMatrix2) := by
  have hV' := Matrix.mem_specialUnitaryGroup_iff.mp hV
  have hinv : V⁻¹ = star V := Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp hV'.1)
  refine hinv.symm ▸ Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · simpa only [Matrix.mem_unitaryGroup_iff, star_star] using! Matrix.mem_unitaryGroup_iff'.mp hV'.1
  · rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hV'.2, star_one]
end YangMills.Construction.Matrices.ConfigurationLogCharts
