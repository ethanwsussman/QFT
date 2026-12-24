import YangMills.Lattice.Coordinates.GaugeFieldSpacesAndRealAnalyticMaps
import YangMills.Lattice.GaugeGroup.Conventions
open Set YangMills.Construction.Matrices.GroupLieProduct
open scoped ContDiff Matrix.Norms.L2Operator Topology
namespace YangMills.Construction.Matrices.PowerExpCharts
noncomputable def pauliFamily : Fin 3 → ComplexMatrix2 := ![OneLoop.pauliX, OneLoop.pauliY, OneLoop.pauliZ]
theorem pauliFamily_mem_hermitianTraceless (k : Fin 3) : pauliFamily k ∈ ComplexMatrix2.hermitianTraceless := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [pauliFamily, OneLoop.pauliX, OneLoop.pauliY, OneLoop.pauliZ, Matrix.conjTranspose_apply]
  · fin_cases k <;>
      simp [pauliFamily, OneLoop.pauliX, OneLoop.pauliY, OneLoop.pauliZ, ComplexMatrix2.fullTrace, Matrix.trace_fin_two]
end YangMills.Construction.Matrices.PowerExpCharts
