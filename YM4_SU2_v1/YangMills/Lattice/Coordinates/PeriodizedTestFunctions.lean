import YangMills.Lattice.Coordinates.ObservablesAndTestNorms

open Set Filter
open scoped ENNReal Topology
namespace YangMills.Construction.TestFunctions.Periodized
open TorusMetric

theorem norm_le_euclidean (v : Fin 4 → ℝ) : ‖v‖ ≤ euclidNormVec v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun μ => ?_; rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun ν => v ν ^ 2) (fun ν _ => sq_nonneg _) (Finset.mem_univ μ))


end YangMills.Construction.TestFunctions.Periodized
