import YangMills.Lattice.Coordinates.GaugeConfigurations
open Set
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction
open Matrices
namespace PeriodicLattice.TransposeFormulas
variable {L m : ℕ} {j : ℤ}
theorem opposite_opposite (b : Bond L m j) : b.opposite.opposite = b := rfl
theorem det_eq_one_of_compact {V : ComplexMatrix2} (h : V ∈ compactGaugeGroup) : V.det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.1 h).2
end PeriodicLattice.TransposeFormulas
end YangMills.Construction
