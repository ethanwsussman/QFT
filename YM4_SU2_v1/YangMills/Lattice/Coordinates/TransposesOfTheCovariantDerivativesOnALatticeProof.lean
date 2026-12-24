import YangMills.Lattice.GaugeGroup.SpecialUnitaryMatrixCalculus
import YangMills.Lattice.Coordinates.CovariantAdjointsBySummationByParts
import YangMills.Lattice.StandingParameters
import YangMills.Lattice.Coordinates.BlockCoordinatesAndPaths
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.PeriodicLattice.CovariantAdjoints
open Matrices
theorem isUnit_det_of_det_eq_one {T : ComplexMatrix2} (h : T.det = 1) : IsUnit T.det := h.symm ▸ isUnit_one
end YangMills.Construction.PeriodicLattice.CovariantAdjoints
