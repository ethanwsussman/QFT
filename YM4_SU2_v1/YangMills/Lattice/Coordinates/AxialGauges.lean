import YangMills.Lattice.Coordinates.BlockCoordinatesAndPaths
import YangMills.Lattice.GaugeGroup.SpecialUnitaryMatrixCalculus
import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
open MeasureTheory Set YangMills.Construction.TorusMetric
namespace YangMills.Construction.PeriodicLattice
abbrev SignedFrame : Type := Equiv.Perm (Fin 4) × (Fin 4 → ℤˣ)
namespace SignedFrame
noncomputable def actOnVector (r : SignedFrame) (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun μ => ((r.2 μ : ℤ) : ℝ) * v (r.1 μ)
end SignedFrame
end YangMills.Construction.PeriodicLattice
