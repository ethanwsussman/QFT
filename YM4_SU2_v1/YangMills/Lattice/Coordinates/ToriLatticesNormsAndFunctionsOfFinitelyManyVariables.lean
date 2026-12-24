import YangMills.Foundations.TorusMetric
import YangMills.Lattice.Coordinates.GaugeConfigurations
open Filter Set
open scoped ENNReal Topology
noncomputable section
namespace YangMills.Construction
namespace PeriodicLattice
open TorusMetric
variable {L m : ℕ} {j : ℤ}
def CompactGaugeField (L m : ℕ) (j : ℤ) : Type := ↥(compactGaugeFields L m j)
namespace CompactGaugeField
def linkValue (U : CompactGaugeField L m j) (b : Bond L m j) : Matrices.ComplexMatrix2.specialUnitary :=
  ⟨U.1 b, U.2.1 b (mem_univ b)⟩
instance instTopologicalSpace : TopologicalSpace (CompactGaugeField L m j) :=
  ⨅ b : Bond L m j, TopologicalSpace.induced (fun U => linkValue U b) inferInstance
instance instMeasurableSpace : MeasurableSpace (CompactGaugeField L m j) := borel _
instance instBorelSpace : BorelSpace (CompactGaugeField L m j) := ⟨rfl⟩
end CompactGaugeField
end PeriodicLattice
end YangMills.Construction
