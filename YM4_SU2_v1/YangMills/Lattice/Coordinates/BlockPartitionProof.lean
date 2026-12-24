import YangMills.Lattice.Coordinates.BlockPartition
import YangMills.Lattice.Coordinates.SiteAndBlockCoordinates
namespace YangMills.Construction.PeriodicLattice.BlockPartition
variable {L m n : ℕ}
theorem properties_hold : BlockPartition.Properties := by
  rintro L m ⟨hodd, h13⟩ _ j n n' hj; have hL0 : 0 < L := by omega
  exact ⟨refinedBlockCoordinates_of_pos hodd hL0 hj n, existsUnique_refinedBlock_center hodd hL0 hj n,
    refinedBlock_sum_decomposition hodd hL0 hj n n'⟩
end YangMills.Construction.PeriodicLattice.BlockPartition
