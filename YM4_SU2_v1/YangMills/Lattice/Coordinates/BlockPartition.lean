import YangMills.Lattice.StandingParameters
import YangMills.Lattice.Coordinates.BlockCoordinatesAndPaths
open Set
namespace YangMills.Construction.PeriodicLattice
def RefinedBlockOfSumOrder (L m : ℕ) (j : ℤ) (n n' : ℕ) (y : Site L m j) : Prop :=
  refinedBlock (n + n') y = ⋃ x : Site L m (j + n), ⋃ _ : (x : FourTorus L m) ∈ refinedBlock n y, refinedBlock n' x
def BlockPartition.Properties : Prop := ∀ L m : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < m →
    ∀ (j : ℤ) (n n' : ℕ), -(m : ℤ) ≤ j → RefinedBlockCoordinates L m j n ∧ (∀ x ∈ sublattice L m (j + n),
    ∃! y : Site L m j, x ∈ refinedBlock n y) ∧ ∀ y : Site L m j, RefinedBlockOfSumOrder L m j n n' y
end YangMills.Construction.PeriodicLattice
