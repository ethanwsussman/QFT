import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Towers.WilsonActionOnTowers
namespace YangMills.Construction
open Set
namespace Tower
section PeriodicSide
open PeriodicLattice (FourTorus unitBlock refinedBlock levelDepth sublattice sitesIn)
structure RefinedBlocksPartition (L m k n j : ℕ) : Prop where
  ncard_eq : ∀ y : Vertex L m k j, (refinedBlock n y).ncard = L ^ (4 * n)
  subset_sublattice : ∀ y : Vertex L m k j,
    refinedBlock n y ⊆ (sublattice L m (levelDepth k (j - n)) : Set (FourTorus L m))
  existsUnique_mem : ∀ x : Vertex L m k (j - n), ∃! y : Vertex L m k j, (x : FourTorus L m) ∈ refinedBlock n y
def BlockStructure : Prop := ∀ L m k j : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < m → j < k →
    RefinedBlocksPartition L m k 1 (j + 1)
end PeriodicSide
end Tower
end YangMills.Construction
