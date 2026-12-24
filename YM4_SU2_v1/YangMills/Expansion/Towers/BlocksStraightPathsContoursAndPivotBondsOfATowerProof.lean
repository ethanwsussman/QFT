import YangMills.Gibbs.Coordinates.ElementaryBoundsOfOneStepProof
import YangMills.Expansion.Towers.LatticesIsometriesDilationsAndQuotientsOfATower
import YangMills.Lattice.Coordinates.ClosedFormsWithVanishingAveragesAreDifferencesProof
import YangMills.Lattice.Coordinates.TransposesOfTheCovariantDerivativesOnALatticeProof
namespace YangMills.Construction.Tower.BlockStructureProof
open Set
open PeriodicLattice (FourTorus levelDepth refinedBlock sublattice)
variable {L m k : ℕ}
theorem levelDepth_add {n j : ℕ} (hn : n ≤ j) : levelDepth k j + (n : ℤ) = levelDepth k (j - n) := by
  simp only [levelDepth]; omega
theorem refinedBlocksPartition (h₁ : PeriodicLattice.BlockPartition.Properties)
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hm : 0 < m) {n j : ℕ} (hn : n ≤ j)
    (hj : j ≤ k) : RefinedBlocksPartition L m k n j := by
  have hneg : -(m : ℤ) ≤ levelDepth k j := PeriodicLattice.le_levelDepth_of_add_le (by omega)
  obtain ⟨hd, hp, -⟩ := h₁ L m hL hm (levelDepth k j) n 0 hneg
  refine ⟨fun y => (hd y).2.2, fun y x hx => ?_, fun x => ?_⟩
  · have h : x ∈ (sublattice L m (levelDepth k j + (n : ℤ)) : Set (FourTorus L m)) := hx.2
    rwa [levelDepth_add hn] at h
  · apply hp x; simpa only [levelDepth_add hn] using! x.2
theorem blockStructure_holds (h₁ : PeriodicLattice.BlockPartition.Properties) :
    BlockStructure := fun L m k j hL hm hj =>
  refinedBlocksPartition (k := k) (n := 1) (j := j + 1) h₁ hL hm (by omega) hj
end YangMills.Construction.Tower.BlockStructureProof
