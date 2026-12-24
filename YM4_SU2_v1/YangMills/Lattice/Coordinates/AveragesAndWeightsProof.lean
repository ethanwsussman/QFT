import YangMills.Lattice.Coordinates.LayerBondsCoarseSpacesAndAverages
namespace YangMills.Construction
open PeriodicLattice
namespace SeparatedSequences.BlockAverages
variable {L m K : ℕ}
theorem coe_toSublattice {j j' : ℤ} (hL : 0 < L) (h : j ≤ j') (y : Site L m j) :
    ((y.toSublattice j' : Site L m j') : FourTorus L m) = y :=
  Classical.epsilon_spec (p := fun x : Site L m j' => (x : FourTorus L m) = y) ⟨⟨y, sublattice_mono hL m h y.2⟩, rfl⟩
end SeparatedSequences.BlockAverages
end YangMills.Construction
