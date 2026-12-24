import YangMills.Gibbs.Towers.TowersOfLattices
open Set
noncomputable section
namespace YangMills.Construction.PeriodicOperators
section Tower
open YangMills.Construction.Tower
abbrev PosEdge (L k j : ℕ) : Type := {b : FullSpace.Edge L k j // b.IsPositivelyOriented}
instance posEdge_nonempty (L k j : ℕ) : Nonempty (PosEdge L k j) :=
  ⟨⟨InfiniteLattice.Link.forwardFrom 0 0, 0, by simp [InfiniteLattice.Link.forwardFrom]⟩⟩
end Tower
end YangMills.Construction.PeriodicOperators
end
