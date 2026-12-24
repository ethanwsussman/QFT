import YangMills.Lattice.StandingParameters
namespace YangMills.Construction.PeriodicLattice
def LevelBondOrientationDichotomy : Prop := ∀ L m K : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < m → 0 < K →
  ∀ j : ℕ, j ≤ K → ∀ b : BondAtLevel L m K j, Xor b.IsPositivelyOriented b.opposite.IsPositivelyOriented
theorem levelBondOrientationDichotomy_holds : LevelBondOrientationDichotomy := by
  intro L m K hL hm _ j hj b; have := hL.2
  exact Bond.xor_positive_opposite (by omega) (by unfold levelDepth; omega) b
end YangMills.Construction.PeriodicLattice
