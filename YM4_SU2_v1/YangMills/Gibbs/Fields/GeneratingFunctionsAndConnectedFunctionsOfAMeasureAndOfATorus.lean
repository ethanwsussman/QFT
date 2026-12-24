import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
import YangMills.Gibbs.Fields.ConnectedCorrelations
import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
namespace YangMills.Construction
namespace PeriodicLattice
variable {n : ℕ}
noncomputable def torusUrsellFunction (L m K : ℕ) (β : ℝ) (h : Fin n → FourTorus L m → ℝ) : ℂ :=
  gibbsCumulant L m K β fun j U => smearedObservable (h j) U
end PeriodicLattice
end YangMills.Construction
