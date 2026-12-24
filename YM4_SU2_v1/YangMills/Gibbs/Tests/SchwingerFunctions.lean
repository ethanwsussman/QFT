import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
namespace YangMills.Construction.SchwingerFunctions
open PeriodicLattice TestFunctions
variable {n q : ℕ}
noncomputable def connectedSchwinger (L m K : ℕ) (β : ℝ) (f : Fin n → FourTorus L m → ℝ) : ℂ :=
  gibbsCumulant L m K β fun i U => smearedObservable (f i) U
end YangMills.Construction.SchwingerFunctions
