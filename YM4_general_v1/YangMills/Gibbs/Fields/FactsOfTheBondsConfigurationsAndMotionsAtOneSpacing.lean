import YangMills.Lattice.Coordinates.RectangularGrids  import YangMills.Gibbs.Fields.HypercubicActions
namespace YangMills.Construction.InfiniteLattice.OneSpacing  open InfiniteLattice
theorem meshSize_pos (p : Conventions.StandingParameters) : 0 < PeriodicLattice.meshSize p.L ((p.K : ℕ) : ℤ) := zpow_pos (by exact_mod_cast p.isAdmissible.pos) _
