import Solution.Lattice.Coordinates.RectangularGrids  import Solution.Gibbs.Fields.HypercubicActions  set_option autoImplicit false
namespace YangMills.Construction.InfiniteLattice.OneSpacing  open InfiniteLattice
theorem meshSize_pos (p : Conventions.StandingParameters) : 0 < PeriodicLattice.meshSize p.L ((p.K : ℕ) : ℤ) := zpow_pos (by exact_mod_cast p.isAdmissible.pos) _
