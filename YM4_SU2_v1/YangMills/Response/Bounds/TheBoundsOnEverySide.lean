import YangMills.Lattice.StandingParameters
import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
namespace YangMills.Construction.SystemsWithFiveBounds
open MeasureTheory TestFunctions
open InfiniteLattice (IsInfiniteVolumeLimit periodicGibbsSet)
structure StatedSideFamily where
  L : ℕ
  admissible : Conventions.IsAdmissibleBlockingFactor L
  M : ℝ
  one_le_M : 1 ≤ M
  IsBoundedFlow : ℕ+ → ℝ → Prop
  pos_of_isBoundedFlow : ∀ K β, IsBoundedFlow K β → 0 < β
  volumeLimits_mem : ∀ K β, IsBoundedFlow K β → ∀ ν, IsInfiniteVolumeLimit L K β ν → ν ∈ periodicGibbsSet L K β
end YangMills.Construction.SystemsWithFiveBounds
