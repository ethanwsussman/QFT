import YangMills.Lattice.Coordinates.HolomorphyInCoordinates
import YangMills.Continuum.Schwinger.ReconstructionOfCentredFunctionals
noncomputable section
open Filter Topology
open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace YangMills.Construction.EuclideanFunctionals
def conv (φ g : R4 → ℂ) (x : R4) : ℂ := ∫ x', φ x' * g (x - x')

abbrev upperOpenHalf (t : ℝ) : Set R4 := {x | t < x 3}
abbrev lowerHalf (t : ℝ) : Set R4 := {x | x 3 < t}
abbrev timeSlab (t : ℝ) : Set R4 := {x | |x 3| < t}
end YangMills.Construction.EuclideanFunctionals
