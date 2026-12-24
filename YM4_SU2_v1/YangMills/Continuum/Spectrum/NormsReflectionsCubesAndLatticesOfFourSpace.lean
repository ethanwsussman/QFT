import YangMills.Lattice.LatticeAndStateDefs
import YangMills.Gibbs.Reflection.SeparatedTuples
open Set
noncomputable section
namespace YangMills.Construction.ReflectionPositivity
def maxNorm (x : Space) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun μ => |x μ|
theorem maxNorm_eq_norm (x : Space) : maxNorm x = ‖x‖ := @LatticeConventions.supNorm_eq_norm x
def centredCube (r : ℝ) : Set Space := {x | maxNorm x < r}
abbrev GaugeFieldsAt (a : ℝ) : Type := InfiniteLattice.GaugeField a
abbrev GaugeFieldsAtLevel (L K : ℕ) : Type := GaugeFieldsAt (PeriodicLattice.meshSize L (K : ℤ))
end YangMills.Construction.ReflectionPositivity
