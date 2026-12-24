import YangMills.Lattice.StandingParameters
import YangMills.Gibbs.Coordinates.EuclideanIsometries
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
noncomputable section
namespace YangMills.Construction.LatticeLimits
inductive ModelSpace where
  | euclidean
  | torus
namespace ModelSpace
variable (P : Conventions.StandingParameters)
def Carrier : ModelSpace → Type
  | euclidean => Fin 4 → ℝ
  | torus => P.Torus
instance (X : ModelSpace) : AddCommGroup (X.Carrier P) :=
  match X with
  | euclidean => inferInstanceAs (AddCommGroup (Fin 4 → ℝ))
  | torus => inferInstanceAs (AddCommGroup P.Torus)
end ModelSpace
end YangMills.Construction.LatticeLimits
end
