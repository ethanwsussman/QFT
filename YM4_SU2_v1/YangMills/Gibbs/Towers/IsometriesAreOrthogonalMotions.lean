import YangMills.Lattice.StandingParameters
import YangMills.Gibbs.Towers.TowersOfLattices
open Matrix
open scoped ENNReal
namespace YangMills.Construction.Tower.OrthogonalMotions
open InfiniteLattice (AmbientSpace)
open TorusMetric (euclidNormVec torusProj)
noncomputable def openBall (r : ℝ≥0∞) : Set AmbientSpace := {h | ENNReal.ofReal (euclidNormVec h) < r}
def BallIsometryFixingOriginIsLinear : Prop := ∀ r : ℝ≥0∞, 0 < r → ∀ g : AmbientSpace → AmbientSpace, g 0 = 0 →
    (∀ h ∈ openBall r, ∀ h' ∈ openBall r, euclidNormVec (g h - g h') = euclidNormVec (h - h')) →
    ∃ R ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∀ h ∈ openBall r, g h = R *ᵥ h
def IsometryOfSpaceIsAffine : Prop := ∀ f : AmbientSpace → AmbientSpace, FullSpace.IsDistancePreserving f →
    ∃ R ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∃ v : AmbientSpace, ∀ x, f x = R *ᵥ x + v
end YangMills.Construction.Tower.OrthogonalMotions
