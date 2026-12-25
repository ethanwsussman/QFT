import Solution.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts  import Solution.Expansion.Coupling.SoftChainOnATower  set_option autoImplicit false
open Matrix  open scoped ENNReal  namespace YangMills.Construction.Tower.OrthogonalMotions  open InfiniteLattice (AmbientSpace)
noncomputable def openBall (r : ℝ≥0∞) : Set AmbientSpace := {h | ENNReal.ofReal (TorusMetric.euclidNormVec h) < r}
def BallIsometryFixingOriginIsLinear : Prop := ∀ r : ℝ≥0∞, 0 < r → ∀ g : AmbientSpace → AmbientSpace, g 0 = 0 → (∀ h ∈ openBall r, ∀ h' ∈ openBall r, TorusMetric.euclidNormVec (g h - g h') = TorusMetric.euclidNormVec (h - h')) → ∃ R ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∀ h ∈ openBall r, g h = R *ᵥ h
def IsometryOfSpaceIsAffine : Prop := ∀ f : AmbientSpace → AmbientSpace, FullSpace.IsDistancePreserving f → ∃ R ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∃ v : AmbientSpace, ∀ x, f x = R *ᵥ x + v
