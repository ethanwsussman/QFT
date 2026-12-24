import YangMills.Continuum.Tests.AxiomsOfOsterwalderAndSchrader
import YangMills.Continuum.Limits.FunctionalDefs
import YangMills.Lattice.Coordinates.SignedPermutationMatricesAndAffineHypercubicMaps
import YangMills.Gibbs.Reflection.IsometriesCentringTuplesAndTheTwoFunctionals
import YangMills.Gibbs.Geometry.SeparatedTuplesAndIsometries
import YangMills.Continuum.Tests.CanonicalDecompositionOfAFunctional
noncomputable section
open Filter MeasureTheory Set
open scoped ComplexOrder InnerProductSpace NNReal Topology

namespace YangMills.Construction.SystemsWithFiveBounds
structure LimitConstants where
  schwartzOrder : ℕ
  schwartzPrefactor : ℝ
  schwartzBase : ℝ
  schwartzExp : ℝ
structure LimitConstants.Valid (K : LimitConstants) : Prop where
  schwartzOrder_pos : 0 < K.schwartzOrder
  schwartzPrefactor_pos : 0 < K.schwartzPrefactor
  schwartzBase_pos : 0 < K.schwartzBase
  schwartzExp_pos : 0 < K.schwartzExp
end YangMills.Construction.SystemsWithFiveBounds

namespace YangMills.Construction.LimitTheorem
open SystemsWithFiveBounds (LimitConstants)
variable (C : LimitConstants)
def HasSchwingerSequence (F : SeparatedTuples.TupleFunctional) (T : ConfigSpace.FlatSequence) : Prop :=
  TestSpaces.IsSepFunctional (evalOnMap F) ∧ TestSpaces.IsSchwingerFamily (evalOnMap F) T
def SatisfiesGrowth (T : ConfigSpace.FlatSequence) (k : ℕ) (c K ϰ : ℝ) : Prop :=
  ∀ (m : ℕ) (φ : TestSpaces.flatSchwartzSet (m + 1)), ‖T (m+1) φ‖ ≤ c * K ^ (m + 1) * ((m + 1).factorial : ℝ) ^ ϰ *
        (TestSpaces.weightedSeminorm (k * (m + 1)) φ.1).toReal
def GrowthBound (F : SeparatedTuples.TupleFunctional) : Prop :=
  ∃ T, HasSchwingerSequence F T ∧ SatisfiesGrowth T C.schwartzOrder C.schwartzPrefactor C.schwartzBase C.schwartzExp
structure OSConditions (T : ConfigSpace.FlatSequence) : Prop where
  growth : SatisfiesGrowth T C.schwartzOrder C.schwartzPrefactor C.schwartzBase C.schwartzExp
  euclidInv : ConfigSpace.IsEuclidInvariant T
  osPositive : ConfigSpace.IsOSPositive T
  permSymm : ConfigSpace.IsPermSymmetric T
  cluster : ConfigSpace.HasClusterProperty T
  reality : ConfigSpace.IsReflectionReal T
open SeparatedTuples
open InfiniteLattice (AmbientSpace)
def orthogonalMap (R : Orthogonal.orthogonalGroupFour) : AmbientSpace → AmbientSpace := (ofOrthogonal R).toFun
def IsO4InvariantFunctional (σ : TupleFunctional) : Prop := ∀ R, σ.IsInvariant (orthogonalMap R)
namespace ComponentConditions
open SeparatedTuples ReflectionPositivity.TupleForm
open TorusMetric (euclidNormVec)
open HilbertSpaceBasics (IsPosSemidef)
def ClustersAtInfinity (σ : TupleFunctional) : Prop :=
  ∀ X Y : SepTuple, ∃ C r : ℝ, ∀ v : AmbientSpace, r ≤ euclidNormVec v → SepTuple.Composable X (push (translate v) Y) ∧
      |σ (SepTuple.juxt X (push (translate v) Y)) - σ X * σ Y| ≤ C * (euclidNormVec v ^ 2)⁻¹

/-- Euclidean hypotheses sufficient for all six axioms of a component. -/
def OSFromConditionsStatement : Prop := ∀ (C : LimitConstants) (σ : TupleFunctional),
    IsPosSemidef (reflectionForm σ) → TestSpaces.IsSepFunctional (evalOnMap σ) →
    (∀ v : AmbientSpace, σ.IsInvariant (SeparatedTuples.translate v)) → IsO4InvariantFunctional σ →
    σ.IsPermInvariant → GrowthBound C σ → ClustersAtInfinity σ → ∃ T, HasSchwingerSequence σ T ∧ OSConditions C T
end ComponentConditions
open ReflectionPositivity.TupleForm

/-- The part of the lattice symmetries used in passing to a Schwinger sequence. -/
structure TupleSymmetries (σ : TupleFunctional) : Prop where
  perm : σ.IsPermInvariant
  translate : σ.IsTranslateInvariant
  positive : HilbertSpaceBasics.IsPosSemidef (reflectionForm σ)
end YangMills.Construction.LimitTheorem
