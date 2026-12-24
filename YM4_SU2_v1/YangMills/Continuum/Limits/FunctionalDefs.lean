import YangMills.Continuum.Tests.EuclideanMotionsAndOperationsOnFunctionsAndTuples
import YangMills.Continuum.Tests.PositiveTimeTests
import YangMills.Gibbs.Geometry.LiftsAndInducedMaps
import YangMills.Gibbs.Towers.TowersOfLattices
import YangMills.Continuum.Tests.OrthogonalBlockEmbedding
import YangMills.Continuum.Tests.SeparatedTuplesAsListsAndAsMaps
import YangMills.Gibbs.Reflection.FormOfAFunctionalOnSeparatedTuples
open Filter MeasureTheory Set
open scoped ComplexOrder InnerProductSpace NNReal Topology
noncomputable section
namespace YangMills.Construction.LimitTheorem
open TestSpaces (SepTupleOfCard flatSchwartzSet)
open SeparatedTuples ReflectionPositivity.TupleForm
def evalOnMap (σ : TupleFunctional) (X : TestSpaces.SepTuple) : ℝ := σ (TupleLists.toList X)
def connectedFn (σ : TupleFunctional) {n : ℕ} (X : SepTupleOfCard n) : ℝ := TestSpaces.cumulant (evalOnMap σ) X
abbrev CumulantFamily : Type := (n : ℕ) → 2 ≤ n → SepTupleOfCard n → ℝ
def centredOf (S : CumulantFamily) : TupleFunctional where
  toFun X := TestSpaces.centredOfCumulants S (TupleLists.ofList X)
  map_nil := by
    have hnil : TupleLists.ofList SepTuple.nil = TestSpaces.sepTupleNil := by
      rw [← TupleLists.toList_sepTupleNil, TupleLists.ofList_toList]
    exact hnil.symm ▸ TestSpaces.centredOfCumulants_nil S
theorem evalOnMap_centredOf (S : CumulantFamily) (Z : TestSpaces.SepTuple) : evalOnMap (centredOf S) Z =
    TestSpaces.centredOfCumulants S Z := congrArg (TestSpaces.centredOfCumulants S) (TupleLists.ofList_toList Z)
def HasCumulants (σ : TupleFunctional) (S : CumulantFamily) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : SepTupleOfCard n), connectedFn σ X = S n hn X
def ofOrthogonal (R : Orthogonal.orthogonalGroupFour) : Motions.RigidMotion := ⟨R.1, R.2, 0⟩
end YangMills.Construction.LimitTheorem
end
