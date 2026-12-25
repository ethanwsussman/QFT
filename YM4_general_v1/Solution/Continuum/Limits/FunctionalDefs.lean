import Solution.Moments.Correlations.FactsOfAReflectionProof  import Solution.Expansion.Coupling.SoftChainOnATower  import Solution.Continuum.MultilinearityOfALimitFunctional  import Solution.Gibbs.Reflection.ReconstructionOfAFunctional  set_option autoImplicit false
open Filter MeasureTheory Set  open scoped ComplexOrder InnerProductSpace NNReal Topology  noncomputable section  namespace YangMills.Construction.LimitTheorem  open SeparatedTuples
def evalOnMap (σ : TupleFunctional) (X : TestSpaces.SepTuple) : ℝ := σ (TupleLists.toList X)
def connectedFn (σ : TupleFunctional) {n : ℕ} (X : TestSpaces.SepTupleOfCard n) : ℝ := TestSpaces.cumulant (evalOnMap σ) X
abbrev CumulantFamily := TestSpaces.CentredMoments
def centredOf (S : CumulantFamily) : TupleFunctional where
  toFun X := TestSpaces.mixtureMoments S (TupleLists.ofList X)
  map_nil := (show TupleLists.ofList SepTuple.nil = TestSpaces.sepTupleNil by rw [← TupleLists.toList_sepTupleNil, TupleLists.ofList_toList]).symm ▸ TestSpaces.mixtureMoments_nil S
theorem evalOnMap_centredOf (S : CumulantFamily) (Z : TestSpaces.SepTuple) : evalOnMap (centredOf S) Z = TestSpaces.mixtureMoments S Z := congrArg (TestSpaces.mixtureMoments S) (TupleLists.ofList_toList Z)
def HasCumulants (σ : TupleFunctional) (S : CumulantFamily) : Prop := ∀ (n : ℕ) (hn : 2 ≤ n) (X : TestSpaces.SepTupleOfCard n), connectedFn σ X = S n hn X
def ofOrthogonal (R : Orthogonal.orthogonalGroupFour) : Motions.RigidMotion := ⟨R.1, R.2, 0⟩
