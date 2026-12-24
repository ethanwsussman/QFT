import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof  import YangMills.Continuum.Tests.TheRecursionOfTheConnectedFunctionsIsTriangularProof  import YangMills.Continuum.Limits.FunctionalDefs
open Filter MeasureTheory Set TopologicalSpace  open scoped Topology  namespace YangMills.Construction.PairFunctions  open Filter Set TopologicalSpace LimitTheorem SeparatedTuples
def IsDyadicAxialFamily (g : ℕ → EuclideanFunctionals.R4 → ℝ) : Prop := ∀ n, (SeparatedTuples.IsC1c (g n) ∧ tsupport (g n) ⊆ EuclideanFunctionals.upperHalf) ∧ (∀ x, 0 ≤ g n x) ∧ (∀ x, g n x ≠ 0 → ∀ j, |x j| ≤ ((2 : ℝ) ^ n)⁻¹) ∧ ∫ x, g n x = ((2 : ℝ) ^ n)⁻¹ ^ (4 : ℕ)
def HasVanishingAxialPair (q : sepPairs → ℝ) : Prop := ∃ g, IsDyadicAxialFamily g ∧ Tendsto (fun n => evalPair q (EuclideanFunctionals.timeFlip.actFn (g n)) (g n)) atTop (𝓝 0)
def HasVanishingAxialMoment (σ : TupleFunctional) : Prop := HasVanishingAxialPair fun z => evalOnMap σ ⟨2,(TestSpaces.sepTupleListEquiv 2).symm z⟩
