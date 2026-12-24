import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof
import YangMills.Continuum.Spectrum.RealFunctionsOnSeparatedPairsAndTheirBilinearExtension
import YangMills.Continuum.Tests.TheRecursionOfTheConnectedFunctionsIsTriangular
import YangMills.Continuum.Limits.FunctionalDefs

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace YangMills.Construction.PairFunctions
open Filter Set TopologicalSpace TestFunctions TorusMetric
open LimitTheorem SeparatedTuples

def IsDyadicAxialFamily (g : ℕ → EuclideanFunctionals.R4 → ℝ) : Prop :=
  ∀ n, (SeparatedTuples.IsC1c (g n) ∧ tsupport (g n) ⊆ EuclideanFunctionals.upperHalf) ∧ (∀ x, 0 ≤ g n x) ∧
    (∀ x, g n x ≠ 0 → ∀ j, |x j| ≤ ((2 : ℝ) ^ n)⁻¹) ∧ ∫ x, g n x = ((2 : ℝ) ^ n)⁻¹ ^ (4 : ℕ)

def HasVanishingAxialPair (q : sepPairs → ℝ) : Prop := ∃ g, IsDyadicAxialFamily g ∧
    Tendsto (fun n => evalPair q (EuclideanFunctionals.timeFlip.actFn (g n)) (g n)) atTop (𝓝 0)

def HasVanishingAxialCumulant (σ : TupleFunctional) : Prop :=
  HasVanishingAxialPair fun z => connectedFn σ ((TestSpaces.sepTupleListEquiv 2).symm z)

theorem HasVanishingAxialCumulant.toPair {σ : TupleFunctional} {q : sepPairs → ℝ} (h : HasVanishingAxialCumulant σ)
    (hq : ∀ X : TestSpaces.SepTupleOfCard 2, q (TestSpaces.sepTupleListEquiv 2 X) = connectedFn σ X) :
    HasVanishingAxialPair q := by
  have hEq : (fun z => connectedFn σ ((TestSpaces.sepTupleListEquiv 2).symm z)) = q := funext fun z => by
    simpa only [Equiv.apply_symm_apply] using (hq ((TestSpaces.sepTupleListEquiv 2).symm z)).symm
  exact hEq ▸ h

end YangMills.Construction.PairFunctions
