import YangMills.Gibbs.Tests.FormsOfTheSeparatedTuplesOfFourSpaceTheirSpanAndFunctionals
import YangMills.Continuum.Schwinger.TuplesIsometriesFreeSpaceAndMirrorOfFourSpace
namespace YangMills.Construction.PairFunctions
open EuclideanFunctionals (R4 FnList)
noncomputable abbrev sepPairs : Set FnList := EuclideanFunctionals.sepN 2
noncomputable def evalPair (S : sepPairs → ℝ) (φ ψ : R4 → ℝ) : ℝ :=
  ReflectionPositivity.AxisMirror.Ambient.evalOrZero S [φ, ψ]
theorem evalPair_of_mem (S : sepPairs → ℝ) {φ ψ : R4 → ℝ} (hmem : [φ, ψ] ∈ sepPairs) :
    evalPair S φ ψ = S ⟨[φ, ψ], hmem⟩ := dif_pos hmem
theorem mem_sepPairs_iff (φ ψ : R4 → ℝ) : [φ, ψ] ∈ sepPairs ↔ SeparatedTuples.IsC1c φ ∧
      SeparatedTuples.IsC1c ψ ∧ Disjoint (tsupport φ) (tsupport ψ) := by
  simp [sepPairs, EuclideanFunctionals.sepN, ReflectionPositivity.AxisMirror.Ambient.separatedN,
    ReflectionPositivity.AxisMirror.Ambient.IsSeparatedList, SeparatedTuples.IsDisjointlySupported, and_assoc]
end YangMills.Construction.PairFunctions
