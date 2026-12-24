import YangMills.Continuum.Tests.SeparatedTuplesAsListsAndAsMaps
namespace YangMills.Construction.ReflectionPositivity.LimitSymmetries
open TestSpaces (IsSepFunctional SepTupleOfCard)
open SeparatedTuples (TupleFunctional)
open TupleLists (ofList ofList_toList toList)
theorem isMultilinearSepFunctional_of_tupleFunctional (s : TestSpaces.SepTuple → ℝ)
    (F : TupleFunctional) (hF : ∀ X, F X = s (ofList X)) (hm : F.IsEntrywiseLinear) : IsSepFunctional s := by
  refine ⟨?_, fun n _ i b b' X X' X'' h₁ h₂ h₃ => ?_⟩
  · have hnil := ofList_toList TestSpaces.sepTupleNil; rw [TupleLists.toList_sepTupleNil] at hnil
    rw [← hnil, ← hF]; exact F.map_nil
  · have hv (Y : SepTupleOfCard n) : s ⟨n, Y⟩ = F (toList ⟨n, Y⟩) := by rw [hF, ofList_toList]
    simp only [hv]
    exact hm _ i b b' X.1 X'.1 X''.1 (TupleLists.isDisjointlySupported_ofFn X)
      (TupleLists.isDisjointlySupported_ofFn X') (TupleLists.isDisjointlySupported_ofFn X'') h₁ h₂ h₃
end YangMills.Construction.ReflectionPositivity.LimitSymmetries
