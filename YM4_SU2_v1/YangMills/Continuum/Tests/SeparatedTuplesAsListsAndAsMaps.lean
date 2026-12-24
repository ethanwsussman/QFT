import YangMills.Continuum.Tests.SeparatedTupleFunctionals
import YangMills.Gibbs.Reflection.LatticeRepresentatives
noncomputable section
namespace YangMills.Construction.TupleLists
theorem isDisjointlySupported_ofFn {n : ℕ} (X : TestSpaces.SepTupleOfCard n) :
    SeparatedTuples.IsDisjointlySupported (List.ofFn X.1) := by
  refine ⟨fun f hf => ?_, List.pairwise_ofFn.2 fun i j hij => X.2.2 hij.ne⟩
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hf; obtain ⟨h₁, h₂, -⟩ := X.2.1 i; exact ⟨h₁, h₂⟩
theorem get_mem_disjointSupportTuples (X : SeparatedTuples.SepTuple) :
    X.1.get ∈ TestSpaces.disjointSupportTuples (Set.univ : Set (Fin 4 → ℝ)) X.1.length := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · exact match X.2.1 _ (List.get_mem X.1 i) with | ⟨h₁, h₂⟩ => ⟨h₁, h₂, Set.subset_univ _⟩
  · have hp := List.pairwise_iff_get.1 X.2.2
    exact (lt_or_gt_of_ne hij).elim (fun h => hp i j h) (fun h => (hp j i h).symm)
def toList (X : TestSpaces.SepTuple) : SeparatedTuples.SepTuple := ⟨List.ofFn X.2.1, isDisjointlySupported_ofFn X.2⟩
def ofList (X : SeparatedTuples.SepTuple) : TestSpaces.SepTuple :=
  ⟨X.1.length, X.1.get, get_mem_disjointSupportTuples X⟩
theorem toList_ofList (X : SeparatedTuples.SepTuple) : toList (ofList X) = X := Subtype.ext (List.ofFn_get X.1)
theorem ofList_toList (X : TestSpaces.SepTuple) : ofList (toList X) = X := by
  obtain ⟨n, Y⟩ := X; exact TestSpaces.sepTuple_ext _ _ List.length_ofFn fun k => List.get_ofFn Y.1 k
theorem toList_sepTupleNil : toList TestSpaces.sepTupleNil = SeparatedTuples.SepTuple.nil :=
  Subtype.ext (by simp [toList, TestSpaces.sepTupleNil, SeparatedTuples.SepTuple.nil])
end YangMills.Construction.TupleLists
