import YangMills.Gibbs.Tests.TuplesOfDisjointSupports
import YangMills.Gibbs.NumberOfBlocksAndImagesOfPartitions
import YangMills.Gibbs.Geometry.SeparatedTuplesAndIsometries
namespace YangMills.Construction.R4TupleForms
noncomputable def singleTuple (f : SeparatedTuples.RealValued) (hf : SeparatedTuples.IsC1c f) : SeparatedTuples.SepTuple :=
  ⟨[f], by simpa [SeparatedTuples.IsDisjointlySupported] using hf⟩
alias mem_spanIn_iff := SeparatedTuples.mem_spanIn_iff_supported
def FormalMulDefined (F F' : SeparatedTuples.FormalSpan) : Prop :=
  ∀ X ∈ F.support, ∀ Y ∈ F'.support, SeparatedTuples.SepTuple.Composable X Y
theorem formalMulDefined_of_mem {O O' : Set (Fin 4 → ℝ)} (hO : Disjoint O O')
    {F F' : SeparatedTuples.FormalSpan} (hF : F ∈ SeparatedTuples.spanIn O) (hF' : F' ∈ SeparatedTuples.spanIn O') :
    FormalMulDefined F F' := fun X hX Y hY => SeparatedTuples.composable_of_mem_supportedIn hO
    ((mem_spanIn_iff O F).1 hF X hX) ((mem_spanIn_iff O' F').1 hF' Y hY)
theorem formalMul_mem {O O' : Set (Fin 4 → ℝ)} (hO : Disjoint O O')
    {F F' : SeparatedTuples.FormalSpan} (hF : F ∈ SeparatedTuples.spanIn O)
    (hF' : F' ∈ SeparatedTuples.spanIn O') : SeparatedTuples.formalMul F F' ∈ SeparatedTuples.spanIn (O ∪ O') := by
  rw [SeparatedTuples.formalMul_eq_sum]
  refine Submodule.sum_mem _ fun X hX => Submodule.sum_mem _ fun Y hY => Submodule.smul_mem _ _ ?_
  have hmem : SeparatedTuples.SepTuple.juxt X Y ∈ SeparatedTuples.supportedIn (O ∪ O') := fun f hf => by
    rw [SeparatedTuples.SepTuple.juxt_val (formalMulDefined_of_mem hO hF hF' X hX Y hY)] at hf
    exact (List.mem_append.1 hf).elim (fun hf => ((mem_spanIn_iff O F).1 hF X hX f hf).trans Set.subset_union_left)
      (fun hf => ((mem_spanIn_iff O' F').1 hF' Y hY f hf).trans Set.subset_union_right)
  exact Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩
end YangMills.Construction.R4TupleForms
