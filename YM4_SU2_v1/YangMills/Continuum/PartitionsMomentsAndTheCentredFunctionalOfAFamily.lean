import YangMills.Continuum.Tests.SeparatedTupleFunctionals
import YangMills.Gibbs.Reflection.IsometriesCentringTuplesAndTheTwoFunctionals
namespace YangMills.Construction
namespace TestSpaces
open SetPartition
theorem isPartition_parts {E : Type*} [Fintype E] [DecidableEq E]
    (π : Partitions (Finset.univ : Finset E)) : ClusterExpansion.SymGraph.IsPartition π.parts :=
  ⟨fun _ hb => π.nonempty_of_mem_parts hb, π.disjoint, by convert π.biUnion_parts⟩
noncomputable def finpartitionOfIsPartition {E : Type*} [Fintype E] [DecidableEq E] {η : Finset (Finset E)}
    (h : ClusterExpansion.SymGraph.IsPartition η) : Partitions (Finset.univ : Finset E) where
  parts := η
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 h.2.1
  sup_parts := by rw [Finset.sup_eq_biUnion]; convert h.2.2
  bot_notMem := fun hb => by simpa using h.1 _ hb
theorem sum_finpartitions_by_parts {E M : Type*} [Fintype E] [DecidableEq E] [AddCommMonoid M]
    (G : Partitions (Finset.univ : Finset E) → M) (F : Finset (Finset E) → M) (h : ∀ π, G π = F π.parts) :
    ∑ π, G π = ∑ η ∈ ClusterExpansion.SymGraph.partitions E, F η := by
  refine Finset.sum_bij (fun π _ => π.parts) (fun π _ => ?_)
    (fun _ _ _ _ he => Finpartition.ext he) (fun η hη => ?_) (fun π _ => h π)
  · simpa only [ClusterExpansion.SymGraph.partitions, Finset.mem_filter, Finset.mem_univ, true_and] using isPartition_parts π
  · have hη' : ClusterExpansion.SymGraph.IsPartition η := by
      simpa only [ClusterExpansion.SymGraph.partitions, Finset.mem_filter, Finset.mem_univ, true_and] using hη
    exact ⟨finpartitionOfIsPartition hη', Finset.mem_univ _, rfl⟩
end TestSpaces
end YangMills.Construction
