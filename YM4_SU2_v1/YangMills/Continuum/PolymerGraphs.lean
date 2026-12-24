import Mathlib
open scoped Classical
universe v
namespace YangMills.Construction.ClusterExpansion
namespace SymGraph
variable {V : Type v} [Fintype V]
def IsPartition (B : Finset (Finset V)) : Prop :=
  (∀ b ∈ B, b.Nonempty) ∧ (B : Set (Finset V)).PairwiseDisjoint id ∧ B.biUnion id = Finset.univ
noncomputable def partitions (V : Type v) [Fintype V] : Finset (Finset (Finset V)) := Finset.univ.filter IsPartition
end SymGraph
end YangMills.Construction.ClusterExpansion
