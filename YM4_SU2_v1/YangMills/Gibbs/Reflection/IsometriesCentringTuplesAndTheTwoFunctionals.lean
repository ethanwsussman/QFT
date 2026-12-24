import YangMills.Gibbs.NonSingletonPartitions
import YangMills.Gibbs.Tests.SchwingerFunctions
import YangMills.Lattice.Analysis.BoundedRealRandomVariable
import YangMills.Gibbs.Coordinates.ActionOnBondsAndPlaquettes
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction
namespace SetPartition
variable {α : Type*} [DecidableEq α]
abbrev Partitions (A : Finset α) : Type _ := Finpartition A
abbrev PartitionsFin (q : ℕ) : Type := Partitions (Finset.univ : Finset (Fin q))
def singletonFree (q : ℕ) : Finset (PartitionsFin q) := Finset.univ.filter fun π => ∀ B ∈ π.parts, B.card ≠ 1
theorem singletonFree_eq_nonSingletonPartitions (q : ℕ) : singletonFree q = nonSingletonPartitions q := by
  refine Finset.filter_congr fun π _ => forall₂_congr fun B hB => ?_
  have hpos : 0 < B.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hB); omega
end SetPartition
end YangMills.Construction
end
