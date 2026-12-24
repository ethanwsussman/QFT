import Mathlib
namespace YangMills.Construction.SetPartition
def nonSingletonPartitions (m : ℕ) : Finset (Finpartition (Finset.univ : Finset (Fin m))) :=
  Finset.univ.filter fun π => ∀ B ∈ π.parts, 2 ≤ B.card
theorem empty_partition_parts (π : Finpartition (Finset.univ : Finset (Fin 0))) :
    π.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
theorem nonSingletonPartitions_zero : nonSingletonPartitions 0 = {⊥} := by
  ext π; simp [nonSingletonPartitions, empty_partition_parts, Finpartition.ext_iff]
theorem nonSingletonPartitions_one : nonSingletonPartitions 1 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun π hπ => ?_
  obtain ⟨b, hb, -⟩ := π.exists_mem (Finset.mem_univ (0 : Fin 1)); have h2 := (Finset.mem_filter.1 hπ).2 b hb
  have h1 : b.card ≤ 1 := by simpa using Finset.card_le_univ b
  omega
theorem univ_fin_two_ne_bot : (Finset.univ : Finset (Fin 2)) ≠ ⊥ := Finset.univ_nonempty.ne_empty
theorem nonSingletonPartitions_two : nonSingletonPartitions 2 = {Finpartition.indiscrete univ_fin_two_ne_bot} := by
  ext π; simp only [nonSingletonPartitions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h => ?_, ?_⟩
  · have full (B) (hB : B ∈ π.parts) : B = Finset.univ :=
      (Finset.card_eq_iff_eq_univ B).1 (le_antisymm (Finset.card_le_univ B) (by simpa using h B hB))
    obtain ⟨B, hB, -⟩ := π.exists_mem (Finset.mem_univ (0 : Fin 2))
    exact Finpartition.ext (Finset.eq_singleton_iff_unique_mem.2 ⟨full B hB ▸ hB, full⟩)
  · rintro rfl; simp
end YangMills.Construction.SetPartition
