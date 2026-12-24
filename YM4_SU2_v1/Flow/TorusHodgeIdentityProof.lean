import Mathlib
open Set
namespace YangMills.Construction.RegionSequence.TorusHodge
theorem sum_ordered_pairs (G : {p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ) :
    ∑ q, G q = G ⟨(0, 1), by decide⟩ + G ⟨(0, 2), by decide⟩ + G ⟨(0, 3), by decide⟩ +
      G ⟨(1, 2), by decide⟩ + G ⟨(1, 3), by decide⟩ + G ⟨(2, 3), by decide⟩ := by
  have hu : (Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩,
        ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  rw [hu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring
end YangMills.Construction.RegionSequence.TorusHodge
