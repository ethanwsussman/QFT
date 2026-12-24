import YangMills.Gibbs.Fields.CylinderKernels

namespace YangMills.Construction
open MeasureTheory Set
open GibbsAtFixedSpacing
namespace InfiniteLattice
variable {a : ℝ}
private noncomputable def coordTotal (x : LatticePoint a) : ℝ := ∑ μ, (x : AmbientSpace) μ
private theorem coordTotal_add (x y : LatticePoint a) : coordTotal (x + y) = coordTotal x + coordTotal y := by
  simp [coordTotal, Finset.sum_add_distrib]
private theorem coordTotal_axisStep (μ : Fin 4) : coordTotal (axisStep a μ) = a := by simp [coordTotal, axisStep]
theorem mem_edgesOf_of_mem_edges (p : ElementaryPlaquette a) {b : Link a} (hb : b ∈ p.edges) : b ∈ edgesOf p := by
  simp only [ElementaryPlaquette.edges, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    refine ⟨⟨_, _, rfl⟩, ?_, ?_⟩ <;>
    simp [ElementaryPlaquette.cornerSet, Link.forwardFrom, add_right_comm]
theorem mem_edgesOf_iff_mem_edges (ha : 0 < a) (p : ElementaryPlaquette a) (b : Link a) :
    b ∈ edgesOf p ↔ b ∈ p.edges := by
  refine ⟨fun ⟨hb, hi, ht⟩ => ?_, ?_⟩
  · obtain ⟨κ, hκ⟩ := mem_positiveLinks_iff.mp hb
    have hs : coordTotal b.terminal = coordTotal b.initial + a := by
      rw [eq_add_of_sub_eq' hκ, coordTotal_add, coordTotal_axisStep]
    simp only [ElementaryPlaquette.cornerSet, mem_insert_iff, mem_singleton_iff] at hi ht
    simp only [ElementaryPlaquette.edges, List.mem_cons, List.not_mem_nil, or_false]
    rcases hi with hi | hi | hi | hi <;> rcases ht with ht | ht | ht | ht <;>
      rw [hi, ht] at hs <;>
      (try simp only [coordTotal_add, coordTotal_axisStep] at hs)
    all_goals first
      | (exfalso; linarith)
      | exact Or.inl (Link.ext hi ht)
      | exact Or.inr (Or.inl (Link.ext hi ht))
      | exact Or.inr (Or.inr (Or.inl (Link.ext hi (ht.trans (add_right_comm _ _ _)))))
      | exact Or.inr (Or.inr (Or.inr (Link.ext hi ht)))
  · exact mem_edgesOf_of_mem_edges p
end InfiniteLattice
end YangMills.Construction
