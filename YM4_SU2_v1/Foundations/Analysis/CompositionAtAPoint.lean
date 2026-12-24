import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
namespace YangMills.Construction.Calculus
/-- The ordered-partition chain rule at one point, with no global smoothness hypothesis. -/
theorem iteratedFDeriv_comp_eq_sum {𝕜 E G H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] {g : G → H} {f : E → G} {n : ℕ} {x : E} (hg : ContDiffAt 𝕜 n g (f x))
    (hf : ContDiffAt 𝕜 n f x) (v : Fin n → E) : iteratedFDeriv 𝕜 n (g ∘ f) x v = ∑ c : OrderedFinpartition n,
    iteratedFDeriv 𝕜 c.length g (f x) fun i => iteratedFDeriv 𝕜 (c.partSize i) f x (v ∘ c.emb i) := by
  obtain ⟨U, hU, hgU⟩ := hg.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨U', hU'sub, hU'o, hfx⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hW, hfW⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  have hpre := hf.continuousAt.preimage_mem_nhds (hU'o.mem_nhds hfx)
  obtain ⟨W', hW'sub, hW'o, hxW⟩ := mem_nhds_iff.mp (Filter.inter_mem hW hpre)
  have hg' := (hgU.mono hU'sub).ftaylorSeriesWithin hU'o.uniqueDiffOn
  have hf' := (hfW.mono fun y hy => (hW'sub hy).1).ftaylorSeriesWithin hW'o.uniqueDiffOn
  have hmaps : Set.MapsTo f W' U' := fun y hy => (hW'sub hy).2
  have he := (hg'.comp hf' hmaps).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) le_rfl hW'o.uniqueDiffOn hxW
  rw [iteratedFDerivWithin_of_isOpen n hW'o hxW] at he; rw [← he]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeriesWithin,
    iteratedFDerivWithin_of_isOpen _ hU'o hfx, OrderedFinpartition.applyOrderedFinpartition_apply,
    iteratedFDerivWithin_of_isOpen _ hW'o hxW]
end YangMills.Construction.Calculus
