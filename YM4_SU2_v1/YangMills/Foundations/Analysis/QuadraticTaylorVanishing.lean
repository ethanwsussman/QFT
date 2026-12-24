import Mathlib
open Filter Topology
namespace YangMills.Construction.Taylor
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Submodule ℝ F} in
theorem hasDerivAt_mem_of_eventually_mem (hS : IsClosed (S : Set F)) {f : ℝ → F} {a : ℝ} {d : F}
    (hd : HasDerivAt f d a) (hf : ∀ᶠ t in 𝓝 a, f t ∈ S) : d ∈ S := by
  refine hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) ?_
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with t ht
  rw [slope_def_module]; exact S.smul_mem _ (S.sub_mem ht hf.self_of_nhds)

end YangMills.Construction.Taylor
