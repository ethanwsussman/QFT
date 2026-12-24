import YangMills.Calibration.ReferenceCorrelations
import YangMills.Moments.FixedReferenceBump

/-! The SU(2) bare coupling selected by the fixed reference two-point observable. -/

noncomputable section
open Filter Set
open scoped Topology

namespace YangMills.Solution

/-- A single value above the level suffices for the smallest positive root,
even if the observable oscillates. -/
private theorem isLeast_positive_level_of_le {F : ℝ → ℝ} {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hcross : r ≤ F b) (hc : ContinuousOn F (Ioi 0)) (hz : Tendsto F (𝓝[>] 0) (𝓝 0)) :
    IsLeast {g : ℝ | 0 < g ∧ F g = r} (sInf {g : ℝ | 0 < g ∧ F g = r}) ∧ sInf {g : ℝ | 0 < g ∧ F g = r} ≤ b := by
  let S := {g : ℝ | 0 < g ∧ F g = r}
  obtain ⟨g, hg, heq⟩ := isPreconnected_Ioc.intermediate_value_Ioc
    (right_mem_Ioc.mpr hb) (le_principal_iff.mpr (Ioc_mem_nhdsGT hb))
    (hc.mono Ioc_subset_Ioi_self) hz (show r ∈ Ioc 0 (F b) from ⟨hr, hcross⟩)
  have hgS : g ∈ S := ⟨hg.1, heq⟩
  obtain ⟨ε, hε, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hz.eventually_lt_const hr)
  have hS : S ⊆ Ici ε ∩ F ⁻¹' {r} := fun x hx => ⟨le_of_not_gt fun h => (hsmall ⟨hx.1,h⟩).ne hx.2, hx.2⟩
  have hclosed := (hc.mono (Ici_subset_Ioi.mpr hε)).preimage_isClosed_of_isClosed
    isClosed_Ici (isClosed_singleton (x := r))
  have hl : IsGLB S (sInf S) := isGLB_csInf ⟨g, hgS⟩ ⟨0, fun _ hx => hx.1.le⟩
  have h := closure_minimal hS hclosed (csInf_mem_closure ⟨g, hgS⟩ ⟨0, fun _ hx => hx.1.le⟩)
  exact ⟨⟨⟨hε.trans_le h.1, h.2⟩, hl.1⟩, (hl.1 hgS).trans hg.2⟩

/-- The smallest positive bare coupling at which the fixed observable reaches the given level.
The observable takes inverse temperature as its argument. -/
def leastBareAt (F : ℝ → ℝ) (r : ℝ) : ℝ := sInf {g : ℝ | 0 < g ∧ F (g ^ 2)⁻¹ = r}

theorem leastBareAt_of_trial {F : ℝ → ℝ} {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hcross : r ≤ F β) (hf : ContinuousOn F (Ioi 0)) (hz : Tendsto F atTop (𝓝 0)) :
    IsLeast {g : ℝ | 0 < g ∧ F (g ^ 2)⁻¹ = r} (leastBareAt F r) ∧ leastBareAt F r ≤ (Real.sqrt β)⁻¹ := by
  have hid : (((Real.sqrt β)⁻¹) ^ 2)⁻¹ = β := by rw [inv_pow, inv_inv, Real.sq_sqrt hβ.le]
  apply isLeast_positive_level_of_le hr (inv_pos.mpr (Real.sqrt_pos.2 hβ))
  · rw [hid]; exact hcross
  · refine hf.comp (continuousOn_id.pow 2 |>.inv₀ ?_) ?_
    · intro x hx; exact pow_ne_zero _ (ne_of_gt hx)
    · intro x hx; exact inv_pos.mpr (pow_pos (show 0 < x from hx) 2)
  · apply hz.comp
    simpa [Function.comp_def, inv_pow] using (tendsto_pow_atTop (n := 2) (by decide)).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

end YangMills.Solution

namespace YangMills

open Construction Construction.PeriodicLattice Solution

def renormalizedBareCoupling (L M K : ℕ) (g₀ : ℝ) : ℝ := leastBareAt (referenceResponse L M K) (fixedPhysicalLevel g₀)

end YangMills
end
