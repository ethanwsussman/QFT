import Mathlib.Analysis.Normed.Module.Basic  set_option autoImplicit false
namespace YangMills.Construction.UnitSphereBounds  variable {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem norm_le {g : V → E} (hs : ∀ (a : ℝ) x, g (a • x) = a • g x) {M : ℝ} (h : ∀ x, ‖x‖ = 1 → ‖g x‖ ≤ M) (x : V) : ‖g x‖ ≤ M * ‖x‖ := by
  open Classical in refine if hx : ‖x‖ = 0 then (by simp [norm_eq_zero.mp hx, (show g 0 = 0 by simpa only [zero_smul] using hs 0 0)]) else ?_
  · have hu := h (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx])
    rw [hs, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)), mul_comm ‖x‖ M] at hu; exact hu
open Classical in
noncomputable def normalizeWith (unit v : V) : V := if v = 0 then unit else ‖v‖⁻¹ • v
theorem norm_normalizeWith (unit : V) (hu : ‖unit‖ = 1) (v : V) : ‖normalizeWith unit v‖ = 1 := by unfold normalizeWith; split; · { exact hu }; · { rename_i h; rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)] }
theorem norm_smul_normalizeWith (unit v : V) : ‖v‖ • normalizeWith unit v = v := by unfold normalizeWith; split; · { rename_i h; simp [h] }; · { rename_i h; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul] }
theorem exists_unit_smul_of_unit (unit : V) (hunit : ‖unit‖ = 1) (v : V) : ∃ u : V, ‖u‖ = 1 ∧ v = ‖v‖ • u := ⟨normalizeWith unit v, norm_normalizeWith unit hunit v, (norm_smul_normalizeWith unit v).symm⟩
theorem norm_le_prod_of_unit_slots {ι : Type*} [Fintype ι] {g : (ι → V) → E} {B : ℝ} (hn : ∀ v : V, ∃ u : V, ‖u‖ = 1 ∧ v = ‖v‖ • u) (hs : ∀ (r : ι → ℝ) (u : ι → V), g (fun i => r i • u i) = (∏ i, r i) • g u) (hb : ∀ u : ι → V, (∀ i, ‖u i‖ = 1) → ‖g u‖ ≤ B) (v : ι → V) : ‖g v‖ ≤ (∏ i, ‖v i‖) * B := by classical choose u hu he using fun i => hn (v i); have hp : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _; rw [((congrArg g (funext he)).trans (hs (fun i => ‖v i‖) u)), norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left (hb u hu) hp
