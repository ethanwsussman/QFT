import Mathlib.Analysis.Normed.Module.Basic

namespace YangMills.Construction.UnitSphereBounds
variable {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_le {g : V → E} (hs : ∀ (a : ℝ) x, g (a • x) = a • g x) {M : ℝ}
    (h : ∀ x, ‖x‖ = 1 → ‖g x‖ ≤ M) (x : V) : ‖g x‖ ≤ M * ‖x‖ := by
  by_cases hx : ‖x‖ = 0
  · have hzero : g 0 = 0 := by simpa only [zero_smul] using hs 0 0
    simp [norm_eq_zero.mp hx, hzero]
  · have hu : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx]
    have he : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
    have hg := (congrArg g he).trans (hs ‖x‖ (‖x‖⁻¹ • x))
    calc ‖g x‖ = ‖x‖ * ‖g (‖x‖⁻¹ • x)‖ := by rw [hg, norm_smul, norm_norm]
      _ ≤ ‖x‖ * M := mul_le_mul_of_nonneg_left (h _ hu) (norm_nonneg x)
      _ = M * ‖x‖ := mul_comm _ _

theorem norm_le_two {g : V → W → E} (h₁ : ∀ (a : ℝ) x y, g (a • x) y = a • g x y) (h₂ : ∀ (a : ℝ) x y, g x
    (a • y) = a • g x y) {M : ℝ} (h : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖g x y‖ ≤ M) (x : V) (y : W) : ‖g x y‖ ≤ M * ‖x‖ *
    ‖y‖ := norm_le (fun a v => h₂ a x v) (fun v hv => norm_le (fun a u => h₁ a u v) (fun u hu => h u v hu hv) x) y

theorem norm_le_two_of_smul {g : V → W → E} (hs : ∀ (a b : ℝ) x y, g (a • x) (b • y) = (a * b) • g x y) {M : ℝ}
    (h : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖g x y‖ ≤ M) (x : V) (y : W) : ‖g x y‖ ≤ M * ‖x‖ * ‖y‖ :=
  norm_le_two (fun a u v => by simpa only [one_smul, mul_one] using hs a 1 u v)
    (fun a u v => by simpa only [one_smul, one_mul] using hs 1 a u v) h x y
open Classical in
noncomputable def normalizeWith (unit v : V) : V := if v = 0 then unit else ‖v‖⁻¹ • v

theorem norm_normalizeWith (unit : V) (hu : ‖unit‖ = 1) (v : V) : ‖normalizeWith unit v‖ = 1 := by
  classical
  by_cases hv : v = 0
  · simpa only [normalizeWith, if_pos hv] using hu
  · simp only [normalizeWith, if_neg hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem norm_smul_normalizeWith (unit v : V) : ‖v‖ • normalizeWith unit v = v := by
  classical
  by_cases hv : v = 0
  · simp [normalizeWith, hv]
  · simp only [normalizeWith, if_neg hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

theorem exists_unit_smul_of_unit (unit : V) (hunit : ‖unit‖ = 1) (v : V) :
    ∃ u : V, ‖u‖ = 1 ∧ v = ‖v‖ • u := ⟨normalizeWith unit v, norm_normalizeWith unit hunit v, (norm_smul_normalizeWith unit v).symm⟩
theorem norm_le_prod_of_unit_slots {ι : Type*} [Fintype ι] {g : (ι → V) → E} {B : ℝ} (hn : ∀ v : V, ∃ u : V,
    ‖u‖ = 1 ∧ v = ‖v‖ • u) (hs : ∀ (r : ι → ℝ) (u : ι → V), g (fun i => r i • u i) = (∏ i, r i) • g u)
    (hb : ∀ u : ι → V, (∀ i, ‖u i‖ = 1) → ‖g u‖ ≤ B) (v : ι → V) : ‖g v‖ ≤ (∏ i, ‖v i‖) * B := by
  classical
  choose u hu he using fun i => hn (v i)
  have eq := (congrArg g (funext he)).trans (hs (fun i => ‖v i‖) u)
  have hp : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left (hb u hu) hp

end YangMills.Construction.UnitSphereBounds
