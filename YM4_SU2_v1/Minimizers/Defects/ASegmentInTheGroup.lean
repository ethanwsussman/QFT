import YangMills.Minimizers.Chains.UnitPartsOfQuaternions
open scoped Quaternion
namespace YangMills.Construction.GroupPaths
open YangMills.Construction.BlockAverages
noncomputable def straightSegment (t : ℝ) (q : UnitQuaternion) : ℍ[ℝ] := 1 + t • ((q : ℍ[ℝ]) - 1)
theorem straightSegment_norm_bounds (t : ℝ) (q : UnitQuaternion) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hq : ‖(q : ℍ[ℝ]) - 1‖ ≤ 1 / 2) : 1 / 2 ≤ ‖straightSegment t q‖ ∧ ‖straightSegment t q‖ ≤ 1 ∧
      1 - ‖straightSegment t q‖ ≤ ‖(q : ℍ[ℝ]) - 1‖ ^ 2 := by
  have hs : ‖straightSegment t q‖ ^ 2 = 1 - t * (1 - t) * ‖(q : ℍ[ℝ]) - 1‖ ^ 2 := by
    set a : ℍ[ℝ] := (q : ℍ[ℝ]) - 1 with ha
    have h1 : ‖(1 : ℍ[ℝ]) + a‖ ^ 2 = 1 := by rw [ha, add_sub_cancel, norm_coe_unitQuaternion, one_pow]
    rw [norm_add_sq_real, norm_one] at h1; unfold straightSegment
    rw [← ha, norm_add_sq_real, norm_one, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination t * h1
  set n := ‖straightSegment t q‖ with hn
  set a := ‖(q : ℍ[ℝ]) - 1‖ with ha
  have hn0 : 0 ≤ n := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hp : t * (1 - t) * a ^ 2 ≤ a ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_right ht₀ (sub_le_self _ ht₀)).trans ht₁)
  have hq0 : 0 ≤ t * (1 - t) * a ^ 2 := by positivity
  have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith
  have hn1 : n ≤ 1 := by nlinarith
  exact ⟨by nlinarith, hn1, by nlinarith⟩
noncomputable def normalizedSegment (t : ℝ) (q : UnitQuaternion) : UnitQuaternion := polarUnit (straightSegment t q)
theorem radial_segment (t : ℝ) (q : UnitQuaternion) :
    ‖straightSegment t q‖ • (normalizedSegment t q : ℍ[ℝ]) = straightSegment t q := ChartFits.norm_smul_polarUnit _
theorem existsPathFromOne : ∃ Φ : ℝ → UnitQuaternion → UnitQuaternion, (∀ g, Φ 0 g = 1) ∧ (∀ g, Φ 1 g = g) ∧
    (∀ (s : ℝ) (g : UnitQuaternion), 0 ≤ s → s ≤ 1 → ‖(g : ℍ[ℝ]) - 1‖ ≤ 1 / 2 →
      ‖((Φ s g : UnitQuaternion) : ℍ[ℝ]) - (1 + s • ((g : ℍ[ℝ]) - 1))‖ ≤ ‖(g : ℍ[ℝ]) - 1‖ ^ 2) ∧
    (∀ (s s' : ℝ) (g g' : UnitQuaternion), 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 → ‖(g : ℍ[ℝ]) - 1‖ ≤ 1 / 2 →
      ‖(g' : ℍ[ℝ]) - 1‖ ≤ 1 / 2 → ‖((Φ s g : UnitQuaternion) : ℍ[ℝ]) - ((Φ s' g' : UnitQuaternion) : ℍ[ℝ])‖ ≤
        4 * (|s - s'| * ‖(g : ℍ[ℝ]) - 1‖ + ‖(g : ℍ[ℝ]) - (g' : ℍ[ℝ])‖)) := by
  refine ⟨normalizedSegment, fun q => ?_, fun q => ?_, @fun t q ht₀ ht₁ hq => ?_, ?_⟩
  · apply Subtype.ext; simpa [straightSegment] using radial_segment 0 q
  · apply Subtype.ext; simpa [straightSegment, CStarRing.norm_coe_unitary] using radial_segment 1 q
  · obtain ⟨-, h, h'⟩ := straightSegment_norm_bounds t q ht₀ ht₁ hq
    have he := ChartFits.norm_polarUnit_sub (straightSegment t q)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at he; exact he.trans_le h'
  · intro t t' q q' ht₀ ht₁ ht₀' ht₁' hq hq'
    set v := straightSegment t q with hv; set v' := straightSegment t' q' with hv'
    have hd : ‖v - v'‖ ≤ |t - t'| * ‖(q : ℍ[ℝ]) - 1‖ + ‖(q : ℍ[ℝ]) - (q' : ℍ[ℝ])‖ := by
      have e : v - v' = (t - t') • ((q : ℍ[ℝ]) - 1) + t' • ((q : ℍ[ℝ]) - (q' : ℍ[ℝ])) := by
        rw [hv, hv']; simp only [straightSegment, sub_smul, smul_sub]; abel
      refine e.symm ▸ (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht₀']
      exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht₁')
    have hbound : ‖v‖ * ‖(normalizedSegment t q : ℍ[ℝ]) - (normalizedSegment t' q' : ℍ[ℝ])‖ ≤ 2 * ‖v - v'‖ := by
      rw [← norm_norm v, ← norm_smul, smul_sub, radial_segment]
      refine (norm_sub_le_norm_sub_add_norm_sub _ v' _).trans ?_
      rw [norm_sub_rev v', normalizedSegment, ChartFits.norm_radial_error, two_mul]
      exact add_le_add le_rfl (abs_norm_sub_norm_le v v')
    have hlo : 1 / 2 ≤ ‖v‖ := (straightSegment_norm_bounds t q ht₀ ht₁ hq).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4))
    nlinarith [norm_nonneg ((normalizedSegment t q : ℍ[ℝ]) - (normalizedSegment t' q' : ℍ[ℝ]))]
end YangMills.Construction.GroupPaths
