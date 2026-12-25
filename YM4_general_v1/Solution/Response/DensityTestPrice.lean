import Mathlib.Analysis.SpecialFunctions.Exp  import Mathlib.Tactic.Linarith  import Mathlib.Tactic.Ring  import Mathlib.Tactic.FieldSimp  import Mathlib.Tactic.Positivity
/-! Costs for a density with zero limiting curvature. The leading term in the trilinear estimate is fixed. Shrinking the two error budgets by sixteen permits the estimate with coefficient 1/32. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.ResponseStage  variable {w L e η σ A C t x y : ℝ}
theorem density_test_near {u ε B D : ℝ} (hw : 0 < w) (hu : 0 ≤ u) (h : u*((1/1024)/w) + A*(u*(3*(16*ε)*B) + (16*e)*D) ≤ u/4/w) : u*((1/1024)/w) + A*(u*(3*ε*B) + e*D) ≤ u/32/w := by have h' := div_nonneg hu hw.le; simp only [div_eq_mul_inv] at h h' ⊢; linarith only [h,h']
theorem density_test_ratio {b : ℝ} (he : 0 < e) (hη : η ≤ b/16) : (16*e)/(e/η) ≤ b := by rw [div_div_eq_mul_div,mul_assoc,mul_div_assoc,mul_div_cancel_left₀ _ he.ne']; linarith only [hη]
theorem density_test_low (hw : 0 < w) (hL : 1/4 ≤ L) (he : 0 ≤ e) (hη : 0 < η) (hσ : 0 < σ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hs : σ ≤ η / (A*C+1)) (ht : t ≤ C/w) (h : |x-y| ≤ A*(e/η)*t*(σ/64)) (h₀ : |y| ≤ L*e/16/w) : |x| ≤ L*e/8/w := by
  have hb : A*C*σ ≤ η := by linarith only [(le_div_iff₀ (by positivity : 0 < A*C+1)).mp hs,hσ]
  have hh := (abs_add_le (x-y) y).trans (add_le_add (show |x-y| ≤ e/64/w by
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)).trans ?_); rw [show A*(e/η)*(C/w)*(σ/64) = (A*C*σ)*(e/η/64/w) by ring]
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (by field_simp)) h₀)
  rw [sub_add_cancel,← add_div] at hh; exact hh.trans (div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hL he]) hw.le)
theorem density_test_high (hw : 0 < w) (hL : 1/4 ≤ L) (he : 0 ≤ e) (h : |x| ≤ e/32/w) : |x| ≤ L*e/8/w := h.trans (div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hL he]) hw.le)
theorem density_test_far (he : 0 ≤ e) (ht : A*t ≤ (1/32)/w) (hx : |x| ≤ A*e*t) : |x| ≤ e/32/w := by rw [mul_right_comm] at hx; exact hx.trans ((mul_le_mul_of_nonneg_right ht he).trans_eq (by ring))
