import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic  import Mathlib.Analysis.Calculus.MeanValue  import Mathlib.Analysis.Calculus.ContDiff.Operations  import Mathlib.Tactic.Linarith  import Mathlib.Tactic.Positivity  import Mathlib.Tactic.Ring
/-! Differentiate a matched cost in the owner direction. The parameter of that direction ranges over the unit interval while all other coordinates are fixed. An inward step works at either endpoint. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Dilation
local notation "I" => Set.Icc (0:ℝ) 1
private theorem slope_pair_step {t h : ℝ} (ht : t ∈ I) (hh : 0 < h) (he : h ≤ 1) : ∃ s ∈ I, |s-t| = h/2 := by
  open Classical in refine if h₀ : t ≤ 1/2 then ⟨t+h/2,⟨by linarith only [ht.1,hh],by linarith only [h₀,he]⟩,by rw [add_sub_cancel_left,abs_of_pos (half_pos hh)]⟩ else ?_
  exact ⟨t-h/2,⟨by linarith only [h₀,he],by linarith only [ht.2,hh]⟩,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (half_pos hh)]⟩
theorem slope_pair_scalar {f g k : ℝ → ℝ} {h A B t : ℝ} (ht : t ∈ I) (hh : 0 < h) (he : h ≤ 1) (hf : ∀ x ∈ I, HasDerivAt f (g x) x) (hg : ∀ x ∈ I, HasDerivAt g (k x) x) (ha : ∀ x ∈ I, |f x| ≤ A*h^2) (hb : ∀ x ∈ I, |k x| ≤ B) : |g t| ≤ (4*A+B)*h := by
  obtain ⟨⟨s,hs,hs'⟩, hB⟩ := slope_pair_step ht hh he, (abs_nonneg _).trans (hb t ht); have hseg (x : ℝ) (hx : x ∈ Set.uIcc t s) : x ∈ I := ⟨(le_min ht.1 hs.1).trans hx.1,hx.2.trans (max_le ht.2 hs.2)⟩; have hsub (x) (hx : x ∈ Set.uIcc t s) : |x-t| ≤ h/2 := by
    rw [← hs']; rcases le_total t s with h | h
    · rw [Set.uIcc_of_le h] at hx; rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg (sub_nonneg.mpr h)]; exact sub_le_sub hx.2 le_rfl
    rw [Set.uIcc_of_ge h] at hx; rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr h)]; exact neg_le_neg (sub_le_sub hx.1 le_rfl)
  have hgrad (x) (hx : x ∈ Set.uIcc t s) : ‖g x - g t‖ ≤ B*(h/2) := by
    exact ((convex_Icc (𝕜:=ℝ) (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun y hy => (hg y hy).hasDerivWithinAt) (fun y hy => (Real.norm_eq_abs _).trans_le (hb y hy)) ht (hseg x hx)).trans (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hsub x hx) hB)
  have hd (x) (hx : x ∈ Set.uIcc t s) : HasDerivWithinAt (fun y => f y - y*g t) (g x - g t) (Set.uIcc t s) x := (by simpa only [one_mul] using! ((hf x (hseg x hx)).sub ((hasDerivAt_id' x).mul_const (g t))).hasDerivWithinAt); have hr := (convex_Icc (𝕜:=ℝ) (min t s) (max t s)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hgrad Set.left_mem_uIcc Set.right_mem_uIcc; rw [Real.norm_eq_abs,Real.norm_eq_abs,hs'] at hr; apply le_of_mul_le_mul_left _ (half_pos hh); rw [← hs',← abs_mul,hs']
  exact (show |(s-t)*g t| ≤ |f s - f t| + |f s - s*g t - (f t - t*g t)| by
    convert abs_sub (f s - f t) (f s - s*g t - (f t - t*g t)) using 2
    ring).trans (((add_le_add ((abs_sub _ _).trans (add_le_add (ha s hs) (ha t ht))) hr)).trans (by linarith only [mul_nonneg hB (sq_nonneg h)]))
