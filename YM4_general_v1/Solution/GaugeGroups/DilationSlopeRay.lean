import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic  import Mathlib.Analysis.Calculus.MeanValue  import Mathlib.Analysis.Calculus.ContDiff.Operations  import Mathlib.Tactic.Linarith  import Mathlib.Tactic.Ring
/-! Twice the ray integral cancels the linear term exactly. The constant term remains, so the first estimate retains the force at the origin. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Dilation  open MeasureTheory
local notation "I" => Set.Icc (0:ℝ) 1
private theorem slope_integral_linear : (∫ t in (0:ℝ)..1, t) = 1/2 := by have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) (fun t : ℝ => t) 1; rw [sub_self,sub_zero,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const] at h; simp only [sub_zero,smul_eq_mul,mul_one] at h; linarith
private theorem slope_integral_bound {f : ℝ → ℝ} {a c B : ℝ} (hf : ContinuousOn f I) (hb : ∀ t ∈ I, |f t - t*a - c| ≤ B) : |f 1 - 2 * ∫ t in (0:ℝ)..1, f t| ≤ |c| + 3*B := by
  let r (t : ℝ) := f t - t*a - c
  have hi : |∫ t in (0:ℝ)..1, r t| ≤ B := by rw [← Real.norm_eq_abs]; refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) (fun t ht => ?_)).trans_eq (by simp); rw [Set.uIoc_of_le zero_le_one] at ht; exact (Real.norm_eq_abs _).trans_le (hb t ⟨ht.1.le,ht.2⟩)
  have ha : IntervalIntegrable (fun t : ℝ => t*a) volume 0 1 := (continuous_id'.mul continuous_const : Continuous (fun t : ℝ => t*a)).intervalIntegrable (μ:=volume) 0 1; have hf' := hf.intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  rw [(show f 1 - 2 * (∫ t in (0:ℝ)..1, f t) = r 1 - 2 * (∫ t in (0:ℝ)..1, r t) - c by
    unfold r; rw [intervalIntegral.integral_sub (hf'.sub ha) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_sub hf' ha,intervalIntegral.integral_const, intervalIntegral.integral_mul_const,slope_integral_linear,smul_eq_mul]
    ring)]; refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]; linarith only [hi,(show |r 1| ≤ B from hb 1 ⟨zero_le_one,le_rfl⟩)]
theorem slope_segment {f g : ℝ → ℝ} {B : ℝ} (hf : ∀ t ∈ I, HasDerivAt f (g t) t) (hb : ∀ t ∈ I, |g t| ≤ B) : ∀ t ∈ I, |f t - f 0| ≤ B := fun t ht => by
  have h₀ : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩; have hm := (convex_Icc (𝕜:=ℝ) (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun u hu => (hf u hu).hasDerivWithinAt) (fun u hu => (Real.norm_eq_abs _).trans_le (hb u hu)) h₀ ht; rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs t,abs_of_nonneg ht.1] at hm; exact hm.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hb 0 h₀)) ht.2)
theorem slope_ray_first {f g h : ℝ → ℝ} {B : ℝ} (hf : ∀ t ∈ I, HasDerivAt f (g t) t) (hg : ∀ t ∈ I, HasDerivAt g (h t) t) (hb : ∀ t ∈ I, |h t| ≤ B) :
    |f 1 - 2 * ∫ t in (0:ℝ)..1, f t| ≤ |f 0| + 3*B := slope_integral_bound (a:=g 0) (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (by
  have hd (t) (ht : t ∈ I) : HasDerivAt (fun u => f u - u*g 0) (g t - g 0) t := by simpa only [one_mul] using! (hf t ht).sub ((hasDerivAt_id' t).mul_const (g 0))
  simpa only [zero_mul,sub_zero] using slope_segment hd (slope_segment hg hb))
theorem slope_ray_second {g h : ℝ → ℝ} {B : ℝ} (hg : ∀ t ∈ I, HasDerivAt g (h t) t) (hb : ∀ t ∈ I, |h t| ≤ B) : |g 1 - 2 * ∫ t in (0:ℝ)..1, t*g t| ≤ 3*B := by
  have hc : ContinuousOn (fun t => t*g t) I := fun t ht => ((continuous_id'.continuousAt).mul (hg t ht).continuousAt).continuousWithinAt
  simpa only [one_mul,abs_zero,zero_add] using (slope_integral_bound (a:=g 0) (c:=0) (B:=B) hc (fun t ht => by
    rw [sub_zero,← mul_sub,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (slope_segment hg hb t ht)))
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {η : E} {B : ℝ}
private theorem slope_ray_hd (η : E) (t : ℝ) : HasDerivAt (fun x : ℝ => x • η) η t := by simpa using (hasDerivAt_id' t).smul_const η
private theorem slope_ray_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E →L[ℝ] F} {f' : E →L[ℝ] F} {t : ℝ} (h : HasDerivAt f f' t) (u : E) : HasDerivAt (fun x => f x u) (f' u) t := by have hh := h.clm_apply (hasDerivAt_const t u); rw [map_zero,add_zero] at hh; exact hh
private theorem slope_ray_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {t : ℝ} (hd : DifferentiableAt ℝ f (t • η)) : HasDerivAt (fun x : ℝ => f (x • η)) (fderiv ℝ f (t • η) η) t := hd.hasFDerivAt.comp_hasDerivAt t (slope_ray_hd η t)
theorem slope_ray_once {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (v : E) {t : ℝ} (hs : ContDiffAt ℝ 2 f (t • η)) : HasDerivAt (fun x : ℝ => fderiv ℝ f (x • η) v) (fderiv ℝ (fderiv ℝ f) (t • η) η v) t := by exact slope_ray_apply (slope_ray_comp ((hs.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero : DifferentiableAt ℝ (fderiv ℝ f) (t • η))) v
private theorem slope_ray_hess (v u : E) {t : ℝ} (hs : ContDiffAt ℝ 3 g (t • η)) : HasDerivAt (fun x : ℝ => fderiv ℝ (fderiv ℝ g) (x • η) v u) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (t • η) η v u) t := by exact slope_ray_apply (slope_ray_once v (show ContDiffAt ℝ 2 (fderiv ℝ g) (t • η) from hs.fderiv_right (by norm_num))) u
theorem abs_slope_first_apply (u : E) (hs : ∀ t ∈ I, ContDiffAt ℝ 3 g (t • η)) (hb : ∀ t ∈ I, |fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (t • η) η η u| ≤ B) : |fderiv ℝ g η u - 2 * ∫ t in (0:ℝ)..1, fderiv ℝ g (t • η) u| ≤ |fderiv ℝ g 0 u| + 3*B := by
  have hf (t) (ht : t ∈ I) : HasDerivAt (fun x : ℝ => fderiv ℝ g (x • η) u)
      (fderiv ℝ (fderiv ℝ g) (t • η) η u) t := by exact slope_ray_once u ((hs t ht).of_le (by norm_num))
  simpa only [one_smul,zero_smul] using slope_ray_first hf (fun t ht => slope_ray_hess η u (hs t ht)) hb
theorem abs_slope_second_apply (v u : E) (hs : ∀ t ∈ I, ContDiffAt ℝ 3 g (t • η)) (hb : ∀ t ∈ I, |fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (t • η) η v u| ≤ B) : |fderiv ℝ (fderiv ℝ g) η v u - 2 * ∫ t in (0:ℝ)..1, t * fderiv ℝ (fderiv ℝ g) (t • η) v u| ≤ 3*B := by simpa only [one_smul] using slope_ray_second (fun t ht => slope_ray_hess v u (hs t ht)) hb
