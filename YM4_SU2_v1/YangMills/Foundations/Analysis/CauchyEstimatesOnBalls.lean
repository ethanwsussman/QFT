import Mathlib
open Filter Metric Set
open scoped Topology

namespace YangMills.Construction.CauchyEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem le_div_pow_of_forall_lt {a b R : ℝ} (n : ℕ) (hR : 0 < R)
    (h : ∀ r, 0 < r → r < R → a ≤ b / r ^ n) : a ≤ b / R ^ n := by
  have ht : ContinuousAt (fun r : ℝ => b / r ^ n) R :=
    continuousAt_const.div (continuousAt_id.pow n) (pow_ne_zero n hR.ne')
  have hlim : Tendsto (fun r : ℝ => b / r ^ n) (𝓝[<] R) (𝓝 (b / R ^ n)) := ht.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim; filter_upwards [Ioo_mem_nhdsLT hR] with r hr using h r hr.1 hr.2


theorem norm_deriv_le_ball {f : ℂ → F} {c : ℂ} {M R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball c R)) (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) : ‖deriv f c‖ ≤ M / R := by
  suffices h : ‖deriv f c‖ ≤ M / R ^ 1 from by simpa using h
  apply le_div_pow_of_forall_lt 1 hR; intro r hr h
  simpa only [pow_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball (closedBall_subset_ball h)) (fun z hz => hM z (closedBall_subset_ball h (sphere_subset_closedBall hz)))

theorem hasDerivAt_affineLine {g : E → F} {x v : E} {z : ℂ} (hg : DifferentiableAt ℂ g (x + z • v)) :
    HasDerivAt (fun t : ℂ => g (x + t • v)) (fderiv ℂ g (x + z • v) v) z :=
  hg.hasFDerivAt.comp_hasDerivAt z (by simpa using ((hasDerivAt_id z).smul_const v).const_add x)

theorem norm_fderiv_apply_le_of_affineLine {g : E → F} {x v : E} {M r : ℝ} (hr : 0 < r) (hg : ∀ z : ℂ, ‖z‖ < r →
    DifferentiableAt ℂ g (x + z • v)) (hM : ∀ z : ℂ, ‖z‖ < r → ‖g (x + z • v)‖ ≤ M) : ‖fderiv ℂ g x v‖ ≤ M / r := by
  have h := norm_deriv_le_ball (f := fun z : ℂ => g (x + z • v)) (c := 0) hr
    (fun z hz => (hasDerivAt_affineLine (hg z (mem_ball_zero_iff.mp hz))).differentiableAt.differentiableWithinAt)
    (fun z hz => hM z (mem_ball_zero_iff.mp hz))
  simpa only [(hasDerivAt_affineLine (hg 0 (by simpa using hr))).deriv, zero_smul, add_zero] using h

/-- Restriction to the complex line in direction v gives the sharp directional estimate. -/
theorem norm_fderiv_apply_le_ball {g : E → F} {x : E} {M r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball x r))
    (hM : ∀ y ∈ ball x r, ‖g y‖ ≤ M) (v : E) : ‖fderiv ℂ g x v‖ ≤ M / r * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hin (z : ℂ) (hz : ‖z‖ < r / ‖v‖) : x + z • v ∈ ball x r := by
    simpa [mem_ball, dist_eq_norm, norm_smul] using (lt_div_iff₀ hv').mp hz
  have hb := norm_fderiv_apply_le_of_affineLine (x := x) (v := v) (div_pos hr hv')
    (fun z hz => hg.differentiableAt (isOpen_ball.mem_nhds (hin z hz))) (fun z hz => hM _ (hin z hz))
  simpa [div_div_eq_mul_div, div_mul_eq_mul_div] using hb

end YangMills.Construction.CauchyEstimates
