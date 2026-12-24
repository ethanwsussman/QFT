import Mathlib
noncomputable section
open scoped Quaternion
open NormedSpace
namespace YangMills.Construction.QuaternionLog
local instance instNormedAlgebraRatQuaternion : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
theorem contDiffAt_exp_zero : ContDiffAt ℝ 3 (exp : ℍ[ℝ] → ℍ[ℝ]) 0 := (exp_analytic (𝕂 := ℝ) (0 : ℍ[ℝ])).contDiffAt
theorem hasFDerivAt_exp_zero_refl : HasFDerivAt (exp : ℍ[ℝ] → ℍ[ℝ])
    ((ContinuousLinearEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) 0 := hasFDerivAt_exp_zero (𝕂 := ℝ)
theorem hasStrictFDerivAt_exp_zero_refl : HasStrictFDerivAt (exp : ℍ[ℝ] → ℍ[ℝ])
    ((ContinuousLinearEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) 0 := hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
def qlog : ℍ[ℝ] → ℍ[ℝ] := contDiffAt_exp_zero.localInverse hasFDerivAt_exp_zero_refl (by norm_num)
theorem exp_zero_eq_one : (exp (0 : ℍ[ℝ]) : ℍ[ℝ]) = 1 := exp_zero
theorem contDiffAt_qlog_one : ContDiffAt ℝ 3 qlog 1 := by
  simpa only [exp_zero_eq_one] using! contDiffAt_exp_zero.to_localInverse hasFDerivAt_exp_zero_refl (by norm_num)
theorem hasStrictFDerivAt_qlog_one : HasStrictFDerivAt qlog (1 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) 1 := by
  simpa only [exp_zero_eq_one] using! hasStrictFDerivAt_exp_zero_refl.to_localInverse
theorem eventually_qlog_exp : ∀ᶠ q in nhds (0 : ℍ[ℝ]), qlog (exp q) = q :=
  hasStrictFDerivAt_exp_zero_refl.eventually_left_inverse
theorem eventually_exp_qlog : ∀ᶠ g in nhds (1 : ℍ[ℝ]), exp (qlog g) = g := by
  simpa only [exp_zero_eq_one] using! hasStrictFDerivAt_exp_zero_refl.eventually_right_inverse
theorem qlog_one : qlog 1 = 0 := by
  simpa only [exp_zero_eq_one] using! hasStrictFDerivAt_exp_zero_refl.localInverse_apply_image
def unitConj (h : ℍ[ℝ]) (q : ℍ[ℝ]) : ℍ[ℝ] := h * q * star h
theorem star_mul_self_of_norm_eq_one {h : ℍ[ℝ]} (hh : ‖h‖ = 1) : star h * h = 1 := by
  simp [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hh]
theorem mul_star_self_of_norm_eq_one {h : ℍ[ℝ]} (hh : ‖h‖ = 1) : h * star h = 1 := by
  simp [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hh]
theorem exp_unitConj {h : ℍ[ℝ]} (hh : ‖h‖ = 1) (q : ℍ[ℝ]) : exp (unitConj h q) = unitConj h (exp q) := by
  let y : (ℍ[ℝ])ˣ := ⟨h, star h, mul_star_self_of_norm_eq_one hh, star_mul_self_of_norm_eq_one hh⟩
  exact exp_units_conj y q
structure QlogRadii (ρ r : ℝ) : Prop where
  left_pos : 0 < ρ
  right_pos : 0 < r
  qlog_exp : ∀ q : ℍ[ℝ], ‖q‖ < ρ → qlog (exp q) = q
  exp_qlog : ∀ g : ℍ[ℝ], ‖g - 1‖ < r → exp (qlog g) = g
  contDiffAt : ∀ g : ℍ[ℝ], ‖g - 1‖ < r → ContDiffAt ℝ 3 qlog g
theorem exists_qlogRadii : ∃ ρ r : ℝ, QlogRadii ρ r := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.1 eventually_qlog_exp
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (eventually_exp_qlog.and (contDiffAt_qlog_one.eventually (by simp)))
  exact ⟨ρ, r, hρ, hr, fun q hq => h1 (by simpa using hq), fun g hg => (h (by simpa [dist_eq_norm] using hg)).1,
    fun g hg => (h (by simpa [dist_eq_norm] using hg)).2⟩
def leftRadius : ℝ := exists_qlogRadii.choose
def rightRadius : ℝ := exists_qlogRadii.choose_spec.choose
theorem qlogRadii_spec : QlogRadii leftRadius rightRadius := exists_qlogRadii.choose_spec.choose_spec

/-- Infinitesimal change in logarithmic coordinates under a gauge rotation at
each end of the bond. At the identity this is the difference of generators. -/
def gaugeTangent (q : ℍ[ℝ]) : (ℍ[ℝ] × ℍ[ℝ]) →L[ℝ] ℍ[ℝ] := (fderiv ℝ qlog (exp q)).comp
    (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (exp q)).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ]) -
     (ContinuousLinearMap.mul ℝ ℍ[ℝ] (exp q)).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ]))
theorem gaugeTangent_apply (q a b : ℍ[ℝ]) : gaugeTangent q (a, b) = fderiv ℝ qlog (exp q) (a * exp q - exp q * b) := rfl
theorem exists_gaugeTangent_bound : ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ q a b : ℍ[ℝ], ‖q‖ < r →
    ‖gaugeTangent q (a, b) - (a - b)‖ ≤ K * ‖q‖ * (‖a‖ + ‖b‖) := by
  have hd : ContDiffAt ℝ 1 gaugeTangent 0 := by
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ qlog) (exp (0 : ℍ[ℝ])) :=
      exp_zero_eq_one.symm ▸ contDiffAt_qlog_one.fderiv_right (by norm_num)
    have he : ContDiffAt ℝ 1 (exp : ℍ[ℝ] → ℍ[ℝ]) 0 := (exp_analytic (𝕂 := ℝ) (0 : ℍ[ℝ])).contDiffAt
    have hR := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.contDiffAt.comp 0 he
    have hL := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.contDiffAt.comp 0 he
    exact (h₁.comp 0 he).clm_comp ((hR.clm_comp (contDiffAt_const (c := ContinuousLinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ]))).sub
      (hL.clm_comp (contDiffAt_const (c := ContinuousLinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ]))))
  obtain ⟨K, t, ht, hK⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp ht; refine ⟨(K : ℝ) + 1, r, by positivity, hr, fun q a b hq => ?_⟩
  have hl := hK.dist_le_mul q (h (by simpa using hq)) 0 (mem_of_mem_nhds ht)
  rw [dist_eq_norm, dist_zero_right] at hl
  have hb := hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have h0 : gaugeTangent 0 (a, b) = a - b := by
    rw [gaugeTangent_apply, exp_zero_eq_one, mul_one, one_mul, hasStrictFDerivAt_qlog_one.hasFDerivAt.fderiv] <;> rfl
  rw [← h0, ← _root_.sub_apply]
  refine (ContinuousLinearMap.le_of_opNorm_le _ hb (a, b)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg b)) (le_add_of_nonneg_left (norm_nonneg a))
theorem re_qlog {g : ℍ[ℝ]} (hn : ‖g‖ = 1) (hg : ‖g - 1‖ < rightRadius) : (qlog g).re = 0 := by
  have h2 : ‖exp (qlog g)‖ = 1 := by rw [qlogRadii_spec.exp_qlog g hg, hn]
  rw [Quaternion.norm_exp, ← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  exact Real.exp_eq_one_iff _ |>.1 h2
end YangMills.Construction.QuaternionLog
end
