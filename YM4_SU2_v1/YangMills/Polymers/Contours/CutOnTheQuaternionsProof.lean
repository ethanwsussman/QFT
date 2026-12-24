import YangMills.Polymers.Frames.IntegrandOfTheColdStep
namespace YangMills.Construction.HaarDensity
open ColdStepAtMirrorFrames
def logHaarDensityContDiffOnBall : Prop := ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ < Real.pi →
    ContDiffAt ℝ 3 (fun w => Real.log (haarLogDensity w)) v
end YangMills.Construction.HaarDensity

namespace YangMills.Construction.ColdStepAtMirrorFrames
def HaarGapSmoothStatement : Prop := ContDiff ℝ 3 haarGap
open scoped Quaternion ContDiff
def QuaternionCutoffSmoothBounded : Prop := ∀ (ρ : ℝ) (p : ℝ → ℝ), 0 < ρ → IsCutoff ρ p →
    ContDiff ℝ ∞ (fun v : ℍ[ℝ] => cutoffFactor ρ p ‖v‖) ∧
      ∀ j : ℕ, ∃ B : ℝ, ∀ v : ℍ[ℝ], ‖iteratedFDeriv ℝ j (fun v : ℍ[ℝ] => cutoffFactor ρ p ‖v‖) v‖ ≤ B
end YangMills.Construction.ColdStepAtMirrorFrames
open scoped Quaternion ContDiff Topology
namespace YangMills.Construction.QuaternionCutoff
open YangMills.Construction.ColdStepAtMirrorFrames
noncomputable def edgeBump (t : ℝ) : ℝ := if 0 < t then Real.exp (-((t ^ 2)⁻¹ / 6)) else 0
theorem edgeBump_of_pos (t : ℝ) (ht : 0 < t) : edgeBump t = Real.exp (-((t ^ 2)⁻¹ / 6)) := if_pos ht
theorem edgeBump_of_nonpos (t : ℝ) (ht : t ≤ 0) : edgeBump t = 0 := if_neg (not_lt.mpr ht)
theorem edgeBump_contDiff : ContDiff ℝ ∞ edgeBump := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have he : edgeBump =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with u hu using edgeBump_of_nonpos u hu.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · let g : ℝ → ℝ := fun u => 6 * u ^ 2 / (1 - 6 * u)
    have hg : ContDiffAt ℝ ∞ g 0 := by
      have h₁ : ContDiff ℝ ∞ (fun u : ℝ => 6 * u ^ 2) := by fun_prop
      have h₂ : ContDiff ℝ ∞ (fun u : ℝ => 1 - 6 * u) := by fun_prop
      exact h₁.contDiffAt.div h₂.contDiffAt (by norm_num)
    have he : edgeBump =ᶠ[𝓝 0] fun u => expNegInvGlue u * expNegInvGlue (g u) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)] with u hu
      rcases le_or_gt u 0 with hn | hp
      · rw [edgeBump_of_nonpos u hn, expNegInvGlue.zero_of_nonpos hn, zero_mul]
      · have hu' : u < (1 : ℝ) / 6 := hu; have hd : 0 < 1 - 6 * u := by linarith only [hu']
        have hgu : 0 < g u := div_pos (by positivity) hd
        rw [edgeBump_of_pos u hp, expNegInvGlue, if_neg (not_le.mpr hp),
          expNegInvGlue, if_neg (not_le.mpr hgu), ← Real.exp_add]
        congr 1; dsimp [g]
        field_simp [hp.ne', hd.ne']
        <;> ring
    have hs : ContDiffAt ℝ ∞ (fun u => expNegInvGlue u * expNegInvGlue (g u)) 0 :=
      (expNegInvGlue.contDiff (n := ⊤)).contDiffAt.mul ((expNegInvGlue.contDiff (n := ⊤)).contDiffAt.comp 0 hg)
    exact hs.congr_of_eventuallyEq he
  · have he : edgeBump =ᶠ[𝓝 t] fun u => Real.exp (-((u ^ 2)⁻¹ / 6)) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using edgeBump_of_pos u hu
    have h₂ : ContDiffAt ℝ ∞ (fun u : ℝ => u ^ 2) t := (contDiff_id.pow 2).contDiffAt
    exact (((h₂.inv (pow_ne_zero 2 ht.ne')).div_const 6).neg.exp).congr_of_eventuallyEq he
theorem cutoff_eq_near_edge (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p) : ∃ u₁ α β : ℝ, 0 <
    u₁ ∧ u₁ < ρ ∧ (∀ u, u₁ < u → u < ρ → deriv p u = α + 1 / 3 * ((ρ - u) ^ 3)⁻¹) ∧ (∀ u, u₁ < u →
    u < ρ → deriv (deriv p) u = ((ρ - u) ^ 4)⁻¹) ∧ ∀ u, u₁ < u → u < ρ → p u = ((ρ - u) ^ 2)⁻¹ / 6 + α * u + β := by
  obtain ⟨u₀, hu₀, hrim⟩ := hp.rim_second_deriv
  set u₁ := max u₀ (ρ / 2) with hu₁
  have h1 : 0 < u₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have h2 : u₁ < ρ := max_lt hu₀ (by linarith)
  have hI : IsOpen (Set.Ioo u₁ ρ) := isOpen_Ioo
  have hIc : IsPreconnected (Set.Ioo u₁ ρ) := isPreconnected_Ioo
  have hpd : ∀ u ∈ Set.Ioo u₁ ρ, HasDerivAt p (deriv p u) u := fun u hu =>
    ((hp.smooth.contDiffAt (Ico_mem_nhds (h1.trans hu.1) hu.2)).differentiableAt (by simp)).hasDerivAt
  have hpdd (u) (hu : u ∈ Set.Ioo u₁ ρ) : HasDerivAt (deriv p) (((ρ - u) ^ 4)⁻¹) u := by
    have e := hrim u (lt_of_le_of_lt (le_max_left _ _) hu.1) hu.2
    have hn : deriv (deriv p) u ≠ 0 := e.trans_ne (inv_ne_zero (pow_ne_zero 4 (sub_ne_zero.mpr hu.2.ne')))
    exact (differentiableAt_of_deriv_ne_zero hn).hasDerivAt.congr_deriv e
  have hw (u) : HasDerivAt (fun u : ℝ => ρ - u) (-1) u := (hasDerivAt_id u).const_sub ρ
  have hw3 (u) (hu : u ∈ Set.Ioo u₁ ρ) : HasDerivAt (fun u : ℝ => ((ρ - u) ^ 3)⁻¹ / 3) (((ρ - u) ^ 4)⁻¹) u := by
    have ht : ρ - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu.2)
    have h2 := (((hw u).pow 3).fun_inv (pow_ne_zero 3 ht)).div_const 3
    refine h2.congr_deriv ?_; simp only [Pi.pow_apply]
    push_cast; field_simp
    try ring
  have hw2 (u) (hu : u ∈ Set.Ioo u₁ ρ) : HasDerivAt (fun u : ℝ => ((ρ - u) ^ 2)⁻¹ / 6) (((ρ - u) ^ 3)⁻¹ / 3) u := by
    have h2 := (((hw u).pow 2).fun_inv (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hu.2)))).div_const 6
    refine h2.congr_deriv ?_; simp only [Pi.pow_apply]
    push_cast; field_simp
    try ring
  have primitive {f g d : ℝ → ℝ} (hf : ∀ u ∈ Set.Ioo u₁ ρ, HasDerivAt f (d u) u)
      (hg : ∀ u ∈ Set.Ioo u₁ ρ, HasDerivAt g (d u) u) : ∃ a, ∀ u ∈ Set.Ioo u₁ ρ, f u = g u + a := by
    refine hI.exists_eq_add_of_deriv_eq hIc (fun u hu => (hf u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hg u hu).differentiableAt.differentiableWithinAt) ?_
    exact fun _ hu => (hf _ hu).deriv.trans (hg _ hu).deriv.symm
  obtain ⟨α, hα⟩ := primitive (d := fun u => ((ρ - u) ^ 4)⁻¹) hpdd hw3
  have ha (u) (hu : u ∈ Set.Ioo u₁ ρ) : HasDerivAt (fun u => ((ρ - u) ^ 2)⁻¹ / 6 + α * u) (deriv p u) u := by
    refine ((hw2 u hu).fun_add ((hasDerivAt_id u).const_mul α)).congr_deriv ?_; rw [mul_one, hα u hu]
  obtain ⟨β, hβ⟩ := primitive hpd ha
  refine ⟨u₁, α, β, h1, h2, fun u hu hlt => ?_, fun u hu hlt => (hpdd u ⟨hu, hlt⟩).deriv,
    fun u hu hlt => hβ u ⟨hu, hlt⟩⟩
  rw [hα u ⟨hu, hlt⟩]; ring
noncomputable def rescaledCutoffFactor (ρ : ℝ) (p : ℝ → ℝ) (a u : ℝ) : ℝ :=
  if u < ρ then Real.exp (-(p u / a)) else 0
theorem rescaledCutoffFactor_contDiffAt (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    (a : ℝ) (ha : 0 < a) (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ ∞ (rescaledCutoffFactor ρ p a) u := by
  obtain ⟨c, A, B, hc0, hcρ, -, -, hform⟩ := cutoff_eq_near_edge ρ p hρ hp
  by_cases hc : c < u
  · have he : rescaledCutoffFactor ρ p a =ᶠ[𝓝 u] fun z =>
        edgeBump (Real.sqrt a * (ρ - z)) * Real.exp (-((A * z + B) / a)) := by
      filter_upwards [Ioi_mem_nhds hc] with z hz
      by_cases hi : z < ρ
      · have ht : 0 < Real.sqrt a * (ρ - z) := mul_pos (Real.sqrt_pos.2 ha) (sub_pos.mpr hi)
        simp only [rescaledCutoffFactor, if_pos hi, edgeBump_of_pos _ ht, ← Real.exp_add, mul_pow, Real.sq_sqrt ha.le]
        congr 1; rw [hform z hz hi]
        field_simp [ha.ne', sub_ne_zero.mpr hi.ne.symm]
        <;> ring
      · have ht : Real.sqrt a * (ρ - z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (sub_nonpos.mpr (le_of_not_gt hi))
        simp [rescaledCutoffFactor, hi, edgeBump_of_nonpos _ ht]
    have hs : ContDiffAt ℝ ∞ (fun z =>
        edgeBump (Real.sqrt a * (ρ - z)) * Real.exp (-((A * z + B) / a))) u :=
      (edgeBump_contDiff.comp (by fun_prop)).contDiffAt.mul (by fun_prop)
    exact hs.congr_of_eventuallyEq he
  · have huρ : u < ρ := (not_lt.mp hc).trans_lt hcρ
    have he : rescaledCutoffFactor ρ p a =ᶠ[𝓝 u] fun z => Real.exp (-(p z / a)) := by
      filter_upwards [Iio_mem_nhds huρ] with z hz using if_pos hz
    exact (((hp.smooth.contDiffAt (Ico_mem_nhds hu huρ)).div_const a).neg.exp).congr_of_eventuallyEq he
theorem rescaledCutoffFactor_clamped_contDiff (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    (a : ℝ) (ha : 0 < a) : ContDiff ℝ ∞ (fun u => rescaledCutoffFactor ρ p a (max u 0)) := by
  rw [contDiff_iff_contDiffAt]; intro u
  by_cases hu : 0 < u
  · refine (rescaledCutoffFactor_contDiffAt ρ p hρ hp a ha u hu).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [max_eq_left hv.le]
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hu' : u < 5 * ρ / 8 := by linarith
    filter_upwards [Iio_mem_nhds hu'] with v hv
    have h : max v 0 ≤ 5 * ρ / 8 := max_le hv.le (by positivity)
    rw [rescaledCutoffFactor, if_pos (by linarith), hp.vanish_small _ (le_max_right _ _) h,
      zero_div, neg_zero, Real.exp_zero]
theorem cutoffFactor_clamped_contDiff (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p) :
    ContDiff ℝ ∞ (fun u => cutoffFactor ρ p (max u 0)) := by
  simpa [rescaledCutoffFactor, cutoffFactor] using rescaledCutoffFactor_clamped_contDiff ρ p hρ hp 1 one_pos
theorem rescaledCutoffFactor_norm_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (fun v : E => rescaledCutoffFactor ρ p a ‖v‖) := by
  rw [contDiff_iff_contDiffAt]; intro v
  open Classical in rcases Decidable.em (v = 0) with rfl | hv
  · have hev : (fun v : E => rescaledCutoffFactor ρ p a ‖v‖) =ᶠ[𝓝 0] fun _ => 1 := by
      have : Metric.ball (0 : E) (5 * ρ / 8) ∈ 𝓝 (0 : E) := Metric.ball_mem_nhds _ (by positivity)
      filter_upwards [this] with z hz
      have h1 : ‖z‖ < 5 * ρ / 8 := by simpa using hz
      have h2 : ‖z‖ < ρ := by linarith
      simp [rescaledCutoffFactor, h2, hp.vanish_small _ (norm_nonneg z) h1.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (rescaledCutoffFactor_contDiffAt ρ p hρ hp a ha ‖v‖ (norm_pos_iff.mpr hv)).comp v (contDiffAt_norm ℝ hv)
theorem _root_.YangMills.Construction.ColdStepAtMirrorFrames.quaternionCutoffSmoothBounded_holds :
    QuaternionCutoffSmoothBounded := fun ρ p hρ hp => by
  have hs : ContDiff ℝ ∞ (fun v : ℍ[ℝ] => cutoffFactor ρ p ‖v‖) := by
    simpa [rescaledCutoffFactor, cutoffFactor] using rescaledCutoffFactor_norm_contDiff (E := ℍ[ℝ]) ρ p hρ hp 1 one_pos
  refine ⟨hs, fun j => ?_⟩
  have hcs : HasCompactSupport (fun v : ℍ[ℝ] => cutoffFactor ρ p ‖v‖) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℍ[ℝ]) ρ) fun v hv => ?_
    suffices h1 : ¬ ‖v‖ < ρ by simp [cutoffFactor, h1]
    · exact fun h => hv (by simpa using h.le)
  have hcont : Continuous (iteratedFDeriv ℝ j (fun v : ℍ[ℝ] => cutoffFactor ρ p ‖v‖)) :=
    hs.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)
  exact hcont.bounded_above_of_compact_support (hcs.iteratedFDeriv j)
end YangMills.Construction.QuaternionCutoff
