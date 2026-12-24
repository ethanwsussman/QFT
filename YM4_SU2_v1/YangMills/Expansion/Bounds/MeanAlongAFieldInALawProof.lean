import Mathlib.Analysis.InnerProductSpace.Calculus
import YangMills.Polymers.Bounds.SumOfTheWeightsAboutACell
import YangMills.Polymers.Frames.MirrorOfAMovedTopForm
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace
namespace YangMills.Construction.BondIntegration
open MeasureTheory ColdStepAtMirrorFrames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {p : ℝ → ℝ}
theorem hasDerivAt_norm_add_smul {v e : BondVector} (hv : v ≠ 0) :
    HasDerivAt (fun τ : ℝ => ‖v + τ • e‖) (‖v‖⁻¹ * ⟪v, e⟫) 0 := by
  have hl : HasDerivAt (fun τ : ℝ => v + τ • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
  have hp := norm_pos_iff.mpr hv
  have hsq : HasDerivAt (fun τ : ℝ => ‖v + τ • e‖ ^ 2) (2 * ⟪v, e⟫) 0 := by simpa using hl.norm_sq
  have hs := hsq.sqrt (by simpa using pow_ne_zero 2 hp.ne')
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at hs; exact hs.congr_deriv (by field_simp)
theorem radialCutoffSlope_self (p : ℝ → ℝ) (v : BondVector) : radialCutoffSlope p v v = ‖v‖ * deriv p ‖v‖ := by
  rw [radialCutoffSlope, real_inner_self_eq_norm_sq, mul_assoc, sq, ← mul_assoc ‖v‖⁻¹, inv_mul_mul_self, mul_comm]

theorem hasDerivAt_cutoffFactor_line (hρ : 0 < ρ) (hp : IsCutoff ρ p) {v : BondVector} (hv : ‖v‖ < ρ) (e : BondVector) :
    HasDerivAt (fun τ : ℝ => cutoffFactor ρ p ‖v + τ • e‖)
      (-(cutoffFactor ρ p ‖v‖ * radialCutoffSlope p v e)) 0 := by
  have hc : Continuous fun τ : ℝ => ‖v + τ • e‖ := by fun_prop
  have hderiv : HasDerivAt (fun τ : ℝ => p ‖v + τ • e‖) (radialCutoffSlope p v e) 0 := by
    by_cases h0 : v = 0
    · subst v
      have hlt : ∀ᶠ τ in nhds (0 : ℝ), ‖(0 : BondVector) + τ • e‖ < 5 * ρ / 8 :=
        hc.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
      have hz : (fun τ : ℝ => p ‖(0 : BondVector) + τ • e‖) =ᶠ[nhds 0] fun _ => 0 :=
        hlt.mono fun τ hτ => hp.vanish_small _ (norm_nonneg _) hτ.le
      simpa [radialCutoffSlope] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz
    · have hpos := norm_pos_iff.mpr h0
      have hs : HasDerivAt p (deriv p ‖v‖) ‖v + (0 : ℝ) • e‖ := by
        simpa using ((hp.smooth.contDiffAt (Ico_mem_nhds hpos hv)).differentiableAt (by simp)).hasDerivAt
      rw [radialCutoffSlope, mul_assoc]; exact hs.comp (0 : ℝ) (hasDerivAt_norm_add_smul (e := e) h0)
  have hev : (fun τ : ℝ => cutoffFactor ρ p ‖v + τ • e‖) =ᶠ[nhds 0]
      fun τ => Real.exp (-(p ‖v + τ • e‖)) := by
    have hlt : ∀ᶠ τ in nhds (0 : ℝ), ‖v + τ • e‖ < ρ :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using hv)
    filter_upwards [hlt] with τ hτ
    rw [cutoffFactor, if_pos hτ]
  refine HasDerivAt.congr_deriv (hderiv.neg.exp.congr_of_eventuallyEq hev :) ?_
  simp only [Pi.neg_apply, zero_smul, add_zero, cutoffFactor, if_pos hv]; ring
theorem add_smul_bondVariation_apply (η : BondField ι) (b : ι) (e : BondVector) (τ : ℝ) (b' : ι) :
    (η + τ • bondVariation b e) b' = if b' = b then η b + τ • e else η b' := by
  by_cases h : b' = b <;> simp [bondVariation, h, Pi.single_apply]
theorem hasDerivAt_along_bond {H : BondField ι → ℝ} {η : BondField ι} (hH : DifferentiableAt ℝ H η)
    (b : ι) (e : BondVector) : HasDerivAt (fun τ : ℝ => H (η + τ • bondVariation b e))
    (fderiv ℝ H η (bondVariation b e)) 0 := hH.hasFDerivAt.hasLineDerivAt (bondVariation b e)

theorem hasDerivAt_ballDensity_line (hρ : 0 < ρ) (hp : IsCutoff ρ p) {Ψ : BondField ι → ℝ} {η : BondField ι}
    (hη : ∀ b, ‖η b‖ < ρ) (hΨ : DifferentiableAt ℝ Ψ η) (b : ι) (e : BondVector) :
    HasDerivAt (fun τ : ℝ => ballDensity (cutoffFactor ρ p) Ψ (η + τ • bondVariation b e))
      (-(ballDensity (cutoffFactor ρ p) Ψ η * (fderiv ℝ Ψ η (bondVariation b e) + radialCutoffSlope p (η b) e))) 0 := by
  set rest : ℝ := ∏ b' ∈ Finset.univ.erase b, cutoffFactor ρ p ‖η b'‖ with hrest
  have hprod (τ : ℝ) : radialWeightProd (cutoffFactor ρ p) (η + τ • bondVariation b e) =
      cutoffFactor ρ p ‖η b + τ • e‖ * rest := by
    rw [radialWeightProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), add_smul_bondVariation_apply]
    simp only [if_true, hrest]; congr 1
    refine Finset.prod_congr rfl fun b' hb' => ?_
    rw [add_smul_bondVariation_apply, if_neg (Finset.ne_of_mem_erase hb')]
  have hprod0 : radialWeightProd (cutoffFactor ρ p) η = cutoffFactor ρ p ‖η b‖ * rest := by simpa using hprod 0
  have h2 := (hasDerivAt_along_bond hΨ b e).neg.exp
  have h3 := ((hasDerivAt_cutoffFactor_line hρ hp (hη b) e).mul_const rest).mul h2
  simp only [ballDensity, hprod, hprod0]; refine HasDerivAt.congr_deriv h3 ?_
  simp only [Pi.neg_apply, zero_smul, add_zero]; ring
end YangMills.Construction.BondIntegration

open MeasureTheory YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.BondIntegration
namespace AlongField
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {p : ℝ → ℝ}
theorem contDiff_ballDensity (hR : CutoffFactorIsRadialCutoff) (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    {Ψ : BondField ι → ℝ} (hΨ : ContDiff ℝ 1 Ψ) : ContDiff ℝ 1 (ballDensity (cutoffFactor ρ p) Ψ) :=
  contDiff_ballDensity_of_contDiff_norm (by
    simpa only [max_eq_left (norm_nonneg _)] using (hR ρ p hρ hp).contDiff_norm hρ) hΨ
/-- The cutoff density and its gradient vanish on the boundary, where the
radial logarithmic derivative need not be continuous. -/
theorem fderiv_ballDensity_bond (hR : CutoffFactorIsRadialCutoff) (hρ : 0 < ρ)
    (hp : IsCutoff ρ p) {Ψ : BondField ι → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (η : BondField ι) (b : ι) (e : BondVector) :
    fderiv ℝ (ballDensity (cutoffFactor ρ p) Ψ) η (bondVariation b e) =
      -(ballDensity (cutoffFactor ρ p) Ψ η * (bondPartialDeriv Ψ b η e + radialCutoffSlope p (η b) e)) := by
  by_cases h : ∀ b, ‖η b‖ < ρ
  · exact (hasDerivAt_along_bond ((contDiff_ballDensity hR hρ hp hΨ).differentiable one_ne_zero η) b e).unique
      (hasDerivAt_ballDensity_line hρ hp h (hΨ.differentiable one_ne_zero η) b e)
  · have h0 : ballDensity (cutoffFactor ρ p) Ψ η = 0 := CutoffExpectation.density_eq_zero_off h
    have hmin : IsLocalMin (ballDensity (cutoffFactor ρ p) Ψ) η :=
      Filter.Eventually.of_forall fun ζ => h0.symm ▸ CutoffExpectation.density_nonneg ρ p Ψ ζ
    simp [hmin.fderiv_eq_zero, h0]
end AlongField

open AlongField in
/-- Both test functions in the field covariance identity are smooth on the
closed balls. Multiplication by the cutoff density gives global compact support. -/
theorem integrationByPartsAlongField (hR : CutoffFactorIsRadialCutoff) : integrationByPartsAlongFieldStatement := by
  intro ι _ _ ρ p Ψ G b z hρ hp hΨ hG hz; let W := ballDensity (cutoffFactor ρ p) Ψ
  have hw : ContDiff ℝ 1 W := contDiff_ballDensity hR hρ hp hΨ
  have hc : HasCompactSupport W :=
    hasCompactSupport_ballDensity_of_zero hρ.le fun _ ht => by simp [cutoffFactor, not_lt_of_ge ht]
  have off (η : BondField ι) (h : ¬ ∀ b, ‖η b‖ ≤ ρ) : W =ᶠ[nhds η] fun _ => 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp h; have hp : Continuous fun ζ : BondField ι => ζ i := continuous_apply i
    filter_upwards [hp.norm.continuousAt.eventually_const_lt (lt_of_not_ge hi)]
      with ζ hζ using CutoffExpectation.density_eq_zero_off (fun hh => hζ.not_ge (hh i).le)
  have hu : ContDiff ℝ 1 (G * W) := by
    refine contDiff_iff_contDiffAt.mpr fun η => ?_; by_cases h : ∀ b, ‖η b‖ ≤ ρ
    · exact (hG η h).mul hw.contDiffAt
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ((off η h).mono fun ζ hz => by simp [hz])
  have hzs (η) (hη : η ∈ tsupport (G * W)) : ContDiffAt ℝ 1 z (η b) := by
    apply hz; by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (off η fun he => h (he b)) (tsupport_mul_subset_right hη)
  obtain ⟨hi, he⟩ := bondDivergence_of_hasCompactSupport b hzs hu hc.mul_left
  let d := fieldDerivative b z G; let s := fun η => G η * fieldScore p Ψ b z η
  have hd : Integrable (d * W) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun η => ?_) hc.mul_left
    by_cases h : ∀ b, ‖η b‖ ≤ ρ
    · have ha := (hG η h).fderiv_right (m := 0) (by simp)
      have hv : ContinuousAt (fun ζ : BondField ι => bondVariation b (z (ζ b))) η :=
        (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b).continuous.continuousAt.comp
          ((hz _ (h b)).continuousAt.comp (f := fun ξ : BondField ι => ξ b) (continuous_apply b).continuousAt)
      exact (ha.continuousAt.clm_apply hv).mul hw.continuous.continuousAt
    · exact (continuousAt_const (y := (0 : ℝ))).congr ((off η h).mono fun ζ hz => by simp [hz])
  have hprod (η : BondField ι) : fderiv ℝ (G * W) η (bondVariation b (z (η b))) + bondDivergence z (η b) * (G * W) η =
        d η * W η - s η * W η := by
    by_cases h : ∀ b, ‖η b‖ ≤ ρ
    · rw [fderiv_mul ((hG η h).differentiableAt one_ne_zero) (hw.differentiable one_ne_zero η)]
      simp only [W, d, s, fieldDerivative, fieldScore, bondPartialDeriv, Pi.mul_apply, _root_.smul_apply,
        _root_.add_apply, smul_eq_mul, fderiv_ballDensity_bond hR hρ hp hΨ]
      ring
    · have hz : G * W =ᶠ[nhds η] fun _ => 0 := (off η h).mono fun ζ hζ => by simp [hζ]
      simp [hz.fderiv_eq, (off η h).eq_of_nhds]
  simp only [hprod] at hi he
  have hs : Integrable (s * W) := by
    have h : Integrable (d * W - s * W) := hi; simpa only [sub_sub_cancel] using hd.sub h
  exact ⟨hs, sub_eq_zero.mp ((integral_sub hd hs).symm.trans he)⟩
end YangMills.Construction.BondIntegration
