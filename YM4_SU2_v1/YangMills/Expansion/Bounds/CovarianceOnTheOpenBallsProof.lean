import YangMills.Polymers.Bounds.CovarianceOnTheOpenBalls
import YangMills.Polymers.Contours.LawsOnProductsOfBalls
import YangMills.Response.Contours.SecondMomentOfAConvexLawProof
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
open MeasureTheory Filter Topology
namespace YangMills.Construction.ConvexObservables.OpenBallCovariance
open ColdStepAtMirrorFrames
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Dilation converges in expectation for every integrable observable. Moving the
dilation to the continuous density leaves the observable fixed. -/
theorem tendsto_ballExpectation_smul {r : ℝ → ℝ} {Ψ : BondField ι → ℝ} (hcont : Continuous (ballDensity r Ψ)) {C : ℝ}
    (hdom : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ ζ, ballDensity r Ψ (t⁻¹ • ζ) ≤ C * ballDensity r Ψ ζ)
    (hnn : ∀ η, 0 ≤ ballDensity r Ψ η) {φ : BondField ι → ℝ} (hi : Integrable fun η => φ η * ballDensity r Ψ η) :
    Tendsto (fun t : ℝ => ballExpectation r Ψ fun η => φ (t • η)) (𝓝[<] 1) (𝓝 (ballExpectation r Ψ φ)) := by
  set D := ballDensity r Ψ
  let n := Module.finrank ℝ (BondField ι)
  have hdct : Tendsto (fun t : ℝ => ∫ ζ, φ ζ * D (t⁻¹ • ζ)) (𝓝[<] 1) (𝓝 (∫ ζ, φ ζ * D ζ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ζ => C * |φ ζ * D ζ|)
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      have hm : Measurable fun ζ => D (t⁻¹ • ζ) / D ζ :=
        (hcont.measurable.comp (measurable_const_smul _)).div hcont.measurable
      refine (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable).congr (ae_of_all _ fun ζ => ?_)
      change φ ζ * D ζ * (D (t⁻¹ • ζ) / D ζ) = φ ζ * D (t⁻¹ • ζ)
      by_cases hz : D ζ = 0
      · have hz' : D (t⁻¹ • ζ) = 0 :=
          le_antisymm ((hdom t ht.1 ht.2.le ζ).trans_eq (by change C * D ζ = 0; rw [hz, mul_zero])) (hnn _)
        simp [hz, hz']
      · rw [mul_assoc, mul_div_cancel₀ _ hz]
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      refine ae_of_all _ fun ζ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hnn (t⁻¹ • ζ)), abs_of_nonneg (hnn ζ), mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hdom t ht.1 ht.2.le ζ) (abs_nonneg _)
    · exact hi.abs.const_mul C
    · refine ae_of_all _ fun ζ => ?_; apply Tendsto.const_mul
      refine (hcont.tendsto ζ).comp (show Tendsto (fun t : ℝ => t⁻¹ • ζ) (𝓝[<] 1) (𝓝 ζ) from ?_)
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : ContinuousAt (fun t : ℝ => t⁻¹ • ζ) 1 := (continuousAt_inv₀ one_ne_zero).smul continuousAt_const
      simpa only [inv_one, one_smul] using hc.tendsto
  have hfac : Tendsto (fun t : ℝ => |(t ^ n)⁻¹|) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => |(t ^ n)⁻¹|) 1 := ((continuousAt_id.pow n).inv₀ (by simp)).abs
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds; simpa only [one_pow, inv_one, abs_one] using hc.tendsto
  have hlim := (hfac.mul hdct).div_const (∫ ζ, D ζ); rw [one_mul] at hlim
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
  unfold ballExpectation
  have e := Measure.integral_comp_smul volume (fun ζ => φ ζ * D (t⁻¹ • ζ)) t
  simp only [inv_smul_smul₀ ht.1.ne', smul_eq_mul] at e; exact congrArg (fun a => a / ∫ ζ, D ζ) e.symm
theorem exists_contDiff_extension_smul {ρ t : ℝ} (hρ : 0 < ρ) (ht0 : 0 < t) (ht1 : t < 1)
    {f : BondField ι → ℝ} (hf : ContDiffOn ℝ 1 f {η | ∀ b, ‖η b‖ < ρ}) :
    ∃ F : BondField ι → ℝ, ContDiff ℝ 1 F ∧ ∀ η, (∀ b, ‖η b‖ < ρ) →
      F η = f (t • η) ∧ ∀ b, bondGradNorm F b η = t * bondGradNorm f b (t • η) := by
  let U := (fun η : BondField ι => t • η) ⁻¹' openPolyball ι ρ
  have hop : IsOpen U := (LocalCalculus.isOpen_openPolyball hρ).preimage (continuous_const_smul t)
  have hin (η : BondField ι) (hη : ∀ b, ‖η b‖ ≤ ρ) : η ∈ U := fun b => by
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_left (hη b) ht0.le).trans_lt (mul_lt_of_lt_one_left hρ ht1)
  have hc : ContDiffOn ℝ 1 (fun η : BondField ι => f (t • η)) U :=
    hf.comp (contDiff_const_smul t).contDiffOn (Set.mapsTo_preimage _ _)
  obtain ⟨F, hF, h⟩ := BallExtensions.contDiffExtensionNearBalls_holds ι ρ 1 _ U hρ hop hin hc
  refine ⟨F, hF, fun η hη => ?_⟩; have hev := h η fun b => (hη b).le
  refine ⟨hev.eq_of_nhds, fun b => ?_⟩; unfold bondGradNorm
  rw [hev.fderiv_eq, fderiv_comp_smul, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_of_nonneg ht0.le]
theorem covarianceOpenBalls (hCov : BallCovarianceBound)
    (hLaw : normalizedBallLawIsProbabilityStatement) : covarianceOpenBallsStatement := by
  intro ι _ _ ρ m κ d Ψ K p hρ hm hκ hcut hd hconv f g hf hg hf2 hg2 hdf hdg
  have hΨ : Continuous Ψ := hconv.smooth.continuous
  obtain ⟨hprob, -, hiff, hae, -, hnn, -, -, -, hsupp, hanti⟩ := hLaw ι ρ p Ψ hρ hcut hΨ
  set r := cutoffFactor ρ p with hr; set O : Set (BondField ι) := {η | ∀ b, ‖η b‖ < ρ} with hO
  set ν := normalizedBallLaw r Ψ with hν
  have hs : ∀ η, ballDensity r Ψ η ≠ 0 → ∀ b, ‖η b‖ < ρ := fun η h => (hsupp η).mp h
  have hOo : IsOpen O := LocalCalculus.isOpen_openPolyball hρ
  have haes : ∀ {φ : BondField ι → ℝ}, ContinuousOn φ O → AEStronglyMeasurable φ ν :=
    fun hf => aestronglyMeasurable_of_continuousOn_ae_open hOo hae hf
  have hfl := (memLp_two_iff_integrable_sq (haes hf.continuousOn)).2 hf2
  have hgl := (memLp_two_iff_integrable_sq (haes hg.continuousOn)).2 hg2
  have hfg : Integrable (fun η => f η * g η) ν := hfl.integrable_mul hgl
  obtain ⟨B, hB⟩ : ∃ B, ∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → |Ψ η| ≤ B := by
    exact (isCompact_bondField_le ρ).exists_bound_of_continuousOn hΨ.continuousOn
  have hdom (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (ζ) :
      ballDensity r Ψ (t⁻¹ • ζ) ≤ Real.exp (2 * B) * ballDensity r Ψ ζ := by
    by_cases hz : ballDensity r Ψ (t⁻¹ • ζ) = 0
    · exact le_of_eq_of_le hz (mul_nonneg (Real.exp_pos _).le (hnn ζ))
    have hin := hs _ hz
    have hle (b) : ‖ζ b‖ ≤ ‖(t⁻¹ • ζ) b‖ := by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le]
      nlinarith [((one_le_inv₀ ht).mpr ht1 : 1 ≤ t⁻¹), norm_nonneg (ζ b)]
    have hζ (b) : ‖ζ b‖ < ρ := lt_of_le_of_lt (hle b) (hin b)
    have h1 : ∏ b, r ‖(t⁻¹ • ζ) b‖ ≤ ∏ b, r ‖ζ b‖ := by
      exact Finset.prod_le_prod₀ (fun b _ => (hcut.cutoffFactor_nonneg_le_one (norm_nonneg ((t⁻¹ • ζ) b))).1)
        (fun b _ => hanti _ _ (norm_nonneg _) (hle b))
    have hb1 := hB (t⁻¹ • ζ) fun b => (hin b).le; have hb2 := hB ζ fun b => (hζ b).le
    have h2 : Real.exp (-Ψ (t⁻¹ • ζ)) ≤ Real.exp (2 * B) * Real.exp (-Ψ ζ) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [abs_le.mp hb1, abs_le.mp hb2]
    have hr0 : 0 ≤ ∏ b, r ‖ζ b‖ := Finset.prod_nonneg fun b _ => (hcut.cutoffFactor_nonneg_le_one (norm_nonneg (ζ b))).1
    unfold ballDensity radialWeightProd
    rw [mul_left_comm (Real.exp (2 * B))]; exact mul_le_mul h1 h2 (Real.exp_pos _).le hr0
  have hcont : Continuous (ballDensity r Ψ) :=
    ConvexMeasures.LocalCovariance.continuous_ballDensity (cutoffFactor_isRadialCutoff ρ p hρ hcut) hΨ
  have hlim {φ : BondField ι → ℝ} (hi : Integrable φ ν) :=
    tendsto_ballExpectation_smul (φ := φ) hcont hdom hnn ((hiff _).mp hi)
  have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝[<] 1) (𝓝 1) := by
    have h := (continuous_pow 2 : Continuous fun t : ℝ => t ^ 2).tendsto 1
    simp only [one_pow] at h; exact h.mono_left nhdsWithin_le_nhds
  have hn (u : BondField ι → ℝ) (b : ι) (hi : Integrable (fun η => bondGradNorm u b η ^ 2) ν) :
    Tendsto (fun t : ℝ => Real.sqrt (t ^ 2 * ballExpectation r Ψ fun η => bondGradNorm u b (t • η) ^ 2))
    (𝓝[<] 1) (𝓝 (ballL2Norm r Ψ (bondGradNorm u b))) := by
    simpa only [one_mul] using! ((hsq.mul (hlim hi)).sqrt)
  refine le_of_tendsto_of_tendsto ((hlim hfg).sub ((hlim (hfl.integrable (by norm_num))).mul
      (hlim (hgl.integrable (by norm_num))))).abs
    (Tendsto.const_mul m⁻¹ (tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun b' _ =>
      ((hn f b (hdf b)).mul_const (Real.exp (-(κ * d b b')))).mul (hn g b' (hdg b')))) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
  obtain ⟨Ff, hFf, hFf'⟩ := exists_contDiff_extension_smul hρ ht.1 ht.2 hf
  obtain ⟨Fg, hFg, hFg'⟩ := exists_contDiff_extension_smul hρ ht.1 ht.2 hg
  have h := hCov ι ρ m κ d Ψ K p hρ hm hκ hcut hd hconv Ff Fg hFf hFg
  have e1 : ballExpectation r Ψ (fun η => Ff η * Fg η) = ballExpectation r Ψ fun η => f (t • η) * g (t • η) :=
    CutoffExpectation.ballExpectation_congr_on_ball fun η hη => by rw [(hFf' η hη).1, (hFg' η hη).1]
  have e2 : ballExpectation r Ψ Ff = ballExpectation r Ψ fun η => f (t • η) :=
    CutoffExpectation.ballExpectation_congr_on_ball fun η hη => (hFf' η hη).1
  have e3 : ballExpectation r Ψ Fg = ballExpectation r Ψ fun η => g (t • η) :=
    CutoffExpectation.ballExpectation_congr_on_ball fun η hη => (hFg' η hη).1
  have hgrad (u U : BondField ι → ℝ) (he : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ b,
    bondGradNorm U b η = t * bondGradNorm u b (t • η)) (b) : ballL2Norm r Ψ (bondGradNorm U b) =
    Real.sqrt (t ^ 2 * ballExpectation r Ψ fun η => bondGradNorm u b (t • η) ^ 2) := by
    unfold ballL2Norm; rw [← BallExpectation.const_mul]; congr 1
    exact CutoffExpectation.ballExpectation_congr_on_ball fun η hη => by rw [he η hη b, mul_pow]
  have e4 := hgrad f Ff (fun η hη => (hFf' η hη).2)
  have e5 := hgrad g Fg (fun η hη => (hFg' η hη).2)
  have h' : |ballCovariance r Ψ Ff Fg| ≤ m⁻¹ * ∑ b, ∑ b', ballL2Norm r Ψ (bondGradNorm Ff b) *
      Real.exp (-(κ * d b b')) * ballL2Norm r Ψ (bondGradNorm Fg b') := h
  simp only [ballCovariance, e1, e2, e3, e4, e5] at h'; exact h'
end YangMills.Construction.ConvexObservables.OpenBallCovariance
