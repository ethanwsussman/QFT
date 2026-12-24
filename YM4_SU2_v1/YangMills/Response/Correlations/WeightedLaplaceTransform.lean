import Mathlib
open MeasureTheory Set
namespace YangMills.Construction.Cumulants.LaplaceTransform
section FiniteMeasure
variable {𝕜 : Type*} [RCLike 𝕜] {W : Type*} [MeasurableSpace W] {ν : Measure W}
  [IsFiniteMeasure ν] {P : Type*} [Fintype P] {X : P → W → 𝕜}
/-- Weighted exponential integral on a finite measure for real or complex coordinates. -/
noncomputable def finiteWeightedLaplace (ν : Measure W) (X : P → W → 𝕜) (Z : W → 𝕜) (t : P → 𝕜) : 𝕜 :=
  ∫ w, Z w * NormedSpace.exp (∑ p, t p * X p w) ∂ν
private theorem measurable_exp_pairing (hXm : ∀ p, Measurable (X p)) (t : P → 𝕜) : Measurable fun w =>
    NormedSpace.exp (∑ p, t p * X p w) := (NormedSpace.exp_continuous (𝔸 := 𝕜)).measurable.comp
    (Finset.measurable_sum _ fun p _ => measurable_const.mul (hXm p))
private theorem norm_scalar_exp_le (x : 𝕜) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, NormedSpace.exp_eq_tsum_div]
  simpa only [norm_div, norm_pow, RCLike.norm_natCast] using
    norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_div_summable x)
omit [MeasurableSpace W] in
private theorem norm_exp_pairing_le {C : P → ℝ} (hC : ∀ p w, ‖X p w‖ ≤ C p) {R : ℝ}
    {t : P → 𝕜} (ht : ‖t‖ ≤ R) (w : W) : ‖NormedSpace.exp (∑ p, t p * X p w)‖ ≤ Real.exp (∑ p, R * C p) := by
  refine (norm_scalar_exp_le _).trans (Real.exp_le_exp.2 (norm_sum_le_of_le _ fun p _ => ?_))
  exact norm_mul_le_of_le ((norm_le_pi_norm t p).trans ht) (hC p w)
theorem integrable_finiteWeightedLaplace {C : P → ℝ} (hXm : ∀ p, Measurable (X p))
    (hC : ∀ p w, ‖X p w‖ ≤ C p) {Z : W → 𝕜} (hZm : Measurable Z) {D : ℝ} (hZ : ∀ w, ‖Z w‖ ≤ D) (t : P → 𝕜) :
    Integrable (fun w => Z w * NormedSpace.exp (∑ p, t p * X p w)) ν := by
  refine Integrable.of_bound (hZm.mul (measurable_exp_pairing hXm t)).aestronglyMeasurable
    (D * Real.exp (∑ p, ‖t‖ * C p)) (ae_of_all _ fun w => ?_)
  exact norm_mul_le_of_le (hZ w) (norm_exp_pairing_le hC le_rfl w)
theorem hasFDerivAt_finiteWeightedLaplace {C : P → ℝ} (hXm : ∀ p, Measurable (X p))
    (hC : ∀ p w, ‖X p w‖ ≤ C p) {Z : W → 𝕜} (hZm : Measurable Z) {D : ℝ} (hZ : ∀ w, ‖Z w‖ ≤ D) (x₀ : P → 𝕜) :
    HasFDerivAt (finiteWeightedLaplace ν X Z) (∑ p, finiteWeightedLaplace ν X (fun w => Z w * X p w) x₀ •
    (ContinuousLinearMap.proj p : (P → 𝕜) →L[𝕜] 𝕜)) x₀ := by
  let e : P → ((P → 𝕜) →L[𝕜] 𝕜) := fun p => ContinuousLinearMap.proj p
  let F' : (P → 𝕜) → W → ((P → 𝕜) →L[𝕜] 𝕜) := fun t w => ∑ p, (Z w * X p w * NormedSpace.exp (∑ j, t j * X j w)) • e p
  have hZXb (p w) : ‖Z w * X p w‖ ≤ D * C p := norm_mul_le_of_le (hZ w) (hC p w)
  have hI : ∀ p, Integrable (fun w => Z w * X p w * NormedSpace.exp (∑ j, x₀ j * X j w)) ν := fun p =>
    integrable_finiteWeightedLaplace hXm hC (hZm.mul (hXm p)) (hZXb p) x₀
  have hint : ∫ w, F' x₀ w ∂ν = ∑ p, finiteWeightedLaplace ν X (fun w => Z w * X p w) x₀ • e p := by
    simp only [F']; rw [integral_finsetSum _ fun p _ => (hI p).smul_const _]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [integral_smul_const]; rfl
  have hdiff (w : W) (t : P → 𝕜) :
      HasFDerivAt (fun s : P → 𝕜 => Z w * NormedSpace.exp (∑ p, s p * X p w)) (F' t w) t := by
    have hA : HasFDerivAt (fun s : P → 𝕜 => ∑ p, s p * X p w) (∑ p, X p w • e p) t := by
      convert ((∑ p, X p w • e p).hasFDerivAt (x := t)) using 1
      ext s; simp [e, mul_comm]
    have h := (_root_.hasDerivAt_exp.comp_hasFDerivAt t hA).const_mul (Z w)
    suffices hF : F' t w = Z w • NormedSpace.exp (∑ p, t p * X p w) • ∑ p, X p w • e p by rwa [hF]
    simp only [F', Finset.smul_sum, smul_smul]; refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; ring
  have hbound (w) (t) (ht : t ∈ Metric.ball x₀ 1) : ‖F' t w‖ ≤
      ∑ p, D * C p * Real.exp (∑ j, (‖x₀‖ + 1) * C j) * ‖e p‖ := norm_sum_le_of_le _ fun p _ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (norm_mul_le_of_le (hZXb p w) (norm_exp_pairing_le hC (norm_lt_of_mem_ball ht).le w)) (norm_nonneg _)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (𝕜 := 𝕜)
    (F := fun (t : P → 𝕜) w => Z w * NormedSpace.exp (∑ p, t p * X p w)) (F' := F')
    (x₀ := x₀) (s := Metric.ball x₀ 1)
    (bound := fun _ => ∑ p, D * C p * Real.exp (∑ j, (‖x₀‖ + 1) * C j) * ‖e p‖) (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun t =>
      (hZm.mul (measurable_exp_pairing hXm t)).aestronglyMeasurable)
    (integrable_finiteWeightedLaplace hXm hC hZm hZ x₀)
    (by
      dsimp only [F']
      exact Finset.aestronglyMeasurable_fun_sum _ fun p _ =>
        (hI p).aestronglyMeasurable.smul_const _)
    (ae_of_all _ hbound) (integrable_const _) (ae_of_all _ fun w t _ => hdiff w t)
  rwa [hint] at key
theorem contDiff_finiteWeightedLaplace {C : P → ℝ} (hXm : ∀ p, Measurable (X p)) (hC : ∀ p w, ‖X p w‖ ≤ C p) (k : ℕ) :
    ∀ (Z : W → 𝕜), Measurable Z → (∃ D, ∀ w, ‖Z w‖ ≤ D) → ContDiff 𝕜 k (finiteWeightedLaplace ν X Z) := by
  induction k with
  | zero =>
    rintro Z hZm ⟨D, hZ⟩
    have hcont : Continuous (finiteWeightedLaplace ν X Z) := continuous_iff_continuousAt.2 fun t =>
      (hasFDerivAt_finiteWeightedLaplace hXm hC hZm hZ t).continuousAt
    simpa using show ContDiff 𝕜 0 (finiteWeightedLaplace ν X Z) from contDiff_zero.2 hcont
  | succ k ih =>
    rintro Z hZm ⟨D, hZ⟩; push_cast
    refine contDiff_succ_iff_hasFDerivAt.mpr ⟨fun t => ∑ p, finiteWeightedLaplace ν X (fun w => Z w * X p w) t •
      (ContinuousLinearMap.proj p : (P → 𝕜) →L[𝕜] 𝕜), ?_, hasFDerivAt_finiteWeightedLaplace hXm hC hZm hZ⟩
    refine ContDiff.sum fun p _ => ContDiff.fun_smul (ih _ (hZm.mul (hXm p)) ⟨D * C p, fun w => ?_⟩) contDiff_const
    exact norm_mul_le_of_le (hZ w) (hC p w)
end FiniteMeasure
end YangMills.Construction.Cumulants.LaplaceTransform
