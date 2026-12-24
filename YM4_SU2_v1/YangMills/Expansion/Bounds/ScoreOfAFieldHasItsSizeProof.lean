import YangMills.Expansion.Bounds.ObservablesInTheLawsBetweenProof
namespace YangMills.Construction.BondIntegration
open BlockAverages ColdStepAtMirrorFrames Interpolation
abbrev FieldScoreBoundAt (ρ : ℝ) (p : ℝ → ℝ) (Cr : ℕ → ℕ → ℕ → ℝ) (lam W : ℝ) (Cq : ℕ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x κ C A u : ℝ) (d : ι → ι → ℝ) (Ψ : BondField ι → ℝ) (b : ι)
          (z : BondVector → BondVector),
          1 ≤ x → 0 ≤ κ → 0 ≤ C → 0 ≤ A → 0 < u → IsPseudoMetricOnBonds d → ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) Ψ →
          HasUniformlyConvexLaw ρ lam x κ C d Ψ → (∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W) →
          (∀ (j q N : ℕ) (b' : ι), 1 ≤ j → 1 ≤ q →
            MeasureTheory.Integrable (fun η => |iteratedDeriv j p ‖η b'‖| ^ q * ballDensity (cutoffFactor ρ p) Ψ η) ∧
            ballExpectation (cutoffFactor ρ p) Ψ (fun η => |iteratedDeriv j p ‖η b'‖| ^ q) ≤ Cr j q N * (x ^ N)⁻¹) →
          (∀ (η : BondField ι) (e : BondVector), (∀ b, ‖η b‖ < ρ) → |bondPartialDeriv Ψ b η e| ≤ C * x * ‖e‖) →
          (∀ (η : BondField ι) (b' : ι) (e e' : BondVector), (∀ b, ‖η b‖ < ρ) →
            |secondDerivAlong Ψ η (bondVariation b e) (bondVariation b' e')| ≤ A * x * Real.exp (-(2 * κ * d b' b)) * ‖e‖ * ‖e'‖) →
          (∀ v : BondVector, ‖v‖ < ρ → ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) z v ∧ ‖z v‖ ≤ u ∧ ‖fderiv ℝ z v‖ ≤ u ∧
            ∀ e : BondVector, ‖e‖ = 1 → ‖fderiv ℝ (fun v' => fderiv ℝ z v' e) v‖ ≤ u) →
          ContDiffOn ℝ 1 (fieldScore p Ψ b z) {η | ∀ b, ‖η b‖ < ρ} ∧
          HasLocalSize ρ (cutoffFactor ρ p) Ψ Cq x κ (((W + 1) * (A + C + 3) + 1) * Real.sqrt x * u) (fun b' => d b' b) (fieldScore p Ψ b z)
def fieldScoreSizeStatement : Prop := ∀ (ρ : ℝ) (p : ℝ → ℝ) (Cr : ℕ → ℕ → ℕ → ℝ) (lam W : ℝ), 0 <
    ρ → IsCutoff ρ p → 0 < lam → 0 ≤ W → ∃ Cq : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ FieldScoreBoundAt ρ p Cr lam W Cq
end YangMills.Construction.BondIntegration
open scoped Classical
namespace YangMills.Construction.IteratedDerivative
open BlockAverages ColdStepAtMirrorFrames IteratedDerivative Interpolation BondIntegration
section FieldTerms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : BondField ι → ℝ} {U : BondVector → BondVector} {b b' : ι}
  {η : BondField ι}
omit [Fintype ι] in
theorem fieldDerivative_eq : fieldDerivative b U H = fun ζ => fderiv ℝ H ζ (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b (U (ζ b))) := rfl
theorem fieldDerivative_contDiffAt (hH : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) H η) (hU : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) U (η b)) :
    ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (fieldDerivative b U H) η := by
  have h1 : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (fderiv ℝ H) η := hH.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (fun ζ : BondField ι => U (ζ b)) η :=
    ContDiffAt.comp (g := U) (f := fun ζ : BondField ι => ζ b) η hU
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) b).contDiff.contDiffAt
  have h3 := (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b).contDiff.contDiffAt.comp η h2
  simpa only [fieldDerivative_eq, Function.comp_apply] using h1.clm_apply h3
theorem fderiv_fieldDerivative (hH : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) H η) (hU : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) U (η b))
    (v : BondField ι) : fderiv ℝ (fieldDerivative b U H) η v = (fderiv ℝ (fderiv ℝ H) η v) (bondVariation b (U (η b))) +
      fderiv ℝ H η (bondVariation b (fderiv ℝ U (η b) (v b))) := by
  have d1 : DifferentiableAt ℝ (fderiv ℝ H) η := (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have dU : DifferentiableAt ℝ U (η b) := hU.differentiableAt (by simp)
  have h2 : HasFDerivAt (fun ζ : BondField ι => U (ζ b))
      ((fderiv ℝ U (η b)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) b)) η :=
    HasFDerivAt.comp (g := U) (f := fun ζ : BondField ι => ζ b) η dU.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) b).hasFDerivAt
  have h3 := (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b).hasFDerivAt.comp η h2
  have h4 := d1.hasFDerivAt.clm_apply h3; rw [fieldDerivative_eq]
  change fderiv ℝ (fun ζ => fderiv ℝ H ζ (((ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b) ∘ fun ζ : BondField ι => U (ζ b)) ζ)) η v = _
  rw [h4.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.proj_apply, Function.comp]
  rw [add_comm]; rfl
end FieldTerms
end YangMills.Construction.IteratedDerivative

set_option linter.unusedSectionVars false
noncomputable section
open scoped RealInnerProductSpace Topology
namespace YangMills.Construction.BondIntegration
open BlockAverages ColdStepAtMirrorFrames Interpolation Estimates ConvexObservables MeasureTheory
namespace FieldScoreSize
section Radial
variable {ρ : ℝ} {p : ℝ → ℝ} {z : BondVector → BondVector}
def radialField (p : ℝ → ℝ) (z : BondVector → BondVector) (v : BondVector) : ℝ := radialCutoffSlope p v (z v)
theorem radialField_eventually_zero (hpow : cutoffDerivBoundsStatement) (hρ : 0 < ρ) (hp : IsCutoff ρ p) {v : BondVector}
    (hv : ‖v‖ < 5 * ρ / 8) : radialField p z =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hv] with v hv
  if h0 : v = 0 then simp [radialField, radialCutoffSlope, h0] else ?neg
  · have hu : 0 < ‖v‖ := norm_pos_iff.mpr h0; obtain ⟨-, h2, -⟩ := hpow ρ p hρ hp
    have h3 := h2 _ hu hv 1 le_rfl; rw [iteratedDeriv_one] at h3
    simp [radialField, radialCutoffSlope, h3]
theorem abs_radialField_le (v : BondVector) : |radialField p z v| ≤ |deriv p ‖v‖| * ‖z v‖ := by
  rw [radialField, radialCutoffSlope, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v (z v)) (by positivity : 0 ≤ ‖v‖⁻¹)).trans ?_
  rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) inv_mul_le_one
def cutoffConstant (ρ : ℝ) : ℝ := 16 / (5 * ρ) + 1
theorem radialField_bounds (hpow : cutoffDerivBoundsStatement) (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    {v : BondVector} {u : ℝ} (hv : ‖v‖ < ρ) (hu : 0 ≤ u)
    (hz : ContDiffAt ℝ 1 z v ∧ ‖z v‖ ≤ u ∧ ‖fderiv ℝ z v‖ ≤ u) : ContDiffAt ℝ 1 (radialField p z) v ∧
      ‖fderiv ℝ (radialField p z) v‖ ≤ (|iteratedDeriv 2 p ‖v‖| + cutoffConstant ρ * |iteratedDeriv 1 p ‖v‖|) * u := by
  unfold cutoffConstant; by_cases h1 : ‖v‖ < 5 * ρ / 8
  · have hz₀ := radialField_eventually_zero (z := z) hpow hρ hp h1
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hz₀, ?_⟩; rw [hz₀.fderiv_eq]
    simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity
  have hw : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) (not_lt.mp h1)
  have hN : ContDiffAt ℝ 1 (fun w : BondVector => ‖w‖) v := contDiffAt_norm ℝ (norm_pos_iff.mp hw)
  have hC : ContDiffAt ℝ 2 p ‖v‖ :=
    (hp.smooth.contDiffAt (Ico_mem_nhds hw hv)).of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top)
  have hD := hC.derivWithin (m := 1) (by norm_num)
  refine ⟨((hD.comp v hN).mul (hN.inv hw.ne')).mul (contDiffAt_id.inner ℝ hz.1), ?_⟩
  let n := fderiv ℝ (fun w : BondVector => ‖w‖) v
  have hnf : HasFDerivAt (fun w : BondVector => ‖w‖) n v := (hN.differentiableAt one_ne_zero).hasFDerivAt
  have hn : ‖n‖ = 1 := norm_fderiv_norm (hN.differentiableAt one_ne_zero)
  have ha : HasFDerivAt (fun w : BondVector => deriv p ‖w‖) (deriv (deriv p) ‖v‖ • n) v :=
    HasDerivAt.comp_hasFDerivAt v (hD.differentiableAt one_ne_zero).hasDerivAt hnf
  have hb : HasFDerivAt (fun w : BondVector => ‖w‖⁻¹) ((-(‖v‖ ^ 2)⁻¹) • n) v :=
    HasDerivAt.comp_hasFDerivAt v (hasDerivAt_inv hw.ne') hnf
  have hc : HasFDerivAt (fun w : BondVector => ⟪w, z w⟫) ((innerSL ℝ v).comp (fderiv ℝ z v) + innerSL ℝ (z v)) v := by
    refine ((hasFDerivAt_id v).inner ℝ (hz.1.differentiableAt one_ne_zero).hasFDerivAt :).congr_fderiv ?_
    ext e; simp [fderivInnerCLM_apply, real_inner_comm]
  have hL : HasFDerivAt (radialField p z) _ v := (ha.mul hb).mul hc
  rw [hL.fderiv, show iteratedDeriv 2 p ‖v‖ = deriv (deriv p) ‖v‖ by simp [iteratedDeriv_succ], iteratedDeriv_one]
  have hinv : ‖v‖⁻¹ ≤ 8 / (5 * ρ) := by rw [inv_le_comm₀ hw (by positivity), inv_div]; linarith [not_lt.mp h1]
  set A := deriv p ‖v‖; set B := deriv (deriv p) ‖v‖
  refine (norm_add_le _ _).trans ?_
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hw)]
  calc
    _ ≤ |A| * ‖v‖⁻¹ * (‖v‖ * ‖fderiv ℝ z v‖ + ‖z v‖) +
        (‖v‖ * ‖z v‖) * (|A| * (‖v‖ ^ 2)⁻¹ + ‖v‖⁻¹ * |B|) := by
      refine add_le_add (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity))
        (mul_le_mul (abs_real_inner_le_norm v (z v)) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity))
      · refine add_le_add ?_ (by rw [innerSL_apply_norm])
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [innerSL_apply_norm])
      · simp only [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hw),
          abs_of_pos (show 0 < (‖v‖ ^ 2)⁻¹ by positivity), le_refl]
    _ = (|B| + 2 * |A| * ‖v‖⁻¹) * ‖z v‖ + |A| * ‖fderiv ℝ z v‖ := by field_simp; ring
    _ ≤ (|B| + 2 * |A| * (8 / (5 * ρ))) * u + |A| * u := by
      have hzu := hz.2.1; have hdu := hz.2.2; gcongr
    _ = _ := by ring
end Radial
section Moments
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open WeightedResponses.SumBounds in
theorem momentBound_of_le_add {ρ : ℝ} {p : ℝ → ℝ} {Φ f f₁ f₂ : BondField ι → ℝ}
    (hL : BallLawFacts ρ p Φ) {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ContinuousOn f (openBondBall ι ρ)) (hle : ∀ η ∈ openBondBall ι ρ, |f η| ≤ |f₁ η| + |f₂ η|)
    (h1 : MomentBound (cutoffFactor ρ p) Φ f₁ q a) (h2 : MomentBound (cutoffFactor ρ p) Φ f₂ q b) :
    MomentBound (cutoffFactor ρ p) Φ f q (2 * (a + b)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hi := ((hL.integrable_iff _).2 h1.1).add ((hL.integrable_iff _).2 h2.1)
  refine MomentBound.of_ae_le hL.integral_eq hL.integrable_iff
    (aestronglyMeasurable_of_continuousOn hL hc) (hi.const_mul ((2 : ℝ) ^ m)) (hL.ae_mem_ball.mono fun η hη => ?_) ?_
  · exact (pow_le_pow_left₀ (abs_nonneg _) (hle η hη) _).trans
      (by simpa only [Nat.add_sub_cancel, Pi.add_apply] using add_pow_le (abs_nonneg (f₁ η)) (abs_nonneg (f₂ η)) (m + 1))
  change ballExpectation (cutoffFactor ρ p) Φ (fun η => 2 ^ m * (|f₁ η| ^ (m + 1) + |f₂ η| ^ (m + 1))) ≤ _
  rw [BallExpectation.const_mul ((2 : ℝ) ^ m), BallExpectation.add h1.1 h2.1, mul_pow]
  exact (mul_le_mul_of_nonneg_left
    ((add_le_add h1.2 h2.2).trans (pow_add_pow_le ha hb (by omega))) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ m)) (by positivity))
theorem momentBound_cutoff_deriv {ρ x : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ} (b : ι) (j q : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hj : 1 ≤ j) (hq : 1 ≤ q) {δ : ℝ} (hx : 0 < x) (hδ : x⁻¹ ≤ δ) (hrim : ∀ (j q N : ℕ), 1 ≤ j → 1 ≤ q →
      Integrable (fun η => |iteratedDeriv j p ‖η b‖| ^ q * ballDensity (cutoffFactor ρ p) Ψ η) ∧
      ballExpectation (cutoffFactor ρ p) Ψ (fun η => |iteratedDeriv j p ‖η b‖| ^ q) ≤ Cr j q N * (x ^ N)⁻¹) :
    MomentBound (cutoffFactor ρ p) Ψ (fun η => c * iteratedDeriv j p ‖η b‖) q (c * ((1 + |Cr j q q|) * δ)) := by
  obtain ⟨hi, hm⟩ := hrim j q q hj hq
  have e : (fun η : BondField ι => |c * iteratedDeriv j p ‖η b‖| ^ q) =
      fun η => c ^ q * |iteratedDeriv j p ‖η b‖| ^ q := funext fun η => by
    rw [abs_mul, abs_of_nonneg hc, mul_pow]
  refine ⟨?_, ?_⟩
  · refine (hi.const_mul (c ^ q)).congr (Filter.Eventually.of_forall fun η => ?_)
    exact (mul_assoc _ _ _).symm.trans
      (congrArg (fun t : ℝ => t * ballDensity (cutoffFactor ρ p) Ψ η) (congrFun e η).symm)
  rw [e, BallExpectation.const_mul (c ^ q), mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [mul_pow]
  refine hm.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg _)) (by omega)))
  · rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hδ _
end Moments
section Divergence
variable {z : BondVector → BondVector} {v : BondVector}
abbrev basisVector (i : Fin 3) : BondVector := EuclideanSpace.single i 1
theorem contDiffAt_bondDivergence (hz : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) z v) : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (bondDivergence z) v := by
  have h1 : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (fderiv ℝ z) v := hz.fderiv_right (by norm_num)
  unfold bondDivergence; refine ContDiffAt.sum fun i _ => ?_
  exact (EuclideanSpace.proj i : BondVector →L[ℝ] ℝ).contDiff.contDiffAt.comp v
    (h1.clm_apply (contDiffAt_const (c := basisVector i)))
theorem abs_proj_le_norm (i : Fin 3) (w : BondVector) : |(EuclideanSpace.proj i : BondVector →L[ℝ] ℝ) w| ≤ ‖w‖ := by
  simpa using PiLp.norm_apply_le w i
theorem abs_fderiv_bondDivergence_le {u : ℝ} (hz : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) z v)
    (hD : ∀ e : BondVector, ‖e‖ = 1 → ‖fderiv ℝ (fun v' => fderiv ℝ z v' e) v‖ ≤ u) (e : BondVector) :
    |fderiv ℝ (bondDivergence z) v e| ≤ 3 * u * ‖e‖ := by
  have d1 : DifferentiableAt ℝ (fderiv ℝ z) v := (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd : ∀ i : Fin 3, HasFDerivAt (fun v' => (EuclideanSpace.proj i : BondVector →L[ℝ] ℝ) (fderiv ℝ z v' (basisVector i)))
      ((EuclideanSpace.proj i : BondVector →L[ℝ] ℝ).comp (fderiv ℝ (fun v' => fderiv ℝ z v' (basisVector i)) v)) v := fun i =>
    (EuclideanSpace.proj i : BondVector →L[ℝ] ℝ).hasFDerivAt.comp v
      (d1.clm_apply (differentiableAt_const (basisVector i))).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i
  have e1 : fderiv ℝ (bondDivergence z) v = _ := hs.fderiv
  rw [e1]; simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]
  have hterm : ∀ i : Fin 3, |(EuclideanSpace.proj i : BondVector →L[ℝ] ℝ) (fderiv ℝ (fun v' => fderiv ℝ z v' (basisVector i)) v e)| ≤ u * ‖e‖ := by
    refine fun i => (abs_proj_le_norm i _).trans ((ContinuousLinearMap.le_opNorm _ e).trans ?_)
    exact mul_le_mul_of_nonneg_right (hD (basisVector i) (by simp [basisVector])) (norm_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  simp; linarith
end Divergence
section Along
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : BondField ι → ℝ} {U : BondVector → BondVector} {b : ι}
  {η : BondField ι}
theorem fderiv_comp_eval_apply {f : BondVector → ℝ} (hf : DifferentiableAt ℝ f (η b)) (u : BondField ι) :
    fderiv ℝ (fun ζ : BondField ι => f (ζ b)) η u = fderiv ℝ f (η b) (u b) := by
  have h := (HasFDerivAt.comp (g := f) (f := fun ζ : BondField ι => ζ b) η hf.hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) b).hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ fun ζ : BondField ι => ζ b) η u = _; exact h.symm ▸ (by rfl)
end Along
def radialConstant (ρ : ℝ) (Cr : ℕ → ℕ → ℕ → ℝ) (q : ℕ) : ℝ :=
  2 * ((1 + |Cr 2 q q|) + cutoffConstant ρ * (1 + |Cr 1 q q|))

theorem radialConstant_pos {ρ : ℝ} (hρ : 0 < ρ) (Cr : ℕ → ℕ → ℕ → ℝ) (q : ℕ) : 0 < radialConstant ρ Cr q := by
  unfold radialConstant cutoffConstant; positivity

-- The same radial estimates apply to the field score and, with the identity
-- field, the barrier observable. Retain a factor δ from the rim moments.
theorem radialMoments (hLaw : normalizedBallLawIsProbabilityStatement) (hpow : cutoffDerivBoundsStatement)
    {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x κ u δ v : ℝ} {C : ℕ → ℝ} {p : ℝ → ℝ}
    {Ψ : BondField ι → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ} {z : BondVector → BondVector}
    (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hΨ : Continuous Ψ) (hx : 1 ≤ x)
    (b : ι) (d : ι → ℝ) (hd : d b = 0) (hu : 0 ≤ u) (hδ : x⁻¹ ≤ δ)
    (hz : ∀ v : BondVector, ‖v‖ < ρ → ContDiffAt ℝ 1 z v ∧ ‖z v‖ ≤ u ∧ ‖fderiv ℝ z v‖ ≤ u)
    (hrim : ∀ (j q N : ℕ), 1 ≤ j → 1 ≤ q →
      Integrable (fun η => |iteratedDeriv j p ‖η b‖| ^ q * ballDensity (cutoffFactor ρ p) Ψ η) ∧
      ballExpectation (cutoffFactor ρ p) Ψ (fun η => |iteratedDeriv j p ‖η b‖| ^ q) ≤ Cr j q N * (x ^ N)⁻¹)
    (hscale : ∀ q, C q * v = radialConstant ρ Cr q * u * δ) :
    ContDiffOn ℝ 1 (fun η : BondField ι => radialField p z (η b)) {η | ∀ b, ‖η b‖ < ρ} ∧
    HasLocalSize ρ (cutoffFactor ρ p) Ψ C x κ v d (fun η => radialField p z (η b)) := by
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 ≤ δ := (inv_pos.mpr hx0).le.trans hδ
  let r := Real.sqrt x
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hx
  let C₂ := radialConstant ρ Cr
  let T₂ : BondField ι → ℝ := fun η => radialField p z (η b)
  let U := {η : BondField ι | ∀ b, ‖η b‖ < ρ}
  have hUo : IsOpen U := YangMills.isOpen_coordinateNorm_lt ρ
  have hrad (η : BondField ι) (hη : η ∈ U) := radialField_bounds hpow hρ hp (hη b) hu (hz _ (hη b))
  have onT₂ : ContDiffOn ℝ 1 T₂ U := fun η hη =>
    (ContDiffAt.comp (g := radialField p z) (f := fun ζ : BondField ι => ζ b) η (hrad η hη).1
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) b).contDiff.contDiffAt).contDiffWithinAt
  set c : ℝ := cutoffConstant ρ with hc
  have hc1 : 1 ≤ c := by
    have : 0 ≤ 16 / (5 * ρ) := by positivity
    simp only [hc, cutoffConstant]; linarith
  obtain ⟨hprob, hmean, hint, hball, -⟩ := hLaw ι ρ p Ψ hρ hp hΨ
  have hL : WeightedResponses.SumBounds.BallLawFacts ρ p Ψ := ⟨hprob, hmean, hint, hball⟩
  refine ⟨onT₂, fun η hη => (onT₂.contDiffAt (hUo.mem_nhds hη)).differentiableAt one_ne_zero, 0, fun q hq => ?_⟩
  have hvar (b' : ι) (e : BondVector) (he : ‖e‖ = 1) :
      ‖(bondVariation b' e : BondField ι) b‖ ≤ Real.exp (-(2 * κ * d b')) := by
    by_cases hb : b' = b
    · simp [hb, bondVariation, he, hd]
    · simpa [bondVariation, Pi.single_eq_of_ne (Ne.symm hb)] using (Real.exp_pos (-(2 * κ * d b'))).le
  have bound (w : ℝ) (hw : 0 ≤ w) (f : BondField ι → ℝ) (hf : ContinuousOn f U)
      (hb : ∀ η ∈ U, |f η| ≤ (|iteratedDeriv 2 p ‖η b‖| + c * |iteratedDeriv 1 p ‖η b‖|) * w) :
      MomentBound (cutoffFactor ρ p) Ψ f q (C₂ q * w * δ) := by
    have m₁ := momentBound_cutoff_deriv (Cr := Cr) b 2 q w hw (by norm_num) hq hx0 hδ hrim
    have m₂ := momentBound_cutoff_deriv (Cr := Cr) b 1 q (w * c) (by positivity) le_rfl hq hx0 hδ hrim
    rw [show C₂ q * w * δ =
        2 * (w * ((1 + |Cr 2 q q|) * δ) + w * c * ((1 + |Cr 1 q q|) * δ)) by
      unfold C₂ radialConstant c
      ring]
    refine momentBound_of_le_add hL hq (by positivity) (by positivity) hf (fun η hη => (hb η hη).trans_eq ?_) m₁ m₂
    rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (show 0 ≤ w * c by positivity)]; ring
  have hdT : ∀ η ∈ U, ∀ (b' : ι) (e : BondVector), fderiv ℝ T₂ η (bondVariation b' e) =
      fderiv ℝ (radialField p z) (η b) ((bondVariation b' e : BondField ι) b) := fun η hη b' e =>
    fderiv_comp_eval_apply ((hrad η hη).1.differentiableAt one_ne_zero) _
  have hcontP (b' : ι) : ContinuousOn (bondGradNorm T₂ b') U := by
    exact ((onT₂.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_comp continuousOn_const).norm
  rw [hscale q]; refine ⟨bound u hu _ (onT₂.continuousOn.sub continuousOn_const) (@fun η hη => ?_), fun b' => ?_⟩
  · rw [sub_zero, iteratedDeriv_one]
    refine (abs_radialField_le (p := p) (z := z) (η b)).trans (mul_le_mul ?_ (hz _ (hη b)).2.1
      (norm_nonneg _) (by positivity))
    exact (le_mul_of_one_le_left (abs_nonneg _) hc1).trans (le_add_of_nonneg_left (abs_nonneg _))
  · let E := Real.exp (-(2 * κ * d b'))
    rw [show C q * r * v * E = C₂ q * (r * u * E) * δ by
      calc C q * r * v * E = C q * v * (r * E) := by ring
        _ = _ := by rw [hscale q]; unfold C₂; ring]
    refine bound (r * u * E) (by positivity) _ (hcontP b') fun η hη => ?_
    rw [abs_of_nonneg (show 0 ≤ bondGradNorm T₂ b' η from norm_nonneg _)]; unfold bondGradNorm
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
    change ‖fderiv ℝ T₂ η (bondVariation b' e)‖ ≤ _; rw [hdT η hη]
    have h1 := (hrad η hη).2
    refine ((fderiv ℝ (radialField p z) (η b)).le_opNorm _).trans ?_; rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hr1) hu)) (hvar b' e he) (norm_nonneg _) (by positivity)
end FieldScoreSize
open FieldScoreSize in
theorem fieldScoreSizeStatement_holds (hSz : localSizeOfQuadraticBoundsStatement) (hpow : cutoffDerivBoundsStatement)
    (hLaw : normalizedBallLawIsProbabilityStatement) : fieldScoreSizeStatement := by
  intro ρ p Cr lam W hρ hp hlam hW; let C₂ := radialConstant ρ Cr
  have hC₂0 (q) : 0 ≤ C₂ q := (radialConstant_pos hρ Cr q).le
  have hM0 := lpMomentConstant_nonneg hlam hW hW; let Cs (q) := lpMomentConstant lam W W q + C₂ q
  have hCs (q) : 0 < Cs q := add_pos_of_nonneg_of_pos (hM0 q) (radialConstant_pos hρ Cr q)
  refine ⟨Cs, fun q => (hCs q).le, ?_⟩
  intro ι _ _ x κ C A u d Ψ b z hx hκ hC hA huPos hd hΨ hconv hWd hrim hP1 hP2 hz
  have hx0 : 0 < x := by linarith
  set r := Real.sqrt x with hr; have hr1 : 1 ≤ r := by rwa [hr, Real.one_le_sqrt]
  have hrr : r * r = x := Real.mul_self_sqrt hx0.le
  set U : Set (BondField ι) := {η | ∀ b, ‖η b‖ < ρ} with hU
  have hu := huPos.le
  have hΨ2 (η) : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) Ψ η := (hΨ.of_le (by norm_num)).contDiffAt
  have hz1 : ∀ v : BondVector, ‖v‖ < ρ → ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) z v := fun v hv =>
    (hz v hv).1.of_le (by norm_num)
  set T₁ : BondField ι → ℝ := fieldDerivative b z Ψ with hT₁
  set T₃ : BondField ι → ℝ := fun η => bondDivergence z (η b) with hT₃
  set T₂ : BondField ι → ℝ := fun η => radialField p z (η b) with hT₂
  set H₁ : BondField ι → ℝ := fun η => T₁ η - T₃ η with hH₁
  have hS : fieldScore p Ψ b z = fun η => H₁ η + T₂ η := funext fun η => by
    simp only [fieldScore, hH₁, hT₁, hT₃, hT₂, fieldDerivative, radialField]; ring
  have hpr (η : BondField ι) : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (fun ζ : BondField ι => ζ b) η :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) b).contDiff.contDiffAt
  have sT₁ : ∀ η ∈ U, ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) T₁ η := fun η hη => IteratedDerivative.fieldDerivative_contDiffAt (hΨ2 η) (hz1 _ (hη b))
  have sT₃ : ∀ η ∈ U, ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) T₃ η := fun η hη =>
    ContDiffAt.comp (g := bondDivergence z) (f := fun ζ : BondField ι => ζ b) η (contDiffAt_bondDivergence (hz _ (hη b)).1) (hpr η)
  have sH₁ : ∀ η ∈ U, ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) H₁ η := fun η hη => (sT₁ η hη).sub (sT₃ η hη)
  have on₁ : ContDiffOn ℝ 1 H₁ U := fun η hη => (sH₁ η hη).contDiffWithinAt
  -- Centre the smooth part at its value at zero. Its gradient needs only the
  -- coarse, order-x slope bound already available for every convex extension.
  let g := (A + C + 3) * x * u
  have hg0 : 0 ≤ g := by unfold g; positivity
  have hvar (b' : ι) (e : BondVector) (he : ‖e‖ = 1) :
      ‖(bondVariation b' e : BondField ι) b‖ ≤ Real.exp (-(2 * κ * d b' b)) := by
    by_cases hb : b' = b
    · simp [hb, bondVariation, he, hd.self]
    · simpa [bondVariation, Pi.single_eq_of_ne (Ne.symm hb)] using (Real.exp_pos (-(2 * κ * d b' b))).le
  have hg (η : BondField ι) (b' : ι) (e' : BondVector) (hη : ∀ b, ‖η b‖ < ρ) (he' : ‖e'‖ = 1) :
      |fderiv ℝ H₁ η (bondVariation b' e')| ≤ g * Real.exp (-(2 * κ * d b' b)) := by
    obtain ⟨hz2, hzv, hdz, hdd⟩ := hz _ (hη b)
    have dT₁ : DifferentiableAt ℝ T₁ η := (sT₁ η hη).differentiableAt (by simp)
    have dT₃ : DifferentiableAt ℝ T₃ η := (sT₃ η hη).differentiableAt (by simp)
    have hdiv : DifferentiableAt ℝ (bondDivergence z) (η b) := (contDiffAt_bondDivergence hz2).differentiableAt (by simp)
    have eH : fderiv ℝ H₁ η (bondVariation b' e') = fderiv ℝ T₁ η (bondVariation b' e') - fderiv ℝ T₃ η (bondVariation b' e') := by
      have := (dT₁.hasFDerivAt.sub dT₃.hasFDerivAt).fderiv
      change fderiv ℝ (T₁ - T₃) η (bondVariation b' e') = _; rw [this]; rfl
    have hDΨ := ((hΨ2 η).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    rw [eH, hT₁, IteratedDerivative.fderiv_fieldDerivative (hΨ2 η) (hz1 _ (hη b)), fderiv_comp_eval_apply hdiv,
      ← secondDerivAlong_of_differentiableAt Ψ η _ _ hDΨ]
    have t1 : |secondDerivAlong Ψ η (bondVariation b (z (η b))) (bondVariation b' e')| ≤ A * x * Real.exp (-(2 * κ * d b' b)) * u := by
      have := hP2 η b' (z (η b)) e' hη
      rw [he', mul_one] at this; exact this.trans (mul_le_mul_of_nonneg_left hzv (by positivity))
    let v := (bondVariation b' e' : BondField ι) b
    let E := Real.exp (-(2 * κ * d b' b)); have hv : ‖v‖ ≤ E := hvar b' e' he'
    have hv' : ‖fderiv ℝ z (η b) v‖ ≤ u * E :=
      ((fderiv ℝ z (η b)).le_opNorm v).trans (mul_le_mul hdz hv (norm_nonneg _) hu)
    have t2 : |fderiv ℝ Ψ η (bondVariation b (fderiv ℝ z (η b) v))| ≤ C * x * (u * E) :=
      (hP1 η _ hη).trans (mul_le_mul_of_nonneg_left hv' (by positivity))
    have t3 : |fderiv ℝ (bondDivergence z) (η b) v| ≤ 3 * u * E :=
      (abs_fderiv_bondDivergence_le hz2 hdd v).trans (mul_le_mul_of_nonneg_left hv (by positivity))
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3 |>.trans ?_)
    unfold g; change A * x * E * u + C * x * (u * E) + 3 * u * E ≤ (A + C + 3) * x * u * E
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ u * E by unfold E; positivity)]
  have s₁ := localSizeOfGradientBound_of_quadraticBounds hSz ι ρ x lam κ W C g d Ψ p
    (fun b' => d b' b) H₁ hρ hx hlam hκ hW hg0 hp hd hconv hWd (hWd b) sH₁ hg
  let h₁ := (W + 1) * (A + C + 3) * r * u; have hr0 : 0 < r := by linarith
  have hh₁pos : 0 < h₁ := by unfold h₁; positivity
  rw [show (W + 1) * g * x ^ (-(1 / 2 : ℝ)) = h₁ by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, ← hr]; unfold g h₁; field_simp
    rw [sq, hrr]] at s₁
  obtain ⟨on₂, s₂⟩ := radialMoments (κ := κ) (Cr := Cr) (z := z) (C := C₂) (v := u)
    hLaw hpow hρ hp hΨ.continuous hx b (fun b' => d b' b) (hd.self b) hu (inv_le_one_of_one_le₀ hx)
    (fun v hv => ⟨hz1 v hv, (hz v hv).2.1, (hz v hv).2.2.1⟩) (fun j q N => hrim j q N b) (fun _ => (mul_one _).symm)
  have hsum := WeightedResponses.KernelSlots.hasLocalSize_add (WeightedResponses.finiteSumSizeBound_holds hLaw)
    hρ hp hΨ.continuous hx0 hCs hh₁pos (mul_pos hr0 huPos) on₁ on₂
    (ResponseInTheExpansion.hasLocalSize_mono
      (fun q => by rw [abs_of_nonneg (hM0 q)]; exact le_add_of_nonneg_right (hC₂0 q)) hh₁pos.le le_rfl s₁)
    (ResponseInTheExpansion.hasLocalSize_mono
      (fun q => by rw [abs_of_nonneg (hC₂0 q)]; exact le_add_of_nonneg_left (hM0 q))
      hu (le_mul_of_one_le_left hu hr1) s₂)
  rw [show h₁ + r * u = ((W + 1) * (A + C + 3) + 1) * r * u by unfold h₁; ring] at hsum
  rw [hS]; exact ⟨on₁.add on₂, hsum⟩
end YangMills.Construction.BondIntegration
end
