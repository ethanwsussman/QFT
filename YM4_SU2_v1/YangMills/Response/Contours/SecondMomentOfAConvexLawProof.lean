import Mathlib.Analysis.Calculus.Deriv.MeanValue
import YangMills.Response.Frames.CovarianceOfAConvexMeasureProof
open MeasureTheory
namespace YangMills.Construction.ConvexBallLaws.SecondMoment
open YangMills.Construction.ColdStepAtMirrorFrames
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem fderiv_radialWeightProd_dilation_nonpos {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsRadialCutoff R χ)
    (ξ : BondField ι) (e : ι) : fderiv ℝ (radialWeightProd (ι := ι) χ) ξ (Pi.single e (ξ e) : BondField ι) ≤ 0 := by
  have hdiff : Differentiable ℝ (radialWeightProd (ι := ι) χ) := (hχ.contDiff_prod hR).differentiable (by norm_num)
  have hline := LineCalculus.hasDerivAt_comp_add_smul_zero (d := (Pi.single e (ξ e) : BondField ι)) (hdiff ξ)
  -- Every factor is antitone under expansion of one bond. At zero use
  -- the right derivative, so the norm never needs differentiating.
  have ha : AntitoneOn χ (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici _) hχ.smooth.continuous.continuousOn
      (hχ.smooth.differentiable (by norm_num)).differentiableOn fun t ht => hχ.anti t (interior_subset ht)
  rw [← hline.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
  apply AntitoneOn.derivWithin_nonpos; intro t ht u hu htu
  refine Finset.prod_le_prod₀ (fun _ _ => hχ.nonneg (norm_nonneg _)) fun b _ => ha (norm_nonneg _) (norm_nonneg _) ?_
  by_cases h : b = e
  · subst b
    have eq (v : ℝ) (hv : 0 ≤ v) : ‖(ξ + v • (Pi.single e (ξ e) : BondField ι)) e‖ = (1 + v) * ‖ξ e‖ := by
      rw [show (ξ + v • (Pi.single e (ξ e) : BondField ι)) e = (1 + v) • ξ e by simp [add_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [eq t ht, eq u hu]; exact mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)
  · simp [Pi.single_eq_of_ne h]
theorem integrable_mul_of_hasCompactSupport {μ g : BondField ι → ℝ} (hμ : Continuous μ)
    (hc : HasCompactSupport μ) (hg : Continuous g) : Integrable (fun ξ => g ξ * μ ξ) := by
  apply Continuous.integrable_of_hasCompactSupport (hg.mul hμ); exact hc.mul_left
noncomputable def bondDilation (e : ι) (ξ : BondField ι) : BondField ι := Pi.single e (ξ e)
theorem continuous_bondDilation (e : ι) : Continuous (bondDilation (ι := ι) e) := by
  unfold bondDilation
  exact (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) e).continuous.comp (continuous_apply e)
variable {R m κ : ℝ} {d : ι → ι → ℝ} {V : BondField ι → ℝ} {K : ι → ι → ℝ}
theorem weighted_slope_lower_bound (hR : 0 < R) (hm : 0 < m) (hκ : 0 ≤ κ) (hd : IsPseudoMetricOnBonds d)
    (hC : IsUniformlyConvexDecaying R m κ d V K) (b₀ : ι) (ξ : BondField ι) (hξ : ∀ b, ‖ξ b‖ < R) : m /
    2 * (∑ b, Real.exp (-(2 * κ * d b b₀)) * ‖ξ b‖ ^ 2) - (2 * m)⁻¹ * ∑ b, Real.exp (-(2 * κ * d b b₀)) *
    bondGradNorm V b 0 ^ 2 ≤ ∑ b, Real.exp (-(2 * κ * d b b₀)) * fderiv ℝ V ξ (bondDilation b ξ) := by
  set w : ι → ℝ := fun b => Real.exp (-(2 * κ * d b b₀)) with hw
  set S : ι → ℝ := fun b => bondGradNorm V b 0 with hS
  have hw0 : ∀ b, 0 < w b := fun b => Real.exp_pos _
  have hdiff2 := ClusterExpansionOfAStep.BallLaws.differentiable_fderiv_apply hC.smooth
  set g : ℝ → ℝ := fun t => ∑ b, w b * fderiv ℝ V (t • ξ) (bondDilation b ξ) with hg
  set g' : ℝ → ℝ := fun t => ∑ b, w b * secondDerivAlong V (t • ξ) (bondDilation b ξ) ξ with hg'
  have hder (t) : HasDerivAt g (g' t) t := by
    apply HasDerivAt.fun_sum; intro b _; apply HasDerivAt.const_mul
    exact IteratedDerivative.RayGradient.hasDerivAt_ray (hdiff2 (bondDilation b ξ) (t • ξ))
  obtain ⟨θ, hθ, hmv⟩ := GridBochner.increment_eq zero_lt_one hder
  have hθξ (b) : ‖(θ • ξ) b‖ < R :=
    (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval hθ (ξ b)).trans_lt (hξ b)
  have e1 : g 1 = ∑ b, w b * fderiv ℝ V ξ (bondDilation b ξ) := by simp only [hg, one_smul]
  have hpart (b) : |fderiv ℝ V 0 (bondDilation b ξ)| ≤ S b * ‖ξ b‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ V 0).comp (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b)).le_opNorm (ξ b)
  have hg0 : -(∑ b, w b * (S b * ‖ξ b‖)) ≤ g 0 := by
    simp only [hg, zero_smul, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun b _ => ?_
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (abs_le.mp (hpart b)).1 (hw0 b).le
  have hsq : ∑ b, w b * (S b * ‖ξ b‖) ≤ m / 2 * (∑ b, w b * ‖ξ b‖ ^ 2) + (2 * m)⁻¹ * ∑ b, w b * S b ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun b _ => ?_
    field_simp; nlinarith [mul_nonneg (hw0 b).le (sq_nonneg (m * ‖ξ b‖ - S b))]
  have e3 : m * (∑ b, w b * ‖ξ b‖ ^ 2) ≤ g' θ := by
    have he (b : ι) : w b = Real.exp (-(κ * d b₀ b)) ^ 2 := by
      change Real.exp (-(2 * κ * d b b₀)) = _; rw [hd.symm b b₀, mul_assoc, ← mul_neg, two_mul, Real.exp_add, sq]
    simpa only [hg', he, secondDerivAlong, GridBochner.secondDeriv, bondDilation] using
      GridBochner.weighted_hessian_lower hR hκ hd hC b₀ (θ • ξ) hθξ ξ
  exact e1 ▸ (by linarith)
end YangMills.Construction.ConvexBallLaws.SecondMoment
namespace YangMills.Construction.ColdStepAtMirrorFrames.BallMoments
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open _root_.YangMills.Construction.ConvexBallLaws.SecondMoment
noncomputable def weightedSquare (w : ι → ℝ) (η : BondField ι) : ℝ := ∑ b, w b * ‖η b‖ ^ 2
theorem contDiff_weightedSquare (w : ι → ℝ) : ContDiff ℝ 1 (weightedSquare w) := by
  exact ContDiff.sum fun b _ => contDiff_const.mul ((contDiff_apply ℝ (fun _ => BondVector) b).norm_sq ℝ)
theorem fderiv_weightedSquare_bondDilation (w : ι → ℝ) (η : BondField ι) (b : ι) :
    fderiv ℝ (weightedSquare w) η (bondDilation b η) = 2 * w b * ‖η b‖ ^ 2 := by
  change fderiv ℝ (fun ζ : BondField ι => ∑ i, w i * ‖ζ i‖ ^ 2) η (bondVariation b (η b)) = _
  simpa only [Finset.mem_univ, if_true, real_inner_self_eq_norm_sq] using
    BondSumCalculus.fderiv_weightedNormSq_bondVariation Finset.univ w η b (η b)
theorem fderiv_const_mul_weightedSquare_pow (w : ι → ℝ) (c : ℝ) (q : ℕ) (η : BondField ι) (b : ι) :
    fderiv ℝ (fun ζ => c * weightedSquare w ζ ^ q) η (bondDilation b η) =
      c * (q * weightedSquare w η ^ (q - 1) * (2 * w b * ‖η b‖ ^ 2)) := by
  have hd := ((contDiff_weightedSquare w).differentiable (by norm_num) η).hasFDerivAt
  rw [((hd.pow q).const_mul c).fderiv]; simp [fderiv_weightedSquare_bondDilation]
/-- Radial integration by parts with the force at the origin accounted for
by the constant in the weighted dilation inequality. -/
theorem weightedSquare_moment_step_of_slope {ρ m κ W : ℝ} {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ}
    {r : ℝ → ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hr : IsRadialCutoff ρ r)
    (hd : IsPseudoMetricOnBonds d) (hΨ : ContDiff ℝ 3 Ψ) (hW : ∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W)
    (b₀ : ι) (q : ℕ) (forceCost : ℝ) (hslope : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) →
      m / 2 * weightedSquare (fun b => Real.exp (-(2 * κ * d b b₀))) η - forceCost ≤
        ∑ b, Real.exp (-(2 * κ * d b b₀)) * fderiv ℝ Ψ η (bondDilation b η)) :
    m / 2 * ∫ η, weightedSquare (fun b => Real.exp (-(2 * κ * d b b₀))) η ^ (q + 1) * ballDensity r Ψ η ≤
      (2 * q + 3 * W + forceCost) * ∫ η, weightedSquare (fun b => Real.exp (-(2 * κ * d b b₀))) η ^ q *
        ballDensity r Ψ η := by
  set w : ι → ℝ := fun b => Real.exp (-(2 * κ * d b b₀)) with hw
  set Y := weightedSquare w with hY; set ϱ := ballDensity r Ψ with hϱd
  have hϱ : ContDiff ℝ 1 ϱ := contDiff_ballDensity_of_contDiff_norm (hr.contDiff_norm hρ) (hΨ.of_le (by norm_num))
  have hc : HasCompactSupport ϱ := hasCompactSupport_ballDensity_of_zero hρ.le hr.zero
  have hϱ0 : ∀ η, 0 ≤ ϱ η := fun η => hr.ballDensity_nonneg η
  have hw0 : ∀ b, 0 < w b := fun b => Real.exp_pos _
  have hw1 (b) : w b ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (ConvexMeasures.LocalCovariance.pseudoMetric_nonneg hd b b₀)))
  have hWsum : ∑ b, w b ≤ W := hW b₀
  have hY0 : ∀ η, 0 ≤ Y η := fun η => Finset.sum_nonneg fun b _ => by positivity [hw0 b]
  have hYc : ContDiff ℝ 1 Y := contDiff_weightedSquare w
  set T : ι → BondField ι → ℝ := fun b η => w b * Y η ^ q with hT
  have hTs : ∀ b, ContDiff ℝ 1 (T b) := fun b => contDiff_const.mul (hYc.pow q)
  have hT0 : ∀ b η, 0 ≤ T b η := fun b η => mul_nonneg (hw0 b).le (pow_nonneg (hY0 η) _)
  -- Apply the divergence identity to the whole weighted density. This
  -- keeps the radial contribution and the potential in one integral.
  let D (b : ι) (η : BondField ι) := fderiv ℝ (fun z => T b z * ϱ z) η (bondDilation b η) + 3 * (T b η * ϱ η)
  have iD (b) : Integrable (D b) := by
    have hd := (hTs b).mul hϱ; have hcomp : HasCompactSupport (fun z => T b z * ϱ z) := hc.mul_left
    refine Integrable.add (((hd.continuous_fderiv (by norm_num)).clm_apply
      (continuous_bondDilation b)).integrable_of_hasCompactSupport ?_)
      ((hd.continuous.integrable_of_hasCompactSupport hcomp).const_mul 3)
    exact (hcomp.fderiv (𝕜 := ℝ)).mono fun η hη h0 => hη (by simp [h0])
  have zero : (∫ η, ∑ b, D b η) = 0 := by
    rw [integral_finsetSum _ fun b _ => iD b]; refine Finset.sum_eq_zero fun b _ => ?_
    have hdiv (η : BondField ι) : BondIntegration.bondDivergence id (η b) = 3 := by
      simp [BondIntegration.bondDivergence, fderiv_id]
    simpa only [id_eq, hdiv] using! BondIntegration.integral_bondDivergence_of_hasCompactSupport
      b (z := id) contDiff_id ((hTs b).mul hϱ) hc.mul_left
  have iq (k : ℕ) : Integrable fun η => Y η ^ k * ϱ η :=
    integrable_mul_of_hasCompactSupport hϱ.continuous hc (hYc.continuous.pow k)
  rw [← sub_nonneg, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((iq q).const_mul _) ((iq (q + 1)).const_mul _), ← zero]
  refine integral_mono (integrable_finsetSum _ fun b _ => iD b)
    (((iq q).const_mul _).sub ((iq (q + 1)).const_mul _)) fun η => ?_
  have hD (b) : D b η ≤ (fderiv ℝ (T b) η (bondDilation b η) + 3 * T b η -
      T b η * fderiv ℝ Ψ η (bondDilation b η)) * ϱ η := by
    have hneg := mul_nonpos_of_nonneg_of_nonpos (hT0 b η)
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (- Ψ η)).le (fderiv_radialWeightProd_dilation_nonpos hρ hr η b))
    unfold D ϱ; rw [fderiv_fun_mul ((hTs b).differentiable (by norm_num) η) (hϱ.differentiable (by norm_num) η)]
    simp only [ϱ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      fderiv_ballDensity_of_differentiableAt ((hr.contDiff_prod hρ).differentiable (by norm_num) η)
        (hΨ.differentiable (by norm_num) η)]
    change T b η * (Real.exp (-Ψ η) * fderiv ℝ (radialWeightProd r) η (bondDilation b η)) ≤ 0 at hneg
    linarith only [hneg]
  refine (Finset.sum_le_sum fun b _ => hD b).trans ?_; rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  by_cases h0 : ϱ η = 0
  · simp [h0]
  have hR : radialWeightProd r η ≠ 0 := fun h => h0 (by simp [hϱd, ballDensity, h])
  have hlow : Y η ^ q * (m / 2 * Y η - forceCost) ≤ ∑ b, T b η * fderiv ℝ Ψ η (bondDilation b η) := by
    have hl := mul_le_mul_of_nonneg_left (hslope η (norm_lt_of_radial_prod_ne_zero hr.zero hR)) (pow_nonneg (hY0 η) q)
    rw [Finset.mul_sum] at hl
    exact hl.trans_eq (Finset.sum_congr rfl fun b _ => by unfold T; ring)
  have hup : ∑ b, (fderiv ℝ (T b) η (bondDilation b η) + 3 * T b η) ≤ (2 * q + 3 * W) * Y η ^ q := by
    have e1 (b) : fderiv ℝ (T b) η (bondDilation b η) + 3 * T b η =
        (q * Y η ^ (q - 1) * 2) * (w b * (w b * ‖η b‖ ^ 2)) + 3 * w b * Y η ^ q := by
      have := fderiv_const_mul_weightedSquare_pow w (w b) q η b; simp only [hT]
      rw [show (fun η => w b * Y η ^ q) = fun ζ => w b * weightedSquare w ζ ^ q from rfl, this]; ring
    simp only [e1]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : ∑ b, w b * (w b * ‖η b‖ ^ 2) ≤ Y η :=
      Finset.sum_le_sum fun b _ => mul_le_of_le_one_left (by positivity) (hw1 b)
    rw [add_mul]; refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by gcongr) (pow_nonneg (hY0 η) q))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity [hY0 η] : 0 ≤ (q : ℝ) * Y η ^ (q - 1) * 2)).trans_eq ?_
    cases q with
    | zero => simp
    | succ q => rw [Nat.succ_sub_one, pow_succ]; ring
  exact (mul_le_mul_of_nonneg_right (sub_le_sub hup hlow) (hϱ0 η)).trans_eq (by rw [pow_succ]; ring)
theorem bond_evenMoment_le_of_force_bound {ρ m κ W : ℝ} {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {r : ℝ → ℝ}
    {K : ι → ι → ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hκ : 0 ≤ κ) (hr : IsRadialCutoff ρ r) (hd : IsPseudoMetricOnBonds d)
    (hC : IsUniformlyConvexDecaying ρ m κ d Ψ K) (hW : ∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W) (b₀ : ι) (q : ℕ)
    (A : ℝ) (hA : 0 ≤ A) (hforce : (2 * m)⁻¹ * (∑ b, Real.exp (-(2 * κ * d b b₀)) * bondGradNorm Ψ b 0 ^ 2) ≤ A - 3 *
    W) : ballExpectation r Ψ (fun η => ‖η b₀‖ ^ (2 * q)) ≤ (∏ k ∈ Finset.range q, (4 * (k : ℝ) + 2 * A)) / m ^ q := by
  set w : ι → ℝ := fun b => Real.exp (-(2 * κ * d b b₀)) with hw
  set Y := weightedSquare w with hY; set ϱ := ballDensity r Ψ with hϱd
  have hϱ0 (η) : 0 ≤ ϱ η := hr.ballDensity_nonneg η
  have hΨ := hC.smooth
  have hstep (k : ℕ) : m / 2 * ∫ η, Y η ^ (k + 1) * ϱ η ≤ (2 * (k : ℝ) + A) * ∫ η, Y η ^ k * ϱ η := by
    have hs := weightedSquare_moment_step_of_slope (m := m) hρ hκ hr hd hΨ hW b₀ k (A - 3 * W)
      (fun η hη => (sub_le_sub_left hforce _).trans (weighted_slope_lower_bound hρ hm hκ hd hC b₀ η hη))
    rwa [show 2 * (k : ℝ) + 3 * W + (A - 3 * W) = 2 * k + A by ring] at hs
  have hmom (q : ℕ) : ∫ η, Y η ^ q * ϱ η ≤ (∏ k ∈ Finset.range q, (4 * (k : ℝ) + 2 * A)) / m ^ q * ∫ η, ϱ η := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.prod_range_succ, pow_succ m]; apply le_of_mul_le_mul_left _ (half_pos hm)
      refine (hstep q).trans ((mul_le_mul_of_nonneg_left ih (show 0 ≤ 2 * (q : ℝ) + A by positivity)).trans_eq ?_)
      field_simp [hm.ne']; ring
  have hb₀ (η : BondField ι) : ‖η b₀‖ ^ 2 ≤ Y η := by
    simpa [hY, weightedSquare, hw, hd.self] using Finset.single_le_sum (f := fun b => w b * ‖η b‖ ^ 2)
      (fun b _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Finset.mem_univ b₀)
  have hϱ : ContDiff ℝ 1 ϱ := contDiff_ballDensity_of_contDiff_norm (hr.contDiff_norm hρ) (hΨ.of_le (by norm_num))
  have hc : HasCompactSupport ϱ := hasCompactSupport_ballDensity_of_zero hρ.le hr.zero
  unfold ballExpectation
  refine div_le_of_le_mul₀ (integral_nonneg hϱ0)
    (div_nonneg (Finset.prod_nonneg fun k _ => by positivity) (pow_nonneg hm.le _)) (le_trans ?_ (hmom q))
  refine integral_mono_of_nonneg (ae_of_all _ fun η => mul_nonneg (pow_nonneg (norm_nonneg _) _) (hϱ0 η))
    (integrable_mul_of_hasCompactSupport hϱ.continuous hc ((contDiff_weightedSquare w).continuous.pow q))
    (ae_of_all _ fun η => mul_le_mul_of_nonneg_right ?_ (hϱ0 η))
  change ‖η b₀‖ ^ (2 * q) ≤ Y η ^ q
  rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (hb₀ η) q
end YangMills.Construction.ColdStepAtMirrorFrames.BallMoments
namespace YangMills.Construction.ConvexBallLaws
open YangMills.Construction.ColdStepAtMirrorFrames
theorem secondMomentBound_holds (hcut : CutoffFactorIsRadialCutoff) : SecondMomentBound := by
  intro ι _ _ R m κ W d V K p hR hm hκ hp hd hC hW b₀
  set χ : ℝ → ℝ := fun t => cutoffFactor R p (max t 0) with hχdef
  have hχ : IsRadialCutoff R χ := hcut R p hR hp
  let Q := ∑ b, Real.exp (-(2 * κ * d b b₀)) * bondGradNorm V b 0 ^ 2
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun b _ => (Real.exp_pos _).le).trans (hW b₀)
  have hrec := BallMoments.bond_evenMoment_le_of_force_bound hR hm hκ hχ hd hC hW b₀ 1
    (3 * W + (2 * m)⁻¹ * Q) (by positivity) (by rw [add_sub_cancel_left])
  have hbound : ballExpectation (cutoffFactor R p) V (fun η => ‖η b₀‖ ^ 2) ≤ 2 * (3 * W + (2 * m)⁻¹ * Q) / m := by
    simpa [Finset.prod_range_succ, hχdef, ballExpectation, ballDensity, radialWeightProd,
      max_eq_left (norm_nonneg _)] using hrec
  refine hbound.trans (le_of_eq ?_)
  change 2 * (3 * W + (2 * m)⁻¹ * Q) / m = 6 * W / m + (m ^ 2)⁻¹ * Q
  field_simp [hm.ne']; ring
end YangMills.Construction.ConvexBallLaws
