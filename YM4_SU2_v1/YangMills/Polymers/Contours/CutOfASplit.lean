import YangMills.Polymers.Contours.LawsOnProductsOfBalls
import YangMills.Polymers.Contours.CalculusOfASplit
import YangMills.Polymers.Contours.CostsOfTwoSettings
open scoped Classical
namespace YangMills.Construction
open MeasureTheory Set ColdStepAtMirrorFrames StepSettings TorusFields TorusLumps
namespace ClusterExpansionOfAStep.Restriction
-- Restrict
variable {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n) (lam : ℝ) (X : Finset s.free)
theorem restrictTo_zero : s.restrictTo X 0 = 0 := funext fun b => by simp [ChartSetting.restrictTo]
theorem restrictedSplit_cost_zero (Y : TorusSite n) : (s.restrictedSplit lam X).cost Y 0 = s.blockCostAt Y 0 := by
  simp [ChartSetting.restrictedSplit, restrictTo_zero]
theorem restrictedSplit_logJacobian_zero (Y : TorusSite n) :
    (s.restrictedSplit lam X).logJacobian Y 0 = s.logJacobianAt Y 0 := by
  simp [ChartSetting.restrictedSplit, restrictTo_zero]
theorem sum_sum_freeBondsAt_sdiff (η : FreeCoords s.free) :
    ∑ Y : TorusSite n, ∑ b ∈ freeBondsAt s.free Y \ X, ‖η b‖ ^ 2 = ∑ b ∈ Finset.univ \ X, ‖η b‖ ^ 2 := by
  rw [← Finset.sum_fiberwise (s := Finset.univ \ X) (g := fun b : s.free => bondBlock (R := R) b.1)]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext b; simp [freeBondsAt, and_comm]
theorem restrictedSplit_totalCost_eq (w : FreeCoords s.free) : (s.restrictedSplit lam X).totalCost w =
      s.totalCost (s.restrictTo X w) + lam / 2 * ∑ b ∈ Finset.univ \ X, ‖w b‖ ^ 2 := by
  rw [← sum_sum_freeBondsAt_sdiff s X w, Finset.mul_sum]
  unfold BlockDensitySplit.totalCost ChartSetting.totalCost
  rw [← Finset.sum_add_distrib]; rfl
theorem restrictedSplit_potential_eq (η : FreeCoords s.free) : (s.restrictedSplit lam X).potential η =
      s.potential (s.restrictTo X η) + R.coupling * lam / 2 * ∑ b ∈ Finset.univ \ X, ‖η b‖ ^ 2 := by
  rw [← sum_sum_freeBondsAt_sdiff s X η]
  rw [BlockDensitySplit.potential, ChartSetting.potential, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [ChartSetting.restrictedSplit, ChartSetting.blockCostAt, ChartSetting.blockDensityAt,
    ChartSetting.logJacobianAt]
  ring
theorem singleBond_eq {free : Finset (TorusBond (n * R.params.side))} (b : free) (η : FreeCoords free) :
    singleBond b η = (Pi.single b (η b) : FreeCoords free) := funext fun b' => by
  by_cases h : b' = b <;> simp [singleBond, h]
variable {X}
theorem restrictTo_line (b : s.free) (v τ : ℝ) (η : FreeCoords s.free) :
    s.restrictTo X (v • η + τ • singleBond b η) = v • s.restrictTo X η + τ • singleBond b (s.restrictTo X η) := by
  funext b'; by_cases he : b' = b
  · subst b'
    by_cases hm : b ∈ X <;> simp [ChartSetting.restrictTo, singleBond, hm]
  · by_cases hm : b' ∈ X <;> simp [ChartSetting.restrictTo, singleBond, he, hm]
theorem deriv_restrictedSplit_totalCost_of_not_mem {b : s.free} (hb : b ∉ X) (v : ℝ) (η : FreeCoords s.free) :
    deriv (fun τ : ℝ => (s.restrictedSplit lam X).totalCost (v • η + τ • singleBond b η)) 0 = lam * v * ‖η b‖ ^ 2 := by
  have h := BallLaws.gaussianOn_contDiff lam (Finset.univ \ X)
  have hd := ((h.differentiable (by norm_num) (v • η)).hasFDerivAt).hasLineDerivAt (bondVariation b (η b))
  rw [BallLaws.gaussianOn_fderiv, BallLaws.sum_inner_bondVariation, if_pos (by simp [hb]),
    Pi.smul_apply, real_inner_smul_left, real_inner_self_eq_norm_sq] at hd
  unfold HasLineDerivAt at hd
  have hzero : singleBond b (s.restrictTo X η) = 0 := by simp [singleBond_eq, ChartSetting.restrictTo, hb]
  simp_rw [restrictedSplit_totalCost_eq, restrictTo_line, hzero, smul_zero, add_zero, singleBond_eq]
  simpa only [BallLaws.gaussianOn, bondVariation, mul_assoc] using
    (hd.const_add (s.totalCost (v • s.restrictTo X η))).deriv
theorem restrictedSplit_interaction_sub_gaussianPart {Y : TorusSite n} (hY : ∀ b ∈ freeBondsAt s.free Y, b ∉ X)
    (η : FreeCoords s.free) : (s.restrictedSplit lam X).interaction Y η - gaussianPart lam Y η =
      (s.restrictedSplit lam X).logJacobian Y 0 - (s.restrictedSplit lam X).logJacobian Y η := by
  have h1 (b) (hb : b ∈ freeBondsAt s.free Y) : ∫ v in (0 : ℝ)..1, deriv
    (fun τ : ℝ => (s.restrictedSplit lam X).totalCost (v • η + τ • singleBond b η)) 0 = lam / 2 * ‖η b‖ ^ 2 := by
    simp_rw [deriv_restrictedSplit_totalCost_of_not_mem s lam (hY b hb)]
    have e (v : ℝ) : lam * v * ‖η b‖ ^ 2 = (lam * ‖η b‖ ^ 2) * v := by ring
    simp_rw [e]; rw [intervalIntegral.integral_const_mul, integral_id]; ring
  unfold BlockDensitySplit.interaction gaussianPart
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; ring
variable (X)
theorem deriv_restrictedSplit_totalCost_of_mem {b : s.free} (hb : b ∈ X) (v : ℝ) (η : FreeCoords s.free) :
    deriv (fun τ : ℝ => (s.restrictedSplit lam X).totalCost (v • η + τ • singleBond b η)) 0 =
      deriv (fun τ : ℝ => s.totalCost (v • s.restrictTo X η + τ • singleBond b (s.restrictTo X η))) 0 := by
  have hform (τ : ℝ) : (s.restrictedSplit lam X).totalCost (v • η + τ • singleBond b η) = s.totalCost (v •
    s.restrictTo X η + τ • singleBond b (s.restrictTo X η)) + lam / 2 * ∑ b' ∈ Finset.univ \ X, ‖(v • η) b'‖ ^ 2 := by
    rw [restrictedSplit_totalCost_eq, restrictTo_line]
    suffices h2 : ∑ b' ∈ Finset.univ \ X, ‖(v • η + τ • singleBond b η) b'‖ ^ 2 =
        ∑ b' ∈ Finset.univ \ X, ‖(v • η) b'‖ ^ 2 by rw [h2]
    · refine Finset.sum_congr rfl fun b' hb' => ?_
      have hne : b' ≠ b := fun e => (Finset.mem_sdiff.mp hb').2 (e ▸ hb); simp [singleBond, hne]
  simp_rw [hform]; rw [deriv_add_const]
theorem restrictedSplit_interaction_of_mem {Y : TorusSite n} (hY : ∀ b ∈ freeBondsAt s.free Y, b ∈ X)
    (η : FreeCoords s.free) : (s.restrictedSplit lam X).interaction Y η = s.blockInteraction Y (s.restrictTo X η) := by
  unfold BlockDensitySplit.interaction ChartSetting.blockInteraction; rw [restrictedSplit_logJacobian_zero]
  refine congrArg (fun t => R.coupling * t - s.logJacobianAt Y (s.restrictTo X η) + s.logJacobianAt Y 0)
    (Finset.sum_congr rfl fun b hb => ?_)
  exact intervalIntegral.integral_congr fun v _ => deriv_restrictedSplit_totalCost_of_mem s lam X (hY b hb) v η
theorem contDiff_restrictTo : ContDiff ℝ 1 (s.restrictTo X) := by
  have e : ⇑(BallLaws.restrictCLM X) = s.restrictTo X := funext (BallLaws.restrictCLM_apply X)
  exact e ▸ (BallLaws.restrictCLM X).contDiff
theorem inBalls_restrictTo (hρ : 0 ≤ R.ballRadius) (ξ : FreeCoords s.free)
    (h : s.InBalls ξ) : s.InBalls (s.restrictTo X ξ) := fun b => by
  unfold ChartSetting.restrictTo; split
  · exact h b
  · rwa [ClusterExpansionOfAStep.coordNorm_eq_norm, norm_zero]
theorem continuous_restrictTo : Continuous (s.restrictTo X) := (contDiff_restrictTo s X).continuous
theorem restrictTo_mem_openBallsIn {η : FreeCoords s.free} (hρ : 0 < R.ballRadius)
    (h : η ∈ openBallsIn R s.free) : s.restrictTo X η ∈ openBallsIn R s.free := fun b => by
  unfold ChartSetting.restrictTo; split
  · exact h b
  · rwa [ClusterExpansionOfAStep.coordNorm_eq_norm, norm_zero]
theorem restrictedSplit_isRegular (hρ : 0 < R.ballRadius) (hreg : s.densitySplit.IsRegular) :
    (s.restrictedSplit lam X).IsRegular := by
  have hBm : MeasurableSet (openBallsIn R s.free) := isOpen_openBallsIn.measurableSet
  have hcm : Measurable (s.restrictTo X) := (continuous_restrictTo s X).measurable
  have hind (h : FreeCoords s.free → ℝ) (hm : Measurable ((openBallsIn R s.free).indicator h)) :
      Measurable ((openBallsIn R s.free).indicator fun η => h (s.restrictTo X η)) := by
    have e : (openBallsIn R s.free).indicator (fun η => h (s.restrictTo X η)) =
        (openBallsIn R s.free).indicator (((openBallsIn R s.free).indicator h) ∘ s.restrictTo X) :=
      Set.indicator_congr fun ⦃η⦄ hη => (Set.indicator_of_mem (restrictTo_mem_openBallsIn s X hρ hη) h).symm
    rw [e]; exact (hm.comp hcm).indicator hBm
  obtain ⟨U, hUo, hUb, hC⟩ := hreg.cost_smooth
  obtain ⟨M, hM⟩ := hreg.bounded
  refine ⟨⟨s.restrictTo X ⁻¹' U, hUo.preimage (continuous_restrictTo s X), fun η hη => hUb (s.restrictTo X η)
    (inBalls_restrictTo s X hρ.le η hη), ?_⟩, fun Y => hind _ (hreg.measurable_logJacobian Y),
    fun Y => hind _ (hreg.measurable_density Y),
    ⟨M, fun η hη Y => hM _ (restrictTo_mem_openBallsIn s X hρ hη) Y⟩⟩
  have e : (s.restrictedSplit lam X).totalCost = fun w =>
      s.densitySplit.totalCost (s.restrictTo X w) + lam / 2 * ∑ b ∈ Finset.univ \ X, ‖w b‖ ^ 2 := funext fun w =>
    restrictedSplit_totalCost_eq s lam X w
  rw [e]; refine (hC.comp (contDiff_restrictTo s X).contDiffOn fun η hη => hη).add ?_
  apply ContDiff.contDiffOn
  exact contDiff_const.mul (ContDiff.sum fun b _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ _ b))
end ClusterExpansionOfAStep.Restriction
namespace ClusterExpansionOfAStep.DeepCutoff
open Restriction
variable {R : StepSetup} {n : ℕ} [NeZero n] {free : Finset (TorusBond (n * R.params.side))}
theorem weightedMean_const_mul {d d' G : FreeCoords free → ℝ} {c : ℝ} (hc : c ≠ 0) (h : ∀ a, d' a = c * d a) :
    weightedMean d' G = weightedMean d G := by
  unfold weightedMean
  have hG : (fun a => G a * d' a) = fun a => c * (G a * d a) :=
    funext fun a => by rw [h, mul_left_comm]
  rw [hG, show d' = fun a => c * d a from funext h, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc]
theorem partPotential_eq (s : ChartSetting R n) (ν : ℝ) (η : FreeCoords s.free) :
    s.partPotential ν η = R.coupling * s.densitySplit.totalCost η - ν * ∑ Y : TorusSite n, s.blockDensityAt Y η -
      ∑ Y : TorusSite n, s.logJacobianAt Y η := by
  simp only [ChartSetting.partPotential, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
theorem restrictedSplit_univ (s : ChartSetting R n) (lam : ℝ) : s.restrictedSplit lam Finset.univ = s.densitySplit := by
  have h (Y : TorusSite n) : freeBondsAt s.free Y \ Finset.univ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
  have hu (η : FreeCoords s.free) : s.restrictTo Finset.univ η = η := funext fun b => by simp [ChartSetting.restrictTo]
  simp only [ChartSetting.restrictedSplit, ChartSetting.densitySplit, hu, h, Finset.sum_empty, mul_zero, add_zero]
theorem restrictedSplit_totalInteraction_eq (s : ChartSetting R n) (lam : ℝ) (X : Finset s.free)
    (hreg : (s.restrictedSplit lam X).IsRegular) {η : FreeCoords s.free} (h : η ∈ closedBallsIn R s.free) :
    (s.restrictedSplit lam X).totalInteraction η = s.partPotential 0 (s.restrictTo X η) +
      R.coupling * lam / 2 * ∑ b ∈ Finset.univ \ X, ‖η b‖ ^ 2 - s.partPotential 0 0 := by
  rw [totalInteraction_eq hreg h, restrictedSplit_totalCost_eq, restrictedSplit_totalCost_eq, partPotential_eq,
    partPotential_eq, restrictTo_zero]
  simp only [ChartSetting.restrictedSplit, ChartSetting.densitySplit, restrictTo_zero, BlockDensitySplit.totalCost,
    ChartSetting.totalCost, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  ring
end ClusterExpansionOfAStep.DeepCutoff
end YangMills.Construction
namespace YangMills.Construction.ClusterExpansionOfAStep
open MeasureTheory ColdStepAtMirrorFrames StepSettings TorusFields
theorem AwayFromNear.extendByZero_eq_restrictTo {R : StepSetup} {n : ℕ} (s : ChartSetting R n)
    (N : Finset (TorusSite n)) (η : FreeCoords s.free) :
    s.extendByZero N (fun b => η b.1) = s.restrictTo (s.freeNear N) η := funext fun b => by
  simp [ChartSetting.extendByZero, ChartSetting.restrictTo, dite_eq_ite]
theorem cutPotentialIntegralFactors (R : StepSetup) (n : ℕ) [NeZero n] (s : ChartSetting R n) (lam : ℝ) (N : Finset
    (TorusSite n)) : (∫ η, cutoffProd η * Real.exp (-(s.restrictedSplit lam (s.freeNear N)).potential η)) =
    (∫ ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3), (∏ b, cutoffFactor R.ballRadius R.barrierFn (coordNorm (ζ b))) *
    Real.exp (-s.potential (s.extendByZero N ζ))) * R.bondGaussian lam ^ (Finset.univ \ s.freeNear N).card := by
  let X := s.freeNear N
  let χ := fun z : BondVector => cutoffFactor R.ballRadius R.barrierFn (coordNorm z)
  let near := fun ξ : BondField X => (∏ b, χ (ξ b)) * Real.exp (-s.potential (s.extendByZero N ξ))
  let far := fun ζ : BondField {b // b ∉ X} => ∏ b, gaussianCutoffFactor R lam (ζ b)
  refine (FrozenPotentialFactorization.integral_eq_mul_of_factor_subtype X near far _ ?_).trans ?_
  · intro η
    have hprod : cutoffProd (R := R) η = (∏ b : X, χ (η b)) * ∏ b : {b // b ∉ X}, χ (η b) := by
      unfold cutoffProd
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun b => b ∈ X),
        show (Subtype.fintype fun b => b ∈ X) = Finset.Subtype.fintype X from Subsingleton.elim _ _]
    have hsq : ∑ b ∈ Finset.univ \ X, ‖η b‖ ^ 2 = ∑ b : {b // b ∉ X}, ‖η b‖ ^ 2 :=
      Finset.sum_subtype _ (fun b => by simp) _
    simp only [near, far, Restriction.restrictedSplit_potential_eq, hprod, gaussianCutoffFactor,
      χ, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, neg_add, Real.exp_add]
    erw [AwayFromNear.extendByZero_eq_restrictTo s N η, hsq]; ring
  · have hcard : (Finset.univ.filter fun b : s.free => b ∉ X) = Finset.univ \ s.freeNear N := by ext b; simp [X]
    unfold far; rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun _ : {b // b ∉ X} => BondVector)
      (fun _ => gaussianCutoffFactor R lam), Finset.prod_const, Finset.card_univ, Fintype.card_subtype, hcard] <;> rfl

open Set
theorem sumActivitiesEqLogIntegral : SumActivitiesEqLogIntegral := by
  intro S n _ free D t hx ht hρ hp hreg; let A₀ := S.coupling * D.totalCost 0 - ∑ Y, D.logJacobian Y 0
  let G := fun Y η => D.interaction Y η - gaussianPart (R := S) t Y η
  have hG (Y) : AEBounded (volume.restrict (openBallsIn S free)) (G Y) :=
    (aeBounded_interaction hreg Y).sub (aeBounded_gaussianPart t Y)
  have h₁ := interpolated_segment hρ hp hreg t; have h₂ := perturbed_segment hρ hp hreg
  -- The first segment starts at a product Gaussian. Its endpoint is the start of the second.
  have hGauss : Real.log (∫ η, D.interpolatedDensity t 0 η) = (Fintype.card free : ℝ) * S.gaussianLogMass t := by
    have hprod (η : FreeCoords free) : D.interpolatedDensity t 0 η = ∏ b : free, gaussianCutoffFactor S t (η b) := by
      simp only [BlockDensitySplit.interpolatedDensity, zero_mul, neg_zero, sub_zero, one_mul,
        zero_sub, gaussianCutoffFactor, Finset.prod_mul_distrib]
      congr 1; rw [← Real.exp_sum]
      congr 1; simp only [gaussianPart, ← Finset.mul_sum]
      rw [sum_freeBondsAt (fun b => ‖η b‖ ^ 2), Finset.sum_neg_distrib, Finset.mul_sum]
    rw [funext hprod, integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun _ : free => EuclideanSpace ℝ (Fin 3))
      (fun _ => gaussianCutoffFactor S t), Finset.prod_const, Real.log_pow]
    rfl
  have h12 : D.interpolatedDensity t 1 = D.perturbedDensity 0 := funext fun η => by
    simp [BlockDensitySplit.interpolatedDensity, BlockDensitySplit.perturbedDensity]
  have e₁ := h₁.log_mass_eq
  have neg_mean (τ : ℝ) : weightedMean (D.interpolatedDensity t τ) (fun η => -∑ Y, G Y η) =
        -weightedMean (D.interpolatedDensity t τ) (fun η => ∑ Y, G Y η) := by
    simpa only [neg_one_mul] using WeightedMean.const_mul (d := D.interpolatedDensity t τ)
      (G := fun η => ∑ Y, G Y η) (-1)
  rw [hGauss, h12] at e₁
  simp only [G] at neg_mean
  simp only [neg_mean, intervalIntegral.integral_neg] at e₁
  have hZ : ∑ Y, D.activity t Y = -A₀ + (Fintype.card free : ℝ) * S.gaussianLogMass t -
      (∑ Y, ∫ τ in (0 : ℝ)..1, weightedMean (D.interpolatedDensity t τ) (G Y)) +
      ∑ Y, ∫ ν in (0 : ℝ)..1, weightedMean (D.perturbedDensity ν) (D.density Y) := by
    simp only [BlockDensitySplit.activity, G, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, sum_card_freeBondsAt, A₀, BlockDensitySplit.totalCost]
    ring
  rw [perturbed_endpoint hreg, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' (h₂.pos 1).ne', Real.log_exp, hZ, h₁.sum_integral _ hG,
    h₂.sum_integral _ (aeBounded_density hreg)]
  unfold G; linarith only [e₁, h₂.log_mass_eq]
open BlockAverages LumpContours RenormalizationStepParameters TorusLumps
section
open Restriction
namespace AwayFromNear
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem not_mem_freeNear_of_mem_freeBondsAt (s : ChartSetting R n) {N : Finset (TorusSite n)} {Y : TorusSite n}
    (hY : Y ∉ N) : ∀ b ∈ freeBondsAt s.free Y, b ∉ s.freeNear N := fun b hb hm => by
  have h1 : bondBlock (R := R) b.1 = Y := (Finset.mem_filter.mp hb).2
  exact hY (h1 ▸ ((Finset.mem_filter.mp hm).2 : bondBlock (R := R) b.1 ∈ N))
end AwayFromNear
open AwayFromNear in
/-- Outside the retained region, the two interpolations each cost at most the
variation bound on the original density and Jacobian. -/
theorem cutActivitiesAwayFromNear {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n)
    (lam : ℝ) (N : Finset (TorusSite n)) (hρ : 0 < R.ballRadius)
    (hp : IsCutoff R.ballRadius R.barrierFn) (hDreg : (s.restrictedSplit lam (s.freeNear N)).IsRegular)
    {Bd : ℝ} (hoffN : ∀ ζ, s.InBalls (s.extendByZero N ζ) →
      |∑ Y ∈ Finset.univ \ N, (s.blockDensity (s.field (s.extendByZero N ζ)) Y - s.blockDensity (s.field 0) Y)| +
      |∑ Y ∈ Finset.univ \ N, (s.logJacobian (s.field (s.extendByZero N ζ)) (s.extendByZero N ζ) Y -
        s.logJacobian (s.field 0) 0 Y)| ≤ Bd) :
    |∑ Y ∈ Finset.univ \ N, ((s.restrictedSplit lam (s.freeNear N)).activity lam Y +
      (R.coupling * s.blockCostAt Y 0 - s.blockDensityAt Y 0 - s.logJacobianAt Y 0) -
      R.gaussianLogMass lam * (freeBondsAt s.free Y).card)| ≤ Bd + Bd := by
  set X := s.freeNear N; set D := s.restrictedSplit lam X
  let μ := volume.restrict (openBallsIn R s.free)
  have hjB (Y) : AEBounded μ fun η => D.logJacobian Y 0 - D.logJacobian Y η :=
    (AEBounded.const _).sub (aeBounded_logJacobian hDreg Y)
  have hball : ∀ η ∈ openBallsIn R s.free, s.InBalls (s.extendByZero N fun b => η b.1) := fun η hη b => by
    rw [extendByZero_eq_restrictTo]; exact (restrictTo_mem_openBallsIn s X hρ hη b).le
  have hboth (η) (hη : η ∈ openBallsIn R s.free) :
      |∑ Y ∈ Finset.univ \ N, (D.logJacobian Y 0 - D.logJacobian Y η)| ≤ Bd ∧
      |∑ Y ∈ Finset.univ \ N, (D.density Y η - s.blockDensityAt Y 0)| ≤ Bd := by
    have h1 := hoffN (fun b => η b.1) (hball η hη); rw [extendByZero_eq_restrictTo] at h1
    refine ⟨?_, (le_add_of_nonneg_right (abs_nonneg _)).trans h1⟩
    have hzero (Y) : D.logJacobian Y 0 = s.logJacobianAt Y 0 := restrictedSplit_logJacobian_zero s lam X Y
    simp only [hzero, Finset.sum_sub_distrib] at h1 ⊢
    rw [abs_sub_comm]; exact (le_add_of_nonneg_left (abs_nonneg _)).trans h1
  have hkey (Y) (hY : Y ∈ Finset.univ \ N) : D.activity lam Y + (R.coupling * s.blockCostAt Y 0 -
    s.blockDensityAt Y 0 - s.logJacobianAt Y 0) - R.gaussianLogMass lam * (freeBondsAt s.free Y).card =
    -((∫ τ in (0 : ℝ)..1, weightedMean (D.interpolatedDensity lam τ) fun η => D.logJacobian Y 0 - D.logJacobian Y η) -
    0) + ((∫ ν in (0 : ℝ)..1, weightedMean (D.perturbedDensity ν) (D.density Y)) - s.blockDensityAt Y 0) := by
    have hYN : Y ∉ N := by simpa using hY
    have e1 : (fun η => D.interaction Y η - gaussianPart lam Y η) =
        fun η => D.logJacobian Y 0 - D.logJacobian Y η := funext fun η =>
      restrictedSplit_interaction_sub_gaussianPart s lam (not_mem_freeNear_of_mem_freeBondsAt s hYN) η
    unfold BlockDensitySplit.activity
    rw [e1, restrictedSplit_cost_zero, restrictedSplit_logJacobian_zero]; ring
  rw [Finset.sum_congr rfl hkey, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    exact (interpolated_segment hρ hp hDreg lam).abs_sum_integral_sub_le (Finset.univ \ N)
      hjB (fun _ => 0) fun η hη => by simpa only [sub_zero] using (hboth η hη).1
  · exact (perturbed_segment hρ hp hDreg).abs_sum_integral_sub_le (Finset.univ \ N)
      (aeBounded_density hDreg) (fun Y => s.blockDensityAt Y 0) fun η hη => (hboth η hη).2
end
open BlockOffsets
variable {R : StepSetup} {n : ℕ} [NeZero n] in
private theorem card_offsets (hodd : Odd R.params.side) :
    ((centredCube R.params.side ×ˢ (Finset.univ : Finset (Fin 4))).card : ℝ) = 4 * (R.params.side : ℝ) ^ 4 := by
  rw [Finset.card_product, card_centredCube hodd]; simp; ring
section Segments
variable {R : StepSetup} {n n' : ℕ} {free : Finset (TorusBond (n * R.params.side))}
  {free' : Finset (TorusBond (n' * R.params.side))}
private theorem segmentBond_eq (b : free) (η : FreeCoords free) :
    singleBond b η = (Pi.single b (η b) : FreeCoords free) := funext fun b' => by
  by_cases h : b' = b <;> simp [singleBond, h]
private theorem mul_abs_segment_sub_le {C : FreeCoords free → ℝ} {C' : FreeCoords free' → ℝ} {U : Set (FreeCoords free)}
    {U' : Set (FreeCoords free')} (hUo : IsOpen U) (hUo' : IsOpen U') (hC : ContDiffOn ℝ 1 C U)
    (hC' : ContDiffOn ℝ 1 C' U') {η : FreeCoords free} {η' : FreeCoords free'}
    (hs : ∀ v ∈ Icc (0 : ℝ) 1, v • η ∈ U) (hs' : ∀ v ∈ Icc (0 : ℝ) 1, v • η' ∈ U') (b : free) (b' : free')
    (hw : η b = η' b') {e x : ℝ} (hx : 0 < x) (he : ∀ v ∈ Icc (0 : ℝ) 1, ∀ X : EuclideanSpace ℝ (Fin 3), ‖X‖ = 1 →
      x * |bondDifferential C (v • η) b X - bondDifferential C' (v • η') b' X| ≤ e) :
    x * |(∫ v in (0 : ℝ)..1, fderiv ℝ C (v • η) (singleBond b η)) -
      ∫ v in (0 : ℝ)..1, fderiv ℝ C' (v • η') (singleBond b' η')| ≤ ‖η b‖ * e := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_fderiv_smul_segment hUo hC hs _)
    (intervalIntegrable_fderiv_smul_segment hUo' hC' hs' _)]
  rw [← abs_of_pos hx, ← abs_mul, ← intervalIntegral.integral_const_mul]
  refine abs_unit_integral_le fun v hv => ?_
  erw [segmentBond_eq, segmentBond_eq, ← hw, mul_comm ‖η b‖, ← Real.norm_eq_abs]
  let L := x • (bondDifferential C (v • η) b - bondDifferential C' (v • η') b')
  refine UnitSphereBounds.norm_le (g := L) (fun a y => map_smul L a y) (fun X hX => ?_) (η b)
  rw [Real.norm_eq_abs]; change |x * (bondDifferential C (v • η) b X - bondDifferential C' (v • η') b' X)| ≤ e
  rw [abs_mul, abs_of_pos hx]; exact he v hv X hX
end Segments
theorem blockInteractionLocality_of_bounds (hcost : BlockCostsAgree) (hgrad : SettingGradientsClose)
    (hreg : DensitySplitRegular) (hrows : CostHessianFloor)
    (hsize : LogJacobianBound) : blockInteractionLocalityBound := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hgrad (AtSmallStepRate.and hreg hrows)) ?_
  rintro T hD ⟨⟨y₁, G⟩, ⟨y₂, Rg⟩, ⟨C₃, y₃, hC₃, Hs⟩⟩; obtain ⟨C₄, y₄, hC₄, Sz⟩ := hsize T hD
  have hlam : 0 < T.lam := hD.chain.2.2.1
  have hρT : 0 < T.ballRadius := div_pos hD.σ_pos (by norm_num)
  have hL0 : (0 : ℝ) < T.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T.side)
  set K : ℝ := 4 * (T.side : ℝ) ^ 4 with hK
  set B := T.ballRadius * C₃ + T.lam / 2 * T.ballRadius ^ 2 with hB; have hB0 : 0 < B := by positivity
  refine ⟨K * T.ballRadius + K * B + 2 * C₄,
    max (max (max T.floorMin y₁) (max y₂ y₃)) (max y₄ 1), by positivity,
    fun y hy R hR n n' _ _ hn hn' s s' Y Y' m k η η' hs hs' hag hk5 hkm hrk hnear hb hb' => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨hy0, hy1⟩, hy2, hy3⟩, hy4, hy5⟩ := hy
  have hx : 0 < R.coupling := zero_lt_one.trans_le (hy5.trans hR.le_coupling)
  have hfit : R.params.Admissible := hR.params_admissible hD hy0; have hodd : Odd R.params.side := hfit.L_odd
  have hreg₁ : s.densitySplit.IsRegular := Rg y hy2 R hR n hn s hs
  have hreg₂ : s'.densitySplit.IsRegular := Rg y hy2 R hR n' hn' s' hs'
  obtain ⟨U, hUo, hUb, hC⟩ := hreg₁.cost_smooth; obtain ⟨U', hUo', hUb', hC'⟩ := hreg₂.cost_smooth
  have hbc : η ∈ closedBallsIn R s.free := hb
  have hbc' : η' ∈ closedBallsIn R s'.free := hb'
  have hseg : ∀ v ∈ Icc (0 : ℝ) 1, v • η ∈ U := fun v hv => hUb _ (smul_mem_closedBallsIn hbc hv)
  have hseg' : ∀ v ∈ Icc (0 : ℝ) 1, v • η' ∈ U' := fun v hv => hUb' _ (smul_mem_closedBallsIn hbc' hv)
  have hscale : ∀ v : ℝ, CoordsAgreeNear s s' Y Y' k (v • η) (v • η') := fun v q hq => by
    have scale {m : ℕ} [NeZero m] (u : ChartSetting R m) (y : TorusSite m) (ξ : FreeCoords u.free) :
        u.coordsByIndex y (v • ξ) q = v • u.coordsByIndex y ξ q := by
      unfold ChartSetting.coordsByIndex
      split <;> simp
    rw [scale, scale, hnear q hq]
  have hcost₁ := hcost T hD y R hy0 hR.params_eq n n' hn hn' s s' Y Y' m k η η' hs hs' hag hk5 hkm hnear hb hb'
  have h00 : CoordsAgreeNear s s' Y Y' k 0 0 := by simpa using hscale 0
  have hρ := (R.ballRadius_pos_of_threshold hfit.σ_pos).le
  have hz := s.inBalls_zero hρ; have hz' := s'.inBalls_zero hρ
  have hcost₀ := hcost T hD y R hy0 hR.params_eq n n' hn hn' s s' Y Y' m k 0 0 hs hs' hag hk5 hkm h00 hz hz'
  -- Subtract the Gaussian for each bond before comparing the two blocks.
  let P := centredCube R.params.side ×ˢ (Finset.univ : Finset (Fin 4))
  let F {N : ℕ} [NeZero N] (u : ChartSetting R N) (Z : TorusSite N) (ξ : FreeCoords u.free) (p : (Fin 4 → ℤ) × Fin 4) :=
    if h : nearBond R.params.side Z (0, p.1, p.2) ∈ u.free then
      R.coupling * (u.densitySplit.segmentIntegral ⟨_, h⟩ ξ - T.lam / 2 * ‖ξ ⟨_, h⟩‖ ^ 2) else 0
  have form {N : ℕ} [NeZero N] (u : ChartSetting R N) (Z : TorusSite N) (ξ : FreeCoords u.free)
      (hu : u.densitySplit.IsRegular) (hξ : u.InBalls ξ) : u.blockInteraction Z ξ - u.blockGaussian T.lam Z ξ =
        (∑ p ∈ P, F u Z ξ p) - u.logJacobianAt Z ξ + u.logJacobianAt Z 0 := by
    have hsum : (∑ p ∈ P, F u Z ξ p) = ∑ b ∈ freeBondsAt u.free Z, R.coupling * (u.densitySplit.segmentIntegral b ξ -
      T.lam / 2 * ‖ξ b‖ ^ 2) := (BlockOffsets.sum_freeBonds_offsets (R := R) hodd u.free Z
      (fun b => R.coupling * (u.densitySplit.segmentIntegral b ξ - T.lam / 2 * ‖ξ b‖ ^ 2))).symm
    have g : u.blockGaussian T.lam Z ξ = R.coupling * T.lam / 2 * ∑ b ∈ freeBondsAt u.free Z, ‖ξ b‖ ^ 2 := rfl
    have e : u.blockInteraction Z ξ = R.coupling * ∑ b ∈ freeBondsAt u.free Z,
        u.densitySplit.segmentIntegral b ξ - u.logJacobianAt Z ξ + u.logJacobianAt Z 0 := interaction_eq hu hξ Z
    rw [e, g, hsum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have bound (g : ((Fin 4 → ℤ) × Fin 4) → ℝ) (D : ℝ) (hg : ∀ p ∈ P, |g p| ≤ D) : |∑ p ∈ P, g p| ≤ K * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ D hg).trans ?_)
    unfold P; rw [nsmul_eq_mul, card_offsets hodd, hR.side_eq, hK]
  have hnorm (b) : ‖η b‖ ≤ T.ballRadius := by
    simpa only [ClusterExpansionOfAStep.coordNorm_eq_norm, hR.step_ballRadius_eq] using hb b
  constructor
  · rw [form s Y η hreg₁ hb, form s' Y' η' hreg₂ hb', hcost₁.2.1, hcost₀.2.1]
    rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine (bound (fun p => F s Y η p - F s' Y' η' p) (T.ballRadius * Real.exp (-(4 * T.rt * k))) ?_).trans ?_
    · intro p hp
      have near (r : ℕ) : IsNearIndex R.params.side r (0, p.1, p.2) :=
        ⟨fun i => by simp only [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _, (Finset.mem_product.mp hp).1⟩
      dsimp only [F]; by_cases h : nearBond R.params.side Y (0, p.1, p.2) ∈ s.free
      · have h' := (hag.free_iff _ (near m)).mp h; have hw := hnear.eq_of_free (near k) h h'
        rw [dif_pos h, dif_pos h', hw, ← mul_sub, abs_mul, abs_of_pos hx, sub_sub_sub_cancel_right]
        have hcl := mul_abs_segment_sub_le (C := s.densitySplit.totalCost) (C' := s'.densitySplit.totalCost)
          hUo hUo' hC hC' hseg hseg' ⟨_, h⟩ ⟨_, h'⟩ hw hx (e := Real.exp (-(4 * T.rt * k))) (fun v hv X hX =>
            (G y hy1 R hR n n' hn hn' s s' Y Y' m k (v • η) (v • η') hs hs' hag hkm hrk (hscale v)
              (smul_mem_closedBallsIn hbc hv) (smul_mem_closedBallsIn hbc' hv) _ h h' X (near _) hX).1)
        exact hcl.trans (mul_le_mul_of_nonneg_right (hnorm _) (Real.exp_pos _).le)
      · rw [dif_neg h, dif_neg (mt (hag.free_iff _ (near m)).mpr h), sub_zero, abs_zero]; positivity
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hC₄, mul_pos (show 0 < K by positivity) hB0]) (Real.exp_pos _).le
  · rw [form s Y η hreg₁ hb]; have hrow := Hs y hy3 R hR n hn s hs
    have hsum : |∑ p ∈ P, F s Y η p| ≤ K * (R.coupling * B) := bound (F s Y η) _ fun p _ => by
      unfold F; split
      · rename_i h
        rw [abs_mul, abs_of_pos hx, hB]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) hx.le
        · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hnorm ⟨_, h⟩) hC₃.le)
          unfold BlockDensitySplit.segmentIntegral
          refine abs_unit_integral_le fun v hv => ?_; erw [segmentBond_eq, mul_comm _ C₃]
          exact UnitSphereBounds.abs_linear_single_le (fderiv ℝ s.densitySplit.totalCost (v • η)) ⟨_, h⟩
            (hrow.first (v • η) (smul_mem_closedBallsIn hbc hv) _) (η ⟨_, h⟩)
        · rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm _) 2) (by positivity)
      · rw [abs_zero]; positivity
    have hj (ξ) (hξ : s.InBalls ξ) : |s.logJacobianAt Y ξ| ≤ C₄ * R.coupling :=
      (Sz y R hR.params_eq hR.anchorRadius_eq (hy4.trans hR.le_coupling) n s Y ξ hξ).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_self hx.le) hC₄.le)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hsum (hj η hb))) (hj 0 hz)).trans ?_)
    linarith only [show 0 ≤ K * T.ballRadius * R.coupling by positivity]
end YangMills.Construction.ClusterExpansionOfAStep
