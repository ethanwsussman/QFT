import YangMills.Polymers.Contours.FactorsAtACaseProof
import YangMills.Polymers.Contours.TwoSettingsOnABoxProof
open scoped Classical
namespace YangMills.Construction.ClusterExpansionOfAStep
open MeasureTheory
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps RenormalizationStepParameters StepSettings
section Means
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Quaternion Topology
open LumpContours TorusBalls StepFloors
namespace GainMean
section ChartSettings
variable {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n)
theorem abs_fderiv_sub_le (hu : ∀ ξ, s.InBalls ξ → ContDiffAt ℝ 2 s.totalCost ξ) {M : s.free → s.free → ℝ}
    (hM : ∀ ξ, s.InBalls ξ → ∀ (b b' : s.free) (X X' : EuclideanSpace ℝ (Fin 3)), ‖X‖ = 1 → ‖X'‖ = 1 →
      |fderiv ℝ (fderiv ℝ s.totalCost) ξ (Pi.single b X) (Pi.single b' X')| ≤ M b b')
    {ζ : FreeCoords s.free} (hζ : s.InBalls ζ) (b : s.free) (X : EuclideanSpace ℝ (Fin 3)) :
    |fderiv ℝ s.totalCost ζ (Pi.single b X) - fderiv ℝ s.totalCost 0 (Pi.single b X)| ≤
      (∑ b', M b b' * ‖ζ b'‖) * ‖X‖ := by
  have hseg (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : s.InBalls (0 + t • (ζ - 0)) := by
    simpa only [sub_zero, zero_add] using! smul_mem_closedBallsIn (R := R) (free := s.free) (η := ζ) hζ ht
  have h := LocalCalculus.abs_bondPartialDeriv_sub_le_hessian_sum (A := s.totalCost) 0 ζ b X (M b)
    (fun t ht => hu _ (hseg t ht)) (fun t ht b' e => by
      have hc := hu _ (hseg t ht)
      rw [secondDerivAlong_of_differentiableAt _ _ _ _
        (LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two hc).differentiableAt,
        (hc.isSymmSndFDerivAt (by simp)).eq (bondVariation b' e) (bondVariation b X)]
      exact UnitSphereBounds.abs_bilinear_single_le (fderiv ℝ (fderiv ℝ s.totalCost) _) b b'
        (hM _ (hseg t ht) b b') X e)
  simpa only [bondPartialDeriv, bondVariation, Pi.zero_apply, sub_zero, Finset.sum_mul, mul_right_comm] using h
theorem coordNorm_lt_of_cutoffProduct_ne_zero {η : FreeCoords s.free} (h : s.cutoffProduct η ≠ 0) :
    ∀ b, coordNorm (η b) < R.ballRadius := by
  by_contra hη; exact h (cutoffProd_eq_zero (R := R) (free := s.free) (η := η) hη)
theorem weightedMean_lawDensity_eq_exp_shift
    {P V G : FreeCoords s.free → ℝ} (c : ℝ) (h : ∀ η ∈ openBallsIn R s.free, -P η = c + V η) :
    weightedMean (fun η => cutoffProd (R := R) η * Real.exp (V η)) G = weightedMean (s.lawDensity P) G := by
  symm; refine DeepCutoff.weightedMean_const_mul (c := Real.exp c) (Real.exp_pos _).ne' fun η => ?_
  change cutoffProd (R := R) η * Real.exp (-P η) = Real.exp c * (cutoffProd (R := R) η * Real.exp (V η))
  by_cases hη : η ∈ openBallsIn R s.free
  · rw [h η hη, Real.exp_add]; ring
  · rw [cutoffProd_eq_zero hη, zero_mul, zero_mul, mul_zero]
theorem weightedMean_interpolated (lam τ : ℝ) (X : Finset s.free) (hreg : (s.restrictedSplit lam X).IsRegular)
    (G : FreeCoords s.free → ℝ) : weightedMean ((s.restrictedSplit lam X).interpolatedDensity lam τ) G =
      weightedMean (fun η => s.cutoffProduct η * Real.exp (-s.cutGaussianMixPotential lam τ X η)) G := by
  refine weightedMean_lawDensity_eq_exp_shift s (P := s.cutGaussianMixPotential lam τ X) (-s.partPotential 0 0) ?_
  intro η hη
  rw [DeepCutoff.restrictedSplit_totalInteraction_eq s lam X hreg (openBallsIn_subset_closedBallsIn hη)]
  unfold gaussianPart
  rw [← Finset.mul_sum, sum_freeBondsAt (R := R) (n := n) (free := s.free) fun b => ‖η b‖ ^ 2]
  unfold ChartSetting.cutGaussianMixPotential; ring
theorem abs_interaction_sub_gaussianPart_le (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset s.free)
    (hc : ∀ η, s.InBalls η → ContDiffAt ℝ 3 s.totalCost η) (hρ : 0 ≤ R.ballRadius) (hx : 0 < R.coupling)
    {Y : TorusSite n} (hX : s.freeBondsOf Y ⊆ X) {M : s.free → s.free → ℝ} (hM0 : ∀ b b', 0 ≤ M b b')
    (hM : ∀ ξ, s.InBalls ξ → ∀ (b b' : s.free) (Z Z' : EuclideanSpace ℝ (Fin 3)), ‖Z‖ = 1 → ‖Z'‖ = 1 →
      |fderiv ℝ (fderiv ℝ s.totalCost) ξ (Pi.single b Z : FreeCoords s.free)
        (Pi.single b' Z' : FreeCoords s.free)| ≤ M b b')
    {J A₀ : ℝ} (hJ : ∀ ξ, s.InBalls ξ → |s.logJacobianAt Y ξ| ≤ J)
    (hA : ∀ b ∈ s.freeBondsOf Y, ∀ Z : EuclideanSpace ℝ (Fin 3),
      R.coupling * |fderiv ℝ s.totalCost 0 (Pi.single b Z : FreeCoords s.free)| ≤ A₀ * ‖Z‖)
    {η : FreeCoords s.free} (hη : s.InBalls η) : |(s.restrictedSplit lam X).interaction Y η - gaussianPart lam Y η| ≤
      2 * J + (∑ b ∈ freeBondsAt s.free Y, (A₀ * ‖η b‖ + R.coupling * ((∑ b', M b b' * ‖η b'‖) * ‖η b‖))) +
        gaussianPart lam Y η := by
  have hg : 0 ≤ gaussianPart (R := R) lam Y η := by
    unfold gaussianPart
    positivity [(Finset.sum_nonneg fun _ _ => by positivity : 0 ≤ ∑ b ∈ freeBondsAt s.free Y, ‖η b‖ ^ 2)]
  have hξ := Restriction.inBalls_restrictTo s X hρ η hη
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_nonneg hg).le); unfold BlockDensitySplit.interaction
  rw [Restriction.restrictedSplit_logJacobian_zero, Finset.mul_sum, two_mul, add_comm (J + J), ← add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ (hJ _ hξ))) (hJ _ (s.inBalls_zero hρ)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [← intervalIntegral.integral_const_mul]; refine abs_unit_integral_le fun v hv => ?_
  have hζ : s.InBalls (v • s.restrictTo X η) := smul_mem_closedBallsIn (R := R) (free := s.free) (η := s.restrictTo X η)
      hξ hv
  rw [abs_mul, abs_of_pos hx, Restriction.deriv_restrictedSplit_totalCost_of_mem s lam X (hX hb),
    Restriction.singleBond_eq, show s.restrictTo X η b = η b by simp [ChartSetting.restrictTo, hX hb]]
  change R.coupling * |lineDeriv ℝ s.totalCost (v • s.restrictTo X η) (Pi.single b (η b))| ≤ _
  rw [((hc _ hζ).differentiableAt (by norm_num)).lineDeriv_eq_fderiv]
  have h1 := abs_fderiv_sub_le s (fun ξ hξ => (hc ξ hξ).of_le (by norm_num)) hM hζ b (η b)
  have h2 : (∑ b', M b b' * ‖(v • s.restrictTo X η) b'‖) ≤ ∑ b', M b b' * ‖η b'‖ := by
    refine Finset.sum_le_sum fun b' _ => mul_le_mul_of_nonneg_left ?_ (hM0 b b')
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hv.2).trans ?_
    unfold ChartSetting.restrictTo; split_ifs
    · exact le_rfl
    · simp
  have hdiff := (abs_sub_abs_le_abs_sub _ _).trans (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
  linarith only [hA b hb (η b), mul_le_mul_of_nonneg_left hdiff hx.le]
end ChartSettings
section WeightedMeans
variable {m : ℕ} {free : Finset (TorusBond m)}
theorem abs_weightedMean_le_of_quadratic {d G : FreeCoords free → ℝ} (hd : ∀ η, 0 ≤ d η)
    (hpos : 0 < ∫ η, d η) (hI : ∀ f : FreeCoords free → ℝ, Continuous f → Integrable fun η => f η * d η)
    {x lam J A₀ m₀ P Bd : ℝ} (hx1 : 1 ≤ x) (hlam : 0 ≤ lam) (hA : 0 ≤ A₀) (hm0 : 0 ≤ m₀) (hP : 0 ≤ P)
    {FY : Finset free} {w : free → ℝ} {M : free → free → ℝ} (hM0 : ∀ b b', 0 ≤ M b b')
    (hpoint : ∀ η, d η ≠ 0 → |G η| ≤ 2 * J +
      (∑ b ∈ FY, (A₀ * ‖η b‖ + x * ((∑ b', M b b' * ‖η b'‖) * ‖η b‖))) + x * lam / 2 * ∑ b ∈ FY, ‖η b‖ ^ 2)
    (hmom : ∀ b, weightedMean d (fun η => ‖η b‖ ^ 2) ≤ w b * (m₀ / x))
    (hw : ∀ b, 1 ≤ w b) (hFY : ∀ b ∈ FY, w b = 1) (hPsum : ∀ b ∈ FY, ∑ b', M b b' * w b' ≤ P)
    (hcard : (FY.card : ℝ) ≤ Bd) : |weightedMean d G| ≤ 2 * J + Bd * (A₀ ^ 2 / 2 + ((1 + lam) / 2 + P) * m₀) := by
  let c := 1 + lam + P
  let g (b : free) (η : FreeCoords free) := A₀ ^ 2 / 2 + x / 2 * (c * ‖η b‖ ^ 2 + ∑ b', M b b' * ‖η b'‖ ^ 2)
  have hcont (b : free) : Continuous fun η : FreeCoords free => ‖η b‖ ^ 2 :=
    (continuous_norm.comp (continuous_apply b)).pow 2
  have hquad (b : free) : Continuous fun η : FreeCoords free => c * ‖η b‖ ^ 2 + ∑ b', M b b' * ‖η b'‖ ^ 2 :=
    (continuous_const.mul (hcont b)).add (continuous_finsetSum _ fun b' _ => continuous_const.mul (hcont b'))
  have hgc (b) : Continuous (g b) := continuous_const.add (continuous_const.mul (hquad b))
  have hbd (η) (hη : d η ≠ 0) : |G η| ≤ 2 * J + ∑ b ∈ FY, g b η := by
    refine (hpoint η hη).trans ?_; rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun b hb => ?_); let t := ‖η b‖
    have hrow : ∑ b', M b b' ≤ P :=
      (Finset.sum_le_sum fun b' _ => le_mul_of_one_le_right (hM0 b b') (hw b')).trans (hPsum b hb)
    have hcross : 2 * ((∑ b', M b b' * ‖η b'‖) * t) ≤ P * t ^ 2 + ∑ b', M b b' * ‖η b'‖ ^ 2 := by
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hrow (sq_nonneg _)) le_rfl)
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b' _ => ?_; nlinarith only [mul_nonneg (hM0 b b') (sq_nonneg (‖η b'‖ - t))]
    unfold g c; unfold t at hcross
    nlinarith only [sq_nonneg (A₀ - ‖η b‖), mul_le_mul_of_nonneg_right hx1 (sq_nonneg ‖η b‖),
      mul_le_mul_of_nonneg_left hcross (show 0 ≤ x by linarith)]
  have hone (b) (hb : b ∈ FY) : weightedMean d (g b) ≤ A₀ ^ 2 / 2 + ((1 + lam) / 2 + P) * m₀ := by
    have hsum : Continuous fun η : FreeCoords free => ∑ b', M b b' * ‖η b'‖ ^ 2 :=
      continuous_finsetSum _ fun b' _ => continuous_const.mul (hcont b')
    have hnb := hmom b; rw [hFY b hb, one_mul] at hnb
    have hrest : ∑ b', M b b' * weightedMean d (fun η => ‖η b'‖ ^ 2) ≤ P * (m₀ / x) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hPsum b hb) (by positivity : 0 ≤ m₀ / x))
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun b' _ => ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hmom b') (hM0 b b')
    unfold g
    rw [StepSettings.WeightedMean.add (hI _ continuous_const)
      (hI (fun η => x / 2 * (c * ‖η b‖ ^ 2 + ∑ b', M b b' * ‖η b'‖ ^ 2)) (continuous_const.mul (hquad b))),
      StepSettings.WeightedMean.const hpos.ne', StepSettings.WeightedMean.const_mul,
      StepSettings.WeightedMean.add (hI (fun η => c * ‖η b‖ ^ 2) (continuous_const.mul (hcont b))) (hI _ hsum),
      StepSettings.WeightedMean.sum (Finset.univ : Finset free) (d := d) (g := fun b' η => M b b' * ‖η b'‖ ^ 2)
        (fun b' _ => hI _ (continuous_const.mul (hcont b')))]
    simp only [StepSettings.WeightedMean.const_mul]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hnb (show 0 ≤ c by positivity)) hrest)
      (by positivity : 0 ≤ x / 2)).trans_eq ?_)
    unfold c
    field_simp <;> ring
  have hs := continuous_finsetSum FY fun b _ => hgc b
  refine (StepSettings.WeightedMean.abs_le_mean hd
    (hI (fun η => 2 * J + ∑ b ∈ FY, g b η) (continuous_const.add hs)) hbd).trans ?_
  rw [StepSettings.WeightedMean.add (hI _ continuous_const) (hI _ hs), StepSettings.WeightedMean.const hpos.ne',
    StepSettings.WeightedMean.sum FY (g := g) fun b _ => hI _ (hgc b)]
  refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ _ hone).trans ?_)
  rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
end WeightedMeans
section Estimates
variable {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n)
theorem deriv_partPotential_line {b : s.free} {Z : EuclideanSpace ℝ (Fin 3)}
    (hc : DifferentiableAt ℝ s.totalCost 0) (hu : DifferentiableAt ℝ (s.partPotential 0) 0) :
    fderiv ℝ (s.partPotential 0) 0 (Pi.single b Z) = R.coupling * fderiv ℝ s.totalCost 0 (Pi.single b Z) -
        fderiv ℝ (fun η => ∑ Y : TorusSite n, s.logJacobianAt Y η) 0 (Pi.single b Z) := by
  have hj : (fun η => ∑ Y : TorusSite n, s.logJacobianAt Y η) =
      fun η => R.coupling * s.totalCost η - s.partPotential 0 η := funext fun η => by
    have h := DeepCutoff.partPotential_eq s 0 η; rw [zero_mul, sub_zero] at h
    change s.partPotential 0 η = R.coupling * s.totalCost η - ∑ Y : TorusSite n, s.logJacobianAt Y η at h
    rw [h, sub_sub_cancel]
  rw [hj, fderiv_fun_sub (hc.const_mul R.coupling) hu, fderiv_const_mul hc,
    _root_.sub_apply, _root_.smul_apply, smul_eq_mul, sub_sub_cancel]
-- Freeze the original potential first. Mixing the two frozen laws then
-- gives the Gaussian interpolation, with no larger force at the origin.
open BallLaws in
private theorem convex_mix {lam τ Cu : ℝ} (hpart : s.HasFullDecay (s.partPotential 0) lam Cu)
    (hCM : ChartPotentialConvex) (hσ : 0 < R.params.threshold) (hrt : 0 < R.params.rt)
    (hx : 0 < R.coupling) (hlam : 0 < lam) (hρ : 0 < R.ballRadius) (X : Finset s.free) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∃ (Ψ : BondField s.free → ℝ) (K : s.free → s.free → ℝ),
      (∀ η, s.InBalls η → Ψ =ᶠ[𝓝 η] s.cutGaussianMixPotential lam τ X) ∧
      IsUniformlyConvexDecaying R.ballRadius (R.coupling * lam / 8) R.params.rt s.bondDist Ψ K ∧
      ∀ b Z, |fderiv ℝ Ψ 0 (bondVariation b Z)| ≤ |fderiv ℝ (s.partPotential 0) 0 (bondVariation b Z)| := by
  obtain ⟨Φ, L, hΦ, hcv, -, -⟩ := hCM R lam Cu hσ hrt hx hlam n s _ hpart
  have hm : 0 < R.coupling * lam / 8 := by positivity
  have cut := isUniformlyConvexDecaying_restrictedPotential hρ hm
    (LocalMeans.isPseudoMetricOnBonds_bondDist s) hcv (show 2 * (R.coupling * lam / 8) ≤ R.coupling * lam by linarith)
  have hz := s.inBalls_zero hρ.le
  refine ⟨_, _, ?_, isUniformlyConvexDecaying_convexComb hτ0 hτ1 (cut ∅) (cut X), fun b Z => ?_⟩
  · intro η hη; have hηX := hΦ _ (Restriction.inBalls_restrictTo s X hρ.le η hη)
    filter_upwards [((Restriction.continuous_restrictTo s X).tendsto η).eventually hηX] with ζ hζ
    have h0 : restrictToSet (∅ : Finset s.free) ζ = 0 := funext fun b => by simp [restrictToSet]
    unfold restrictedPotential ChartSetting.cutGaussianMixPotential
    rw [h0, (hΦ 0 hz).eq_of_nhds, Finset.sdiff_empty, ← LocalMeans.restrictTo_eq_restrictToSet s X ζ, hζ, add_comm]
  · rw [BallLaws.fderiv_linComb (cut ∅).smooth (cut X).smooth,
      LocalMeans.fderiv_restrictedPotential_bondVariation hcv.smooth,
      LocalMeans.fderiv_restrictedPotential_bondVariation hcv.smooth, ← (hΦ 0 hz).fderiv_eq]
    have h0 : restrictToSet X (0 : BondField s.free) = 0 := funext fun b => by simp [restrictToSet]
    simp only [Finset.notMem_empty, if_false, Pi.zero_apply, inner_zero_left, mul_zero, zero_add, h0]
    rw [abs_mul, abs_of_nonneg hτ0]; refine (mul_le_of_le_one_left (abs_nonneg _) hτ1).trans ?_
    split
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
-- A slope growing like exp(z/2) costs one power of the distance weight
-- in the convexity estimate. The other power makes the row summable.
private theorem moment_le_of_slopes {ι : Type} [Fintype ι] {x lam A W t m : ℝ} {z d g : ι → ℝ} (hx1 : 1 ≤ x)
    (hlam : 0 < lam) (hW0 : 0 ≤ W) (ht : 0 ≤ t) (hz : ∀ i, z i ≤ t + d i) (hW : ∑ i, Real.exp (-d i) ≤ W)
    (hg : ∀ i, g i ^ 2 ≤ (A * Real.exp (z i / 2)) ^ 2) (hfact : m ≤ 6 * W / (x * lam / 8) + ((x * lam / 8) ^ 2)⁻¹ *
    ∑ i, Real.exp (-(2 * d i)) * g i ^ 2) : m ≤ Real.exp t * ((48 * W / lam + 64 / lam ^ 2 * A ^ 2 * W) / x) := by
  have hx : 0 < x := by linarith
  have hsum : ∑ i, Real.exp (-(2 * d i)) * g i ^ 2 ≤ A ^ 2 * Real.exp t * W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ A ^ 2 * Real.exp t))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (hg i) (Real.exp_pos (-(2 * d i))).le).trans ?_
    calc
      _ = A ^ 2 * Real.exp (-(2 * d i) + (z i / 2 + z i / 2)) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ A ^ 2 * Real.exp (t + -d i) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hz i])) (sq_nonneg _)
      _ = _ := by rw [Real.exp_add, mul_assoc]
  have hdiv : ((x * lam / 8) ^ 2)⁻¹ ≤ 64 / lam ^ 2 / x := by
    calc
      _ = 64 / lam ^ 2 / x ^ 2 := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hx (by nlinarith)
  have hbase := le_mul_of_one_le_left (by positivity : 0 ≤ 6 * W / (x * lam / 8)) (Real.one_le_exp ht)
  refine hfact.trans ((add_le_add hbase (mul_le_mul hdiv hsum ?_ (by positivity))).trans_eq (by field_simp <;> ring))
  exact Finset.sum_nonneg fun _ _ => by positivity

end Estimates
-- Arithmetic
theorem two_mul_add_le_mul {Cj Lg K : ℝ} (hL : 1 ≤ Lg) (hK : 0 ≤ K) : 2 * (Cj * Lg) + K ≤ (2 * Cj + K + 1) * Lg := by
  nlinarith
end GainMean
open GainMean in
theorem gainMeanLogBound_of_estimates (hConv : SettingsUniformlyConvex) (hCost : CostHessianFloor)
    (hII : ConvexBallLaws.SecondMomentBound) (hCM : ChartPotentialConvex)
    (hPiece : LogJacobianIsPotentialPiece) (hLog : LogJacobianBound) (hRim : CutoffFactorIsRadialCutoff)
    (hReg : DensitySplitRegular) : GainMeanLogBound := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and (AtSmallStepRate.and hConv hCost) hReg) ?_
  rintro T hT ⟨⟨⟨Cc, yc, hCc, hCT⟩, ⟨Ch, yh, hCh, hHT⟩⟩, yr, hRegT⟩
  obtain ⟨CJ, yJ, hCJ, hSJ⟩ := hPiece T hT; obtain ⟨Cj, yj, hCj, hLg⟩ := hLog T hT
  have hrtT : 0 < T.rt := hT.rt_pos; have hlam := StepFloors.lam_pos hT
  have hLpos : (0 : ℝ) < T.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T.side)
  set Bd : ℝ := 4 * (T.side : ℝ) ^ 4; set W := Bd * ExponentialSums.expLatticeSum T.rt
  have hBd0 : 0 ≤ Bd := by positivity
  have hW0 : 0 ≤ W := mul_nonneg hBd0 (pow_nonneg (tsum_nonneg fun k => (Real.exp_pos _).le) 4)
  set c₂ : ℝ := T.rt / (32 * T.side); have hc₂0 : 0 < c₂ := by positivity
  obtain ⟨yf, hF⟩ := StepFloors.eventuallyAbove T hT 1 c₂ one_pos hc₂0
  set m₀ : ℝ := 48 * W / T.lam + 64 / T.lam ^ 2 * (1 + CJ + Cc) ^ 2 * W
  set Q : ℝ := 1 / 2 + ((1 + T.lam) / 2 + (T.lam / 16 + Ch * W)) * m₀; have hQ0 : 0 ≤ Q := by positivity
  refine ⟨2 * Cj + Bd * Q + 1, max (max (max yc (max yh yr)) yJ) (max yj yf),
    by positivity, fun y hy R hR n _ hn s hs c Y hst hoff X hX τ hτ0 hτ1 => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨hyc, hyh, hyr⟩, hyJ⟩, hyj, hyf⟩ := hy
  have hfl := hF R.coupling (hyf.trans hR.le_coupling)
  obtain ⟨hx3, hlog1⟩ := StepFloors.floor_lower_bounds hT hfl
  have hx1 : 1 ≤ R.coupling := by linarith
  have hx : 0 < R.coupling := zero_lt_one.trans_le hx1
  have hcut : IsCutoff R.ballRadius R.barrierFn := hR.cutoff_at_ball hT
  have hρ0 : 0 < R.ballRadius := hR.step_ballRadius_eq.symm ▸ hT.ballRadius_pos
  have hcr := hHT y hyh R hR n hn s hs; obtain ⟨_, hparts⟩ := hCT y hyc R hR n hn s hs
  have hBdR (Z : TorusSite n) :
      (((Finset.univ : Finset s.free).filter fun b => bondBlock (R := R) b.1 = Z).card : ℝ) ≤ Bd := by
    simpa only [hR.side_eq] using LocalMeans.card_bondBlock_le s Z
  have hWR (b₀ : s.free) : ∑ b, Real.exp (-(R.params.rt * s.bondDist b₀ b)) ≤ W := by
    rw [hR.rt_eq]
    have h := LocalMeans.sum_free_exp_bondDist_le s T.rt (ExponentialSums.expLatticeSum T.rt) b₀
      (by simpa only [neg_mul] using ExponentialSums.sum_torus_exp_le hrtT (bondBlock (R := R) b₀.1))
    simpa only [hR.side_eq] using h
  have hJ : ∀ ξ, s.InBalls ξ → |s.logJacobianAt Y ξ| ≤ Cj * Real.log R.coupling := fun ξ hξ =>
    hLg y R hR.params_eq hR.anchorRadius_eq (hyj.trans hR.le_coupling) n s Y ξ hξ
  have hq : R.coupling ≤ Real.exp (R.params.rt / (32 * R.params.side) * (R.range : ℝ)) := by
    rw [hR.rt_eq, hR.side_eq]
    have h := StepFloors.floor_tail_le_one hfl hx1 zero_le_one le_rfl le_rfl le_rfl
    rwa [one_mul, Real.rpow_one, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at h
  -- Interpolate the pointwise Hessian bound and its exponential row estimate.
  have hrt : 0 < R.params.rt := by rwa [hR.rt_eq]
  have hpart := hparts 0 le_rfl zero_le_one; have hρ := hρ0.le
  have hL : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne _)
  let u := s.cutGaussianMixPotential T.lam τ X
  let d : FreeCoords s.free → ℝ := fun η => s.cutoffProduct η * Real.exp (-(u η))
  obtain ⟨Ψ, K, hgerm, hconv, hforce⟩ := convex_mix s hpart hCM
    (by rw [hR.threshold_eq]; exact hT.σ_pos) hrt hx hlam hρ0 X hτ0 hτ1
  have hdens : d = ballDensity (cutoffFactor R.ballRadius R.barrierFn) Ψ := cutoffDensity_eq_ballDensity_of_germ s hgerm
  have hr := hRim R.ballRadius R.barrierFn hρ0 hcut
  have hd0 (η) : 0 ≤ d η := mul_nonneg (cutoffProd_nonneg (R := R) η) (Real.exp_pos _).le
  have hI : ∀ f : FreeCoords s.free → ℝ, Continuous f → Integrable fun η => f η * d η := by
    rw [hdens]
    exact fun f hf => ConvexMeasures.LocalCovariance.integrable_mul_ballDensity hρ0 hr hconv.smooth.continuous hf
  have hpos : 0 < ∫ η, d η := by
    rw [hdens]; exact ConvexMeasures.LocalCovariance.integral_ballDensity_pos hρ0 hr hconv.smooth.continuous
  obtain ⟨M, hMb, hMC, hMrows⟩ := hcr.decay; have hz := s.inBalls_zero hρ
  have hSJ0 := (hSJ y hyJ R hR n hn s hs).first 0 hz
  have hM0 (b) (b') : 0 ≤ M b b' := by
    have hu1 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ = 1 := by simp
    exact (abs_nonneg _).trans (hMb 0 hz b b' _ _ hu1 hu1)
  have hblock (b) (hb : b ∈ freeBondsAt s.free Y) : bondBlock (R := R) b.1 = Y := (Finset.mem_filter.mp hb).2
  have hA (b) (hb : b ∈ s.freeBondsOf Y) (Z : EuclideanSpace ℝ (Fin 3)) :
      R.coupling * |fderiv ℝ s.totalCost 0 (Pi.single b Z : FreeCoords s.free)| ≤ 1 * ‖Z‖ := by
    have h := UnitSphereBounds.norm_le (g := R.coupling • bondDifferential s.totalCost 0 b)
      (fun a X => map_smul _ a X) (M := 1) (fun X hX => by
        rw [Real.norm_eq_abs, _root_.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hx]
        exact hcr.frameSlope c Y hst hoff b X hX (by rw [hblock b hb, supDist_self]; simp)) Z
    rwa [Real.norm_eq_abs, _root_.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hx] at h
  let z (b : s.free) := R.params.rt * (supDist (bondBlock (R := R) b.1) Y : ℝ)
  have hz0 (b) : 0 ≤ z b := by unfold z; positivity
  have hslope (b) (Z) (hZ : ‖Z‖ = 1) :
      |fderiv ℝ (s.partPotential 0) 0 (Pi.single b Z)| ≤ (1 + CJ + Cc) * Real.exp (z b / 2) := by
    by_cases hb' : (16 * R.params.side : ℝ) * supDist (bondBlock (R := R) b.1) Y ≤ R.range
    · refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ 1 + CJ + Cc)
        (Real.one_le_exp (div_nonneg (hz0 b) (by norm_num))))
      refine le_trans ?_ (le_add_of_nonneg_right hCc.le)
      rw [deriv_partPotential_line s
        ((hcr.smooth 0 hz).differentiableAt (by norm_num))
        ((hpart.smooth 0 hz).differentiableAt (by norm_num))]
      refine (abs_sub _ _).trans (add_le_add ?_ (hSJ0 b Z hZ))
      rw [abs_mul, abs_of_pos hx]; exact hcr.frameSlope c Y hst hoff b Z hZ hb'
    · have hside : (0 : ℝ) < R.params.side := by exact_mod_cast hL
      have hfar : R.coupling ≤ Real.exp (z b / 2) := by
        refine hq.trans (Real.exp_le_exp.mpr ?_)
        refine (mul_le_mul_of_nonneg_left (not_le.mp hb').le
          (by positivity : 0 ≤ R.params.rt / (32 * R.params.side))).trans_eq ?_
        unfold z
        field_simp <;> ring
      exact (hpart.first 0 hz b Z hZ).trans
        (mul_le_mul (by linarith : Cc ≤ 1 + CJ + Cc) hfar hx.le (by positivity))
  have hdist := LocalMeans.isPseudoMetricOnBonds_bondDist s
  have hsumW (b₀ : s.free) : ∑ b, Real.exp (-(2 * R.params.rt * s.bondDist b b₀)) ≤ W := by
    refine le_trans (Finset.sum_le_sum fun b _ => Real.exp_le_exp.mpr ?_) (hWR b₀); rw [hdist.symm b₀ b]
    have hd : 0 ≤ s.bondDist b b₀ := by unfold ChartSetting.bondDist; positivity
    linarith [mul_nonneg hrt.le hd]
  have hgrad (b : s.free) : bondGradNorm Ψ b 0 ≤ (1 + CJ + Cc) * Real.exp (z b / 2) := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun Z hZ => ?_
    rw [Real.norm_eq_abs]; exact (hforce b Z).trans (hslope b Z hZ)
  have hmom (b : s.free) : weightedMean d (fun η => ‖η b‖ ^ 2) ≤ Real.exp (z b) * (m₀ / R.coupling) := by
    refine moment_le_of_slopes (d := fun b' => R.params.rt * s.bondDist b b') (z := z)
      (A := 1 + CJ + Cc) (g := fun b' => bondGradNorm Ψ b' 0) hx1 hlam hW0 (hz0 b) ?_ (hWR b)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hgrad i) 2) ?_
    · intro b'
      have h : (supDist (bondBlock (R := R) b'.1) Y : ℝ) ≤ supDist (bondBlock (R := R) b.1) Y + s.bondDist b b' := by
        unfold ChartSetting.bondDist bondBlockDist
        rw [add_comm, supDist_comm (bondBlock (R := R) b.1) (bondBlock (R := R) b'.1)]
        exact_mod_cast supDist_triangle (bondBlock (R := R) b'.1) (bondBlock (R := R) b.1) Y
      simpa only [z, mul_add] using mul_le_mul_of_nonneg_left h hrt.le
    · rw [hdens]; have hsym (b') : s.bondDist b' b = s.bondDist b b' := hdist.symm _ _
      have hmean := hII s.free R.ballRadius (R.coupling * T.lam / 8) R.params.rt W s.bondDist Ψ K
        R.barrierFn hρ0 (by positivity) hrt.le hcut hdist hconv hsumW b
      simp only [hsym, mul_assoc] at hmean; simpa only [mul_assoc] using! hmean
  have hrow (b) (hb : b ∈ freeBondsAt s.free Y) : ∑ b', M b b' * Real.exp (z b') ≤ T.lam / 16 + Ch * W := by
    refine le_trans ?_ (add_le_add (hMrows b) (mul_le_mul_of_nonneg_left (hWR b) hCh.le))
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun b' _ => ?_
    have he : z b' = R.params.rt * s.bondDist b b' := by
      unfold z ChartSetting.bondDist bondBlockDist; rw [hblock b hb, TorusFields.supDist_comm]
    simpa only [he, ChartSetting.bondDist, mul_assoc] using
      ChartPotential.weighted_entry_le (d := z b') (hM0 b b') (hMC b b')
  have hcore := abs_weightedMean_le_of_quadratic hd0 hpos hI
    (G := fun η => (s.restrictedSplit T.lam X).interaction Y η - gaussianPart T.lam Y η)
    (x := R.coupling) (lam := T.lam) (J := Cj * Real.log R.coupling) (A₀ := 1) (m₀ := m₀)
    (P := T.lam / 16 + Ch * W) (Bd := Bd) hx1 hlam.le zero_le_one (by positivity) (by positivity)
    (FY := freeBondsAt s.free Y) (w := fun b => Real.exp (z b)) (M := M) hM0
    (fun η hη => abs_interaction_sub_gaussianPart_le s T.lam hlam.le X hcr.smooth hρ hx hX hM0 hMb hJ hA
      fun b => (coordNorm_lt_of_cutoffProduct_ne_zero s (left_ne_zero_of_mul hη) b).le) hmom
    (fun b => Real.one_le_exp (hz0 b)) (fun b hb => by simp [z, hblock b hb, supDist_self]) hrow (hBdR Y)
  have hreg := Restriction.restrictedSplit_isRegular s T.lam X hρ0 (hRegT y hyr R hR n hn s hs)
  refine le_trans ?_ (two_mul_add_le_mul (Cj := Cj) hlog1 (mul_nonneg hBd0 hQ0))
  simpa only [weightedMean_interpolated s T.lam τ X hreg, one_pow, Q] using hcore
end Means
section Densities
open StepCosts StepFloors
namespace DensityBound
variable {R : StepSetup} {n : ℕ}
theorem activity_restrictedSplit_univ [NeZero n] (s : ChartSetting R n) (lam : ℝ) (Y : TorusSite n) :
    (s.restrictedSplit lam Finset.univ).activity lam Y = s.blockActivity lam Y := by
  exact (DeepCutoff.restrictedSplit_univ s lam).symm ▸ (by rfl)
theorem storedBlockSet_empty [NeZero n] (s : ChartSetting R n) (h : s.support = ∅) : s.storedBlockSet ⟨∅, ∅⟩ = ∅ := by
  ext y
  simp [ChartSetting.storedBlockSet, mem_coreBlocks_iff_exists, ChartSetting.storedComponents,
    clusterComponents, sitesInBlocks, chainComponents, h]
end DensityBound
open DensityBound in
theorem activityNearLevelShare_holds (hMean : GainMeanLogBound) (hCostS : EnergyAndFrameBounds)
    (hLog : LogJacobianBound) (hThree : ExpansionBasicBounds)
    (hFlat : flatTopVanishingStatement) : ActivityNearLevelShare := by
  obtain ⟨rt₀, hrt₀, hM⟩ := hMean; refine ⟨rt₀, hrt₀, fun T hT hrt => ?_⟩
  obtain ⟨Cm, ym, hCm, hMT⟩ := hM T hT hrt
  obtain ⟨y1, hCost⟩ := hCostS T hT; obtain ⟨Cj, yj, hCj, hJ⟩ := hLog T hT
  obtain ⟨Cg, yg, hCg, hG⟩ := gaussianLogMassLeLog_holds T.lam T.ballRadius T.cutoff
    (StepFloors.lam_pos hT) hT.ballRadius_pos hT.cut
  have hE := StepFloors.E_pos hT; let N : ℕ := 4 * T.n₀ + 2 ^ 16
  obtain ⟨yf, hF⟩ := StepFloors.eventuallyAbove T hT N 1 (by unfold N; positivity) one_pos
  set L4 : ℝ := (T.side : ℝ) ^ 4 with hL4; let C := 1 + Cj + Cg * (L4 * 4) + Cm + 2 * T.E * L4
  refine ⟨C, max (max (max ym y1) (max yj yg)) (max yf T.floorMin), by unfold C; positivity, ?_⟩
  intro y hy R hR n _ hn s hs; simp only [max_le_iff] at hy
  obtain ⟨⟨⟨hym, hy1⟩, hyj, hyg⟩, hyf, hyT⟩ := hy
  have hB (c : SettingCore R n) (Y : TorusSite n) (hst : s.IsCoreOf c)
      (hoff : s.AwayFromCore c Y) (X : Finset s.free) (hX : s.freeBondsOf Y ⊆ X) :
      |(s.restrictedSplit T.lam X).activity T.lam Y +
        R.coupling * levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse| ≤
        C * Real.log R.coupling := by
    unfold C
    have hx : y ≤ R.coupling := hR.le_coupling; have hFx := hF R.coupling (hyf.trans hx)
    obtain ⟨hx3, hlog1⟩ := floor_lower_bounds hT hFx; have hxpos : 0 < R.coupling := by linarith
    have hρe : R.ballRadius = T.ballRadius := hR.step_ballRadius_eq
    have hρ0 : 0 ≤ R.ballRadius := hρe.symm ▸ hT.ballRadius_pos.le
    set D := s.restrictedSplit T.lam X with hD
    set a := levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse with ha
    set I₁ := ∫ τ in (0 : ℝ)..1, weightedMean (D.interpolatedDensity T.lam τ)
      (fun η => D.interaction Y η - gaussianPart T.lam Y η) with hI₁
    set I₂ := ∫ ν in (0 : ℝ)..1, weightedMean (D.perturbedDensity ν) (D.density Y) with hI₂
    have hzeta : D.activity T.lam Y + R.coupling * a = -(R.coupling * (s.blockCostAt Y 0 - a)) +
        s.logJacobianAt Y 0 + R.gaussianLogMass T.lam * ((freeBondsAt s.free Y).card : ℝ) - I₁ + I₂ := by
      have hc0 : D.cost Y 0 = s.blockCostAt Y 0 := Restriction.restrictedSplit_cost_zero s T.lam X Y
      have hj0 : D.logJacobian Y 0 = s.logJacobianAt Y 0 := Restriction.restrictedSplit_logJacobian_zero s T.lam X Y
      show -(R.coupling * D.cost Y 0) + D.logJacobian Y 0 +
        R.gaussianLogMass T.lam * ((freeBondsAt s.free Y).card : ℝ) - I₁ + I₂ + R.coupling * a = _
      rw [hc0, hj0]; ring
    have t1 : |R.coupling * (s.blockCostAt Y 0 - a)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hxpos]
      exact (hCost y hy1 R hR).2 n (by rw [hR.n₀_eq]; exact hn) s hs c Y hst hoff
    have t2 := hJ y R hR.params_eq hR.anchorRadius_eq (hyj.trans hx) n s Y 0 (s.inBalls_zero hρ0)
    have hcardL : ((freeBondsAt s.free Y).card : ℝ) ≤ L4 * 4 := by
      rw [hL4, ← hR.side_eq, mul_comm _ (4 : ℝ)]; exact LocalMeans.card_bondBlock_le s Y
    have t3 : |R.gaussianLogMass T.lam * ((freeBondsAt s.free Y).card : ℝ)| ≤ Cg * Real.log R.coupling * (L4 * 4) := by
      have h1 := hG R hρe (by rw [hR.barrierFn_eq]) (hyg.trans hx)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((freeBondsAt s.free Y).card : ℝ))]
      exact mul_le_mul h1 hcardL (Nat.cast_nonneg _) (by positivity)
    have t4 : |I₁| ≤ Cm * Real.log R.coupling := by
      exact abs_unit_integral_le fun τ hτ => hMT y hym R hR n hn s hs c Y hst hoff X hX τ hτ.1 hτ.2
    have hfits : R.params.Admissible := hR.params_admissible hT hyT
    have hrange : 4 * R.params.n₀ + 2 ^ 16 ≤ clusterRange R.coupling := by
      rw [hR.n₀_eq]; exact_mod_cast (show (N : ℝ) ≤ clusterRange R.coupling from hFx.range_ge)
    have hfar (y') (hy' : y' ∈ sitesInBlocks R.params.side {Y}) (z) (hz : z ∈ s.support) :
        (clusterRange R.coupling : ℝ) / 4 ≤ supDist y' z := by
      by_contra! hlt
      have hY : Y ∈ s.storedBlockSet c := by
        refine (ClassNeighbourhood.mem_storedBlockSet s c).mpr
          ⟨y', ?_, z, Finset.mem_union_left _ (Finset.mem_union_right _ hz), ?_⟩
        · simpa [sitesInBlocks] using hy'
        · have hd : (supDist y' z : ℝ) ≤ 4 * (clusterRange R.coupling : ℝ) := by
            linarith [Nat.cast_nonneg (α := ℝ) (clusterRange R.coupling)]
          exact_mod_cast hd
      simpa only [supDist_self, Nat.mul_zero, Nat.not_lt_zero] using hoff Y hY
    have hphi (ζ : FreeCoords s.free) (hζ : s.InBalls ζ) : |s.blockDensityAt Y ζ| ≤ 2 * T.E * L4 := by
      have hcard : ((sitesInBlocks R.params.side {Y}).card : ℝ) = L4 := by
        rw [hL4, BlockPlaces.card_sitesInBlocks_singleton_eq, hR.side_eq, Nat.cast_pow]
      show |∑ y' ∈ sitesInBlocks R.params.side {Y},
        R.siteDensity (n * R.params.side) y' (s.field ζ) s.support s.labelling| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * T.E) (fun y' hy' => ?_)).trans_eq ?_
      · rw [← hR.E_eq]
        exact abs_siteDensity_of_far hThree hs hfits hR.isStep.1 hxpos hrange
          (by rw [hR.n₀_eq]; exact hn) hζ y' (hfar y' hy')
      · rw [nsmul_eq_mul, hcard, mul_comm]
    have hM0 : 0 ≤ 2 * T.E * L4 := by positivity
    have t5 : |I₂| ≤ 2 * T.E * L4 := by
      refine abs_unit_integral_le fun ν _ => StepSettings.WeightedMean.abs_le hM0 (fun η => ?_) fun η hη => ?_
      · exact mul_nonneg (cutoffProd_nonneg η) (Real.exp_pos _).le
      · have hc : cutoffProd (R := R) η ≠ 0 := left_ne_zero_of_mul hη
        exact hphi _ (Restriction.inBalls_restrictTo s X hρ0 η fun b =>
          (GainMean.coordNorm_lt_of_cutoffProduct_ne_zero s (η := η) hc b).le)
    rw [hzeta, abs_le]; rw [abs_le] at t1 t2 t3 t4 t5
    have he := le_mul_of_one_le_right hM0 hlog1
    constructor <;> linarith only [t1, t2, t3, t4, t5, hlog1, he]
  refine ⟨fun c Y hst hoff => ⟨?_, hB c Y hst hoff⟩, fun hst hV hYt Y => ?_⟩
  · rw [← activity_restrictedSplit_univ]; exact hB c Y hst hoff _ (Finset.subset_univ _)
  · have hoff : s.AwayFromCore ⟨∅, ∅⟩ Y := fun Z hZ => by rw [storedBlockSet_empty s hYt] at hZ; simp at hZ
    have h1 := hB ⟨∅, ∅⟩ Y hst hoff _ (Finset.subset_univ _); rw [activity_restrictedSplit_univ] at h1
    have hsh : levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse = 0 := by
      rw [hV]
      exact (hFlat (torusFrame R.params.side R.depth n) R.params.coupling _ (by rw [hR.coupling_eq]; linarith [hT.a_ge])
        (by show Odd R.params.side; rw [hR.side_eq]; exact hT.L_odd)).2.2 _
    rwa [hsh, mul_zero, add_zero] at h1
end Densities
theorem nearPotentialLeEnergy_of_bounds (h₁ : farBlockDensityVariationBound)
    (h₂ : LogJacobianBound) (h₃ : ExpansionBasicBounds) :
    NearPotentialLeEnergy := fun T hT => by
  obtain ⟨C1, y1, hC1, H1⟩ := h₁ T hT
  obtain ⟨C2, y2, hC2, H2⟩ := h₂ T hT
  have hEpos := (StepFloors.E_pos hT).le
  refine ⟨C1 + C2 + (T.side : ℝ) ^ 4 * (1 + 2 * T.E), max (max y1 y2)
      (max T.floorMin (max 3 (((4 * T.n₀ + 2 ^ 16 + 4 * (T.side + 2) : ℕ) : ℝ) ^ 100))), by positivity, ?_⟩
  intro y hy R hR n _ hn s c hs hc K hK Yk hYk hYkK hfar η hη
  simp only [max_le_iff] at hy; obtain ⟨⟨hy1, hy2⟩, hy3, hy4, hy5⟩ := hy
  have hrow := hR.isStep.1; have hfit := hR.params_admissible hT hy3; have hxy := hR.le_coupling
  have hbig : 4 * T.n₀ + 2 ^ 16 + 4 * (T.side + 2) ≤ R.range := TorusLumps.le_clusterRange_of_nat_pow_le (hy5.trans hxy)
  have hr : 4 * (R.params.side + 2) ≤ R.range := hR.side_eq.symm ▸ (by omega)
  have hfl : 4 * R.params.n₀ + 2 ^ 16 ≤ R.range := hR.n₀_eq.symm ▸ (by omega)
  have hrpos : (1 : ℝ) ≤ (R.range : ℝ) := by exact_mod_cast (show 1 ≤ R.range by omega)
  have hlog : 1 ≤ Real.log R.coupling := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  set N := blocksNear R.params.side R.range (K.biUnion id) with hN
  set ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3) := fun b => η b.1 with hζ
  have hρ : 0 ≤ R.ballRadius := (R.ballRadius_pos_of_threshold hfit.σ_pos).le
  have hin := extendByZero_inBalls s N ζ hρ fun b => hη b.1; have hoff := H1 y hy1 R hR n hn s hs N ζ hin
  have hA : nearSites R.range Yk ⊆ sitesInBlocks R.params.side N := fun {z} hz => by
    obtain ⟨u, hu, hzu⟩ : ∃ u ∈ Yk, (supDist z u : ℝ) < (R.range : ℝ) / 4 := by simpa [nearSites] using hz
    simp only [sitesInBlocks, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hN]
    refine StepSettings.mem_blocksNear.mpr ⟨z, rfl, u, hYkK hu, ?_⟩
    suffices h1 : (supDist z u : ℝ) ≤ ((5 * R.range : ℕ) : ℝ) by exact_mod_cast h1
    push_cast; linarith [(show (0 : ℝ) ≤ (R.range : ℝ) by positivity)]
  let χ := s.extendByZero N ζ; have hn' : R.params.n₀ ≤ n := hR.n₀_eq.symm ▸ hn
  let f (ζ : FreeCoords s.free) (y : TorusSite (n * R.params.side)) :=
    R.siteDensity (n * R.params.side) y (s.field ζ) s.support s.labelling
  have h0 := s.inBalls_zero hρ
  have hpoint (y) (hy : y ∈ sitesInBlocks R.params.side N) :
      f χ y ≤ (if y ∈ nearSites R.range Yk then f 0 y else 0) + (1 + 2 * R.params.E) := by
    have hE := hfit.E_ge
    split
    · rename_i h
      obtain ⟨z, hz, hyz⟩ : ∃ z ∈ Yk, (supDist y z : ℝ) < (R.range : ℝ) / 4 := by simpa [nearSites] using h
      have hd : |f χ y - f 0 y| ≤ 1 :=
        s.abs_siteDensity_sub_le_one_of_close hs hfit hrow hn' (by omega) χ 0 hin h0 y z (hYk hz) hyz
      linarith [(abs_le.mp hd).2]
    · rename_i h
      have hdist (z) (hz : z ∈ s.support) : (R.range : ℝ) / 4 ≤ supDist y z := by
        by_cases hzk : z ∈ Yk
        · exact le_of_not_gt fun hlt => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzk, hlt⟩)
        · exact hfar z (Finset.mem_sdiff.mpr ⟨hz, hzk⟩) y hy
      exact (le_abs_self _).trans ((abs_siteDensity_of_far h₃ hs hfit hrow (by linarith) hfl hn' hin y hdist).trans
        (by linarith))
  have hphi : ∑ Y ∈ N, s.blockDensity (s.field χ) Y ≤
      ∑ z ∈ nearSites R.range Yk, f 0 z + (1 + 2 * R.params.E) * (R.params.side : ℝ) ^ 4 * (N.card : ℝ) := by
    refine (TorusLumps.sum_sitesInBlocks_fibres N (f χ)).trans_le ((Finset.sum_le_sum hpoint).trans_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA,
      Finset.sum_const, nsmul_eq_mul, BlockPlaces.card_sitesInBlocks_eq, Nat.cast_mul, Nat.cast_pow]
    ring
  unfold f at hphi
  have hj : ∑ Y ∈ N, s.logJacobian (s.field χ) χ Y ≤ C2 * Real.log R.coupling * (N.card : ℝ) := by
    calc _ ≤ ∑ _Y ∈ N, C2 * Real.log R.coupling := Finset.sum_le_sum fun Y _ =>
          (abs_le.mp (H2 y R hR.params_eq hR.anchorRadius_eq (hy2.trans hxy) n s Y _ hin)).2
      _ = _ := by simp [Finset.sum_const, mul_comm]
  have hout := (add_le_add
    (le_abs_self (∑ Y ∈ Finset.univ \ N, (s.blockDensity (s.field χ) Y - s.blockDensity (s.field 0) Y)))
    (le_abs_self (∑ Y ∈ Finset.univ \ N, (s.logJacobian (s.field χ) χ Y - s.logJacobian (s.field 0) 0 Y)))).trans hoff
  have hLr : (R.params.side : ℝ) = T.side := by rw [hR.side_eq]
  rw [hLr, hR.E_eq] at hphi
  have hr4 : (1 : ℝ) ≤ (R.range : ℝ) ^ 4 := one_le_pow₀ hrpos
  have hclasscost := one_le_mul_of_one_le_of_one_le hr4 hlog
  have hlogb := le_mul_of_one_le_left (zero_le_one.trans hlog) hr4
  have e1 := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity : 0 ≤ (T.side : ℝ) ^ 4 * (1 + 2 * T.E)) hclasscost)
    (Nat.cast_nonneg (α := ℝ) N.card)
  have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogb hC2.le) (Nat.cast_nonneg (α := ℝ) N.card)
  unfold ChartSetting.localPotential ChartSetting.farEnergy ChartSetting.energyNear ChartSetting.potential
    ChartSetting.blockCostAt
  rw [(show ∀ f : TorusSite n → ℝ, ∑ Y, f Y = ∑ Y ∈ Finset.univ \ N, f Y + ∑ Y ∈ N, f Y from fun f =>
    (Finset.sum_sdiff (Finset.subset_univ N)).symm)]
  simp only [← hζ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_sub] at hout ⊢
  unfold χ at hphi hj hout; linear_combination hout + hphi + hj + e1 + e2
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction
namespace StepFactors
open BlockAverages TorusFields TorusLumps RenormalizationStepParameters StepSettings StepCosts KeptRegion
def AttachedUnionFactorBoundAt (R : StepSetup) : Prop :=
    ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n → ∀ (V : TorusField n) (q : CoarseState R n)
      (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
      (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
      (P : Finset (Finset (TorusSite n))),
      IsHullState R.params R.nextRange V q.1 → IsHullState R.params R.range W Yt →
      coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q →
      attachedSites R.params.side R.range bad Yt (hotCoreSites R V) =
        ClusterExpansionOfAStep.clusterSites bad Yt (hotCoreSites R V) →
      P ⊆ chainComponents R.nextRange q.1 → (∀ X ∈ chainComponents R.nextRange q.1, coarseFactor V q X ≠ 0) →
      ∏ X ∈ P, coarseFactor V q X ≤ ∏ Xc ∈ (open Classical in (chainComponents R.range Yt).filter
            (· ⊆ attachedInBlocks R.params.side R.range bad Yt (hotCoreSites R V) (P.biUnion id))),
          R.clusterFactor (n * R.params.side) W Yt ωt Xc
def AttachedUnionFactorBound : Prop := ∀ T : ParameterAssignment, T.Admissible →
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → AttachedUnionFactorBoundAt R
end StepFactors

open BlockAverages ColdStepAtMirrorFrames StepCosts RenormalizationStepParameters StepSettings TorusLumps TorusFields KeptRegion BlockPlaces
  TorusBalls StepFactors
open ClusterExpansionOfAStep.CoarseFactors in
theorem AttachedUnionFactors.attachedUnionFactorBound_holds : AttachedUnionFactorBound := by
  intro T hT
  refine ⟨max T.floorMin (((8 * T.side + 2 ^ 16 : ℕ) : ℝ) ^ 100),
    fun y hy R hR n _ hn V q W Yt ωt bad b P hV hW hst hatt hP hall => ?_⟩
  subst hst; simp only [max_le_iff] at hy; obtain ⟨a0, aBig⟩ := hy
  have hrow := hR.isStep.1; have hfit : R.params.Admissible := hR.params_admissible hT a0
  have hbig : 8 * T.side + 2 ^ 16 ≤ R.range := TorusLumps.le_clusterRange_of_nat_pow_le (aBig.trans hR.le_coupling)
  have hd : KeptPartData R.params.side R.range R.nextRange bad Yt (hotCoreSites R V) P :=
    { attached_eq := hatt
      subset_components := hP
      side_ge := hfit.L_ge
      range_ge := by rw [hR.side_eq]; omega
      range_floor := by omega
      range_le := hR.isStep.2.2 }
  have hZ : ∀ z ∈ Yt, parentBlock R.params.side z ∈ storedBlocks R.params.side R.range bad Yt
    (hotCoreSites R V) := fun z hz => parentBlock_mem_storedBlocks hd (mem_clusterSites_of_mem_support hd hz)
  have hcut : IsCutoff R.ballRadius R.barrierFn := hR.cutoff_at_ball hT
  have hbn := IsBlockTorusSide.mul_side hn
  set q := coarseStateOf R (hotCoreSites R V) W Yt ωt bad b with hq
  have hlabel (X : Finset (TorusSite n)) (z : TorusSite (n * R.params.side)) :
      z ∈ (q.restrict X).labelSet ↔ z ∈ Yt ∧ parentBlock R.params.side z ∈ X := by
    rw [ClusterExpansionOfAStep.mem_labelSet_restrict, hq, ClusterExpansionOfAStep.mem_labelSet_coarseStateOf]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hZ z h.1⟩, h.2⟩⟩
  have hsub X : (q.restrict X).labelSet ⊆ Yt := fun z hz => ((hlabel X z).mp hz).1
  have hcl (X) (hX : X ∈ P) : ∀ u ∈ (q.restrict X).labelSet, ∀ v ∈ Yt,
      supDist u v ≤ R.range → v ∈ (q.restrict X).labelSet := fun u hu v hv huv => by
    have hvY := storedBlocks_subset_coarseHull hd (hZ v hv)
    have hstep := (supDist_parentBlock_le_div_add_one R.params.side u v).trans
      (div_side_add_one_le_nextRange hd _ (by omega))
    exact (hlabel _ _).mpr ⟨hv, mem_of_mem_chainComponents_of_supDist_le (hP hX) ((hlabel X u).mp hu).2 hvY hstep⟩
  have hbound := CoarseFactorLocality.coarseFactor_bounds hrow hbn hcut V q
  refine (Finset.prod_le_prod₀ (fun X _ => (hbound X).1) fun X _ => (hbound X).2).trans (le_of_eq ?_)
  rw [prod_clusterFactorProduct_on V W Yt ωt bad b hrow hbn hq.symm hP]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext Xc; rw [Finset.mem_biUnion, Finset.mem_filter]
  refine ⟨fun ⟨X, hX, hXc⟩ => ?_, fun ⟨hXc, hc⟩ => ?_⟩
  · refine ⟨mem_chainComponents_of_closed (hsub X) (hcl X hX) hXc, fun v hv => ?_⟩
    obtain ⟨hv1, hv2⟩ := (hlabel X v).mp (subset_of_mem_chainComponents hXc hv)
    exact (mem_attachedInBlocks_iff hd).mpr ⟨mem_clusterSites_of_mem_support hd hv1,
      Finset.mem_biUnion.mpr ⟨X, hX, hv2⟩⟩
  · obtain ⟨z, hz⟩ := nonempty_of_mem_chainComponents hXc
    obtain ⟨X, hX, hbX⟩ := Finset.mem_biUnion.mp ((mem_attachedInBlocks_iff hd).mp (hc hz)).2
    exact ⟨X, hX, restrict_chainComponents_of_closed (hsub X) (hcl X hX) hXc hz
      ((hlabel X z).mpr ⟨subset_of_mem_chainComponents hXc hz, hbX⟩)⟩
end YangMills.Construction
