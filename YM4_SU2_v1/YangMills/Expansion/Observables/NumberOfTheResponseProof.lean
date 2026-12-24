import Mathlib.Analysis.Calculus.ContDiff.Operations
import YangMills.Response.Observables.RestAtACurvature
import YangMills.Expansion.Observables.CalculusOfTheParts
section
open scoped BigOperators Topology Quaternion

namespace YangMills.Construction.RunningCouplingSlope.LocalDensityCoefficient
open Filter TorusFields TorusLumps SlopeCoefficient

theorem abs_secondMoment_sub_le {K K' : LatticeBond → LatticeBond → ℝ} {b b' M θ : ℝ}
    (hM : 0 ≤ M) (hθ : 0 < θ) (hb : HasSum (secondMomentTerm K) b) (hb' : HasSum (secondMomentTerm K') b')
    (hdec : ∀ z, |K (0, secondAxis) (z, secondAxis) - K' (0, secondAxis) (z, secondAxis)| ≤
      M * Real.exp (-(θ * offsetNorm z))) :
    |b - b'| ≤ M * ∑' z, expPolyWeight θ z := by
  apply (hb.sub hb').norm_le_of_bounded ((summable_expPolyWeight hθ).hasSum.mul_left M)
  intro z; simp only [Real.norm_eq_abs, secondMomentTerm, ← sub_mul, ← mul_sub, abs_mul, abs_pow]
  unfold expPolyWeight; rw [← mul_assoc M]
  refine mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |-(1/2 : ℝ)| ≤ 1)).trans (hdec z))
    ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_coord_le_offsetNorm z 0).trans (le_add_of_nonneg_left zero_le_one)) 2).trans
    (pow_le_pow_right₀ (by simp) (by norm_num))

end YangMills.Construction.RunningCouplingSlope.LocalDensityCoefficient

namespace YangMills.Construction.ResponseCoefficient
open BlockAverages TorusFields TorusLumps RunningCouplingSlope Filter

attribute [local irreducible] YangMills.Construction.TorusLumps.StepParameters.weight in
theorem isLocalGaugeDensity_of_curvatureFamily {p : StepParameters} (hp : p.Admissible) {C : ℝ}
    {h : LocalDensity} (hf : IsCurvatureFamily p C h) (hlim : HasLimitSecondDeriv h) : IsLocalGaugeDensity h := by
  refine StepDensityIsLocal.isLocalGaugeDensity_of_low_orders (ℓ := p) (C := |C|)
    (by have := hp.n₀_ge; omega) hp.σ_pos (AbelianSecondOrder.weightRate_pos hp)
    ⟨hf.smooth, hf.gauge, hf.translation⟩ ?_ hlim
  intro n _ hn c X hX
  have hd := hf.decay n hn 0 (trivialField n) (isCold_trivialField_of_pos hp.σ_pos n)
    2 c X (by norm_num) (by norm_num) hX
  have hw := (AbelianSecondOrder.stepWeight_pos (ℓ := p) (supportDiam 0 c)).le
  refine (hd.trans (div_le_div_of_nonneg_right (le_abs_self C) hw)).trans ?_
  simpa only [neg_mul] using AbelianSecondOrder.div_weight_le_exp (ℓ := p) (abs_nonneg C) (supportDiam 0 c)

open SlopeCoefficient FamilyNorms WeightedResponses ResponseInTheExpansion
open RunningCouplingSlope.LocalDensityCoefficient

theorem hasSlope_of_unitPlane {p : StepParameters} (hp : p.Admissible) {C b : ℝ}
    {h : LocalDensity} (hf : IsCurvatureFamily p C h) (hb : HasUnitPlaneValue h b) {H : GaugeTotal}
    (he : ∀ᶠ n in atTop, centeredDensityTotal h n =ᶠ[𝓝 (trivialField n)] H n) : HasSlopeCoefficient atTop H b := by
  have hs := CoefficientFromDensity.hasSlopeCoefficient_of_density
    (isLocalGaugeDensity_of_curvatureFamily hp hf hb.1) (H := H) he
  rwa [curvatureCoefficient, hb.2.tsum_eq] at hs

/-- Compare the total Hessians directly, using the existing identification of
the plane coefficient with the second moment of the limiting kernel. -/
theorem abs_slope_sub_le {H r : GaugeTotal} {b b' M θ : ℝ} (hM : 0 ≤ M) (hθ : 0 < θ)
    (hb : HasSlopeCoefficient atTop (H + r) b) (hb' : HasSlopeCoefficient atTop H b')
    (hr : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ c c' : TorusBond n,
      |hessianAtTrivial r n c c' quaternionI quaternionI| ≤ M * Real.exp (-(θ * supDist c.1 c'.1))) :
    |b - b'| ≤ M * ∑' z, expPolyWeight θ z := by
  obtain ⟨K, hK, hs⟩ := hb
  obtain ⟨K', hK', hs'⟩ := hb'; apply abs_secondMoment_sub_le hM hθ hs hs'
  intro z
  have hLim := (hK.tendsto_kernel (0, secondAxis) (z, secondAxis) quaternionI quaternionI).sub
    (hK'.tendsto_kernel (0, secondAxis) (z, secondAxis) quaternionI quaternionI)
  rw [TopAux.inner_quaternionUnitI_self, one_mul, one_mul] at hLim; apply le_of_tendsto hLim.abs
  filter_upwards [hr, hK.eventually_isGaugeTotalAt, hK'.eventually_isGaugeTotalAt,
    eventually_gt_atTop (2 * offsetNorm z + 1)] with n hd h₁ h₂ hn
  haveI : NeZero n := ⟨by omega⟩
  let p : TorusBond n := (0, secondAxis); let q : TorusBond n := (siteOfInt z, secondAxis)
  let V := fun τ => perturb ![p, q] ![quaternionI, quaternionI] τ (trivialField n)
  have diff : (fun τ => r n (V τ)) = (fun τ => (H + r) n (V τ)) - (fun τ => H n (V τ)) :=
    funext fun τ => by simp [add_sub_cancel_left]
  have h := hd p q; unfold hessianAtTrivial mixedDeriv at h
  rw [diff, iteratedFDeriv_sub_apply (h₁.contDiffAt_perturb 2 _ _) (h₂.contDiffAt_perturb 2 _ _)] at h
  have hz : (siteOfInt 0 : TorusSite n) = 0 := by ext i; simp [siteOfInt]
  simpa only [bondFrom_zero, hz, p, q, supDist_zero_left, siteCoords_siteOfInt hn,
    hessianAtTrivial, mixedDeriv, V, ContinuousMultilinearMap.sub_apply] using h

theorem HasControlledSecondJet.add {n : ℕ} [NeZero n]
    {h h' : LocalDensity} {M M' θ : ℝ} (hh : HasControlledSecondJet n h M θ) (hh' : HasControlledSecondJet n h' M' θ) :
    HasControlledSecondJet n (fun n y V => h n y V + h' n y V) (M + M') θ := by
  refine ⟨fun y c => (hh.1 y c).add (hh'.1 y c), fun y c c' => ?_⟩; unfold mixedDeriv
  rw [fun_iteratedFDeriv_add_apply (hh.1 y ![c, c']) (hh'.1 y ![c, c'])]
  exact (abs_add_le _ _).trans ((add_le_add (hh.2 y c c') (hh'.2 y c c')).trans_eq (by ring))

theorem HasControlledSecondJet.mul {n : ℕ} [NeZero n]
    {h : LocalDensity} {M θ a : ℝ} (hh : HasControlledSecondJet n h M θ) :
    HasControlledSecondJet n (fun n y V => a * h n y V) (|a| * M) θ := by
  refine ⟨fun y c => contDiffAt_const.mul (hh.1 y c), fun y c c' => ?_⟩
  let g := fun τ : Fin 2 → ℝ => h n y (perturb ![c, c'] ![quaternionI, quaternionI] τ (trivialField n))
  change |iteratedFDeriv ℝ 2 (a • g) 0 (fun l => Pi.single l 1)| ≤ _
  rw [iteratedFDeriv_const_smul_apply (hh.1 y ![c, c']), ContinuousMultilinearMap.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hh.2 y c c') (abs_nonneg a)).trans_eq (by ring)

theorem HasControlledSecondJet.of_termBounds {n : ℕ} [NeZero n] {p : StepParameters} {h : LocalDensity} {M e₃ C θ : ℝ}
    (hp : p.Admissible) (hn : p.n₀ ≤ n) (hM : 0 ≤ M) (hθ : θ ≤ p.weightRate)
    (hh : TermBounds p M e₃ C h) : HasControlledSecondJet n h M θ := by
  have hflat := isCold_trivialField_of_pos hp.σ_pos n
  refine ⟨fun y c => (hh.admissible.smooth n hn y (trivialField n) hflat 2 c
    ![quaternionI, quaternionI]).of_le (by norm_num), fun y c c' => ?_⟩
  let D := supportDiam y ![c, c']
  have hraw := hh.derivDecay n hn y (trivialField n) hflat 2 ![c, c'] ![quaternionI, quaternionI]
    (by norm_num) (by norm_num) (ClusterExpansionOfAStep.areUnitVectors_pair _root_.YangMills.Construction.FamilyNorms.norm_quaternionI _root_.YangMills.Construction.FamilyNorms.norm_quaternionI)
  refine (show |mixedDeriv (h n y) (trivialField n) ![c, c'] ![quaternionI, quaternionI]| ≤ M / p.weight D from
    by simpa only [if_neg (by decide : (2 : ℕ) ≠ 3)] using hraw).trans ?_
  have hdec := AbelianSecondOrder.div_weight_le_exp (ℓ := p) hM D
  refine hdec.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
  have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  simpa only [neg_mul, D] using neg_le_neg (mul_le_mul_of_nonneg_right hθ hD)

theorem HasControlledSecondJet.of_dilationRemainder {n : ℕ} [NeZero n]
    {T : ColdStepAtMirrorFrames.StepParameters} (hT : dilationRemainderSecondOrderBound T)
    {t : ℕ} {x θ : ℝ} {f : ColdStepAtMirrorFrames.LocalFamily} (hx : 0 ≤ x) (hθ : θ ≤ T.κ / 2 ^ 5)
    (hA : IsAdmissibleAt T t x f (torusFrame T.L t n)
      (readAtLevel (torusFrame T.L t n) (torusFrame T.L t n).top (trivialField n)))
    (hR : ColdStepAtMirrorFrames.IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f) :
    HasControlledSecondJet n (dilationRemainderDensity T t x f) (|T.CE| * x ^ (-(3 / 2) : ℝ)) θ := by
  let X : Fin 2 → imaginaryQuaternions := ![quaternionI, quaternionI]
  have jets (y : TorusSite n) := hT t x f (torusFrame T.L t n) _
    (StepCosts.torusSiteInFrame (torusFrame T.L t n) (torusFrame T.L t n).top y) hA hR
  refine ⟨fun y c => ?_, fun y c c' => ?_⟩
  · simpa only [dilationRemainderDensity, TopFamilyEvaluations.densityOfTopFamily_eq,
      TopFamilyEvaluations.readAtLevel_perturb] using (jets y).1 2 (TopFamilyEvaluations.frameBonds T.L t c) X
  unfold dilationRemainderDensity
  rw [TopFamilyEvaluations.densityOfTopFamily_eq, TopFamilyEvaluations.mixedDeriv_readAtLevel]
  let b := TopFamilyEvaluations.frameBonds T.L t ![c, c']
  have hb : ![b 0, b 1] = b := funext fun i => by fin_cases i <;> rfl
  have h := (jets y).2 (b 0) (b 1) quaternionI quaternionI _root_.YangMills.Construction.FamilyNorms.norm_quaternionI _root_.YangMills.Construction.FamilyNorms.norm_quaternionI
  rw [hb] at h; dsimp [b] at h; rw [TopFamilyEvaluations.bondSpan_frameBonds] at h
  refine h.trans ?_; have hp := Real.rpow_nonneg hx (-(3 / 2) : ℝ)
  have hD : (0 : ℝ) ≤ (supportDiam y ![c, c'] : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self T.CE) hp)
    (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hθ hD))) (mul_nonneg (abs_nonneg _) hp))

theorem abs_planeCoefficient_sub_of_flat_total
    {p : StepParameters} (hp : p.Admissible) {h h' r : LocalDensity} {b v e C C' d θ : ℝ}
    (hl : IsCurvatureFamily p C h) (hl' : IsCurvatureFamily p C' h')
    (hb : HasUnitPlaneValue h b) (hv : HasUnitPlaneValue h' v)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hθ : 0 < θ) (hθp : θ ≤ p.weightRate) {S : ℝ} (hS : 0 ≤ S)
    (hsum : ∀ (n : ℕ) [NeZero n] (x : TorusSite n), ∑ y : TorusSite n, Real.exp (-(θ / 2 * supDist x y)) ≤ S)
    {f₁ f₂ f₃ : LocalDensity} (hf₁ : TermBounds p e e e f₁) (hf₂ : TermBounds p e e e f₂) (hf₃ : TermBounds p e e e f₃)
    (hr : ∀ n [NeZero n], p.n₀ ≤ n → HasControlledSecondJet n r d θ)
    (htot : ∀ n [NeZero n], p.n₀ ≤ n → ∀ V : TorusField n, IsCold p.threshold V →
      ∑ y, centered h n y V = ∑ y, (centered h' n y V + centered f₁ n y V +
        centered f₂ n y V + centered f₃ n y V + centered r n y V)) :
    |b - v| ≤ (3 * e + d) * (S * ∑' z, LocalDensityCoefficient.expPolyWeight (θ / 2) z) := by
  let g : LocalDensity := fun n y V => f₁ n y V + f₂ n y V + f₃ n y V + r n y V
  have hs : HasSlopeCoefficient atTop (centeredDensityTotal h' + centeredDensityTotal g) b := by
    refine hasSlope_of_unitPlane hp hl hb ?_; filter_upwards [eventually_ge_atTop p.n₀] with n hn
    haveI : NeZero n := ⟨by have := hp.n₀_ge; omega⟩
    filter_upwards [RunningCouplingSlope.StepDensityIsLocal.eventually_isCold_nhds_trivial (n := n) hp.σ_pos] with V hV
    simp only [Pi.add_apply, centeredDensityTotal, dif_neg (NeZero.ne n)]; rw [htot n hn V hV]
    simp only [g, centered, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  have hs' := hasSlope_of_unitPlane hp hl' hv (H := centeredDensityTotal h')
    (Eventually.of_forall fun _ => EventuallyEq.rfl)
  refine (abs_slope_sub_le (r := centeredDensityTotal g)
    (by positivity : 0 ≤ (e + e + e + d) * S) (half_pos hθ) hs hs' ?_).trans_eq (by ring)
  filter_upwards [eventually_ge_atTop p.n₀] with n hn
  intro inst c c'
  have hjn : HasControlledSecondJet n g (e + e + e + d) θ :=
    (HasControlledSecondJet.of_termBounds hp hn (by positivity) hθp
      (TermCalculus.termBounds_add (TermCalculus.termBounds_add hf₁ hf₂) hf₃)).add (hr n hn)
  let X : Fin 2 → imaginaryQuaternions := ![quaternionI, quaternionI]
  let p : Fin 2 → TorusBond n := ![c, c']
  simp only [hessianAtTrivial, mixedDeriv, centeredDensityTotal, dif_neg (NeZero.ne n)]
  have hdiff (y) : ContDiffAt ℝ 2 (fun τ => centered g n y (perturb p X τ (trivialField n))) 0 :=
    (hjn.1 y p).sub contDiffAt_const
  rw [iteratedFDeriv_fun_sum_apply (fun y _ => hdiff y), sum_apply]
  refine abs_sum_of_local_decay (by positivity) hθ.le c.1 c'.1 (fun y => supportDiam y p)
    (fun y => mixedDeriv (centered g n y) (trivialField n) p X) (fun y => ?_)
    (fun y => MirrorDensities.supDist_bonds_le_supportDiam y p 0 1)
    (fun y => (supDist_comm _ _).trans_le (MirrorDensities.supDist_le_supportDiam y p 0)) (hsum n c.1)
  unfold centered
  rw [TorusLumps.DensityExpansion.mixedDeriv_sub_const (k := 2) (by norm_num)]; exact hjn.2 y c c'

end YangMills.Construction.ResponseCoefficient
end

namespace YangMills.Construction.ResponseInTheExpansion.ResponseCoefficient
open TorusFields TorusLumps StepSettings RenormalizationStepParameters WeightedResponses FamilyNorms ShareFamilies
open RunningCouplingSlope SlopeCoefficient _root_.YangMills.Construction.ResponseCoefficient
section CurvatureFamilies
variable {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters}
private theorem isCurvatureFamily_of_half {E η : ℝ} {f : LocalDensity} (h : HalfDensityBounds ℓ E η f) :
    IsCurvatureFamily ℓ (max (1 / 2 * (E / η)) (1 / 2 * E)) f :=
  IsCurvatureFamily.of_bounds (d := fun k => 1 / 2 * (if k = 3 then E / η else E)) (c := 1 / 2 * E)
    h.admissible h.decay h.compare (fun k => by split; exact le_max_left _ _; exact le_max_right _ _)
    (le_max_right _ _)
private theorem isCurvatureFamily_of_termBounds {e e₃ c : ℝ} {f : LocalDensity}
    (h : TermBounds ℓ e e₃ c f) : IsCurvatureFamily ℓ (max (max e₃ e) c) f :=
  IsCurvatureFamily.of_bounds (d := fun k => if k = 3 then e₃ else e) (c := c)
    h.admissible h.derivDecay h.centered_compare (fun k => le_max_of_le_left
      (by split; exact le_max_left _ _; exact le_max_right _ _)) (le_max_right _ _)
private theorem centered_responseSubShare {L t : ℕ} (a al : ℝ) (P : ColdResponse L t) (n : ℕ) [NeZero n]
    (y : TorusSite n) (W : TorusField n) : centered (responseSubShare a P al) n y W =
      centeredResponse P n y W (constOneWeight _) - al * centered (levelShareFamily a L t) n y W := by
  have hn : n ≠ 0 := NeZero.ne n
  simp only [centered, responseSubShare, responseAtOne, levelShareFamily, dif_neg hn, centeredResponse]; ring
private theorem exists_curvatureForm_of_invariant (hON : InvariantFamilyCurvatureForm) (hf : ℓ.Admissible)
    {C : ℝ} {h : LocalDensity} (H : IsCurvatureFamily ℓ C h) (hc : SumInvariantUnderIsometries ℓ h) :
    ∃ b : ℝ, HasCurvatureForm h b := by
  obtain ⟨hT, b, hb⟩ := hON ℓ hf C h H hc; exact ⟨b, fun c c' X X' => ⟨_, hT c c' X X'⟩, hb⟩
open Filter
private theorem planeValue_of_form {h : LocalDensity} {b : ℝ} (hb : HasCurvatureForm h b) : HasUnitPlaneValue h b := by
  refine ⟨hb.1, ?_⟩
  have s := hb.2 unitPlaneCurvature unitPlaneCurvature unitPlaneCurvature_antisymm unitPlaneCurvature_antisymm
  rwa [curvaturePairing_unitPlane, mul_one] at s
private theorem curvatureForm_of_equal_totals (hON : InvariantFamilyCurvatureForm) (hf : ℓ.Admissible)
    {C C' b : ℝ} {h G : LocalDensity} (H : IsCurvatureFamily ℓ C h) (hc : SumInvariantUnderIsometries ℓ h)
    (hb : HasCurvatureForm h b) (HG : IsCurvatureFamily ℓ C' G) (ht : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ V : TorusField n,
    IsCold ℓ.threshold V → ∑ y, centered G n y V = ∑ y, centered h n y V) : HasCurvatureForm G b := by
  have hcG : SumInvariantUnderIsometries ℓ G := by
    intro n _ hn g W W' hW hW' hg; simpa only [ht n hn W hW, ht n hn W' hW'] using! hc n hn g W W' hW hW' hg
  obtain ⟨b', hb'⟩ := exists_curvatureForm_of_invariant hON hf HG hcG
  obtain ⟨K, hK, hs⟩ := hasSlope_of_unitPlane hf H (planeValue_of_form hb) (H := centeredDensityTotal h)
    (Eventually.of_forall fun _ => EventuallyEq.rfl)
  have hG : HasSlopeCoefficient atTop (centeredDensityTotal h) b' := by
    refine hasSlope_of_unitPlane hf HG (planeValue_of_form hb') ?_
    filter_upwards [eventually_ge_atTop ℓ.n₀] with n hn
    haveI : NeZero n := ⟨by have := hf.n₀_ge; omega⟩
    filter_upwards [StepDensityIsLocal.eventually_isCold_nhds_trivial (n := n) hf.σ_pos] with V hV
    simp only [centeredDensityTotal, dif_neg (NeZero.ne n), ht n hn V hV]
  obtain ⟨K', hK', hs'⟩ := hG
  have he : K' = K := funext fun c => funext fun c' => by
    have e := tendsto_nhds_unique (hK'.tendsto_kernel c c' quaternionI quaternionI)
      (hK.tendsto_kernel c c' quaternionI quaternionI)
    simpa only [TopAux.inner_quaternionUnitI_self, one_mul] using e
  have e : b' = b := (he ▸ hs' : HasSum (secondMomentTerm K) b').unique hs; exact e ▸ hb'
end CurvatureFamilies
-- Conclusion
open FiniteInversePowerSums (rpow_neg_three_halves_eq_inv_mul_inv_sqrt rpow_neg_half_eq_inv_sqrt)
open TermCalculus ResponseSubShare GasTermBounds StepCosts StepGas ColdStepAtMirrorFrames Interpolation
attribute [local irreducible] YangMills.Construction.TorusLumps.StepParameters.weight in
theorem responseCurvatureCoeff_proof (hSm : smoothTermsBoundsStatement) (hGas : GasTermAtColdFields)
    (hMn : meanOfFamilyAtStepStatement) (hTot : sumOfTermsStatement) (hone : imageOfOneAtBlockStatement)
    (hc : ColdNearStatement) (hShape : ResponseShapeStatement) (hRC : StepResponseIsometryInvariant)
    (hSh : LevelSharesFormCurvatureFamily) (hLab : ClusterExpansionOfAStep.CoarseLabelsStandard)
    (hON : InvariantFamilyCurvatureForm) : responseCurvatureCoeffStatement := by
  obtain ⟨r₁, hr₁, g₁⟩ := atEveryControlledStep_and hGas
    (atEveryControlledStep_and hone (atEveryControlledStep_and hShape hRC))
  obtain ⟨r₂, hr₂, g₂⟩ := hTot
  refine ⟨fun c => min (r₁ c) (r₂ c), fun c => lt_min (hr₁ c) (hr₂ c), fun T hD hCd hOn hrt => ?_⟩
  obtain ⟨t₁, t₂⟩ := le_min_iff.mp hrt; obtain ⟨C₁, y₁, hC₁, g₃⟩ := hSm T hD hCd hOn
  obtain ⟨C₂, y₂, hC₂, g₄⟩ := hMn T hD hOn; have hch := hD.gasRate_pos
  obtain ⟨y₇, g₇⟩ := gasRate_exp_bound (c := T.gasRate) (by positivity) (3 / 2)
  obtain ⟨y₈, g₈⟩ := StepFloors.eventuallyAbove T hD (2 ^ 40 * (T.side : ℝ) + 4 * T.n₀ + 2 ^ 17) 1 (by positivity) one_pos
  let C := max C₁ 2; have hC : 0 ≤ C := le_max_of_le_left hC₁

  refine ⟨32 * C + 1, by linarith, fun K hKa' hKb' => ?_⟩; have hKa : 0 < K.Ka := by linarith
  have hKb : 0 < K.Kb := by linarith
  obtain ⟨y₃, g₁⟩ := g₁ T hD t₁ K; obtain ⟨y₄, g₂⟩ := g₂ T hD hCd hOn t₂ K
  let θ : ℝ := T.rt / 2 ^ 10; have hθ : 0 < θ := div_pos hD.rt_pos (by norm_num)
  obtain ⟨S, hS₀, hsum⟩ := expDecayTorusSumBounded_proof (θ / 2) (half_pos hθ)
  let B : ℝ := S * ∑' z, LocalDensityCoefficient.expPolyWeight (θ / 2) z
  have hB : 0 ≤ B := mul_nonneg hS₀.le (tsum_nonneg fun z => LocalDensityCoefficient.expPolyWeight_nonneg _ z)
  refine ⟨(3 * C + 2 * |T.CE|) * B + C₂ * K.Kb,
    max (max y₁ y₂) (max (max y₃ y₄) (max (max y₇ y₈) (max T.floorMin (max T.yC (2 * T.B + 1))))), by positivity,
    fun y hy R A hK hA hSym => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, ⟨e₇, e₈⟩, hyMin, hyC, hyB⟩ := hy
  have hon := hA.onFamily; have hparams : R.params = T.stepParameters y := hon.params_eq
  have hadmR := hA.admissible; have hxy : y ≤ R.coupling := hon.le_coupling
  have hx1 : 1 ≤ R.coupling := hD.yC_ge.trans (hyC.trans hxy)
  have hx0 : 0 < R.coupling := lt_of_lt_of_le one_pos hx1
  have hfit : R.params.Admissible := hparams.symm ▸ hD.fits y hyMin
  obtain ⟨Pf, Ps, Pm, Pt⟩ := g₃ y e₁ R A hon hadmR.abs_coeff_le; obtain ⟨hslope, htotal⟩ := g₂ y e₄ R A hK hA
  obtain ⟨gasBound, oneBound, shapeBound, carBound⟩ := g₁ y e₃ R A hK hA
  subst hK; have hKf := hadmR.params_admissible
  have hη : A.responseParams.η₃ = T.η₃ := hKf.eta_eq_of_energy_ratio hfit.E_pos hD.η₃_pos (hparams.symm ▸ (by rfl))
  have mean := hη.symm ▸ g₄ y e₂ R hon
  obtain ⟨Pr, v, hv, hvb⟩ := mean (A.responseParams.Kb * R.coupling⁻¹) A.totalRemainder
    (by positivity) hadmR.bounds.total_family
  have Hs := (mean (A.responseParams.Ka * R.coupling ^ (-(1 / 2) : ℝ)) A.siteRemainder
    (by positivity) hadmR.bounds.site_family).1
  have one := oneBound hCd
  have hwp := ImageDensities.wellPosed_of_floor hD hyMin (hD.yC_ge.trans hyC) hon hA.abs_sub_le hSym
    (g₈ R.coupling (e₈.trans hxy))
  have hL := hLab R (le_trans (by norm_num) hfit.L_ge)
  have shape := shapeBound hwp hL; have car := (carBound hL hSym).2

  obtain ⟨sh, hSc, hSum⟩ := hSh T hD y hyMin R.depth
  let power := R.coupling ^ (-(3 / 2) : ℝ); have hpower : 0 ≤ power := by positivity
  have Pg : TermBounds R.params (2 * power) (2 * power) (2 * power) (gasTerm A) := by
    have hσ := hfit.σ_pos; have gas := gasBound hSym
    have hS : ∀ (m : ℕ) [NeZero m] (Y : TorusSite m) (V : TorusField m),
        levelShare R.params.coupling R.params.side (R.depth + 1) Finset.univ Y V =
        levelShareFamily T.coupling T.side (R.depth + 1) m Y V := fun m _ Y V => by
      rw [levelShareFamily, dif_neg (NeZero.ne m), hparams]; rfl
    have hexp := g₇ R.coupling (e₇.trans hxy)
    have plain : IsAdmissibleDensity R.params (gasTerm A) := by
      refine ⟨@fun m _ hm Y W hW => ?_, ?_, ?_⟩
      · rw [gasTerm_eq]; exact (gas.1 m hm Y W hW (constOneWeight _)).1
      · intro m _ hm Y g W hW
        have hW' : IsCold R.params.threshold (TorusFields.gaugeTransform g W) := fun x μ ν hμ => by
          simpa only [TorusFields.curvature_gaugeTransform] using hW x μ ν hμ
        have e := one m hm Y _ hW'; rw [shape.cold_gauge m hm Y g W hW _, one m hm Y W hW] at e
        simp only [hS, sh.gauge m (hparams ▸ hm) Y g W (hparams ▸ hW),
          Pf.admissible.gauge m hm Y g W hW, Pm.admissible.gauge m hm Y g W hW,
          Hs.admissible.gauge m hm Y g W hW, Pt.admissible.gauge m hm Y g W hW] at e
        exact (add_left_cancel (add_right_cancel e)).symm
      · intro m _ hm Y u W hW; have e := one m hm Y _ (TopFamilyEvaluations.isCold_translate hW u)
        have h1 := car m hm (translateBack u) (Y + u) W (TorusFields.translate u W) hW (translateBack_transports u W)
        rw [translateBack_mapSite, add_sub_cancel_right] at h1
        rw [h1, one m hm (Y + u) W hW, blockConstantTerm_add hadmR hσ hm Y u] at e
        simp only [hS, sh.translation m (hparams ▸ hm) Y u W (hparams ▸ hW),
          Pf.admissible.translation m hm Y u W hW, Pm.admissible.translation m hm Y u W hW,
          Hs.admissible.translation m hm Y u W hW, Pt.admissible.translation m hm Y u W hW] at e
        exact (add_left_cancel (add_right_cancel e)).symm
    have h₂ := le_mul_of_one_le_left hpower (show (1 : ℝ) ≤ 2 by norm_num)
    let d := fun m => power / R.params.weight m
    refine termBounds_mono h₂ h₂ le_rfl (DensityExpansion.termBounds_of_plain hfit (d := d) (l := d) plain ?_ ?_
      (fun m => div_nonneg hpower (weight_pos R.params m).le) (fun _ => le_rfl) (fun _ => le_rfl))
    · intro m _ hm Y W hW k c X h1 h3 hX; rw [gasTerm_eq]
      refine ((gas.1 m hm Y W hW (constOneWeight _)).2 k c X h1 h3 hX).trans ?_
      refine div_le_div_of_nonneg_right ?_ (weight_pos R.params (supportDiam Y c)).le
      rwa [weightNorm_constOneWeight, mul_one]
    · intro m m' _ _ hm hm' Y Y' W W' r h2 h2' cW cW' ag k bb X hk hbox hu; rw [gasTerm_eq, gasTerm_eq]
      refine (gas.2 m m' hm hm' Y Y' W W' r h2 h2' cW cW' ag (constOneWeight _) (constOneWeight _)
        (fun _ _ _ _ _ => rfl) (by simp only [weightNorm_constOneWeight, le_refl]) k bb X hk hbox hu).trans ?_
      rw [weightNorm_constOneWeight, mul_one]; exact div_le_div_of_nonneg_right hexp (weight_pos R.params r).le
  have hmv := abs_le.1 hA.abs_sub_le; have hx'0 : 0 < R.nextCoupling := by linarith [hmv.1]
  have hx'2 : R.nextCoupling ≤ 2 * R.coupling := by linarith [hmv.2, hD.B_ge]
  have hh : 0 ≤ R.coupling ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
  have c₁ : C₁ ≤ C := le_max_left _ _; have mt := mul_le_mul_of_nonneg_right c₁ hpower
  have mh := mul_le_mul_of_nonneg_right c₁ hh
  have mi := div_le_div_of_nonneg_right c₁ hx0.le
  have mg := mul_le_mul_of_nonneg_right (le_max_right C₁ 2) hpower
  have frame := termBounds_mono mt mt mt Pf
  have tail := termBounds_mono mt mt mt Pt; have gas := termBounds_mono mg mg mg Pg

  have hhalf : HalfDensityBounds R.params (A.responseParams.Ka * R.nextCoupling ^ (-(1 / 2) : ℝ))
      A.responseParams.η₃ (responseSubShare R.params.coupling A.coldStep A.coeff) := by
    have part := termBounds_add (termBounds_add (termBounds_add (termBounds_add
      (termBounds_add frame (termBounds_mono mh mh mh Pm)) Hs) tail) gas)
      (termBounds_of_siteConstant (ℓ := R.params) (blockConstantTerm A) fun n _ hn y u =>
        GasTermBounds.blockConstantTerm_add hadmR hfit.σ_pos hn y u)
    obtain ⟨hd, hd₃, hcmp⟩ := termBounds_sum_le_half (K := A.responseParams.Ka)
      (s := R.coupling ^ (-(1 / 2) : ℝ)) (t := R.coupling ^ (-(3 / 2) : ℝ))
      (Real.rpow_pos_of_pos hx0 _) (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
      (rpow_neg_half_le_two_mul hx0 hx'0 (by linarith)) hC (by linarith) hKa hKf.η₃_pos hKf.η₃_le
    refine halfDensityBounds_of_termBounds hc hfit.σ_pos (fun n _ hn Y W hW => ?_) part
      (by rw [add_zero]; exact hd) (by rw [add_zero]; exact hd₃) (by rw [add_zero]; exact hcmp)
    unfold WeightedResponses.responseSubShare WeightedResponses.responseAtOne ShareFamilies.levelShareFamily
    rw [dif_neg (NeZero.ne n), dif_neg (NeZero.ne n), one n hn Y W hW]; ring
  have hG : HalfDensityBounds R.params (A.responseParams.Kb * R.nextCoupling⁻¹)
      A.responseParams.η₃ (totalRemainderOfTerms A) := by
    have hinv : R.coupling⁻¹ ≤ 2 * R.nextCoupling⁻¹ := by field_simp; linarith
    have hxt : R.coupling ^ (-(3 / 2) : ℝ) ≤ R.coupling⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have part := termBounds_add (termBounds_add (termBounds_add
      (termBounds_add frame (termBounds_mono mi mi mi Ps)) Pr) tail) gas
    rw [div_eq_mul_inv C R.coupling] at part
    obtain ⟨hd, hd₃, hcmp⟩ := termBounds_sum_le_half (K := A.responseParams.Kb)
      (inv_pos.mpr hx0) hxt hinv hC (by linarith) hKb hKf.η₃_pos hKf.η₃_le
    exact halfDensityBounds_of_termBounds hc hfit.σ_pos (fun _ _ _ _ _ _ => rfl) part hd hd₃ hcmp

  have H := isCurvatureFamily_of_half hhalf
  have hequal : ∀ n [NeZero n], R.params.n₀ ≤ n → ∀ V : TorusField n, IsCold R.params.threshold V →
      ∑ y, centered (responseSubShare R.params.coupling A.coldStep A.coeff) n y V =
        ∑ y, centered (totalRemainderOfTerms A) n y V := by
    intro n _ hn V hV; simp only [centered_responseSubShare]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htotal.sum_eq n hn V hV, hparams]
    rw [hparams] at hn hV; erw [hSum n hn V hV, add_sub_cancel_left]
  have hcS : SumInvariantUnderIsometries R.params (responseSubShare R.params.coupling A.coldStep A.coeff) := by
    intro n _ hn g W W' hW hW' hg; simp only [centered_responseSubShare]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      CoeffUniqueness.sum_centeredResponse_invariant hfit.σ_pos car hn g W W' hW hg]
    congr 2; rw [hparams]; exact hSc n (hparams ▸ hn) g W W' (hparams ▸ hW) (hparams ▸ hW') hg
  obtain ⟨b, hb⟩ := exists_curvatureForm_of_invariant hON hfit H hcS; obtain ⟨r, hr⟩ := hslope
  have hSmall : θ ≤ R.params.weightRate := by rw [hparams]; exact le_rfl
  have hal : |A.coeff| ≤ 2 := hadmR.abs_coeff_le
  have hv' : |v| ≤ C₂ * A.responseParams.Kb * power := hvb.trans (le_of_eq (by
    dsimp only [power]; rw [rpow_neg_three_halves_eq_inv_mul_inv_sqrt hx0, rpow_neg_half_eq_inv_sqrt hx0]
    ring))
  have Fr := isCurvatureFamily_of_termBounds Pr
  have hbound := abs_planeCoefficient_sub_of_flat_total hfit H Fr (planeValue_of_form hb) hv
    (show 0 ≤ C * power by positivity) (show 0 ≤ |A.coeff| * (|T.CE| * power) by positivity)
    hθ hSmall hS₀.le hsum frame tail gas
    (r := r) (fun n _ hn => (hr n hn).1)
    (fun n _ hn V hV => by
      rw [hequal n hn V hV]
      have hlin := (hr n hn).2 V hV; simp only [centered] at hlin ⊢
      simp only [totalRemainderOfTerms, remainderTerm, add_sub_add_comm, Finset.sum_add_distrib, hlin]
      ring)
  have hmain : |b - v| ≤ (3 * C + 2 * |T.CE|) * B * power := by
    refine hbound.trans ?_; change (3 * (C * power) + |A.coeff| * (|T.CE| * power)) * B ≤ _
    calc
      _ ≤ (3 * (C * power) + 2 * (|T.CE| * power)) * B := by gcongr
      _ = (3 * C + 2 * |T.CE|) * B * power := by ring
  refine ⟨b, ?_, hhalf, hb, totalRemainderOfTerms A, hG, htotal, ?_⟩
  · nlinarith only [abs_sub_abs_le_abs_sub b v, hv', hmain]
  · have HG := isCurvatureFamily_of_half hG
    exact curvatureForm_of_equal_totals hON hfit H hcS hb HG fun n _ hn V hV => (hequal n hn V hV).symm
end YangMills.Construction.ResponseInTheExpansion.ResponseCoefficient
