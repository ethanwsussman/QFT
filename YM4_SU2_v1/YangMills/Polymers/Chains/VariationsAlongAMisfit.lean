import YangMills.Polymers.Chains.ComplexDifferences
section
open scoped Quaternion Matrix.Norms.L2Operator
namespace YangMills.Construction.RealChartTerms
open BlockAverages ComplexLevels ComplexContours ComplexRemainders ComplexDifferences ComplexifiedQuaternions
  LatticePaths
variable {F : BlockFrame} {j : ℕ}
theorem levelDeviation_realChart (R : F.FieldChain) (U : ChainChart F) (j : ℕ) (x : F.Site j) (i : Fin 4) :
    levelDeviation R (realChart U) j x i = ofUnit (chartField R U j x i) * ofUnit (R j x i)⁻¹ - 1 := by
  simp only [levelDeviation, linkDeviation, complexChartField_realChart]; rfl
theorem liftedBondMean_realChart (R : F.FieldChain) (U : ChainChart F) (c : F.Site (j + 1) × Fin 4) :
    liftedBondMean (R j) c (levelDeviation R (realChart U) j) = ofQuat (gaugedBondAverage R U j c) := by
  rw [← complexGaugedContourAverage_eq_liftedBondMean, complexChartField_realChart]
  rw [funext (complexBalancingGauge_complexify (chartField R U j) (R j)), complexGaugedContourAverage_complexify]
  rfl
theorem linearizedUnit_realChart (R : F.FieldChain) (U : ChainChart F) (c : F.Site (j + 1) × Fin 4) :
    linearizedUnit (R j) c (levelDeviation R (realChart U) j) = ofUnit (bondAverageGap R U j c) := by
  rw [linearizedUnit_eq_unitPart_mul_polarUnit_inv, liftedBondMean_realChart, unitPart_ofQuat,
    bondAverageGap, ofUnit_mul]
theorem sqrtRemainder_realChart (R : F.FieldChain) (U : ChainChart F) (c : F.Site (j + 1) × Fin 4) :
    sqrtRemainder (R j) c (levelDeviation R (realChart U) j) =
      ((‖gaugedBondAverage R U j c‖ - ‖contourAverage (R j) c‖ : ℝ) : ℂ) := by
  simp only [sqrtRemainder, liftedBondMean_realChart, det_ofQuat, principalSqrt_ofReal_sq (norm_nonneg _)]
  push_cast; rfl
end YangMills.Construction.RealChartTerms

namespace YangMills.Construction.BlockAverages
theorem chartMove_zero {F : BlockFrame} (U A : ChainChart F) : chartMove U A 0 = U := by
  cases U
  simp [chartMove]
end YangMills.Construction.BlockAverages
end

namespace YangMills.Construction.BlockAverages.RotatedTopAction
open scoped Quaternion
open ChartCoordinates LatticePaths ChartFit
variable {F : BlockFrame}
open RunningCouplingSlope (analyticAt_quat_re)
-- Split
private noncomputable def rotationIncrement (g : UnitQuaternion) (v : imaginaryQuaternions) (τ : ℝ) : ℍ[ℝ] :=
  ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (1 - NormedSpace.exp (τ • (-(v : ℍ[ℝ]))))
private theorem chartAction_rotatedField (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F)
    (V : F.GaugeField F.top) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) (τ : ℝ) :
    chartAction a S R U (rotatedField (fun y i => τ • v y i) V) = chartAction a S R U V + a * ∑ c ∈ innerBonds S F.top,
        (gaugedBondAverage R U F.depth c * rotationIncrement (V c.1 c.2) (v c.1 c.2) τ).re := by
  set V' := rotatedField (fun y i => τ • v y i) V
  rw [← sub_eq_iff_eq_add']; unfold chartAction gaugedChainAction
  rw [chartChain_of_lt R U V' (Nat.succ_pos _), chartChain_of_lt R U V (Nat.succ_pos _),
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem F.depth (Finset.mem_range.2 (Nat.lt_succ_self _))]
  · rw [← Finset.sum_sub_distrib]; refine congrArg (a * ·) (Finset.sum_congr rfl fun c _ => ?_)
    have ht (T : F.GaugeField F.top) : chartChain R U T (F.depth + 1) = T := chartChain_top R U T
    rw [ht, ht, chartChain_of_lt R U V' (Nat.lt_succ_self _), chartChain_of_lt R U V (Nat.lt_succ_self _)]
    simp only [gaugedBlockFit, chartGauge, gaugedBondAverage, sub_sub_sub_cancel_left, V', rotatedField]
    rw [mul_inv_rev, Submonoid.coe_mul, ← expUnit_line_neg, ← smul_neg, rotationIncrement,
      mul_sub, mul_sub, mul_one, Quaternion.re_sub]
    <;> rfl
  · intro j hj hj'; have hj0 : j < F.depth + 1 := Finset.mem_range.mp hj
    have h : j + 1 < F.top := Nat.succ_lt_succ (by omega : j < F.depth)
    rw [chartChain_of_lt R U V' (Finset.mem_range.mp hj), chartChain_of_lt R U V' h,
      chartChain_of_lt R U V (Finset.mem_range.mp hj), chartChain_of_lt R U V h, sub_self]
private theorem imaginary_mul_self (v : imaginaryQuaternions) : (v : ℍ[ℝ]) * (v : ℍ[ℝ]) = -((‖v‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  simpa only [sq, Quaternion.normSq_eq_norm_mul_self] using!
    (Quaternion.sq_eq_neg_normSq.mpr (show (v : ℍ[ℝ]).re = 0 from v.2))
private theorem rotationJet (g : UnitQuaternion) (v : imaginaryQuaternions) : TwoJet (rotationIncrement g v) 0
    (((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (v : ℍ[ℝ])) ((‖v‖ ^ 2) • ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])) := by
  simpa only [rotationIncrement, sub_self, zero_sub, neg_neg, neg_mul_neg, imaginary_mul_self, zero_mul,
    mul_zero, zero_add, add_zero, Quaternion.mul_coe_eq_smul] using!
    (TwoJet.const ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).mul ((TwoJet.const (1 : ℍ[ℝ])).sub (expJet (-(v : ℍ[ℝ]))))
theorem _root_.YangMills.SharedProofs.secondDeriv_add {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    deriv (deriv fun τ => f τ + g τ) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 :=
  ((TwoJet.of_analyticAt hf).add (TwoJet.of_analyticAt hg)).2.2.2
theorem _root_.YangMills.SharedProofs.secondDeriv_sum {ι : Type} (B : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ c ∈ B, AnalyticAt ℝ (f c) 0) : deriv (deriv fun τ => ∑ c ∈ B, f c τ) 0 = ∑ c ∈ B, deriv (deriv (f c)) 0 :=
  (TwoJet.sum B fun c hc => TwoJet.of_analyticAt (hf c hc)).2.2.2
private theorem secondDeriv_rotation {p : ℝ → ℍ[ℝ]} (hp : AnalyticAt ℝ p 0)
    (g : UnitQuaternion) (v : imaginaryQuaternions) : deriv (deriv fun τ => (p τ * rotationIncrement g v τ).re) 0 =
      2 * (deriv p 0 * (((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (v : ℍ[ℝ]))).re +
        (p 0 * ((‖v‖ ^ 2) • ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]))).re := by
  refine (((TwoJet.of_analyticAt hp).mul (rotationJet g v)).map_clm reCLM).2.2.2.trans ?_
  rw [mul_zero, zero_add, ← add_assoc, map_add, map_add, two_mul] <;> rfl
private theorem abs_re_mul_imaginary_le {q : ℍ[ℝ]} (hq : ‖q‖ ≤ 1) (g : UnitQuaternion) (v : imaginaryQuaternions) :
    |(q * (((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (v : ℍ[ℝ]))).re| ≤ normSubOne (g * (polarUnit q)⁻¹) * ‖v‖ := by
  let d := g * (polarUnit q)⁻¹
  have hdinv : (polarUnit q : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = ((d⁻¹ : UnitQuaternion) : ℍ[ℝ]) := by
    rw [show d = g * (polarUnit q)⁻¹ by rfl, mul_inv_rev, inv_inv, Submonoid.coe_mul]
  conv_lhs => rw [← ChartFits.norm_smul_polarUnit q, smul_mul_assoc, ← mul_assoc, hdinv]
  rw [show ∀ (r : ℝ) (x : ℍ[ℝ]), (r • x).re = r * x.re from fun _ _ => rfl, abs_mul, abs_of_nonneg (norm_nonneg q)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hq).trans ?_
  have h := VariationRates.quaternion_abs_re_le_norm ((((d⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1) * (v : ℍ[ℝ]))
  rw [norm_mul, norm_coe_inv_sub_one, sub_mul, one_mul, Quaternion.re_sub,
    show (v : ℍ[ℝ]).re = 0 from v.2, sub_zero] at h
  exact h
theorem chartBondMisfit_top (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) (c : F.Site F.top × Fin 4) :
    chartBondMisfit R U V F.depth c = V c.1 c.2 * (polarUnit (gaugedBondAverage R U F.depth c))⁻¹ := by
  have h1 : chartChain R U V F.depth = chartField R U F.depth := chartChain_of_lt R U V (Nat.lt_succ_self _)
  rw [chartBondMisfit, h1, (chartChain_top R U V : chartChain R U V (F.depth + 1) = V)]; rfl
private theorem second_variation_bond_identity (d l p : ℍ[ℝ]) (v : imaginaryQuaternions) (g : ℍ[ℝ])
    (hd : d = p * g - l) (q : ℍ[ℝ]) : 2 * (p * (g * (v : ℍ[ℝ]))).re + (q * ((‖v‖ ^ 2) • g)).re -
    (‖l - (v : ℍ[ℝ])‖ ^ 2 - ‖l‖ ^ 2) = 2 * (d * (v : ℍ[ℝ])).re + ‖v‖ ^ 2 * ((q * g - 1).re) := by
  subst hd
  rw [norm_sub_sq_real, Quaternion.inner_def, GaugeMotions.star_coe_imaginary, mul_neg, Quaternion.re_neg,
    mul_smul_comm, sub_mul, mul_assoc, Quaternion.re_sub, Quaternion.re_sub, Quaternion.re_one]
  rw [show ((‖v‖ ^ 2) • (q * g)).re = ‖v‖ ^ 2 * (q * g).re from rfl, show ‖(v : ℍ[ℝ])‖ = ‖v‖ from rfl]; ring
theorem rotatedTopActionStatement_holds (hT : actionTaylorBoundStatement) (hV : topMeanVelocityStatement) : rotatedTopActionStatement := by
  intro a del ha hdel hdel8; obtain ⟨Ca, L₁, hCa, hT'⟩ := hT a 0 del ha le_rfl (by norm_num) hdel hdel8
  obtain ⟨L₂, hV'⟩ := hV del hdel hdel8; refine ⟨max L₁ L₂, fun L hodd hL CL hCL => ?_⟩
  obtain ⟨l1, l2⟩ := max_le_iff.mp hL; obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := hT' L hodd l1
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := hV' L hodd l2 CL hCL
  refine ⟨min c₁ c₂, C₁ + 2 * a * C₂, lt_min hc₁ hc₂, by positivity, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsc hcold U hU
  have hoddF : Odd F.blockSide := hFL ▸ hodd
  have hTB := h1 F m S hFL hamb hm hreg s V hs (le_min_iff.mp hsc).1 hcold
  set R := referenceFieldChain S V with hRd
  have hr := hTB.regular U (le_min_iff.mp hU).1; refine ⟨hr, fun θ hlocal v => ?_⟩
  obtain ⟨hnear, hvel⟩ := (h2 F m S hFL hamb hm hreg s V hs (le_min_iff.mp hsc).2 hcold) U θ (le_min_iff.mp hU).2 hlocal
  refine ⟨fun A => ?_, ?_⟩
  · have hu0 : 0 ≤ supWeightedNorm S del R U := Real.iSup_nonneg fun _ => Real.sqrt_nonneg _
    set u := supWeightedNorm S del R U with hud
    set N := weightedNorm S R A (oneSiteWeights F) with hN
    set T := C₂ * (s + u) with hTd; have hTpos : 0 < T := by positivity
    have hu' : ∀ b ∈ innerBonds S 0, AnalyticAt ℝ (fun τ : ℝ => (chartMove U A τ).fine b.1 b.2) 0 :=
      fun b _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hmu' : ∀ j, j + 1 < F.top → ∀ b ∈ innerBonds S (j + 1),
        AnalyticAt ℝ (fun τ : ℝ => (chartMove U A τ).coarse j b.1 b.2) 0 := fun j _ b _ =>
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hr0 : ChartIsRegular S R (chartMove U A 0) := by simpa only [chartMove_zero] using hr
    have hG := analyticAt_chartAction_vary hoddF a R (fun _ => V) (fun _ _ => analyticAt_const) hu' hmu' hr0
    have hp : ∀ c ∈ innerBonds S F.top,
        AnalyticAt ℝ (fun τ : ℝ => gaugedBondAverage R (chartMove U A τ) F.depth c) 0 := fun c hc =>
      analyticAt_gaugedBondAverage hoddF R hu' hmu' hr0 (Nat.lt_succ_self _) hc
    have hga : ∀ c ∈ innerBonds S F.top, AnalyticAt ℝ (fun τ : ℝ => (gaugedBondAverage R (chartMove U A τ) F.depth c *
          rotationIncrement (V c.1 c.2) (v c.1 c.2) τ).re) 0 := fun c hc =>
      analyticAt_quat_re ((hp c hc).mul (rotationJet _ _).1)
    have e : (fun τ : ℝ => chartAction a S R (chartMove U A τ) (rotatedField (fun y i => τ • v y i) V)) =
        fun τ => chartAction a S R (chartMove U A τ) V + a * ∑ c ∈ innerBonds S F.top,
          (gaugedBondAverage R (chartMove U A τ) F.depth c * rotationIncrement (V c.1 c.2) (v c.1 c.2) τ).re := by
      exact funext fun τ => chartAction_rotatedField a S R _ V v τ
    have hsec := hTB.second_deriv_le U A (le_min_iff.mp hU).1
    have hform : rotatedTopQuadraticForm a S R A v =
        quadraticFormNormSq a S R A (oneSiteWeights F) + a * ∑ c ∈ innerBonds S F.top,
        (‖linearPart R A F.top c.1 c.2 - (v c.1 c.2 : ℍ[ℝ])‖ ^ 2 - ‖linearPart R A F.top c.1 c.2‖ ^ 2) := by
      simp only [rotatedTopQuadraticForm, quadraticFormNormSq, oneSiteWeights, one_mul]
      rw [SharedProofs.bondsOver_self hoddF S F.top, Finset.sum_sub_distrib]; ring
    set dd : F.Site F.top × Fin 4 → ℍ[ℝ] := fun c =>
      deriv (fun τ : ℝ => gaugedBondAverage R (chartMove U A τ) F.depth c) 0 *
        (((V c.1 c.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - linearPart R A F.top c.1 c.2 with hdd
    have hE (c) (hc : c ∈ innerBonds S F.top) :
        |deriv (deriv fun τ : ℝ => (gaugedBondAverage R (chartMove U A τ) F.depth c *
          rotationIncrement (V c.1 c.2) (v c.1 c.2) τ).re) 0 -
          (‖linearPart R A F.top c.1 c.2 - (v c.1 c.2 : ℍ[ℝ])‖ ^ 2 - ‖linearPart R A F.top c.1 c.2‖ ^ 2)| ≤
        ‖dd c‖ ^ 2 / T + 2 * T * ‖v c.1 c.2‖ ^ 2 := by
      rw [secondDeriv_rotation (hp c hc), chartMove_zero, second_variation_bond_identity (dd c) _ _ (v c.1 c.2) _ rfl]
      have h₁ := VariationRates.quaternion_abs_re_le_norm (dd c * (v c.1 c.2 : ℍ[ℝ]))
      rw [norm_mul, Submodule.norm_coe] at h₁
      have h₃ : 2 * (‖dd c‖ * ‖v c.1 c.2‖) ≤ ‖dd c‖ ^ 2 / T + T * ‖v c.1 c.2‖ ^ 2 := by
        field_simp; nlinarith [sq_nonneg (‖dd c‖ - T * ‖v c.1 c.2‖)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg ‖v c.1 c.2‖)]
      linarith [mul_le_mul_of_nonneg_left (hnear c hc) (sq_nonneg ‖v c.1 c.2‖)]
    have hsumE := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hE)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsumE
    have hdsq : (∑ c ∈ innerBonds S F.top, ‖dd c‖ ^ 2) / T ≤ T * N ^ 2 := by
      rw [div_le_iff₀ hTpos]
      have := hvel A; exact le_of_le_of_eq (b := T ^ 2 * N ^ 2) this (by ring)
    set Sv := ∑ c ∈ innerBonds S F.top, ‖v c.1 c.2‖ ^ 2 with hSv
    rw [e, HessianLowerBound.deriv_deriv_add_const_mul_sum _ _ _ a hG hga,
      hform, add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos ha]
    refine (add_le_add hsec (mul_le_mul_of_nonneg_left hsumE ha.le)).trans ?_
    have hN0 : 0 ≤ a * T * N ^ 2 := by positivity
    have hS0 : 0 ≤ C₁ * (s + u) * Sv := by positivity
    change C₁ * (s + u) * N ^ 2 + a * ((∑ c ∈ innerBonds S F.top, ‖dd c‖ ^ 2) / T + 2 * T * Sv) ≤
      (C₁ + 2 * a * C₂) * (s + u) * (N ^ 2 + Sv)
    rw [hTd] at hdsq hN0 ⊢; linarith only [hN0, hS0, mul_le_mul_of_nonneg_left hdsq ha.le]
  · have e := funext (chartAction_rotatedField a S R U V v)
    have hd : HasDerivAt (fun τ : ℝ => chartAction a S R U V + a * ∑ c ∈ innerBonds S F.top,
          (gaugedBondAverage R U F.depth c * rotationIncrement (V c.1 c.2) (v c.1 c.2) τ).re)
        (a * ∑ c ∈ innerBonds S F.top, (gaugedBondAverage R U F.depth c *
          ((((V c.1 c.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (v c.1 c.2 : ℍ[ℝ]))).re) 0 := by
      refine HasDerivAt.const_add _ (HasDerivAt.const_mul a (HasDerivAt.fun_sum fun c _ => ?_))
      have j := rotationJet (V c.1 c.2) (v c.1 c.2)
      have h := j.1.differentiableAt.hasDerivAt; rw [j.2.2.1] at h
      exact reCLM.hasFDerivAt.comp_hasDerivAt 0 (h.const_mul _)
    rw [e, hd.deriv, abs_mul, abs_of_pos ha, mul_assoc a CL, mul_assoc a (CL * s), Finset.mul_sum (a := CL * s)]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    have hm := hlocal.misfit_le F.depth (Nat.lt_succ_self _) c hc; rw [chartBondMisfit_top] at hm
    exact (abs_re_mul_imaginary_le (CriticalShare.norm_gaugedContourAverage_le hoddF
      (chartField R U F.depth) (balancingGauge (chartField R U F.depth) (R F.depth)) c) _ _).trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
end YangMills.Construction.BlockAverages.RotatedTopAction
