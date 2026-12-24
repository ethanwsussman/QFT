import YangMills.Polymers.Chains.SecondVariationOfTheWilsonActionProof
import YangMills.Polymers.Chains.SecondDifferenceOfTheTotal
open scoped Quaternion Topology Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction
open scoped Matrix.Norms.L2Operator
open Filter Metric
open BlockAverages ComplexifiedQuaternions CoordinateSeminorms BlockAverages.ComplexChartCoordinates
  PlaquetteSecondDifference ComplexAnalyticity ComplexDifferences
namespace RotatedTop
open SpanVariations (complexSpan_line differentiableAt_move complexChartMove_zero)
section Splitting
variable {k m : ℕ}
theorem complexBlockFit_sub (M Y Y' : ComplexQuat) : complexBlockFit M Y - complexBlockFit M Y' =
    -(1 / 2 : ℂ) * (M * (Matrix.adjugate Y - Matrix.adjugate Y')).trace := by
  simp only [complexBlockFit, mul_sub, Matrix.trace_sub]; ring
def twistAt (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (ζ : Fin k → ℂ)
    (e : F.Site F.top × Fin 4) : ComplexQuat :=
  ∑ l, if b l = e then ζ l • ofQuat (X l : ℍ[ℝ]) else 0
def adjugateChangeAt (V : F.GaugeField F.top) (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (ζ : Fin k → ℂ) (e : F.Site F.top × Fin 4) : ComplexQuat :=
  Matrix.adjugate (NormedSpace.exp (twistAt b X ζ e) * ofUnit (V e.1 e.2)) - Matrix.adjugate (ofUnit (V e.1 e.2))
theorem complexTotalOverTop_twisted (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (W : ComplexChainChart F)
    (V : F.GaugeField F.top) (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (ζ : Fin k → ℂ) :
    complexTotalOverTop a S R W (complexTwistedTop b X ζ V) = complexTotalOverTop a S R W (complexifyField V) -
      ((a : ℂ) / 2) * ∑ e ∈ innerBonds S F.top, (topBondGaugedAverage R W e * adjugateChangeAt V b X ζ e).trace := by
  rw [sub_eq_add_neg, ← sub_eq_iff_eq_add']; unfold complexTotalOverTop
  rw [add_sub_add_left_eq_sub, ← mul_sub, sum_complexBondTermOverTop_sub]
  have hy (e : F.Site F.top × Fin 4) : Matrix.adjugate (complexTwistedTop b X ζ V e.1 e.2) -
      Matrix.adjugate (complexifyField V e.1 e.2) = adjugateChangeAt V b X ζ e := rfl
  simp only [complexBlockFit_sub, hy, ← Finset.mul_sum]; ring
theorem sum_norm_twistAt_le {b : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions}
    (hX : AreUnitVectors X) (ζ : Fin k → ℂ) (B : Finset (F.Site F.top × Fin 4)) :
    ∑ e ∈ B, ‖twistAt b X ζ e‖ ≤ ∑ l, ‖ζ l‖ := by
  have unit (l) : ‖(X l : ℍ[ℝ])‖ = 1 := hX l
  -- Group the amplitudes by their target bond before applying the triangle inequality.
  simp only [twistAt, ← Finset.sum_filter]
  refine (Finset.sum_le_sum fun e (_ : e ∈ B) => norm_sum_le
    (Finset.univ.filter fun l => b l = e) (fun l => ζ l • ofQuat (X l : ℍ[ℝ]))).trans ?_
  simp only [norm_smul, norm_ofQuat, unit, mul_one]; rw [Finset.sum_fiberwise_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
theorem norm_twistAt_le_sum {b : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions}
    (hX : AreUnitVectors X) (ζ : Fin k → ℂ) (e : F.Site F.top × Fin 4) : ‖twistAt b X ζ e‖ ≤ ∑ l, ‖ζ l‖ := by
  simpa using sum_norm_twistAt_le (b := b) hX ζ {e}
theorem adjugateChangeAt_eq (V : F.GaugeField F.top) (b : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (ζ : Fin k → ℂ) (e : F.Site F.top × Fin 4) :
    adjugateChangeAt V b X ζ e = ofUnit (V e.1 e.2)⁻¹ * Matrix.adjugate (NormedSpace.exp (twistAt b X ζ e) - 1) := by
  rw [adjugateChangeAt, Matrix.adjugate_mul_distrib, adjugate_map_sub, Matrix.adjugate_one, mul_sub, mul_one, ofUnit_inv]
theorem norm_adjugateChangeAt_le (V : F.GaugeField F.top) (b : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (ζ : Fin k → ℂ) (e : F.Site F.top × Fin 4) (h : ‖twistAt b X ζ e‖ ≤ 1) :
    ‖adjugateChangeAt V b X ζ e‖ ≤ 2 * ‖twistAt b X ζ e‖ := by
  rw [adjugateChangeAt_eq, norm_ofUnit_mul, norm_adjugate]; set x := twistAt b X ζ e
  nlinarith [norm_nonneg x, (norm_sub_norm_le (NormedSpace.exp x - 1) x).trans (norm_exp_sub_one_sub_le h)]
-- Lines
theorem norm_exp_sub_exp_le {x y : ComplexQuat} (hx : ‖x‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) :
    ‖NormedSpace.exp x - NormedSpace.exp y‖ ≤ 6 * ‖x - y‖ := by
  refine (_root_.YangMills.Construction.ExponentialPowerBounds.norm_exp_sub_exp_le (𝕂 := ℂ) hx hy).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := Real.exp_le_exp.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)
  linarith [Real.exp_one_lt_three]
variable {a θ δ c C : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top}
theorem differentiableAt_average_line (hB : ComplexChartBounds a θ δ c C S V) {W : ComplexChainChart F}
    (hW : complexSupWeightedNorm S δ (referenceFieldChain S V) W ≤ c) (A : ChainChart F)
    {b : F.Site F.top × Fin 4} (hb : b ∈ innerBonds S F.top) :
    DifferentiableAt ℂ (fun τ : ℂ => topBondGaugedAverage (referenceFieldChain S V) (complexChartMove W A τ) b) 0 := by
  apply differentiableAt_move (W := W) A (fun Z => topBondGaugedAverage (referenceFieldChain S V) Z b)
  exact hB.analyticAt_average b hb 3 ![W.re, W.im, A] ![1, Complex.I, 0]
    (by rw [complexSpan_line, complexChartMove_zero]; exact hW)
def traceMulRight (Y : ComplexQuat) : ComplexQuat →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ (LinearMap.mulRight ℂ Y))
theorem complexFirstVariation_twisted (hB : ComplexChartBounds a θ δ c C S V) {W : ComplexChainChart F}
    (hW : complexSupWeightedNorm S δ (referenceFieldChain S V) W ≤ c) (b : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (ζ : Fin k → ℂ) (A : ChainChart F) :
    complexFirstVariation a S (referenceFieldChain S V) W (complexTwistedTop b X ζ V) A =
      complexFirstVariation a S (referenceFieldChain S V) W (complexifyField V) A -
        ((a : ℂ) / 2) * ∑ e ∈ innerBonds S F.top,
          (topBondAverageVelocity (referenceFieldChain S V) W A e * adjugateChangeAt V b X ζ e).trace := by
  set R := referenceFieldChain S V with hR
  unfold complexFirstVariation; simp_rw [complexTotalOverTop_twisted]
  have h1 := (differentiableAt_move (W := W) A (fun Z => complexTotalOverTop a S R Z (complexifyField V))
    (hB.analyticAt_total 3 ![W.re, W.im, A] ![1, Complex.I, 0]
      (by rw [complexSpan_line, complexChartMove_zero]; exact hW))).hasDerivAt
  have h2 : HasDerivAt (fun τ : ℂ => ∑ e ∈ innerBonds S F.top,
    (topBondGaugedAverage R (complexChartMove W A τ) e * adjugateChangeAt V b X ζ e).trace)
    (∑ e ∈ innerBonds S F.top, (topBondAverageVelocity R W A e * adjugateChangeAt V b X ζ e).trace) 0 :=
    HasDerivAt.fun_sum fun e he => (traceMulRight (adjugateChangeAt V b X ζ e)).hasFDerivAt.comp_hasDerivAt
    (0 : ℂ) (differentiableAt_average_line hB hW A he).hasDerivAt
  exact (h1.sub (h2.const_mul ((a : ℂ) / 2))).deriv
theorem analyticAt_adjugateChangeAt (V : F.GaugeField F.top) (b : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (e : F.Site F.top × Fin 4) (ζ₀ : Fin k → ℂ) :
    AnalyticAt ℂ (fun ζ => adjugateChangeAt V b X ζ e) ζ₀ := by
  refine AnalyticAt.sub (analyticAt_adjugate (AnalyticAt.mul ?_ analyticAt_const)) analyticAt_const
  refine AnalyticAt.comp (g := NormedSpace.exp) (f := fun ζ => twistAt b X ζ e)
    (NormedSpace.exp_analytic (𝕂 := ℂ) _) ?_
  simp only [twistAt, ← Finset.sum_filter]; refine Finset.analyticAt_fun_sum _ fun l _ => ?_
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) l).analyticAt ζ₀).smul
    (analyticAt_const (v := ofQuat (X l : ℍ[ℝ])))
end Splitting
section Fields
variable {k : ℕ}
variable {a θ δ c C : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top} {b : Fin k → F.Site F.top × Fin 4}
  {X : Fin k → imaginaryQuaternions}
private theorem norm_trace_product_le {P Q : ComplexQuat} {p q : ℝ}
    (hp : ‖P‖ ≤ p) (hq : ‖Q‖ ≤ q) : ‖(P * Q).trace‖ ≤ 2 * (p * q) :=
  (norm_trace_le _).trans (mul_le_mul_of_nonneg_left (norm_mul_le_of_le hp hq) (by norm_num))
private theorem norm_twist_trace_sum_le (V : F.GaugeField F.top) (b : Fin k → F.Site F.top × Fin 4)
    (hX : AreUnitVectors X) {ζ : Fin k → ℂ} (hζ : ∑ l, ‖ζ l‖ ≤ 1)
    (Y : F.Site F.top × Fin 4 → ComplexQuat) {B : ℝ} (hB : 0 ≤ B) (hY : ∀ d ∈ innerBonds S F.top, ‖Y d‖ ≤ B) :
    ‖∑ e ∈ innerBonds S F.top, (Y e * adjugateChangeAt V b X ζ e).trace‖ ≤ 4 * B * ∑ l, ‖ζ l‖ := by
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_norm_twistAt_le (b := b) hX ζ (innerBonds S F.top)) (by positivity : 0 ≤ 4 * B)))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd => ?_
  have h := norm_adjugateChangeAt_le V b X ζ d ((norm_twistAt_le_sum hX ζ d).trans hζ)
  exact (norm_trace_product_le (hY d hd) h).trans_eq (by ring)
private theorem norm_half_real (ha : 0 ≤ a) : ‖(a : ℂ) / 2‖ = a / 2 := by
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
theorem firstVariation_twisted_sub_le (ha : 0 ≤ a) (hC : 0 ≤ C) (hB : ComplexChartBounds a θ δ c C S V)
    {Cf : ℝ} (hCf : C * (1 + 2 * a) ≤ Cf) (hX : AreUnitVectors X) {W W' : ComplexChainChart F} {ζ : Fin k → ℂ}
    (hW : complexSupWeightedNorm S δ (referenceFieldChain S V) W ≤ c)
    (hW' : complexSupWeightedNorm S δ (referenceFieldChain S V) W' ≤ c)
    (hζ : ∑ l, ‖ζ l‖ ≤ 1) {φ : F.Cell → ℝ} {θ' : ℝ} (p : F.Site 0) (hθ' : θ' = θ ∨ θ' = 0 ∨ θ' = -θ)
    (hφ : ∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') (A : ChainChart F)
    (hn : 0 ≤ complexSupWeightedNorm S δ (referenceFieldChain S V) W)
    (hn' : 0 ≤ complexSupWeightedNorm S δ (referenceFieldChain S V) W') :
    ‖complexFirstVariation a S (referenceFieldChain S V) W (complexTwistedTop b X ζ V) A -
        complexFirstVariation a S (referenceFieldChain S V) W' (complexTwistedTop b X ζ V) A -
        complexReferenceSecondDeriv a S (referenceFieldChain S V) V (complexChartSub W W') A‖ ≤
      Cf * (complexSupWeightedNorm S δ (referenceFieldChain S V) W +
          complexSupWeightedNorm S δ (referenceFieldChain S V) W' + ∑ l, ‖ζ l‖) *
        complexWeightedNorm S (referenceFieldChain S V) (complexChartSub W W') (classWeight F φ θ' p) *
        _root_.YangMills.Construction.BlockAverages.weightedNorm S (referenceFieldChain S V) A (invertedWeights (classWeight F φ θ' p)) := by
  set R := referenceFieldChain S V with hR
  set Nw := complexWeightedNorm S R (complexChartSub W W') (classWeight F φ θ' p) with hNw
  set Na := _root_.YangMills.Construction.BlockAverages.weightedNorm S R A (invertedWeights (classWeight F φ θ' p)) with hNa
  have hNw0 : 0 ≤ Nw := add_nonneg (_root_.YangMills.Construction.CoordinateSeminorms.weightedNorm_nonneg _ _ _ _) (_root_.YangMills.Construction.CoordinateSeminorms.weightedNorm_nonneg _ _ _ _)
  have hNa0 : 0 ≤ Na := _root_.YangMills.Construction.CoordinateSeminorms.weightedNorm_nonneg _ _ _ _
  set ξ := ∑ l, ‖ζ l‖ with hξ
  rw [complexFirstVariation_twisted hB hW, complexFirstVariation_twisted hB hW']
  have hbase := hB.firstVariation_sub_le W W' hW hW' φ θ' p hθ' hφ A
  have hsum := norm_twist_trace_sum_le (S := S) V b hX hζ
    (fun d => topBondAverageVelocity R W A d - topBondAverageVelocity R W' A d)
    (by positivity : 0 ≤ C * Nw * Na) (fun d hd => by
      have hlocal := hB.velocity_sub_le d hd W W' hW hW' φ θ' p hθ' hφ A; let w := classWeight F φ θ' p
      have hmonRe := CoordinateSeminorms.localNorm_le_weightedNorm S R (complexChartSub W W').re w (enclosingCell d.1)
      have hmonIm := CoordinateSeminorms.localNorm_le_weightedNorm S R (complexChartSub W W').im w (enclosingCell d.1)
      have hmonA := CoordinateSeminorms.localNorm_le_weightedNorm S R A (invertedWeights w) (enclosingCell d.1)
      exact hlocal.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hmonRe hmonIm) hC) hmonA
          (Real.sqrt_nonneg _) (mul_nonneg hC hNw0)))
  simp only [sub_mul, Matrix.trace_sub, Finset.sum_sub_distrib] at hsum
  have e (x y p q t z : ℂ) : x - t * p - (y - t * q) - z = x - y - z - t * (p - q) := by ring
  rw [e]; refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_half_real ha]
  have h5 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ a / 2)
  have hξ0 : 0 ≤ ξ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have htotal := add_nonneg (add_nonneg hn hn') hξ0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCf htotal) hNw0) hNa0)
  have hq : 0 ≤ C * a * (complexSupWeightedNorm S δ R W + complexSupWeightedNorm S δ R W') * (Nw * Na) := by
    positivity
  have hr : 0 ≤ C * ξ * (Nw * Na) := by positivity
  calc _ ≤ C * (complexSupWeightedNorm S δ R W + complexSupWeightedNorm S δ R W') * Nw * Na +
        a / 2 * (4 * (C * Nw * Na) * ξ) := add_le_add hbase h5
    _ ≤ _ := by nlinarith
theorem firstVariation_twist_sub_le (ha : 0 ≤ a) {D : ℝ} (hD : 0 ≤ D) (hB : ComplexChartBounds a θ δ c C S V)
    (hX : AreUnitVectors X) {W : ComplexChainChart F} {ζ ζ' : Fin k → ℂ} {l : Fin k}
    (hW : complexSupWeightedNorm S δ (referenceFieldChain S V) W ≤ c) (hζ : ∑ l, ‖ζ l‖ ≤ 1 / 2)
    (hζ' : ∑ l, ‖ζ' l‖ ≤ 1 / 2) (hne : ∀ l', l' ≠ l → ζ l' = ζ' l') (A : ChainChart F)
    (hvel : b l ∈ innerBonds S F.top → ‖topBondAverageVelocity (referenceFieldChain S V) W A (b l)‖ ≤
        D * localNorm S (referenceFieldChain S V) A (constOneWeights F) (enclosingCell (b l).1)) :
    ‖complexFirstVariation a S (referenceFieldChain S V) W (complexTwistedTop b X ζ V) A -
        complexFirstVariation a S (referenceFieldChain S V) W (complexTwistedTop b X ζ' V) A‖ ≤
      (6 * a * D) * ‖ζ l - ζ' l‖ * localNorm S (referenceFieldChain S V) A (constOneWeights F) (b l).1 := by
  set R := referenceFieldChain S V with hR
  rw [complexFirstVariation_twisted hB hW, complexFirstVariation_twisted hB hW]
  have hdiff (d) : twistAt b X ζ d - twistAt b X ζ' d =
      if b l = d then (ζ l - ζ' l) • ofQuat (X l : ℍ[ℝ]) else 0 := by
    unfold twistAt; rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single l]
    · split_ifs <;> simp [sub_smul]
    · intro l' hl'; rw [hne l' hl', sub_self]
  have hy (d) (hd : d ≠ b l) : adjugateChangeAt V b X ζ d = adjugateChangeAt V b X ζ' d := by
    unfold adjugateChangeAt; rw [sub_eq_zero.mp ((hdiff d).trans (if_neg (Ne.symm hd)))]
  have hnv : ‖twistAt b X ζ (b l) - twistAt b X ζ' (b l)‖ = ‖ζ l - ζ' l‖ := by
    rw [hdiff, if_pos rfl, norm_smul, norm_ofQuat]
    have hx : ‖(X l : ℍ[ℝ])‖ = 1 := hX l; rw [hx, mul_one]
  have hY : ‖adjugateChangeAt V b X ζ (b l) - adjugateChangeAt V b X ζ' (b l)‖ ≤ 6 * ‖ζ l - ζ' l‖ := by
    rw [adjugateChangeAt_eq, adjugateChangeAt_eq, ← mul_sub, ← adjugate_map_sub, norm_ofUnit_mul, norm_adjugate,
      sub_sub_sub_cancel_right, ← hnv]
    exact norm_exp_sub_exp_le ((norm_twistAt_le_sum hX ζ _).trans hζ) ((norm_twistAt_le_sum hX ζ' _).trans hζ')
  rw [sub_sub_sub_cancel_left, ← mul_sub, norm_mul, norm_half_real ha, norm_sub_rev, ← Finset.sum_sub_distrib]
  by_cases hbl : b l ∈ innerBonds S F.top
  · rw [Finset.sum_eq_single_of_mem (b l) hbl]
    · rw [← Matrix.trace_sub, ← mul_sub]
      have h3 := hvel hbl; rw [PotentialMeans.enclosingCell_self] at h3
      exact (mul_le_mul_of_nonneg_left (norm_trace_product_le h3 hY) (by positivity : 0 ≤ a / 2)).trans_eq (by ring)
    · intro d _ hd; rw [hy d hd, sub_self]
  · rw [Finset.sum_eq_zero, norm_zero, mul_zero]
    · have hnear0 : 0 ≤ localNorm S R A (constOneWeights F) (b l).1 := Real.sqrt_nonneg _; positivity
    · intro d hd; rw [hy d fun h => hbl (h ▸ hd), sub_self]
end Fields
section RealDirections
theorem topBondGaugedAverage_realChart (R : F.FieldChain) (U : ChainChart F) (e : F.Site F.top × Fin 4) :
    topBondGaugedAverage R (realChart U) e = ofQuat (gaugedBondAverage R U F.depth e) := by
  unfold topBondGaugedAverage gaugedBondAverage; rw [complexChartField_realChart]
  rw [funext (complexBalancingGauge_complexify (chartField R U F.depth) (R F.depth))]
  exact complexGaugedContourAverage_complexify _ _ e
variable {a θ δ c C : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top}
theorem exists_real_velocity (hodd : Odd F.blockSide) (hB : ComplexChartBounds a θ δ c C S V)
    (U : ChainChart F) (h0 : complexSupWeightedNorm S δ (referenceFieldChain S V) (realChart U) ≤ c) (A : ChainChart F)
    {d : F.Site F.top × Fin 4} (hd : d ∈ innerBonds S F.top) : ∃ q : ℍ[ℝ], HasDerivAt
        (fun τ : ℝ => gaugedBondAverage (referenceFieldChain S V) (chartMove U A τ) F.depth d) q 0 ∧
      topBondAverageVelocity (referenceFieldChain S V) (realChart U) A d = ofQuat q := by
  set R := referenceFieldChain S V with hR
  have hf := (differentiableAt_average_line hB h0 A hd).hasDerivAt
  have hf' : HasDerivAt (fun τ : ℂ => topBondGaugedAverage R (complexChartMove (realChart U) A τ) d)
      (topBondAverageVelocity R (realChart U) A d) (((0 : ℝ)) : ℂ) := by
    rwa [Complex.ofReal_zero]
  have h1 := ComplexRemainders.hasDerivAt_ofReal_comp hf'
  have e : (fun u : ℝ => topBondGaugedAverage R (complexChartMove (realChart U) A (u : ℂ)) d) =
      fun τ : ℝ => ofQuat (gaugedBondAverage R (chartMove U A τ) F.depth d) := funext fun τ => by
    rw [complexChartMove_realChart, topBondGaugedAverage_realChart]
  rw [e] at h1
  have hr : ChartIsRegular S R (chartMove U A 0) := by
    rw [BlockAverages.chartMove_zero]
    exact hB.regular U (by rwa [ComplexFamilies.complexSupWeightedNorm_realChart] at h0)
  have h2 := (RotatedTopAction.analyticAt_gaugedBondAverage hodd R (C := chartMove U A) (p₀ := (0 : ℝ))
    (fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    (fun _ _ _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) hr (Nat.lt_succ_self _) hd).differentiableAt.hasDerivAt
  exact ⟨_, h2, h1.unique (ofQuatCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)⟩
end RealDirections
-- Linear Part Bound
variable {k : ℕ}
variable {a θ δ c C : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top} {b : Fin k → F.Site F.top × Fin 4}
  {X : Fin k → imaginaryQuaternions}
theorem localNorm_invDecayWeights_le (S : Finset F.Cell) (R : F.FieldChain) (A : ChainChart F)
    {δ : ℝ} (hδ : 0 ≤ δ) (z : F.Cell) : localNorm S R A (invertedWeights (decayWeights F δ 0 0 z)) z ≤
      Real.exp (3 * δ) * localNorm S R A (constOneWeights F) z := by
  have hw : invertedWeights (decayWeights F δ 0 0 z) = classWeight F (fun x => δ * cellSupDist x z) 0 0 := by
    funext j x; simp [classWeight, invertedWeights, decayWeights, neg_mul, ← Real.exp_neg]
  have h0 : classWeight F (fun _ => 0) 0 0 = constOneWeights F := by funext j x; simp [classWeight, constOneWeights]
  simpa only [BlockLines.cellSupDist_self, Nat.cast_zero, mul_zero, add_zero, sub_zero, abs_of_nonneg hδ,
    hw, zero_mul, h0] using CoordinateSeminorms.localNorm_exp_weight_le (S := S) δ 0 R A z z
/-- The same velocity difference controls real means and the complex twist. -/
theorem velocity_sub_zero_le (hδ : 0 < δ) (hB : ComplexChartBounds a θ δ c C S V) (hC : 0 ≤ C)
    {W : ComplexChainChart F} (hW : complexSupWeightedNorm S δ (referenceFieldChain S V) W ≤ c)
    (hzero : complexSupWeightedNorm S δ (referenceFieldChain S V) (realChart (zeroChart F)) ≤ c)
    (A : ChainChart F) {d : F.Site F.top × Fin 4} (hd : d ∈ innerBonds S F.top) :
    let R := referenceFieldChain S V
    ‖topBondAverageVelocity R W A d - topBondAverageVelocity R (realChart (zeroChart F)) A d‖ ≤
      C * (Real.exp (3 * δ) * complexSupWeightedNorm S δ R W) * localNorm S R A (constOneWeights F) (enclosingCell d.1) := by
  let R := referenceFieldChain S V
  have hdiff := hB.velocity_sub_le d hd W (realChart (zeroChart F)) hW hzero (fun _ => 0) 0 0
    (Or.inr (Or.inl rfl)) (fun x y => by simpa using mul_nonneg hδ.le (show (0 : ℝ) ≤ cellSupDist x y by positivity)) A
  rw [CoordinateSeminorms.classWeight_zero, CoordinateSeminorms.invertedWeights_one, complexChartSub_zero] at hdiff
  have hsum := add_le_add (CoordinateSeminorms.localNorm_le_supWeightedNorm S R W.re hδ.le (enclosingCell d.1))
    (CoordinateSeminorms.localNorm_le_supWeightedNorm S R W.im hδ.le (enclosingCell d.1))
  rw [← mul_add] at hsum
  exact hdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC) (Real.sqrt_nonneg _))
private theorem velocity_bound {K C s n : ℝ} {u v : ℍ[ℝ]} (hsmall : C * s ≤ 1)
    (hv : ‖v‖ ≤ K * n) (he : ‖u - v‖ ≤ C * s * n) (hn : 0 ≤ n) : ‖u‖ ≤ (K + 1) * n := by
  rw [add_mul, one_mul, add_comm]
  exact (norm_le_norm_sub_add u v).trans (add_le_add (he.trans (mul_le_of_le_one_left hn hsmall)) hv)
end RotatedTop
open RotatedTop in
theorem BlockAverages.rotatedTopTaylorBounds (hT : complexChartBoundsStatement)
    (hM : topAverageInDecayWeightStatement) : rotatedTopTaylorBoundsStatement := by
  intro a θ δ ha hθ0 hθ8 hδ hδ8
  obtain ⟨K, hK, LM, hLM⟩ := hM δ hδ hδ8; obtain ⟨LT, hLT⟩ := hT
  refine ⟨2 * a * (K + 1), by positivity, max LM LT, fun L hodd hL => ?_⟩
  obtain ⟨cM, Cv, hcM, hCv, hMb⟩ := hLM L hodd ((le_max_left _ _).trans hL)
  obtain ⟨cT, CT, hcT, hCT, hTb⟩ := hLT L a θ δ hodd ((le_max_right _ _).trans hL) ha hθ0 hθ8 hδ hδ8
  set c := min (min cM cT) (min (1 / 2) (1 / Cv)) with hc
  have hc0 : 0 < c := lt_min (lt_min hcM hcT) (lt_min (by norm_num) (one_div_pos.mpr hCv))
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩ := (le_min_iff.mp (le_rfl : c ≤ c)).imp le_min_iff.mp le_min_iff.mp
  let D := (CT + (K + 1)) * Real.exp (3 * δ)
  have hD : 0 < D := by unfold D; positivity
  let Cf := max (CT * (1 + 2 * a)) (6 * a * D); have hCf0 : 0 < Cf := lt_max_of_lt_left (by positivity)
  refine ⟨c, Cf, hc0, hCf0, fun F m S hFL hamb hm hreg s V hs hsc hcold k b X hX => ?_⟩
  have hoddF : Odd F.blockSide := hFL ▸ hodd
  have hB := hTb F m S hFL hamb hm hreg s V hs (hsc.trans c2) hcold
  have hVb := hMb F m S hFL hamb hm hreg s V hs (hsc.trans c1) hcold
  set R := referenceFieldChain S V with hR
  have nS (U : ChainChart F) : 0 ≤ supWeightedNorm S δ R U := supWeightedNorm_nonneg _ _ _ _
  have nC (W : ComplexChainChart F) : 0 ≤ complexSupWeightedNorm S δ R W := add_nonneg (nS _) (nS _)
  have hCvS : Cv * s ≤ 1 := (le_div_iff₀' hCv).mp (hsc.trans c4)
  have hzero : complexSupWeightedNorm S δ R (realChart (zeroChart F)) ≤ cT := by
    simpa only [ComplexFamilies.complexSupWeightedNorm_realChart, CoordinateSeminorms.supWeightedNorm_zeroChart]
      using hcT.le
  have hVzero (A : ChainChart F) (p : F.Site 0) (y : F.Cell) (θ' : ℝ) (hθ' : θ' = θ ∨ θ' = 0)
      (d : F.Site F.top × Fin 4) (hd : d ∈ innerBonds S F.top) :
      ‖topBondAverageVelocity R (realChart (zeroChart F)) A d‖ ≤
        (K + 1) * localNorm S R A (invertedWeights (decayWeights F δ θ' p y)) (enclosingCell d.1) := by
    have h0 : 0 ≤ θ' := by rcases hθ' with h | h <;> rw [h] <;> positivity
    have h8 : θ' ≤ 1 / 8 := by rcases hθ' with h | h <;> rw [h] <;> linarith
    obtain ⟨q, hq, hvel⟩ := exists_real_velocity hoddF hB (zeroChart F) hzero A hd
    obtain ⟨hlin, herr⟩ := hVb A θ' p y h0 h8 d hd
    rw [hvel, norm_ofQuat, ← CStarRing.norm_mul_coe_unitary q (V d.1 d.2)⁻¹]
    refine (velocity_bound hCvS hlin (herr q hq) (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_) (by positivity)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  refine ⟨@fun m' A t ζ hW hζ => ?_, ?_, ?_, ?_⟩
  · have hWc := hW.trans c2; simp_rw [complexTotalOverTop_twisted]
    refine AnalyticAt.sub ((hB.analyticAt_total m' A t hWc).comp (f := Prod.fst) (x := (t, ζ)) analyticAt_fst)
      (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun d hd => ?_))
    exact analyticAt_trace
      (((hB.analyticAt_average d hd m' A t hWc).comp (f := Prod.fst) (x := (t, ζ)) analyticAt_fst).mul
        ((analyticAt_adjugateChangeAt V b X d ζ).comp (f := Prod.snd) (x := (t, ζ)) analyticAt_snd))
  · intro W W' ζ hW hW' hζ φ θ' p hθ' hφ A
    exact firstVariation_twisted_sub_le (b := b) (Cf := Cf) ha.le hCT.le hB (le_max_left _ _) hX
      (hW.trans c2) (hW'.trans c2) (hζ.trans (by linarith)) p hθ' hφ A (nC W) (nC W')
  · intro W ζ ζ' l hW hζ hζ' hne A
    refine (firstVariation_twist_sub_le (b := b) ha.le hD.le hB hX (hW.trans c2)
      (hζ.trans c3) (hζ'.trans c3) hne A ?_).trans ?_
    · intro hd; let z := enclosingCell (b l).1
      have hdiff := velocity_sub_zero_le hδ hB hCT.le (hW.trans c2) hzero A hd
      have hle := mul_le_of_le_one_right (Real.exp_pos (3 * δ)).le (hW.trans (by linarith : c ≤ 1))
      refine (norm_le_norm_sub_add _ (topBondAverageVelocity R (realChart (zeroChart F)) A (b l))).trans ?_
      unfold D; rw [add_mul, add_mul, mul_assoc (K + 1)]
      exact add_le_add
        (hdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hCT.le) (Real.sqrt_nonneg _)))
        ((hVzero A 0 z 0 (Or.inr rfl) (b l) hd).trans
          (mul_le_mul_of_nonneg_left (localNorm_invDecayWeights_le S R A hδ.le z) (by positivity)))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 6 * a * D ≤ Cf from le_max_right _ _) (norm_nonneg _)) (Real.sqrt_nonneg _)
  · intro ζ hζ A p y θ' hθ'
    rw [SpanVariations.complexTwistedTop_zero, complexFirstVariation_twisted hB hzero b X, sub_right_comm,
      sub_self, zero_sub, norm_neg, norm_mul, norm_half_real ha.le]
    let N := weightedNorm S R A (invertedWeights (decayWeights F δ θ' p y))
    have hN : 0 ≤ N := CoordinateSeminorms.weightedNorm_nonneg _ _ _ _
    have hle := norm_twist_trace_sum_le (S := S) V b hX (hζ.trans (by linarith))
      (topBondAverageVelocity R (realChart (zeroChart F)) A) (show 0 ≤ (K + 1) * N by positivity)
      (fun d hd => (hVzero A p y θ' hθ' d hd).trans
        (mul_le_mul_of_nonneg_left (CoordinateSeminorms.localNorm_le_weightedNorm _ _ _ _ _) (by positivity)))
    change _ ≤ (2 * a * (K + 1)) * (∑ l, ‖ζ l‖) * N
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ a / 2)).trans_eq (by ring)
end YangMills.Construction

namespace YangMills.Construction.TopMeanVelocity
open scoped Matrix.Norms.L2Operator
open BlockAverages ComplexifiedQuaternions ComplexChartEstimates ComplexFamilies ComplexContours
  RotatedTop CellNormBounds CellContexts CoordinateSeminorms


theorem topMeanVelocityStatement_holds (hbd : referenceBoundsStatement) (hcomplex : complexChartBoundsStatement)
    (hdecay : topAverageInDecayWeightStatement) : topMeanVelocityStatement := by
  intro δ hδ hδ8; obtain ⟨Cb, cb, Lb, hCb, hcb, hRef⟩ := hbd
  obtain ⟨Lx, hComplex⟩ := hcomplex; obtain ⟨K, hK, Lw, hW⟩ := hdecay δ hδ hδ8
  refine ⟨max Lb (max Lx Lw), fun L hodd hL CL hCL => ?_⟩
  obtain ⟨hbL, hxL, hwL⟩ := (max_le_iff.mp hL).imp id max_le_iff.mp
  obtain ⟨cx, Cx, hcx, hCx, hX⟩ := hComplex L 1 0 δ hodd hxL one_pos le_rfl (by norm_num) hδ hδ8
  obtain ⟨cw, Cw, hcw, hCw, hWeight⟩ := hW L hodd hwL; let c := min (min cb cx) (min cw 1)
  have hc : 0 < c := lt_min (lt_min hcb hcx) (lt_min hcw one_pos)
  obtain ⟨⟨h1b, h1x⟩, ⟨h1w, h1⟩⟩ := (le_min_iff.mp (le_rfl : c ≤ c)).imp le_min_iff.mp le_min_iff.mp
  let E := Real.exp (3 * δ); let B := (Cx + Cw) * E
  let P := 5 * (L : ℝ) * CL + Cb + CL ^ 2; have hE : 0 < E := Real.exp_pos _
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨c, P + 2 * B, hc, by positivity, fun F m S hFL hamb hm hregS s V hs hsc hcold U θ hU hlocal => ?_⟩
  have hoddF : Odd F.blockSide := hFL ▸ hodd
  let R := referenceFieldChain S V; let u := supWeightedNorm S δ R U
  have hu : 0 ≤ u := supWeightedNorm_nonneg _ _ _ _; have hsu : 0 ≤ s + u := by positivity
  have hX' := hX F m S hFL hamb hm hregS s V hs (hsc.trans h1x) hcold
  have hW' := hWeight F m S hFL hamb hm hregS s V hs (hsc.trans h1w) hcold
  have hRef' := hRef F m S hoddF (hFL ▸ hbL) hamb hm hregS s V hs (hsc.trans h1b) hcold
  have hreal0 : complexSupWeightedNorm S δ R (realChart (zeroChart F)) ≤ cx := by
    simpa only [complexSupWeightedNorm_realChart, supWeightedNorm_zeroChart] using hcx.le
  refine ⟨?_, fun A => ?_⟩
  · -- A small misfit controls the real part up to the loss in contour length.
    intro b hb; let M := gaugedBondAverage R U F.depth b; let v := V b.1 b.2
    have hd : F.depth < F.top := Nat.lt_succ_self _
    have hM : ‖M‖ ≤ 1 := CriticalShare.norm_gaugedContourAverage_le hoddF
      (chartField R U F.depth) (balancingGauge (chartField R U F.depth) (R F.depth)) b
    have hm := hlocal.misfit_le _ hd b hb; rw [RotatedTopAction.chartBondMisfit_top] at hm
    have hfit := (CriticalShare.norm_sub_re_mul_inv_le M hM v).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm 2) (by norm_num : 0 ≤ (2 : ℝ)))
    have hlen := (hRef'.2.2.2.2.2 F.depth hd b hb).2
    simp only [levelScale, BlockFrame.top, Nat.sub_self, pow_zero, one_pow, mul_one] at hlen
    have hgap := GaugedCriticality.norm_contourAverage_sub_le (R := R F.depth)
      (X := chartField R U F.depth) (S := S) hoddF hd (mul_nonneg hCL.le hs.le) (hlocal.gap_le _ hd) hb
    have hnorm : ‖M‖ = ‖contourAverage (chartField R U F.depth) b‖ := by
      simp only [M, gaugedBondAverage, gaugedContourAverage, norm_mul, norm_coe_unitQuaternion, mul_one, one_mul]
    have hlow := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans hgap)
    have hhigh : (M * ((v⁻¹ : UnitQuaternion) : ℍ[ℝ])).re ≤ 1 :=
      (quaternion_re_le_norm _).trans ((CStarRing.norm_mul_coe_unitary M v⁻¹).le.trans hM)
    have hs2 : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_right hs.le (hsc.trans h1)
    refine le_trans (b := P * s) ?_
      (mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hu) hs.le (by positivity))
    have bound (x : ℝ) (hfit' : ‖M‖ - x ≤ (CL * s) ^ 2 / 2) (hh : x ≤ 1) : |x - 1| ≤ P * s := by
      refine abs_le.mpr ⟨?_, (sub_nonpos.mpr hh).trans (mul_pos hP hs).le⟩
      unfold P; rw [← hFL]
      have hlen' : 1 - ‖contourAverage (R F.depth) b‖ ≤ Cb * s ^ 2 := hlen
      linarith only [hfit', hlen', hnorm, hlow, mul_le_mul_of_nonneg_left hs2 hCb.le,
        mul_le_mul_of_nonneg_left hs2 (sq_nonneg CL), mul_nonneg (sq_nonneg CL) hs.le]
    exact bound _ hfit hhigh
  · have hreal : complexSupWeightedNorm S δ R (realChart U) ≤ cx := by
      simpa only [complexSupWeightedNorm_realChart] using hU.trans h1x
    have hpoint (b) (hb : b ∈ innerBonds S F.top) : ‖deriv (fun τ : ℝ => gaugedBondAverage R
      (chartMove U A τ) F.depth b) 0 * (((V b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) -
      linearPart R A F.top b.1 b.2‖ ≤ B * (s + u) * localNorm S R A (constOneWeights F) b.1 := by
      obtain ⟨q, hq, hv⟩ := exists_real_velocity hoddF hX' U hreal A hb
      obtain ⟨q₀, hq₀, hv₀⟩ := exists_real_velocity hoddF hX' (zeroChart F) hreal0 A hb
      have hcomp := velocity_sub_zero_le hδ hX' hCx.le hreal hreal0 A hb
      simp only [hv, hv₀, ← CellSpans.ofQuat_sub, norm_ofQuat, complexSupWeightedNorm_realChart,
        PotentialMeans.enclosingCell_self] at hcomp
      have hbase := (hW' A 0 0 b.1 le_rfl (by norm_num) b hb).2 q₀ hq₀
      simp only [PotentialMeans.enclosingCell_self, BlockLines.cellSupDist_self, Nat.cast_zero, mul_zero,
        Real.exp_zero, one_mul] at hbase
      have hbase' := hbase.trans (mul_le_mul_of_nonneg_left (localNorm_invDecayWeights_le S R A hδ.le b.1)
        (by positivity))
      rw [hq.deriv]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (q₀ * (((V b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ])) _).trans ?_
      rw [← sub_mul, CStarRing.norm_mul_coe_unitary]; refine (add_le_add hcomp hbase').trans ?_
      have hn : 0 ≤ localNorm S R A (constOneWeights F) b.1 := Real.sqrt_nonneg _; dsimp [B, E]
      linarith only [mul_nonneg (mul_nonneg (mul_nonneg hCx.le hE.le) hs.le) hn,
        mul_nonneg (mul_nonneg (mul_nonneg hCw.le hE.le) hu) hn]
    refine (Finset.sum_le_sum fun b hb => pow_le_pow_left₀ (norm_nonneg _) (hpoint b hb) 2).trans ?_
    simp only [mul_pow, ← Finset.mul_sum]
    obtain ⟨hg, -⟩ := sum_top_bond_endpoints_le (S := S)
      (fun z => localNorm S R A (constOneWeights F) z ^ 2) (fun _ => by positivity)
    rw [show weightedNorm S R A (oneSiteWeights F) ^ 2 = ∑ z ∈ S, localNorm S R A (constOneWeights F) z ^ 2 from
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
    rw [show B ^ 2 * (s + u) ^ 2 * (4 * ∑ z ∈ S, localNorm S R A (constOneWeights F) z ^ 2) =
      (2 * B * (s + u)) ^ 2 * ∑ z ∈ S, localNorm S R A (constOneWeights F) z ^ 2 by ring]
    have hcoef : 2 * B ≤ P + 2 * B := by linarith only [hP]
    rw [← mul_pow (P + 2 * B) (s + u) 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hcoef hsu) 2)
      (Finset.sum_nonneg fun _ _ => by positivity)
end YangMills.Construction.TopMeanVelocity

namespace YangMills.Construction
open scoped Matrix.Norms.L2Operator
namespace SecondDifferences
open BlockAverages SmallMultiples LowerLevelTerms BlockLines CellSums BondSecondDifference RealDirections
  LevelRecursion ComplexDifferences FiniteDifferences Filter Topology
theorem linearizedCurl_scaledChart (R : F.GaugeField 0) (U : ChainChart F) (ε : ℝ) (q : F.Site 0 × Fin 4 × Fin 4) :
    linearizedCurl R (scaledChart U ε).fine q = ε • linearizedCurl R U.fine q := by
  have hc (x) (i) : (((scaledChart U ε).fine x i : imaginaryQuaternions) : ℍ[ℝ]) =
      ε • ((U.fine x i : imaginaryQuaternions) : ℍ[ℝ]) := by
    rw [scaledChart_fine]; rfl
  simp only [linearizedCurl, hc, BlockAverages.adjointAction_smul, smul_sub, smul_add]
theorem inner_smul_smul_eq (ε : ℝ) (v w : ℍ[ℝ]) : inner ℝ (ε • v) (ε • w) = ε ^ 2 * inner ℝ v w := by
  rw [real_inner_smul_left, real_inner_smul_right]; ring
theorem plaquettesOver_self (hodd : Odd F.blockSide) (S : Finset F.Cell) :
    plaquettesOver S S 0 = innerPlaquettes S 0 := Finset.filter_true_of_mem fun q hq => by
  exact enclosingCell_mem hodd (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
theorem principalHessian_scaledChart (hodd : Odd F.blockSide) (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain)
    (U A : ChainChart F) (ε : ℝ) : ∑ q ∈ innerPlaquettes S 0, inner ℝ (linearizedCurl (R 0) (scaledChart U ε).fine q)
        (linearizedCurl (R 0) (scaledChart A ε).fine q) +
      a * ∑ j ∈ Finset.range F.depth, ∑ c ∈ innerBonds S (j + 1),
        inner ℝ ((scaledChart U ε).coarse j c.1 c.2 : ℍ[ℝ]) ((scaledChart A ε).coarse j c.1 c.2 : ℍ[ℝ]) +
      a * ∑ c ∈ innerBonds S (F.depth + 1), inner ℝ (linearPart R (scaledChart U ε) (F.depth + 1) c.1 c.2)
        (linearPart R (scaledChart A ε) (F.depth + 1) c.1 c.2) =
    ε ^ 2 * principalHessian a S R U A := by
  have hmu (X : ChainChart F) (j : ℕ) (y : F.Site (j + 1)) (i : Fin 4) :
      (((scaledChart X ε).coarse j y i : imaginaryQuaternions) : ℍ[ℝ]) =
        ε • ((X.coarse j y i : imaginaryQuaternions) : ℍ[ℝ]) := by
    rw [scaledChart_coarse]; rfl
  have en : F.top - 1 = F.depth := rfl
  simp only [linearizedCurl_scaledChart, hmu, linearPart_scaledChart, inner_smul_smul_eq]
  simp only [principalHessian, plaquettesOver_self hodd, SharedProofs.bondsOver_self hodd, en]
  simp only [← Finset.mul_sum, mul_add]; ring_nf
theorem abs_sub_principalHessian_le {a del C₀ s Bf : ℝ} {S : Finset F.Cell}
    {R : F.FieldChain} {V : F.GaugeField F.top} (h : BlockAverages.FirstVariation.ColdTopHyp del C₀ s S R V)
    (ha : 0 ≤ a) {p : F.Site 0} {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {U A : ChainChart F} {Bu Ba : F.Cell → ℝ}
    (nm : ∀ z ∈ S, PairWeightedNorms (cellBall S z 1) p θ U A (Bu z) (Ba z))
    (tends : Tendsto (fun ε : ℝ => (chartAction a S R (scaledSumChart U A ε) V - chartAction a S R (scaledChart U ε) V -
      chartAction a S R (scaledChart A ε) V + chartAction a S R (zeroChart F) V) / ε ^ 2) (𝓝[>] 0) (𝓝 Bf)) :
    |Bf - principalHessian a S R U A| ≤ C₀ * s * cellSecondDiffConst F.blockSide a * ∑ z ∈ S, Bu z * Ba z := by
  have hodd := h.odd
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S, cellSecondDiffError a S R V (scaledChart U ε) (scaledChart A ε)
    (scaledSumChart U A ε) z ≤ ε ^ 2 * (C₀ * s * cellSecondDiffConst F.blockSide a * (Bu z * Ba z)) := by
    refine (Filter.eventually_all_finset S).2 fun z hz => ?_
    obtain ⟨ε₀, h0, hε⟩ := cellSecondDiffError_scaled_le h ha hz hθ (nm z hz)
    filter_upwards [Ioo_mem_nhdsGT h0] with ε he using hε ε he.1 he.2
  set E := C₀ * s * cellSecondDiffConst F.blockSide a * ∑ z ∈ S, Bu z * Ba z with hE
  set M₀ := principalHessian a S R U A with hM₀
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(chartAction a S R (scaledSumChart U A ε) V -
      chartAction a S R (scaledChart U ε) V - chartAction a S R (scaledChart A ε) V +
      chartAction a S R (zeroChart F) V) / ε ^ 2 - M₀| ≤ E := by
    filter_upwards [hall, self_mem_nhdsWithin] with ε hε hpos
    have hε0 : (0 : ℝ) < ε := hpos
    have key := abs_chartAction_second_diff_sub_inner_le hodd ha S R V (scaledChart U ε) (scaledChart A ε)
      (scaledSumChart U A ε)
    rw [principalHessian_scaledChart hodd] at key
    have hsum : ∑ z ∈ S, cellSecondDiffError a S R V (scaledChart U ε) (scaledChart A ε) (scaledSumChart U A ε) z ≤
        ε ^ 2 * E := (Finset.sum_le_sum hε).trans_eq (by rw [← Finset.mul_sum, ← Finset.mul_sum, hE])
    set Δ := chartAction a S R (scaledSumChart U A ε) V - chartAction a S R (scaledChart U ε) V -
      chartAction a S R (scaledChart A ε) V + chartAction a S R (zeroChart F) V with hΔ
    have hsq : 0 < ε ^ 2 := by positivity
    have e : Δ / ε ^ 2 - M₀ = (Δ - ε ^ 2 * M₀) / ε ^ 2 := by field_simp
    rw [e, abs_div, abs_of_pos hsq, div_le_iff₀ hsq]; exact (key.trans hsum).trans (le_of_eq (by ring))
  exact le_of_tendsto (tends.sub_const M₀).abs hle
end SecondDifferences
namespace BlockAverages
open SecondDifferences SmallMultiples LowerLevelTerms BlockLines CellSums RealDirections LevelRecursion
  ComplexDifferences Filter Topology
theorem analyticAt_chartAction_shift {F : BlockFrame} (hodd : Odd F.blockSide) (a : ℝ) {S : Finset F.Cell}
    {R : F.FieldChain} (V : F.GaugeField F.top) {U : ChainChart F} (hr : ChartIsRegular S R U) {k : ℕ} (A : Fin k →
    ChainChart F) : AnalyticAt ℝ (fun t : Fin k → ℝ => chartAction a S R (chartShiftAlong U A t) V) 0 := by
  have han (u : imaginaryQuaternions) (B : Fin k → imaginaryQuaternions) :
      AnalyticAt ℝ (fun t : Fin k → ℝ => u + ∑ i, t i • B i) 0 := by
    refine analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ => ?_)
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).analyticAt _).smul analyticAt_const
  refine RotatedTopAction.analyticAt_chartAction_vary (C := chartShiftAlong U A) hodd a R (fun _ => V)
    (fun _ _ => analyticAt_const) (fun b _ => han (U.fine b.1 b.2) (fun i => (A i).fine b.1 b.2))
    (fun j _ b _ => han (U.coarse j b.1 b.2) (fun i => (A i).coarse j b.1 b.2)) ?_
  simpa [chartShiftAlong] using hr
theorem hessianNearPrincipal_holds (hb : referenceBoundsStatement)
    (hd : complexChartBoundsStatement) : hessianNearPrincipalStatement := by
  intro a θ del ha hθ0 hθ8 hdel hdel8; obtain ⟨Cb, hCb, L₀, hB⟩ := exists_coldTopHyp hb hdel
  obtain ⟨Ld, hdL⟩ := hd; refine ⟨max L₀ Ld, fun L hodd hL => ?_⟩
  obtain ⟨hLb, hLd⟩ := max_le_iff.mp hL
  obtain ⟨cd, _Ck, hcd, -, hD⟩ := hdL L a θ del hodd hLd ha hθ0 hθ8 hdel hdel8
  obtain ⟨cb, hcb, hctx⟩ := hB L hodd hLb
  refine ⟨min cb cd, Cb * |cellSecondDiffConst L a| * Real.exp (2 * del) + 1, lt_min hcb hcd, by positivity, ?_⟩
  intro F m S hFL hamb hm hreg s V hs0 hsc hcold φ θ' p hθ' hφ U A
  obtain ⟨hscb, hscd⟩ := le_min_iff.mp hsc; have h := hctx F m S hFL hamb hm hreg s V hs0 hscb hcold
  have hodd' := h.odd; have hL1' := hodd'.pos
  let R := referenceFieldChain S V
  have hθ'' : |θ'| ≤ 1 / 8 := by
    rcases hθ' with rfl | rfl | rfl
    · rwa [abs_of_nonneg hθ0]
    · simp
    · rwa [abs_neg, abs_of_nonneg hθ0]
  set w := classWeight F φ θ' p with hw
  set lam : F.Cell → ℝ := fun z => Real.exp (φ z) * ((F.blockSide : ℝ) ^ F.top) ^ θ' with hlam
  set Bu : F.Cell → ℝ := fun z => Real.exp del * localNorm S R U w z / lam z with hBu
  set Ba : F.Cell → ℝ := fun z => Real.exp del * lam z * localNorm S R A (invertedWeights w) z with hBa
  have nm : ∀ z ∈ S, PairWeightedNorms (cellBall S z 1) p θ' U A (Bu z) (Ba z) := fun z hz =>
    pairWeightedNorms_of_classWeight hodd' hz hdel.le hφ p R U A
  have han := analyticAt_chartAction_shift hodd' a V ((hD F m S hFL hamb hm hreg s V hs0 hscd hcold).regular
    (zeroChart F) ((CoordinateSeminorms.supWeightedNorm_zeroChart S del _).le.trans hcd.le)) ![U, A]
  have key := abs_sub_principalHessian_le h ha.le hθ'' nm (tendsto_chartAction_secondDifference a S R V U A han)
  rw [hFL] at key; refine key.trans ?_
  have hprod (z) : Bu z * Ba z =
      Real.exp (2 * del) * (localNorm S R U w z * localNorm S R A (invertedWeights w) z) := by
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (F.blockSide : ℝ) ^ F.top by positivity) θ'
    simp only [hBu, hBa, hlam]; rw [two_mul, Real.exp_add]; field_simp
  simp only [hprod, ← Finset.mul_sum]
  have hcs : ∑ z ∈ S, localNorm S R U w z * localNorm S R A (invertedWeights w) z ≤
      BlockAverages.weightedNorm S R U w * BlockAverages.weightedNorm S R A (invertedWeights w) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hsum0 : 0 ≤ ∑ z ∈ S, localNorm S R U w z * localNorm S R A (invertedWeights w) z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ha' := mul_le_mul_of_nonneg_left (le_abs_self (cellSecondDiffConst L a)) (show 0 ≤ Cb * s by positivity)
  refine (mul_le_mul ha' (mul_le_mul_of_nonneg_left hcs (Real.exp_pos (2 * del)).le)
    (by positivity) (by positivity)).trans ?_
  linarith only [mul_nonneg hs0.le (hsum0.trans hcs)]
end BlockAverages
end YangMills.Construction

namespace YangMills.Construction.BlockAverages
open ChartCoordinates CoordinateSeminorms in
theorem actionTaylorBound_of_statements (hD : complexChartBoundsStatement)
    (hF : hessianNearPrincipalStatement) (hV : referenceFirstVariationStatement) : actionTaylorBoundStatement := by
  intro a θ δ ha hθ hθ8 hδ hδ8
  obtain ⟨L₀, hD⟩ := hD; obtain ⟨LF, hF⟩ := hF a θ δ ha hθ hθ8 hδ hδ8
  obtain ⟨Ca, LV, hCa, hV⟩ := hV a θ δ ha hθ hθ8 hδ hδ8
  refine ⟨Ca, max L₀ (max LF LV), hCa, fun L hodd hL => ?_⟩
  obtain ⟨hL₀, ⟨hLF, hLV⟩⟩ := (max_le_iff.mp hL).imp id max_le_iff.mp
  obtain ⟨cD, CD, hcD, hCD, hD⟩ := hD L a θ δ hodd hL₀ ha hθ hθ8 hδ hδ8
  obtain ⟨cF, CF, hcF, hCF, hF⟩ := hF L hodd hLF
  obtain ⟨cV, hcV, hV⟩ := hV L hodd hLV; set c := min cD (min cF cV)
  obtain ⟨hc1, ⟨hc2, hc3⟩⟩ := (le_min_iff.mp (le_rfl : c ≤ c)).imp id le_min_iff.mp
  refine ⟨c, CF + CD, (lt_min hcD (lt_min hcF hcV)), by positivity, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsc hcold
  have hb := hD F m S hFL hamb hm hreg s V hs (hsc.trans hc1) hcold
  have hod : Odd F.blockSide := hFL.symm ▸ hodd; let R := referenceFieldChain S V
  have hzero := (CoordinateSeminorms.supWeightedNorm_zeroChart S δ R).trans_lt hcD
  refine ⟨fun U hU => hb.regular U (hU.trans hc1), ?_, ?_, hV F m S hFL hamb hm hreg s V hs (hsc.trans hc3) hcold, ?_⟩
  · -- The Hessian in the finite set of bond coordinates gives both linearities at once.
    let f := fun e => chartAction a S R (chartOfValues S (zeroChart F) e) V
    have hf : AnalyticAt ℝ f 0 := RotatedTopAction.analyticAt_chartAction_ofValues hod a V (hb.regular _ hzero.le)
    have he (W) : chartAction a S (referenceFieldChain S V) W V = f (chartValues S W) :=
      (chartAction_congr hod a R V (chartOfValues_agreeOn (zeroChart F) W)).symm
    refine ⟨fderiv ℝ (fderiv ℝ f) 0, fun U A => ?_⟩
    have h0 : chartValues S ⟨fun _ _ => 0, fun _ _ _ => 0⟩ = 0 := rfl
    simp only [referenceSecondDeriv, he, chartValues_chartMove, h0, zero_add]
    exact (Calculus.hasDerivAt_iterated_directional hf.contDiffAt _ _).deriv
  · refine @fun φ θ' p hcl U A => (hb.reference_le φ θ' p hcl.1 hcl.2 U A).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCF.le) (weightedNorm_nonneg S R U (classWeight F φ θ' p)))
      (weightedNorm_nonneg S R A (invertedWeights (classWeight F φ θ' p)))
  · intro U A hU
    have h1 := hF F m S hFL hamb hm hreg s V hs (hsc.trans hc2) hcold (fun _ => 0) 0 0 (Or.inr (Or.inl rfl))
      (fun y y' => by
        simp only [sub_self, abs_zero]
        positivity) A A
    rw [CoordinateSeminorms.classWeight_zero, CoordinateSeminorms.invertedWeights_one] at h1
    have e : principalHessian a S (referenceFieldChain S V) A A =
        quadraticFormNormSq a S (referenceFieldChain S V) A (oneSiteWeights F) := by
      simp only [principalHessian, quadraticFormNormSq, oneSiteWeights, one_mul, real_inner_self_eq_norm_sq]; rfl
    rw [e, mul_assoc (CF * s), ← sq] at h1
    have h2 := hb.second_sub_le U A (hU.trans hc1)
    refine (abs_sub_le _ (referenceSecondDeriv a S (referenceFieldChain S V) V A A) _).trans ((add_le_add h2 h1).trans ?_)
    have hN : 0 ≤ supWeightedNorm S δ R U := supWeightedNorm_nonneg _ _ _ _; rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg hCF.le hN, mul_nonneg hCD.le hs.le]) (sq_nonneg _)
end YangMills.Construction.BlockAverages

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.BlockAverages
namespace FirstVariation
open CellDistanceSums (expCellCount sum_exp_cellSupDist_le)
open YangMills.Construction.BlockLines YangMills.Construction.WeightedAverages.Sums
open YangMills.Construction.LevelRecursion YangMills.Construction.BlockAverages.ChartNorms
open YangMills.Construction.BlockAverages.ChartFits YangMills.Construction.ComplexRemainders
open YangMills.Construction.ComplexLevels YangMills.Construction.HullBounds
open YangMills.Construction.SmallMultiples YangMills.Construction.LowerLevelTerms
open YangMills.Construction.ComplexDifferences YangMills.Construction.RealDirections
open TopLevelTerms BondSecondDifference LinearLevels
variable {del Cb s : ℝ} {S : Finset F.Cell} {R : F.FieldChain} {V : F.GaugeField F.top}
theorem blockCount_mul_scaleAt (hodd : Odd F.blockSide) (m : ℕ) :
    ((F.blockSide ^ (F.top - m) : ℕ) : ℝ) * scaleAt F m = 1 := by
  have hL := (show (0 : ℝ) < F.blockSide by exact_mod_cast hodd.pos).ne'
  push_cast; rw [scaleAt, ← mul_pow, mul_one_div_cancel hL, one_pow]
theorem abs_re_mul_unit_le_of_re_eq_zero {Z : ℍ[ℝ]} (hZ : Z.re = 0) (g : UnitQuaternion) :
    |(Z * (g : ℍ[ℝ])).re| ≤ ‖Z‖ * ‖(g : ℍ[ℝ]) - 1‖ := by
  have e : (Z * (g : ℍ[ℝ])).re = (Z * ((g : ℍ[ℝ]) - 1)).re := by
    rw [mul_sub, mul_one, Quaternion.re_sub, hZ, sub_zero]
  rw [e]
  have h := VariationRates.quaternion_abs_re_le_norm (Z * ((g : ℍ[ℝ]) - 1)); rwa [norm_mul] at h
theorem one_sub_re_coe_eq (g : UnitQuaternion) : 1 - ((g : UnitQuaternion) : ℍ[ℝ]).re = ‖(g : ℍ[ℝ]) - 1‖ ^ 2 / 2 := by
  linarith [BlockAverages.norm_coe_sub_one_sq g]
theorem ray_zero (A : ChainChart F) : ray A 0 = zeroChart F := chartMove_zero _ _
def plaquetteRate (R : F.FieldChain) (A : ChainChart F) (p : F.Site 0 × Fin 4 × Fin 4) : ℝ :=
  - (linearizedCurl (R 0) A.fine p * ((plaquetteHolonomy (R 0) p : UnitQuaternion) : ℍ[ℝ])).re
theorem sum_innerBonds_le_sum_cellBall (h : ColdTopHyp del Cb s S R V) {l : ℕ} (hl : l ≤ F.top)
    (G : F.Site l × Fin 4 → ℝ) (hG : ∀ b, 0 ≤ G b) :
    ∑ b ∈ innerBonds S l, G b ≤ ∑ z ∈ S, ∑ b ∈ innerBonds (cellBall S z 1) l, G b := by
  rw [BlockWeights.sum_innerBonds_eq_sum_cells h.odd]
  exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hb => mem_innerBonds_cellBall_of_mem_bondsOver h.odd S z hl hb) fun _ _ _ => hG _
theorem abs_deriv_sub_le_of_slope {J G : ℝ → ℝ} {d l X : ℝ} (hJ : HasDerivAt J d 0) (hG : HasDerivAt G l 0)
    (hb : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), |J τ - G τ - (J 0 - G 0)| ≤ τ * X) : |d - l| ≤ X := by
  refine le_of_tendsto (hJ.sub hG).tendsto_slope_zero_right.abs ?_
  filter_upwards [hb, self_mem_nhdsWithin] with τ ht hτ
  have hp : 0 < τ := hτ; change |τ⁻¹ • ((J - G) (0 + τ) - (J - G) 0)| ≤ X
  simp only [Pi.sub_apply, zero_add, smul_eq_mul, ← div_eq_inv_mul, abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (ht.trans_eq (mul_comm _ _))
theorem re_linearizedCurl (X : F.GaugeField 0) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (q : F.Site 0 × Fin 4 × Fin 4) : (linearizedCurl X u q).re = 0 := by
  unfold linearizedCurl
  have hu (x i) : ((u x i : imaginaryQuaternions) : ℍ[ℝ]).re = 0 := (u x i).2
  simp only [Quaternion.re_add, Quaternion.re_sub, PlaquetteLinearization.adjointAction_re, hu]; simp
theorem sum_plaquette_curl_sq_le (h : ColdTopHyp del Cb s S R V) (A : ChainChart F) (w : F.SiteWeights) :
    ∑ q ∈ innerPlaquettes S 0, (w 0 q.1 * ‖linearizedCurl (R 0) A.fine q‖) ^ 2 ≤ _root_.YangMills.Construction.BlockAverages.weightedNorm S R A w ^ 2 := by
  rw [BlockWeights.sum_innerPlaquettes_eq_sum_cells h.odd, CoordinateSeminorms.weightedNorm_sq]
  exact Finset.sum_le_sum fun z hz => (ChartNorms.sum_curl_sq_le_localNormSq S {z} R A w).trans
    (CoordinateSeminorms.localNormSq_mono_cells S (BlockWeights.singleton_subset_cellBall hz) R A w)

private theorem plaquette_rate_le (h : ColdTopHyp del Cb s S R V) (A : ChainChart F)
    (p : F.Site 0) (y : F.Cell) {θ : ℝ} (h0 : 0 ≤ θ) (h8 : θ ≤ 1 / 8) :
    |∑ q ∈ innerPlaquettes S 0, plaquetteRate R A q| ≤ Cb * s * Real.sqrt (240 * expCellCount del) *
      BlockAverages.weightedNorm S R A (invertedWeights (decayWeights F del θ p y)) := by
  let w := invertedWeights (decayWeights F del θ p y)
  let d := decayWeights F del θ p y
  let κ := Cb * s * scaleAt F 0 ^ 2; let P := innerPlaquettes S 0
  have hC := h.hCb; have hs := h.s0
  have he := CellDistanceSums.expCellCount_pos h.hdel
  have hd : Real.sqrt (∑ q ∈ P, (d 0 q.1 * κ) ^ 2) ≤ Cb * s * Real.sqrt (240 * expCellCount del) := by
    have hc := sum_innerPlaquettes_le (S := S) (l := 0) (g := fun x => d 0 x ^ 2) (fun _ => by positivity)
    have hv := sum_sitesOfCells_decayWeights_sq_le h.odd (Nat.zero_le F.top) S h.hdel h0 h8 p y
    have hh := hc.trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 16))
    simp only [mul_pow, ← Finset.sum_mul]; rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (mul_le_mul_of_nonneg_right hh (sq_nonneg κ)).trans_eq ?_⟩
    rw [mul_pow (Cb * s) (Real.sqrt (240 * expCellCount del)), Real.sq_sqrt (by positivity)]; unfold κ
    have eq := congrArg (fun x : ℝ => x ^ 4) (blockCount_mul_scaleAt h.odd 0)
    linear_combination 240 * (Cb * s) ^ 2 * expCellCount del * eq
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun q hq => ?_)).trans
    ((Real.sum_mul_le_sqrt_mul_sqrt P (fun q => d 0 q.1 * κ) (fun q => w 0 q.1 * ‖linearizedCurl (R 0) A.fine q‖)).trans
      (mul_le_mul hd (Real.sqrt_le_iff.2 ⟨CoordinateSeminorms.weightedNorm_nonneg _ _ _ _,
        sum_plaquette_curl_sq_le h A w⟩) (Real.sqrt_nonneg _) (by positivity))))
  have hwd : d 0 q.1 * w 0 q.1 = 1 :=
    mul_inv_cancel₀ (CoordinateSeminorms.decayWeights_pos h.odd.pos del θ p y 0 q.1).ne'
  rw [plaquetteRate, abs_neg, mul_mul_mul_comm, hwd, one_mul, mul_comm κ]
  exact (abs_re_mul_unit_le_of_re_eq_zero (re_linearizedCurl _ _ _) _).trans
    (mul_le_mul_of_nonneg_left (h.curv q hq) (norm_nonneg _))

/-- Changes of length see the squared defect. For angular changes, the
real part of a unit quaternion has no term linear at the identity. -/
private theorem fit_change {r r₀ κ N : ℝ} {A P : UnitQuaternion} (v : ℍ[ℝ])
    (hk : κ ≤ 1/2) (hr : |r₀ - 1| ≤ κ) (hn : |r - r₀| ≤ N) (hN : N ≤ κ)
    (hA : ‖(A : ℍ[ℝ]) - 1‖ ≤ κ) (hP : ‖(P : ℍ[ℝ]) - 1‖ ≤ κ) :
    |r * (1 - ((A * P : UnitQuaternion) : ℍ[ℝ]).re) - r₀ * (1 - (P : ℍ[ℝ]).re)| ≤
      κ ^ 2 * N + 4 * κ * (‖v‖ + ‖(A : ℍ[ℝ]) - 1 - v‖) := by
  have hk0 := (norm_nonneg _).trans hP
  have h₀ : |r| ≤ 2 := by
    rw [abs_le]; have h' := abs_le.mp (abs_sub_le r r₀ 1)
    constructor <;> linarith
  have h₁ : |1 - (P : ℍ[ℝ]).re| ≤ κ ^ 2 := by
    rw [one_sub_re_coe_eq, abs_of_nonneg (by positivity)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hP 2, sq_nonneg κ]
  have h₂ : |(P : ℍ[ℝ]).re - ((A * P : UnitQuaternion) : ℍ[ℝ]).re| ≤ 2 * κ * (‖v‖ + ‖(A : ℍ[ℝ]) - 1 - v‖) := by
    rw [show (P : ℍ[ℝ]).re - ((A * P : UnitQuaternion) : ℍ[ℝ]).re =
        (1 - (A : ℍ[ℝ]).re) - (((A : ℍ[ℝ]) - 1) * ((P : ℍ[ℝ]) - 1)).re by
          rw [Submonoid.coe_mul, sub_mul, mul_sub, one_mul, mul_one, Quaternion.re_sub,
            Quaternion.re_sub, Quaternion.re_sub, Quaternion.re_one]; ring]
    refine (abs_sub _ _).trans ?_; rw [one_sub_re_coe_eq, abs_of_nonneg (by positivity)]
    have hq := VariationRates.quaternion_abs_re_le_norm (((A : ℍ[ℝ]) - 1) * ((P : ℍ[ℝ]) - 1))
    rw [norm_mul] at hq
    have hd := norm_sub_le_norm_sub_add_norm_sub ((A : ℍ[ℝ]) - 1) v 0; simp only [sub_zero] at hd
    linear_combination hq + ‖(A : ℍ[ℝ]) - 1‖ * hP + ‖(A : ℍ[ℝ]) - 1‖ * hA +
      2 * κ * hd + (1 / 2) * sq_nonneg ‖(A : ℍ[ℝ]) - 1‖
  rw [show r * (1 - ((A * P : UnitQuaternion) : ℍ[ℝ]).re) - r₀ * (1 - (P : ℍ[ℝ]).re) =
      (1 - (P : ℍ[ℝ]).re) * (r - r₀) + r * ((P : ℍ[ℝ]).re - ((A * P : UnitQuaternion) : ℍ[ℝ]).re) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h₁ hn (abs_nonneg _) (sq_nonneg _))
    ((mul_le_mul h₀ h₂ (abs_nonneg _) zero_le_two).trans_eq (by ring))

def fitLoss (L : ℕ) : ℝ := (5 * (hullFactor L * 24) + 12) + 4 * topErrorCold L

/-- The loss in the hull and remainder bounds occurs only in a higher
order term. After shrinking s once at the given block size, the leading
constant is independent of that size. -/
private theorem level_fit_le (h : ColdTopHyp del Cb s S R V)
    {D : Finset F.Cell} (hD : D.card ≤ 81) {p : F.Site 0} {θ T B₁ B₂ : ℝ} {W₁ W₂ W₃ : ChainChart F}
    (h0 : 0 ≤ θ) (h8 : θ ≤ 1 / 8) (ref : ReferenceNear D R Cb s)
    (dir : SmallDirectionTriple D p θ R W₁ W₂ W₃ Cb s T B₁ B₂)
    (top : TopDirectionBounds D p θ R W₁ W₂ B₁ B₂
      (Cb * s * B₁ * topErrorCold F.blockSide) (Cb * s * B₂ * topErrorCold F.blockSide))
    (hsmall : Cb * s * fitLoss F.blockSide ≤ 1) {j : ℕ} (hj : j < F.top) :
    ∑ c ∈ innerBonds D (j+1), |bondEnergy R W₂ V j c - bondEnergy R (zeroChart F) V j c| ≤
      1225 * Cb * s * ((F.blockSide : ℝ) ^ F.top) ^ (-θ) * B₂ * scaleAt F (j+1) := by
  let l := scaleAt F (j+1)
  let M := (F.blockSide : ℝ) ^ (F.top - (j+1))
  let κ := Cb * s * l ^ 3; let G := fitSize R W₂ j
  let u (x i) := ‖fitLinear R W₂ j (x,i)‖; let e := fitError R W₂ j
  let q := ((F.blockSide : ℝ) ^ F.top) ^ (-θ)
  have hL : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast h.odd.pos
  obtain ⟨hl0, hl1, hlM⟩ := inv_pow_bounds hL (F.top - (j+1)); change l * M = 1 at hlM
  have ht : 8 * T ≤ κ := dir.tiny _ (Nat.sub_le _ _)
  have hT := dir.T_nonneg; have hk : 0 ≤ κ := by linarith
  have hk1 : κ ≤ 1/2 := by
    have ht' := mul_le_mul_of_nonneg_left (show l ^ 3 ≤ 1 from pow_le_one₀ hl0 hl1) (mul_pos h.hCb h.s0).le
    unfold κ; linarith only [ht', dir.spread_le]
  refine le_trans (b := ∑ c ∈ innerBonds D (j+1),
    (κ ^ 2 * G c.1 c.2 + 4 * κ * (u c.1 c.2 + e c.1 c.2))) (Finset.sum_le_sum ?_) ?_
  · intro c hc; obtain ⟨-,hr,-,-,hu,-,-,-,ht₂,-⟩ := dir.polar h.odd hj hc
    have hd : ‖(fitUnit R W₂ j c : ℍ[ℝ]) - 1‖ ≤ κ := by
      unfold fitUnit; split
      · rename_i hj'
        exact (SmallCellTerms.norm_coe_expUnit_sub_one_le _).trans <| by
          rw [Submodule.coe_neg, norm_neg]; linarith only [dir.coarse₂ j hj' c hc, ht, hT]
      · exact hu.trans (by linarith only [ht₂, ht, hT])
    rw [bondEnergy_eq h.top hj, add_sub_cancel, bondEnergy_zero h.odd h.top hj]
    refine (fit_change (fitLinear R W₂ j c) hk1 (ref.length j hj c hc) hr
      (by linarith only [ht₂,ht,hT]) hd (inverseDefect_le ref hj hc)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (sq_nonneg _)) le_rfl
  · have hθ : |(-θ)| ≤ 1 / 8 := by rwa [abs_neg, abs_of_nonneg h0]
    obtain ⟨hu,hG,he⟩ := fit_bounds h.odd hD hθ dir.B₂_nonneg dir.bound₂ dir.dev₂ dir.coarse₂
      top.nu₂ top.lin₂ hj hT (by linarith only [dir.T_le]) (by linarith only [ht,hT])
    have bound (f : F.Site (j+1) → Fin 4 → ℝ) {b : ℝ} (hb : weightedScaleNorm D p (-θ) 2 (j+1) f ≤ b) :
        ∑ c ∈ innerBonds D (j+1), f c.1 c.2 ≤ 25 * M ^ 2 * q * b := by
      have hq := sum_innerBonds_le_weightedScaleNorm h.odd (show j+1 ≤ F.top from hj) hD p h0 h8 (f := f)
      rw [Nat.cast_pow] at hq; exact hq.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    have h₁ := bound G hG; have h₂ := bound u hu
    have h₃ := bound e he
    have hEq : κ * M ^ 2 = Cb * s * l := by
      unfold κ
      rw [show l ^ 3 = l * l ^ 2 by ring, ← mul_assoc, mul_assoc _ (l ^ 2), ← mul_pow, hlM, one_pow, mul_one]
    have hm : κ * M ≤ Cb * s := by
      change l ≤ 1 at hl1
      exact (mul_le_mul_of_nonneg_left (le_self_pow₀ (show 1 ≤ M from one_le_pow₀ hL) (by decide : (2 : ℕ) ≠ 0)) hk).trans
        (hEq.trans_le (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hl1 (mul_pos h.hCb h.s0).le)))
    have hf := ComplexCells.hullFactor_nonneg F.blockSide
    have hf0 : 0 ≤ fitLoss F.blockSide := by unfold fitLoss topErrorCold; positivity
    have hsm := (mul_le_mul_of_nonneg_right hm hf0).trans hsmall
    have hB := dir.B₂_nonneg; have hq : 0 ≤ q := by positivity
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; change _ ≤ 1225 * Cb * s * q * B₂ * l
    rw [show 1225 * Cb * s * q * B₂ * l = 1225 * (κ * M ^ 2) * q * B₂ by rw [hEq]; ring]
    unfold fitLoss at hsm
    linear_combination κ ^ 2 * h₁ + 4 * κ * h₂ + 4 * κ * h₃ + 25 * κ * M ^ 2 * q * B₂ * hsm

private theorem sum_local_le (h : ColdTopHyp del Cb s S R V) (A : ChainChart F) (w : F.SiteWeights) (y : F.Cell) :
    ∑ z ∈ S, Real.exp (-del * cellSupDist z y) * localNorm S R A w z ≤
      Real.sqrt (expCellCount del) * BlockAverages.weightedNorm S R A w := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  refine le_trans (le_of_eq ?_) (sum_exp_cellSupDist_le h.hdel S y)
  refine Finset.sum_congr rfl fun z _ => ?_; rw [← Real.exp_nat_mul]; congr 1
  push_cast; ring

private theorem eventually_fit_le (h : ColdTopHyp del Cb s S R V) (hsmall : Cb * s * fitLoss F.blockSide ≤ 1)
    (A : ChainChart F) (p : F.Site 0) (y : F.Cell) {θ : ℝ} (h0 : 0 ≤ θ) (h8 : θ ≤ 1 / 8) :
    ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds S (j+1),
        (bondEnergy R (ray A τ) V j c - bondEnergy R (zeroChart F) V j c)| ≤
        τ * (2450 * Cb * Real.exp del * Real.sqrt (expCellCount del) * s *
        BlockAverages.weightedNorm S R A (invertedWeights (decayWeights F del θ p y))) := by
  have hC := h.hCb; have hs := h.s0
  let φ (z : F.Cell) := -del * (cellSupDist z y : ℝ)
  have hφ (z z') : |φ z - φ z'| ≤ del * cellSupDist z z' :=
    ComplexFamilies.abs_neg_mul_cellSupDist_sub_le del h.hdel.le y z z'
  let w := invertedWeights (decayWeights F del θ p y)
  let E (z) := Real.exp (φ z) * localNorm S R A w z
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast h.odd.pos
  let N := (F.blockSide : ℝ) ^ F.top
  have hN : 0 < N := by positivity
  have hcells : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ z ∈ S,
      ∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds (cellBall S z 1) (j + 1),
        |bondEnergy R (ray A τ) V j c - bondEnergy R (zeroChart F) V j c| ≤
          τ * (2450 * Cb * Real.exp del * s) * E z := by
    refine (Finset.eventually_all _).mpr fun z hz => ?_
    have nm := pairWeightedNorms_of_classWeight h.odd hz h.hdel.le hφ p R (zeroChart F) A (θ := θ)
    rw [show classWeight F φ θ p = decayWeights F del θ p y from rfl] at nm
    obtain ⟨c, hc, hball⟩ := h.ball
    obtain ⟨M, ε₀, hε₀, hscaled⟩ := smallDirectionTriple_scaledChart h.odd h.two S z rfl
      (by rwa [abs_of_nonneg h0]) h.hCb h.s0 h.small (h.near z hz) (hball z hz) nm hc
    filter_upwards [Ioo_mem_nhdsGT hε₀] with τ hτ
    obtain ⟨dir,top⟩ := hscaled τ hτ.1 hτ.2; have ht := hτ.1
    have b := Finset.sum_le_sum (s := Finset.range F.top) fun j hj =>
      level_fit_le h (card_cellBall_one_le S z) h0 h8 (h.near z hz) dir top hsmall (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum] at b
    have hb := dir.B₂_nonneg
    refine (b.trans (mul_le_mul_of_nonneg_left (CellSums.sum_scaleAt_le_two h.two) (by positivity))).trans_eq ?_
    have hNθ : N ^ (-θ) * N ^ θ = 1 := by rw [← Real.rpow_add hN]; simp
    dsimp only [N] at hNθ; dsimp only [E, w]
    linear_combination (2450 * Cb * Real.exp del * s * τ * Real.exp (φ z) * localNorm S R A w z) * hNθ
  filter_upwards [self_mem_nhdsWithin, hcells] with τ hτ hc
  have ht : 0 < τ := hτ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj =>
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_innerBonds_le_sum_cellBall h
      (show j + 1 ≤ F.top from Finset.mem_range.mp hj) _ (fun _ => abs_nonneg _))).trans ?_)
  rw [Finset.sum_comm]; refine (Finset.sum_le_sum hc).trans ?_; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_local_le h A w y) (by positivity)).trans_eq (by ring)

private def sourceBound (a del Cb : ℝ) :=
  Cb * (Real.sqrt (240 * expCellCount del) + a * 2450 * Real.exp del * Real.sqrt (expCellCount del))

private theorem deriv_bound (h : ColdTopHyp del Cb s S R V) {a : ℝ} (ha : 0 ≤ a)
    (A : ChainChart F) (p : F.Site 0) (y0 : F.Cell) {θ : ℝ} (h0 : 0 ≤ θ) (h8 : θ ≤ 1 / 8)
    (hReg : ChartIsRegular S R (zeroChart F)) (hsmall : Cb * s * fitLoss F.blockSide ≤ 1) :
    |deriv (fun τ : ℝ => chartAction a S R (ray A τ) V) 0| ≤
      sourceBound a del Cb * s * BlockAverages.weightedNorm S R A (invertedWeights (decayWeights F del θ p y0)) := by
  have hReg' : ChartIsRegular S R (ray A 0) := (ray_zero A).symm ▸ hReg
  have hfine (b : F.Site 0 × Fin 4) : AnalyticAt ℝ (fun τ : ℝ => (ray A τ).fine b.1 b.2) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hcoarse (j : ℕ) (b : F.Site (j + 1) × Fin 4) : AnalyticAt ℝ (fun τ : ℝ => (ray A τ).coarse j b.1 b.2) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  set d := deriv (fun τ : ℝ => chartAction a S R (ray A τ) V) 0
  have hJ : HasDerivAt (fun τ : ℝ => chartAction a S R (ray A τ) V) d 0 :=
    (RotatedTopAction.analyticAt_chartAction_vary h.odd a R (C := ray A) (fun _ => V) (fun _ _ => analyticAt_const)
      (fun b _ => hfine b) (fun j _ b _ => hcoarse j b) hReg').differentiableAt.hasDerivAt
  let ideal := ∑ q ∈ innerPlaquettes S 0, plaquetteRate R A q
  have hw : HasDerivAt (fun τ => wilsonAction S (chartField R (ray A τ) 0)) ideal 0 := by
    simpa only [ray, chartField, chartMove, zeroChart, zero_add, expRotatedField, ideal, plaquetteRate] using!
      WilsonSecondVariation.hasDerivAt_wilsonAction S (R 0) A.fine
  have ht := abs_sub_le d ideal 0; rw [sub_zero, sub_zero] at ht
  refine ht.trans ?_
  refine (add_le_add (abs_deriv_sub_le_of_slope (X := a * (2450 * Cb * Real.exp del *
    Real.sqrt (expCellCount del) * s * BlockAverages.weightedNorm S R A (invertedWeights (decayWeights F del θ p y0))))
    hJ hw ?_) (plaquette_rate_le h A p y0 h0 h8)).trans_eq ?_
  · filter_upwards [eventually_fit_le h hsmall A p y0 h0 h8] with τ herr
    simp only [SecondDifferences.chartAction_eq_sum, add_sub_cancel_left, ray_zero, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left herr ha).trans_eq (by ring)
  · unfold sourceBound; ring
end FirstVariation
open FirstVariation in
theorem referenceFirstVariationStatement_holds (hB : referenceBoundsStatement)
    (hR : smallChartIsRegularStatement) : referenceFirstVariationStatement := by
  intro a θ del ha hθ hθ8 hdel hdel8
  obtain ⟨Cb, hCb, LB, hB⟩ := SecondDifferences.exists_coldTopHyp hB hdel; obtain ⟨LR, hR⟩ := hR
  have he := CellDistanceSums.expCellCount_pos hdel
  refine ⟨sourceBound a del Cb, max LR LB, by unfold sourceBound; positivity, fun L hodd hL => ?_⟩
  obtain ⟨lR,lB⟩ := max_le_iff.mp hL; obtain ⟨cR, hcR, hR⟩ := hR L hodd lR del hdel hdel8
  obtain ⟨cB, hcB, hB⟩ := hB L hodd lB
  have hE : 0 < Cb * fitLoss L := by
    have := ComplexCells.hullFactor_nonneg L
    unfold fitLoss LinearLevels.topErrorCold; positivity
  refine ⟨min (min cR cB) (1 / (Cb * fitLoss L)), by positivity, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsmall hcold
  simp only [le_min_iff] at hsmall; obtain ⟨⟨hsR, hsB⟩,hsE⟩ := hsmall
  have hReg := (hR F m S hFL hamb hm hreg s V hs hsR hcold (zeroChart F)
    (le_of_eq_of_le (CoordinateSeminorms.supWeightedNorm_zeroChart S del _) hcR.le)).1
  intro A p y0 θ' hθ'
  have hθI : 0 ≤ θ' ∧ θ' ≤ 1 / 8 := by rcases hθ' with rfl | rfl <;> constructor <;> linarith
  refine deriv_bound (hB F m S hFL hamb hm hreg s V hs hsB hcold) ha.le A p y0 hθI.1 hθI.2 hReg ?_
  rw [hFL, mul_comm Cb, mul_assoc]; exact (le_div_iff₀ hE).mp hsE
end YangMills.Construction.BlockAverages
end
