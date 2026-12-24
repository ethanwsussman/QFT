import YangMills.Expansion.Observables.ComparisonFromBoundsOfAMoveProof
import YangMills.Expansion.Bounds.MeanAlongAFieldInALawProof
import YangMills.Expansion.Bounds.LawOfACutIsAProbabilityProof
import YangMills.Expansion.Bounds.ExponentBetweenAtATopProof
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames
open DerivativeInterpolation LocalComparison in
theorem derivDiffLeOfValueDiffLe_holds (hT2 : DerivDiffLeOfCloseAlongLines) : DerivDiffLeOfValueDiffLe := by
  obtain ⟨C₀, hC₀, hb⟩ := hT2; refine ⟨C₀, hC₀, ?_⟩
  intro σ κ A h CE F F' G G' Y Y' V V' q k b X hσ hκ hA hh hk hCE hs hs' h3 h3' hclose hV hV' hAg hbox hX
  have h1 := bondDeriv_difference_of_agreement (G := G) (G' := G') hb hC₀ hσ hκ
    (show 0 < A * h by positivity) hk hV hV' hAg hbox hX
    (fun W hW => ⟨hs W hW, fun c X' => h3 W c X' hW⟩) (fun W hW => ⟨hs' W hW, fun c X' => h3' W c X' hW⟩) hclose
  have h2 : Real.exp (-(κ / 384 * q)) ≤ Real.exp (-(2 * (κ / 2 ^ 10) * q)) := by
    rw [Real.exp_le_exp]; nlinarith [(show 0 ≤ κ * (q : ℝ) by positivity)]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
  have hscale : C₀ * (A * (1 + 64 / σ + (64 / σ) ^ 2 + 1)) ≤ CE := by linarith
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hh.le)
    (Real.exp_pos (-(2 * (κ / 2 ^ 10) * q))).le using 1
  ring

open MeasureTheory WeightedResponses
open scoped Topology in
open Interpolation ConvexObservables WeightedResponses.KernelSlots in
theorem remainderOfBounds_holds (hFB : interpolatedFramesStatement)
    (hLaw : normalizedBallLawIsProbabilityStatement) (hG : CubicTorusCellGeometry) : remainderOfBoundsStatement := by
  intro A hA; obtain ⟨Cq, hCq, hL⟩ := growthLaws hFB hLaw hG
  let C (U : StepParameters) := A U + Cq (sizeParameters U) 1
  have hC (U) : 0 < C U := add_pos_of_nonneg_of_pos (hA _) (hCq _ _)
  refine ⟨fun U => Cq (sizeParameters U), C, fun U q => (hCq _ _).le, hC, hL.mono ?_⟩
  intro T hl t x f F V Y K hst hb; let U := parametersBeforeSide T
  have h := hl t x f F V Y hst; have hx : 0 < x := zero_lt_one.trans_le h.coupling
  have ha : A U ≤ C U := le_add_of_nonneg_right (hCq _ _).le; have hc := hC U
  have hr := h.slot (K := K) (m := 2) (n := 2) (by decide) le_rfl
    (show 0 ≤ C U * x ^ (-(1 / 2) : ℝ) by positivity) (fun _ _ => 0) hb.smooth
    (fun k c X hk hX η hη => by
      rw [sub_zero, mul_right_comm (C U)]
      exact (hb.deriv_le k c X hk hX η hη).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
          (Real.rpow_nonneg hx.le _)) (pow_nonneg (zero_le_one.trans (one_le_weightedBallGrowth _ _ _ _)) _)))
    (fun k c X hk hX η b hη => by
      change _ ≤ Real.sqrt x * (C U * x ^ (-(1 / 2) : ℝ) * spanWeight T.κ Y c) *
        bondWeight T.κ Y b * weightedBallGrowth T.κ x Y η ^ 3
      rw [← mul_assoc (Real.sqrt x), mul_left_comm (Real.sqrt x), sqrt_mul_neg_half hx, mul_one]
      exact (hb.gradNorm_le k c X (by omega) hX η b hη).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
          (Real.exp_pos _).le) (pow_nonneg (zero_le_one.trans (one_le_weightedBallGrowth _ _ _ _)) _)))
  refine ⟨hr.1, ?_, fun c X hX => ?_⟩
  · simpa only [Estimates.fieldDeriv, StepDensities.bondDeriv_of_order_zero] using
      (hr.2 0 ![] ![] (by decide) (fun i => i.elim0)).1
  · have hh := (hr.2 2 c X le_rfl hX).2; rw [sub_zero, ← mul_assoc] at hh
    have hle : Cq (sizeParameters T) 1 ≤ C U := le_add_of_nonneg_left (hA U)
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (Real.exp_pos _).le)

open TorusComparison SummableBounds
theorem moveWithGradient_mono {F : BlockFrame} {ρ x κ g₀ g₁ G₀ G₁ : ℝ} {Y : F.Cell}
    {A : StepVariable (finiteCells F) → ℝ} (hx : 0 ≤ x) (hg₀ : g₀ ≤ G₀) (hg₁ : g₁ ≤ G₁)
    (hA : IsMoveWithGradient ρ x κ g₀ g₁ Y A) : IsMoveWithGradient ρ x κ G₀ G₁ Y A := by
  refine ⟨hA.smooth, hA.bounded, fun η hη b => (hA.gradient_le η hη b).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_right hg₁ (mul_nonneg hx (Real.sqrt_nonneg (localSqNorm κ Y η)))]
theorem smoothIncrementsComparable (hC : comparisonFromGradientBoundsStatement) (hB : smoothIncrementBounds)
    (hT : SmoothIncrementsOnTwoTori) (hOne : couplingAtLeastOneStatement) : smoothIncrementsComparableStatement := by
  obtain ⟨⟨C₁, h₁, hc⟩, ⟨C₂, h₂, hb⟩, ⟨C₃, h₃, ht⟩⟩ := hC, hB, hT
  refine ⟨fun U => 2 * C₁ U * (C₂ U + C₃ U), fun U => ?_, ?_⟩
  · positivity [h₁ U, h₂ U, h₃ U]
  refine EventuallyInParameters.mono (hOne _ (EventuallyInParameters.and (EventuallyInParameters.and hc hb) ht)) (fun T h => ?_)
  obtain ⟨⟨⟨hcT, hbT⟩, htT⟩, hy⟩ := h
  set c₁ := C₁ (parametersBeforeSide T) with hc₁
  set c₂ := C₂ (parametersBeforeSide T) with hc₂
  set c₃ := C₃ (parametersBeforeSide T) with hc₃
  have p₁ : 0 ≤ c₁ := h₁ _; have p₂ : 0 ≤ c₂ := h₂ _
  have p₃ : 0 ≤ c₃ := h₃ _
  set G := c₂ + c₃ with hG; have pG : 0 ≤ G := by positivity
  have e₂ : c₂ ≤ G := by linarith
  have e₃ : c₃ ≤ G := by linarith
  intro t x f F F' V V' Y Y' q ι _ _ j j' hs hs' hrow hag hnp
  have hx1 := hy.trans hs.coupling_le; have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have tl : x ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have both : c₁ * (G * x ^ (-(1 / 2) : ℝ) + G) ≤ 2 * c₁ * G :=
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right pG tl) (le_refl G)) p₁).trans_eq (by ring)
  have w (ζ : BondField ι) : 0 ≤ weightedBondNorm T.κ Y j ζ := Finset.sum_nonneg fun _ _ => by positivity
  have sq (ζ : BondField ι) : 0 ≤ x * weightedBondNormSq T.κ Y j ζ :=
    mul_nonneg hx0 (Finset.sum_nonneg fun _ _ => by positivity)
  obtain ⟨a₁, a₂, a₃⟩ := hbT t x f F V Y hs hrow; obtain ⟨b₁, b₂, b₃⟩ := hbT t x f F' V' Y' hs' hrow
  have two := fun hq ζ hζ => htT.2 t x f F F' V V' Y Y' q ι j j' ζ hs hs' hrow hag hnp hq hζ
  refine ⟨⟨a₁.smooth, b₁.smooth, ?_⟩, ⟨a₂.smooth, b₂.smooth, ?_⟩, fun i back =>
    ⟨(a₃ i back).smooth, (b₃ i back).smooth, ?_⟩⟩
  · refine hcT t x f F F' V V' Y Y' q ι j j' G 0 _ _ _ hs hs' hag hnp pG le_rfl ?_ ?_
      (moveWithGradient_mono hx0 e₂ le_rfl a₁) (moveWithGradient_mono hx0 e₂ le_rfl b₁) fun hq ζ hζ => ?_
    · change c₁ * (G * x ^ (-(1 / 2) : ℝ) + 0) ≤ 2 * c₁ * G * x ^ (-(1 / 2) : ℝ); rw [add_zero, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) pG) (Real.rpow_nonneg hx0 _)
    · simp [ColdHalfLaw.blockIncrement]
    · refine (two hq ζ hζ).1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      simpa [weightedBondNorm] using mul_le_mul_of_nonneg_right e₃ (w ζ)
  · refine hcT t x f F F' V V' Y Y' q ι j j' G G _ _ _ hs hs' hag hnp pG pG both ?_
      (moveWithGradient_mono hx0 e₂ e₂ a₂) (moveWithGradient_mono hx0 e₂ e₂ b₂) fun hq ζ hζ => ?_
    · simpa only [SmoothIncrementBounds.linearBlockPart_zero, sub_zero, abs_zero] using pG
    · exact (two hq ζ hζ).2.1.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right e₃ (w ζ))
          (mul_le_mul_of_nonneg_right e₃ (add_nonneg (sq ζ) zero_le_one))) (Real.exp_pos _).le)
  · refine hcT t x f F F' V V' Y Y' q ι j j' G G _ _ _ hs hs' hag hnp pG pG both ?_
      (moveWithGradient_mono hx0 e₂ pG (a₃ i back)) (moveWithGradient_mono hx0 e₂ pG (b₃ i back)) fun hq ζ hζ => ?_
    · refine (abs_sub _ _).trans ((add_le_add (htT.1 t x f F V Y i back hs) (htT.1 t x f F' V' Y' i back hs')).trans ?_)
      simpa only [add_halves] using! e₃
    · exact ((two hq ζ hζ).2.2 i back).trans (mul_le_mul_of_nonneg_left
        (e₃.trans ((le_mul_of_one_le_right pG (le_add_of_nonneg_left (sq ζ))).trans
          (le_add_of_nonneg_left (mul_nonneg pG (w ζ))))) (Real.exp_pos _).le)
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction
open MeasureTheory
open BlockAverages ColdStepAtMirrorFrames Interpolation Cumulants ConvexObservables TiltedMeans Estimates
  WeightedResponses
namespace ResponseInTheExpansion
namespace CutoffTermMean
variable {ρ : ℝ} {p : ℝ → ℝ} in
noncomputable def radialTerm (p : ℝ → ℝ) (v : BondVector) : ℝ := ‖v‖ * deriv p ‖v‖
section Sizes
open BondIntegration.FieldScoreSize
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A radial insertion is the derivative of the cutoff density without the
potential. It extends continuously by zero at the edge of the ball. -/
private theorem integrable_radialSlope_mul_ballDensity {ρ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ}
    (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hΨ : Continuous Ψ) (b : ι) :
    Integrable (fun η : BondField ι => ‖η b‖ * deriv p ‖η b‖ * ballDensity (cutoffFactor ρ p) Ψ η) := by
  let D := ballDensity (cutoffFactor ρ p) (fun _ : BondField ι => 0)
  have hD : ContDiff ℝ 1 D :=
    BondIntegration.AlongField.contDiff_ballDensity cutoffFactor_isRadialCutoff hρ hp contDiff_const
  have hu : Continuous fun η : BondField ι => bondVariation b (η b) :=
    (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b).continuous.comp (continuous_apply b)
  refine Continuous.integrable_of_hasCompactSupport ?_
    (ConvexMeasures.LocalCovariance.hasCompactSupport_ballDensity hρ Ψ).mul_left
  refine ((((hD.continuous_fderiv one_ne_zero).clm_apply hu).neg).mul hΨ.neg.rexp).congr fun η => ?_
  change -(fderiv ℝ D η (bondVariation b (η b))) * Real.exp (-Ψ η) = _; unfold D
  rw [BondIntegration.AlongField.fderiv_ballDensity_bond cutoffFactor_isRadialCutoff hρ hp contDiff_const]
  simp [bondPartialDeriv, BondIntegration.radialCutoffSlope_self, ballDensity]; ring

noncomputable def radialSizeConstant (ρ : ℝ) (Cr : ℕ → ℕ → ℕ → ℝ) (q : ℕ) : ℝ := radialConstant ρ Cr q * (1 + ρ)
theorem radialTerm_hasLocalSize (hLaw : normalizedBallLawIsProbabilityStatement) (hPow : cutoffDerivBoundsStatement)
    {ρ x κ : ℝ} {p : ℝ → ℝ}
    {Ψ : BondField ι → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hΨ : Continuous Ψ) (hx : 1 ≤ x) (b : ι)
    (hr : ∀ (j q N : ℕ), 1 ≤ j → 1 ≤ q →
      Integrable (fun η : BondField ι => |iteratedDeriv j p ‖η b‖| ^ q * ballDensity (cutoffFactor ρ p) Ψ η) ∧
      ballExpectation (cutoffFactor ρ p) Ψ (fun η => |iteratedDeriv j p ‖η b‖| ^ q) ≤ Cr j q N * (x ^ N)⁻¹)
    (dZ : ι → ℝ) (hdZ : dZ b = 0) :
    ContDiffOn ℝ 1 (fun η : BondField ι => radialTerm p (η b)) {η | ∀ b, ‖η b‖ < ρ} ∧
    HasLocalSize ρ (cutoffFactor ρ p) Ψ (radialSizeConstant ρ Cr) x κ (x ^ (-(1 / 2) : ℝ)) dZ
      (fun η => radialTerm p (η b)) := by
  have he : radialTerm p = radialField p id := funext fun v => (BondIntegration.radialCutoffSlope_self p v).symm
  rw [he]
  have hd : x⁻¹ ≤ x ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hz (v : BondVector) (hv : ‖v‖ < ρ) : ContDiffAt ℝ 1 id v ∧ ‖id v‖ ≤ 1 + ρ ∧ ‖fderiv ℝ id v‖ ≤ 1 + ρ := by
    refine ⟨contDiffAt_id, hv.le.trans (le_add_of_nonneg_left zero_le_one), ?_⟩
    rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right hρ.le)
  exact radialMoments hLaw hPow hρ hp hΨ hx b dZ hdZ (by positivity : 0 ≤ 1 + ρ) hd hz hr fun _ => rfl
end Sizes
end CutoffTermMean
open CutoffTermMean in
theorem cutoffTermExpectation (hRim : CutoffMeanIsGibbsMean) (hEL : exponentLocalityStatement)
    (hCum : cumulantDecayBound) (hFew : cellBondsCardStatement) (hLaw : normalizedBallLawIsProbabilityStatement)
    (hFB : interpolatedFramesStatement) (hB : CellExponentsBounded) (hRw : CentredExpansionsBounded)
    (hPow : cutoffDerivBoundsStatement) (hS : FiniteSumSizeBound) : cutoffTermExpectationStatement := by
  classical
  obtain ⟨⟨Cm, Cz, Cr, hP⟩, ⟨Cp, A, hCp, hA, hLoc⟩⟩ := hFB, hEL
  obtain ⟨T₀, hcumulant⟩ := SecondOrderSlotMean.exists_coldLaw_cumulantBounds hCum hFew
  have h64 : EventuallyInParameters fun T => 64 ≤ T.n₀ ∧ 1 ≤ T.coupling := .size_and_coupling 64 1
  refine ⟨fun U => |(TiltedMeans.GibbsCalculus.slotCount * (T₀ (4 * U.L ^ 4) U.κ U.chainParams.lam *
      (sizeConstantSum (radialSizeConstant U.ballRadius (Cr (momentParameters U))) 4 *
      (sizeConstantSum (Cp (sizeParameters U)) 4 * (1 + A U)) ^ 3))) * ((4 * U.L ^ 4 : ℕ) : ℝ)|,
    fun T => abs_nonneg _, ?_⟩
  refine EventuallyInParameters.mono_ordered (hP.and (h64.and (hLoc.and (EventuallyInParameters.and hB hRw)))) ?_
  rintro T hDr ⟨hPT, ⟨h64', hy1⟩, hLocT, hXb, hRb⟩
  intro t x f F V Y hst hrow; have hfl := hst.coupling_le
  have hρ := ColdStepAtMirrorFrames.StepParameters.ballRadius_pos_of (T := T) hDr.σ_pos
  have hx1 := hy1.trans hfl
  have hx := zero_lt_one.trans_le hx1; have hκ := hDr.κ_pos
  set Q := coldHalfLawAt T x f with hQ
  obtain ⟨hconv, hmoms, -⟩ := singleColdLaw_bounds (hPT t x hfl) hst
  obtain ⟨hT₀, hfin, hN, Ψ', hΨc, hd, cb⟩ := hcumulant hDr h64' hx hst.torus hconv
  set r := cutoffFactor T.ballRadius T.p with hr
  set Cb := radialSizeConstant T.ballRadius (Cr (momentParameters T)) with hCb
  have hrim (b : FrameChordBond F) (j q N : ℕ) (hj : 1 ≤ j) (hq : 1 ≤ q) :
      Integrable (fun η : BondField (FrameChordBond F) =>
        |iteratedDeriv j T.p ‖η b‖| ^ q * ballDensity r Ψ' η) ∧
      ballExpectation r Ψ' (fun η => |iteratedDeriv j T.p ‖η b‖| ^ q) ≤ Cr (momentParameters T) j q N * (x ^ N)⁻¹ := by
    unfold ballExpectation; rw [← hd]; exact hmoms.cutoff_deriv_moments j q N b hj hq
  let Sb : Finset (FrameChordBond F) := Finset.univ.filter fun b => enclosingCell b.1.1 = Y
  let G : StepVariable (finiteCells F) → ℝ := fun η => ∑ b ∈ Sb, radialTerm T.p (η b)
  have hGd : Q.cutoffTerm Y = fun η _ => G η := funext fun η => funext fun V' => by
    show ColdHalfLaw.sumOverBlock Y _ = _; simp only [ColdHalfLaw.sumOverBlock, G, Sb]
    rw [Finset.sum_filter]; rfl
  have hradm : Measurable (radialTerm T.p) := measurable_norm.mul ((measurable_deriv T.p).comp measurable_norm)
  have hbm (b : FrameChordBond F) :
      Measurable fun η : StepVariable (finiteCells F) => radialTerm T.p (η b) := hradm.comp (measurable_pi_apply b)
  have hGm : Measurable G := Finset.measurable_fun_sum _ fun b _ => hbm b
  have hrad0 : ∀ v : BondVector, ‖v‖ < T.ballRadius → 0 ≤ radialTerm T.p v := fun v hv => by
    unfold radialTerm
    if h0 : v = 0 then simp [h0] else ?neg
    · exact mul_nonneg (norm_nonneg _) ((hPow T.ballRadius T.p hρ hDr.cutoff).1 _ (norm_pos_iff.2 h0) hv)
  have hG0 : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) → 0 ≤ G η := fun η hη =>
    Finset.sum_nonneg fun b _ => hrad0 _ (hη b)
  have hy0 : 0 < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hx _
  have hself (a : F.Cell) : cellSupDist a a = 0 := by simp [cellSupDist]
  let dZ₀ : (FrameChordBond F) → ℝ := fun b => (cellSupDist (enclosingCell b.1.1) Y : ℝ)
  have hCbp (q) : 0 < Cb q :=
    mul_pos (BondIntegration.FieldScoreSize.radialConstant_pos hρ (Cr (momentParameters T)) q) (by positivity)
  have hcard : (Sb.card : ℝ) ≤ ((4 * T.L ^ 4 : ℕ) : ℝ) := by exact_mod_cast hN Y
  have hC1b (b : FrameChordBond F) :=
    (radialTerm_hasLocalSize hLaw hPow hρ hDr.cutoff hΨc hx1 b (hrim b) (fun _ => 0) rfl (κ := T.κ)).1
  have hsize := hS _ _ Sb T.ballRadius x T.κ (((4 * T.L ^ 4 : ℕ) : ℝ) * x ^ (-(1 / 2) : ℝ)) T.p Ψ' Cb
    (fun b η => radialTerm T.p (η b))
    (fun _ => x ^ (-(1 / 2) : ℝ)) (fun _ => dZ₀) dZ₀ hρ hDr.cutoff hΨc hx hCbp (fun _ => hy0)
    hC1b
    (fun b hb => (radialTerm_hasLocalSize hLaw hPow hρ hDr.cutoff hΨc hx1 b (hrim b) dZ₀ (by
      simp only [dZ₀, ((Finset.mem_filter.1 hb).2 : enclosingCell b.1.1 = Y), hself]
      simp) (κ := T.κ)).2)
    (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hy0.le)
    (fun b => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard (by positivity) |>.trans (le_of_eq (by ring)))
  have hC1 : ContDiffOn ℝ 1 G {η | ∀ b, ‖η b‖ < T.ballRadius} := ContDiffOn.sum fun b _ => hC1b b
  have hobs : SecondOrderSlotMean.SizedObservable T.ballRadius x T.κ r Ψ'
      (fun b : (FrameChordBond F) => enclosingCell b.1.1) Cb
      (((4 * T.L ^ 4 : ℕ) : ℝ) * x ^ (-(1 / 2) : ℝ)) Y G :=
    ⟨hC1, hsize, by positivity, fun q => (hCbp q).le⟩
  -- The same radial integral covers the cutoff measure (zero potential) and the tilted law.
  have hbd (Ψ : StepVariable (finiteCells F) → ℝ) (hc : Continuous Ψ) :
      Integrable (fun η => G η * ballDensity r Ψ η) := by
    simp only [G, Finset.sum_mul]
    exact integrable_finsetSum _ fun b _ => integrable_radialSlope_mul_ballDensity hρ hDr.cutoff hc b
  have hGρ : Integrable G (cutoffLaw F T.ballRadius T.p) := by
    let Ψ₀ : StepVariable (finiteCells F) → ℝ := fun _ => 0
    obtain ⟨-, -, -, -, hdm, hdens0, _⟩ := hLaw _ T.ballRadius T.p Ψ₀ hρ hDr.cutoff continuous_const
    have hw : cutoffWeight (F := F) T.ballRadius T.p = ballDensity r Ψ₀ := funext fun η => by
      simp [Ψ₀, r, cutoffWeight, ballDensity, radialWeightProd]
    unfold cutoffLaw
    rw [hw, integrable_withDensity_iff_integrable_smul' hdm.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hdens0 _), smul_eq_mul, mul_comm] using hbd Ψ₀ continuous_const
  have hres := SlotExpectation.slot_expectation_deriv_bound (ord := 2) le_rfl (by decide)
    hRim T hρ hDr.cutoff hκ (Cq := Cb) (K := Q.cutoffTerm Y) (Y := Y)
    (h := (((4 * T.L ^ 4 : ℕ) : ℝ) * x ^ (-(1 / 2) : ℝ))) (B₃ := 0)
    (Cp := Cp (sizeParameters T))
    (fun q => (hCbp q).le) (fun q => (hCp _ q).le) (hA (parametersBeforeSide T)) le_rfl hT₀
    hst hrow (by positivity) hfin Ψ' hd cb hXb hRb hLocT
    (fun h => by cases h) (Or.inr ⟨G, hGd, hGm, hGρ, hG0, hobs⟩)
  refine ⟨?_, hres.1, fun c X hX => ?_⟩
  · rw [hGd]; change Integrable (fun η => G η * ballDensity r (Q.exponent V) η)
    rw [hd]; exact hbd Ψ' hΨc
  · have bound := hres.2 2 c X (by decide) le_rfl hX
    have hz : Q.expectation V (fun η => bondDeriv (Q.cutoffTerm Y η) V c X) = 0 := by
      rw [hGd]
      simp [ColdHalfLaw.expectation, ballExpectation, bondDeriv, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0)]
    rw [hz, sub_zero, add_zero] at bound; refine bound.trans ?_
    have hE := (Real.exp_pos (-(T.κ / 2 ^ 5 * (bondSpan Y c : ℝ)))).le
    set Bv := TiltedMeans.GibbsCalculus.slotCount * (T₀ (4 * T.L ^ 4) T.κ T.chainParams.lam * (sizeConstantSum Cb 4 *
      (sizeConstantSum (Cp (sizeParameters T)) 4 * (1 + A (parametersBeforeSide T))) ^ 3)) with hBv
    calc Bv * (((4 * T.L ^ 4 : ℕ) : ℝ) * x ^ (-(1 / 2) : ℝ)) * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)) =
          (Bv * ((4 * T.L ^ 4 : ℕ) : ℝ)) * x ^ (-(1 / 2) : ℝ) * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hy0.le) hE
end ResponseInTheExpansion
end YangMills.Construction

namespace YangMills.Construction.ResponseInTheExpansion
open scoped Topology
open MeasureTheory
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames WeightedResponses Interpolation
namespace DilationRemainderSecondOrder
private theorem eventually_le_CE (K : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters → ℝ) :
    EventuallyInParameters fun T => K (parametersBeforeSide T) ≤ T.CE := by
  intro a _
  refine ⟨0, fun L _ _ c _ => ⟨0, fun Ct _ => ⟨1, one_pos, fun κ _ _ => ⟨1, one_pos, fun η₃ _ _ _ => ⟨0, fun nss _ =>
    ⟨1, one_pos, fun σ _ _ p _ => ⟨0, fun Cs _ => fun E _ => ⟨0, fun n₀ _ => ?_⟩⟩⟩⟩⟩⟩⟩⟩
  exact ⟨K ⟨a, L, c, Ct, κ, η₃, nss, σ, p, Cs, E, 0, 0, 0⟩, fun CE h => ⟨0, fun y₁ _ => h⟩⟩
private theorem abs_le_of_expectation_bound {D M s c y E₅ E : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (hE₅ : E₅ ≤ E)
    (h₁ : |D - M| ≤ s * (c * y) * E) (h₂ : |M| ≤ c * (c * y) * E₅) : |D| ≤ (s + c) * c * y * E := by
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub D M).trans h₁)).trans ?_
  exact (add_le_add le_rfl (h₂.trans (mul_le_mul_of_nonneg_left hE₅ (by positivity)))).trans_eq (by ring)
private theorem abs_half_inv_three_terms_le {D₁ D₂ D₃ a b c y E x CE z : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hE : 0 ≤ E) (hz : z = x⁻¹ * y) (hCE : (a + b + c) / 2 ≤ CE)
    (h₁ : |D₁| ≤ a * y * E) (h₂ : |D₂| ≤ b * y * E) (h₃ : |D₃| ≤ c * y * E) :
    |1 / (2 * x) * (- D₁ + D₂ - D₃)| ≤ CE * z * E := by
  have hs : |- D₁ + D₂ - D₃| ≤ (a + b + c) * y * E := by
    simp only [add_mul]; refine (abs_sub _ _).trans (add_le_add ?_ h₃)
    exact (abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le h₁) h₂)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * x)), hz]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  exact le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE (by positivity)) hE)
end DilationRemainderSecondOrder
open DilationRemainderSecondOrder in
theorem dilationRemainder_secondOrder (hS : secondOrderSlotMeanStatement) (hBar : cutoffTermExpectationStatement)
    (hSlots : dilationSlotsStatement) : dilationRemainderSecondOrderStatement := by
  classical
  obtain ⟨⟨B₁, hB₁, hB₁T⟩, ⟨Cq, C, hq, hC, hGT⟩⟩ := hBar, hSlots
  obtain ⟨S, hS₀, hST⟩ := hS Cq hq; let B := fun U => (S U + C U) * C U
  let Kc := fun U => (B₁ U + B U + B U) / 2
  have h64 : EventuallyInParameters fun T => 64 ≤ T.n₀ ∧ 1 ≤ T.coupling := .size_and_coupling 64 1
  refine EventuallyInParameters.mono_ordered (hB₁T.and (hGT.and (hST.and (h64.and (eventually_le_CE Kc))))) ?_
  rintro T hDr ⟨bar, slots, est, ⟨h64', one⟩, hCE⟩; intro t x f F V Y hst hrow
  have hx1 : 1 ≤ x := one.trans hst.coupling_le; have hx0 : 0 < x := by linarith
  have hκ := hDr.κ_pos
  set Q := coldHalfLawAt T x f with hQ; set U := parametersBeforeSide T with hU
  have hfin : Finite F.Cell := IsCubicTopTorus.finite_cells hst.torus (by omega)
  have stand : ∀ W : F.GaugeField F.top, IsSmallCurvature (5 / 4 * T.σ) W → IsAdmissibleAt T t x f F W :=
    fun W hW => ⟨hst.coupling_le, hst.family_bounded, hst.torus, hW⟩
  have split (W : F.GaugeField F.top) (hW : IsSmallCurvature (5 / 4 * T.σ) W) :
      Q.dilationRemainder Y W = 1 / (2 * x) * (- Q.expectationOf (Q.cutoffTerm Y) W +
        Q.expectationOf (Q.correctionTerm Y) W - Q.expectationOf (Q.slopeTerm Y) W) := by
    have b := (bar t x f F W Y (stand W hW) hrow).1
    obtain ⟨corr, slope, -⟩ := slots t x f F W Y (stand W hW)
    unfold ColdHalfLaw.dilationRemainder; refine congrArg (fun z => 1 / (2 * x) * z) ?_
    simp only [ColdHalfLaw.expectationOf, ColdHalfLaw.expectation, ballExpectation, sub_mul, add_mul, neg_mul]
    erw [integral_sub (b.neg.add corr.2.1) slope.2.1, integral_add b.neg corr.2.1, integral_neg]; ring
  have hmov {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :
    (fun τ : Fin k → ℝ => Q.dilationRemainder Y (leftTranslate (bondSpread c X τ) V)) =ᶠ[𝓝 0] fun τ => 1 / (2 * x) *
    (- Q.expectationOf (Q.cutoffTerm Y) (leftTranslate (bondSpread c X τ) V) + Q.expectationOf (Q.correctionTerm Y)
    (leftTranslate (bondSpread c X τ) V) - Q.expectationOf (Q.slopeTerm Y) (leftTranslate (bondSpread c X τ) V)) := by
    filter_upwards [eventually_isSmallCurvature_of_bondSpread hst.small_curvature c X] with τ hτ
      using split _ hτ
  obtain ⟨corr, slope, -⟩ := slots t x f F V Y hst
  have mean := est t x (C U * x ^ (-(1 / 2) : ℝ)) f F V Y
  have hp := mul_pos (hC U) (Real.rpow_pos_of_pos hx0 (-(1 / 2) : ℝ))
  have r₂ := mean _ hst hrow hp corr.1; have r₃ := mean _ hst hrow hp slope.1
  have r₁ := (bar t x f F V Y hst hrow).2
  refine ⟨fun k c X => ?_, fun c c' X X' hX hX' => ?_⟩
  · have h := (contDiffAt_const (c := 1 / (2 * x))).mul (((r₁.1 k c X).neg.add (r₂.1 k c X)).sub (r₃.1 k c X))
    exact h.congr_of_eventuallyEq (hmov c X)
  · have hu := ClusterExpansionOfAStep.areUnitVectors_pair hX hX'; have h₁ := r₁.1 2 ![c, c'] ![X, X']
    have h₂ := r₂.1 2 ![c, c'] ![X, X']; unfold bondDeriv
    rw [((hmov ![c, c'] ![X, X']).iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_mul_eval,
      fun_iteratedFDeriv_sub_apply (h₁.neg.add h₂) (r₃.1 2 ![c, c'] ![X, X']),
      fun_iteratedFDeriv_add_apply h₁.neg h₂, ← Pi.neg_def, iteratedFDeriv_neg_apply]
    set E := Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y ![c, c'])) with hEd; have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hE₅ : Real.exp (-(2 ^ 5 * T.κ * bondSpan Y ![c, c'])) ≤ E := Real.exp_le_exp.2 (by
      nlinarith [(show 0 ≤ T.κ * (bondSpan Y ![c, c'] : ℝ) by positivity)])
    have hy : 0 ≤ x ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    have b₂ := abs_le_of_expectation_bound (hC U).le hy hE₅ (r₂.2 2 _ _ (by norm_num) le_rfl hu) (corr.2.2 _ _ hu)
    have b₃ := abs_le_of_expectation_bound (hC U).le hy hE₅ (r₃.2 2 _ _ (by norm_num) le_rfl hu) (slope.2.2 _ _ hu)
    have hz : x ^ (-(3 / 2) : ℝ) = x⁻¹ * x ^ (-(1 / 2) : ℝ) := by
      rw [show (-(3 / 2) : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add hx0, Real.rpow_neg_one]
    exact abs_half_inv_three_terms_le hx1 hy hE0 hz hCE (r₁.2 _ _ hu) b₂ b₃
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.ResponseInTheExpansion
open scoped Topology
open BlockAverages ColdStepAtMirrorFrames IteratedDerivative Interpolation WeightedResponses
namespace RemainderCalculus
open scoped Classical
open Set
section Dilation
variable {F : BlockFrame} {k : ℕ}
open Estimates KernelSlots
noncomputable def dilation (G : AboveFrames F) : AboveFrames F := fun η V => fderiv ℝ (fun ζ => G ζ V) η η

theorem contDiffAt_partialEval {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : U × E → ℝ} {η : E} (B C : E →L[ℝ] E) (h : ContDiffAt ℝ 3 A (0, B η)) :
    ContDiffAt ℝ 2 (fun q : U × E => fderiv ℝ (fun z => A (q.1, z)) (B q.2) (C q.2)) (0, η) :=
  (ContDiffAt.fderiv (f := fun q : U × E => fun z => A (q.1, z)) (g := fun q : U × E => B q.2) (m := 2)
    (h.comp (((0 : U), η), B η) (f := fun q : (U × E) × E => (q.1.1, q.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    (B.contDiff.contDiffAt.comp _ contDiffAt_snd) (by norm_num)).clm_apply (C.contDiff.contDiffAt.comp _ contDiffAt_snd)

/-- The radial derivative and all top derivatives commute. -/
theorem bondDeriv_dilation (hTwo : Calculus.IteratedFDerivParamDiff) {G : AboveFrames F}
    {V : F.GaugeField F.top} {c : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions}
    {ζ : StepVariable (finiteCells F)} (hk : k ≤ 2)
    (h : ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      G q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, ζ)) :
    bondDeriv (dilation G ζ) V c X = fderiv ℝ (fieldDeriv G V c X) ζ ζ :=
  ((hTwo (Fin k → ℝ) (StepVariable (finiteCells F)) k
    (fun q => G q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) ζ (fun l => Pi.single l 1)
    (h.of_le (by exact_mod_cast (by omega : k + 1 ≤ 3)))).2 ζ).symm

variable {T : StepParameters} {x A : ℝ} {Y : F.Cell} {G : AboveFrames F} {V : F.GaugeField F.top}
theorem CorrectionBounds.add {H : AboveFrames F} {B : ℝ} (g : CorrectionBounds T A Y G V)
    (h : CorrectionBounds T B Y H V) : CorrectionBounds T (A + B) Y (fun η V => G η V + H η V) V := by
  refine ⟨fun k c X η hη => (g.smooth k c X η hη).add (h.smooth k c X η hη), ?_⟩
  intro l k b u c X η hl hk hη hu hX
  have d₁ := ChartDisplacement.jointDisplacement_contDiffAt b u c X
    ((ChartDisplacement.rotatedEval_contDiffAt (g.smooth k c X η hη)).of_le (m := (l + k : ℕ)) (by exact_mod_cast hk))
  have d₂ := ChartDisplacement.jointDisplacement_contDiffAt b u c X
    ((ChartDisplacement.rotatedEval_contDiffAt (h.smooth k c X η hη)).of_le (m := (l + k : ℕ)) (by exact_mod_cast hk))
  have e : jointMixedDeriv (fun η V => G η V + H η V) η V b u c X = jointMixedDeriv G η V b u c X +
    jointMixedDeriv H η V b u c X := DFunLike.congr_fun (iteratedFDeriv_add_apply d₁ d₂) (fun i => Pi.single i 1)
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (g.mixed l k b u c X η hl hk hη hu hX) (h.mixed l k b u c X η hl hk hη hu hX))

theorem CorrectionBounds.hessian (h : CorrectionBounds T A Y G V) (hκ : 0 < T.κ) (hA : 0 ≤ A)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hk : k ≤ 1) (hX : AreUnitVectors X) (η : StepVariable (finiteCells F))
    (hη : ∀ b, ‖η b‖ < T.ballRadius) (b₀ b : FrameChordBond F) (e : BondVector) (he : ‖e‖ = 1) :
    |fderiv ℝ (fderiv ℝ (fieldDeriv G V c X)) η (bondVariation b₀ e) (bondVariation b (η b))| ≤
      A * spanWeight T.κ Y c * bondWeight T.κ Y b₀ * bondWeight T.κ Y b * ‖η b‖ := by
  have hr := ChartDisplacement.rotatedEval_contDiffAt (h.smooth k c X η fun i => (hη i).le)
  have hh : ContDiffAt ℝ (2 + k : ℕ) (rotatedEval G V c X) (η, 0) := hr.of_le (by exact_mod_cast (show 2 + k ≤ 3 by omega))
  have hb := Interpolation.AtTop.jointMixedDeriv_bonds_le G V η c X hh ![b₀, b]
    (fun u hu => h.mixed 2 k _ u c X η (by decide) (by omega) (fun i => (hη i).le) hu hX) ![e, η b]
  rw [ChartDisplacement.jointMixedDeriv_eq_sndJet G η V _ _ c X hh, iteratedFDeriv_two_apply] at hb
  refine hb.trans ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he, one_mul, mul_comm ‖η b‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  obtain ⟨htop, dist⟩ := kernel_distances Y c ![b₀,b]
  simp only [spanWeight, bondWeight, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hA
  simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using! split_weight hκ.le (Nat.cast_le.mpr htop)
    (Nat.cast_le.mpr (dist 0)) (Nat.cast_le.mpr (dist 1)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem CorrectionBounds.hasRemainderBounds (h : CorrectionBounds T A Y G V) (hTwo : Calculus.IteratedFDerivParamDiff)
    (hx : 1 ≤ x) (hA : 0 ≤ A) (hκ : 0 < T.κ) : HasRemainderBounds T x A Y (dilation G) V := by
  have hx0 := zero_lt_one.trans_le hx
  let w : FrameChordBond F → ℝ := bondWeight T.κ Y
  have hw (b) : 0 ≤ w b := (Real.exp_pos _).le
  have hsum (η : StepVariable (finiteCells F)) :
      1 + Real.sqrt x * (∑ b, w b * ‖η b‖) ≤ weightedBallGrowth T.κ x Y η ^ 3 :=
    (growth_sum hκ.le Y η).trans (le_self_pow₀ (one_le_weightedBallGrowth _ _ _ _) (by decide : 3 ≠ 0))
  have radial (L : StepVariable (finiteCells F) →L[ℝ] ℝ) (η : StepVariable (finiteCells F))
      (C : ℝ) (hL : ∀ b, |L (bondVariation b (η b))| ≤ C * w b * ‖η b‖) : |L η| ≤ C * ∑ b, w b * ‖η b‖ := by
    have hu : ∑ b, bondVariation b (η b) = η := Finset.univ_sum_single η
    conv_lhs => rw [← hu, map_sum]
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by rw [← mul_assoc]; exact hL b)
  have first (k) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hk : k ≤ 2) (hX : AreUnitVectors X)
      η hη b (u : BondVector) (hu : ‖u‖ = 1) :=
    kernelSlope (Q := coldHalfLawAt T x (fun _ _ _ => 0)) hκ hA h.kernel c X hk hX η hη b u hu
  refine ⟨fun η k c X hη =>
    contDiffAt_partialEval (η := η) (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _)
      (h.smooth k c X η hη), ?_, ?_⟩
  · intro k c X hk hX η hη; rw [bondDeriv_dilation hTwo hk (h.smooth k c X η fun i => (hη i).le)]
    let C := A * spanWeight T.κ Y c; have hC : 0 ≤ C := mul_nonneg hA (Real.exp_pos _).le
    refine (radial _ η C fun b => ?_).trans ?_
    · let L := (fderiv ℝ (fieldDeriv G V c X) η).comp (ContinuousLinearMap.single ℝ (fun _ : FrameChordBond F => BondVector) b)
      have hb : ‖L‖ ≤ C * w b := ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hC (hw b))
        (fun u hu => first k c X hk hX η hη b u hu)
      exact (L.le_opNorm (η b)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [mul_assoc (A * Real.exp _)]; refine mul_le_mul_of_nonneg_left ?_ hC
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 hx0)
    rw [← mul_assoc, sqrt_mul_neg_half hx0, one_mul]; linarith only [hsum η]
  · intro k c X hk hX η b₀ hη; let C := A * spanWeight T.κ Y c * w b₀
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (hw b₀)
    let g := fieldDeriv G V c X
    have hr := ChartDisplacement.rotatedEval_contDiffAt (h.smooth k c X η fun i => (hη i).le)
    have hg : ContDiffAt ℝ 2 g η := ParameterListDerivatives.contDiffAt_sndJet hr
      (show 2 + k ≤ 3 by omega) (fun l => Pi.single l 1)
    have hdf : DifferentiableAt ℝ (fderiv ℝ g) η :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have ev : (fun ζ => bondDeriv (dilation G ζ) V c X) =ᶠ[𝓝 η] fun ζ => fderiv ℝ g ζ ζ := by
      filter_upwards [(YangMills.isOpen_coordinateNorm_lt T.ballRadius).mem_nhds hη] with ζ hζ
      exact bondDeriv_dilation hTwo (by omega) (h.smooth k c X ζ fun i => (hζ i).le)
    refine bondGradNorm_le_of_unit (mul_nonneg hC (pow_nonneg (zero_le_one.trans (one_le_weightedBallGrowth _ _ _ _)) _)) ?_
    intro e he
    have hd := hdf.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) η); simp only [id_eq] at hd
    rw [ev.fderiv_eq, hd.fderiv]
    change |fderiv ℝ g η (bondVariation b₀ e) + fderiv ℝ (fderiv ℝ g) η (bondVariation b₀ e) η| ≤ C * _
    refine (abs_add_le _ _).trans ((add_le_add (first k c X (by omega) hX η hη b₀ e he)
      (radial _ η C ?_)).trans ?_)
    · exact fun b => h.hessian hκ hA c X hk hX η hη b₀ b e he
    · have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
      have ha := le_mul_of_one_le_left (Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) =>
        mul_nonneg (hw b) (norm_nonneg (η b))) hs
      change C + C * _ ≤ _
      rw [← mul_one_add]; exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl ha).trans (hsum η)) hC
end Dilation
-- Remainders
variable {F : BlockFrame} {k : ℕ}
theorem HasRemainderBounds.mono {T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters} {x A A' : ℝ} {Y : F.Cell} {K : AboveFrames F}
    {V : F.GaugeField F.top}
    (hx : 0 ≤ x) (hAA : A ≤ A') (h : HasRemainderBounds T x A Y K V) : HasRemainderBounds T x A' Y K V := by
  refine ⟨h.smooth, fun k c X hk hX η hη => (h.deriv_le k c X hk hX η hη).trans ?_,
    fun k c X hk hX η b₀ hη => (h.gradNorm_le k c X hk hX η b₀ hη).trans ?_⟩
  all_goals
    have hM := zero_le_one.trans (one_le_weightedBallGrowth T.κ x Y η); gcongr
end RemainderCalculus

open RemainderCalculus Estimates
theorem dilationSlots_holds (hPB : remainderOfBoundsStatement) (hSlope : slopeTermBoundsStatement)
    (hTr : remainderExpansionAboveFramesStatement) (hSites : CellCounting.SitesPerCellLePow)
    (hCost : costKernelBoundsStatement) (hTwo : Calculus.IteratedFDerivParamDiff) : dilationSlotsStatement := by
  classical
  obtain ⟨B, hB, hGT⟩ := hCost; obtain ⟨As, hAs⟩ := hSlope
  obtain ⟨Ct, hCt, hTT⟩ := hTr
  let Af := fun U : ColdStepAtMirrorFrames.StepParameters => (U.L : ℝ) ^ 4 * (Ct U * U.energyRatio)
  let At := fun U => max (As U) (B U + |Af U|)
  obtain ⟨Cq, C, hCq, hC', hPT⟩ := hPB At fun U => (add_nonneg (hB U).le (abs_nonneg _)).trans (le_max_right _ _)
  refine ⟨Cq, C, hCq, hC', ?_⟩
  have h64 : EventuallyInParameters fun T => 64 ≤ T.n₀ ∧ 1 ≤ T.coupling := .size_and_coupling 64 1
  refine EventuallyInParameters.mono_ordered
    (hPT.and (EventuallyInParameters.and hAs (EventuallyInParameters.and hTT (hGT.and h64)))) ?_
  rintro T hDr ⟨hPBT, hS, hTrT, gap, h64', hy1⟩; intro t x f F V Y hst
  have hfl := hst.coupling_le; have hx : 0 < x := by linarith
  let Q := coldHalfLawAt T x f; let U := parametersBeforeSide T
  obtain ⟨hcard, -⟩ := SlotLemmas.sites_and_period hSites hDr.odd_L hst.torus
    (hst.torus.extent_ge (le_trans (by decide : 3 ≤ 64) h64'))
  obtain ⟨-, -, kg, hm, -⟩ := gap t x f F V Y hst
  have hg : CorrectionBounds T (B U) Y (Q.blockGapTerms Y) V :=
    ⟨fun k c X η hη => (kg.smooth k c X η hη).of_le (by norm_num), hm⟩
  have hfamily : CorrectionBounds T |Af U| Y
      (interpolatedBlockExpansion 1 T.a T.chainParams.ρA (frameRadius x) f Y) V := by
    have hE := zero_lt_one.trans_le hDr.one_le_E
    have hE₃ : T.E ≤ T.energyRatio := (le_div_iff₀ hDr.η₃_pos).mpr (by nlinarith [hDr.η₃_le_one])
    have hlow := CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hDr.odd_L.pos hst.torus
    have hs := hTrT t x T.E f F V _ hfl hst.torus hst.small_curvature hE
      (centred_remainder hlow hst.family_bounded).decaying
    have hAf : 0 ≤ Af U := mul_nonneg (by positivity) (mul_nonneg (hCt U).le (hE.le.trans hE₃))
    rw [abs_of_nonneg hAf]
    exact SlotLemmas.blockSumDerivBounds_of_expansion (Y := Y) (hCt U).le hE.le hE₃ (hcard Y) hs
  have hc : CorrectionBounds T (B U + |Af U|) Y (Q.correction Y) V := hg.add hfamily
  have slot := hPBT t x f F V Y
  refine ⟨slot (Q.correctionTerm Y) hst ?_, slot (Q.slopeTerm Y) hst ?_, fun η hη => ?_⟩
  · exact HasRemainderBounds.mono hx.le (le_max_right _ _)
      (hc.hasRemainderBounds hTwo (hy1.trans hfl) (add_nonneg (hB U).le (abs_nonneg _)) hDr.κ_pos)
  · exact HasRemainderBounds.mono hx.le (le_max_left _ _) (hS t x f F V Y hst)
  · exact (KernelSlots.contDiffAt_top_of_joint (hc.smooth 0 ![] ![] η hη)).of_le (by norm_num)
end YangMills.Construction.ResponseInTheExpansion
