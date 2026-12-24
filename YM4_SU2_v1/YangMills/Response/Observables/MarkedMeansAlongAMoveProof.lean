import YangMills.Polymers.Contours.KernelAlongAMoveProof
import YangMills.Response.Contours.DerivativesOfAMarkedIntegralProof
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames Interpolation
theorem framesEquivariant_holds (hF : interpolatedFramesStatement) (hM : ChartShiftLipschitz) :
    framesEquivariantStatement := by
  obtain ⟨Cq, Cz, Cr, h⟩ := hF; apply eventuallyInParameters_iff.mpr
  filter_upwards [eventuallyInParameters_iff.mp h, stepParameters_eventually_ordered,
    stepParameters_eventually_chart_room] with T hT ho hr
  intro t x hx F V hFt hV
  have one := ((hT t x hx).one_torus F V (segmentEnd false) hFt hV zero_le_one le_rfl).small
  refine ⟨fun γ b hb => Subtype.ext ?_, fun g b hb => ?_, fun η hη => ⟨fun q hq => ?_, ?_⟩⟩
  · simpa only [interpolatedFrame_segmentEnd] using! one.gauge_covariant b hb γ
  · simpa only [interpolatedFrame_segmentEnd] using! one.translation_invariant b hb g
  · simpa only [interpolatedField_segmentEnd] using! one.small_curvature_nearby η hη q hq
  · have hρ : 0 ≤ T.ballRadius := div_nonneg ho.σ_pos.le (by norm_num)
    have hodd : Odd F.blockSide := by simpa only [hFt.1] using ho.odd_L
    have hc := (hM F V (fun z i => interpolatedFrame 1 T.a T.chainParams.ρA (frameRadius x) (z, i) V) η
      T.ballRadius hodd hη hρ).1
    rw [← interpolatedCoords_segmentEnd]
    refine ⟨fun b hb => ?_, fun p hp => lt_of_lt_of_le (one.small_curvature_nearby η hη p hp) hr.2⟩
    · have h1 := one.norm_le b hb
      calc ‖interpolatedCoords 1 T.a T.chainParams.ρA (frameRadius x) V η b.1 b.2‖
          ≤ ‖interpolatedFrame 1 T.a T.chainParams.ρA (frameRadius x) b V‖ + ‖stepCoordinates η b.1 b.2‖ :=
            norm_add_le _ _
        _ ≤ T.Ct * T.σ + T.ballRadius := add_le_add h1 (hc b.1 b.2)
        _ ≤ 1 / (64 * (T.L : ℝ)) := hr.1

open scoped Quaternion
open MeasureTheory LumpContours TorusLumps TorusFields BondMoves StepCosts WeightedResponses TopLevelSites
open KernelVariation
theorem kernelProductAlongPerturbation_of_jets (hs : BondScoreProperties) : KernelProductAlongPerturbation := by
  classical
  obtain ⟨Ch, hCh1, hC⟩ := jetMajorant40 QuaternionExponential.iteratedDerivBounded_holds
  have hfac1 : (1 : ℝ) ≤ (Nat.factorial 40 : ℝ) := by exact_mod_cast Nat.factorial_pos 40
  refine ⟨(Nat.factorial 40 : ℝ) * Ch, one_le_mul_of_one_le_of_one_le hfac1 hCh1, ?_⟩
  intro ℓ x hfit ha hx n _ W V b k c X S hS1 hXS
  let F := stepBlockFrame ℓ.side n; let W₀ : F.GaugeField 0 := readAtLevel F 0 W
  have hsize : ∑ l, ‖X l‖ ≤ ((k : ℝ) + 1) * S := hXS.trans
    (le_mul_of_one_le_left (le_trans zero_le_one hS1) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  obtain ⟨hreg, hpos, hjets, hosc⟩ := movedBaseKernel_bounds hCh1 hC ℓ x ha hx W₀ V b c X S hS1 hsize
  refine ⟨hreg, hpos, hjets, hosc, fun c₀ => ?_⟩
  obtain ⟨-, hsc, habs, -⟩ := hs ℓ hfit x n b c₀
  let q₀ : ℍ[ℝ] := -(bondMean ℓ W₀ b c₀ * (((V c₀.1 c₀.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]))
  have hq₀ : ‖q₀‖ ≤ 1 := by
    simp only [q₀]; rw [norm_neg, norm_mul, WeightedResponses.norm_unitQuaternion, mul_one]
    exact norm_bondMean_le _ _ _ _
  let Ξ₀ : (Fin k → ℝ) →L[ℝ] imaginaryQuaternions := -bondMoveLinear c X c₀
  have hΞ₀ : ‖Ξ₀‖ ≤ S := by
    exact (_root_.norm_neg (bondMoveLinear c X c₀)).le.trans ((norm_bondMoveLinear_le c X c₀).trans hXS)
  let R₀ : ℝ := meanNorm ℓ W b c₀ *
    (deriv partitionFn (ℓ.coupling * x * meanNorm ℓ W b c₀) / partitionFn (ℓ.coupling * x * meanNorm ℓ W b c₀))
  have hform : (fun τ => bondScore ℓ x W (perturb c X τ V) b c₀) =
      (fun τ => reMulCLM q₀ (NormedSpace.exp ((Ξ₀ τ : imaginaryQuaternions) : ℍ[ℝ])) + R₀) := by
    funext τ
    have h1 : perturb c X τ V c₀.1 c₀.2 = expUnit (bondMoveLinear c X c₀ τ) * V c₀.1 c₀.2 :=
      perturb_eq_expUnit_mul _ _ _ _ _ _
    rw [hsc W (perturb c X τ V), h1, re_mul_inv_expUnit_mul]
    simp only [q₀, Ξ₀, reMulCLM_apply, neg_mul, Quaternion.re_neg, neg_apply]; rw [sub_eq_add_neg, add_comm]
  refine ⟨hform.symm ▸ ((contDiff_reMulCLM_exp q₀ Ξ₀).of_le le_top).add contDiff_const, ?_⟩
  · intro τ i hi; rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs]; exact habs _ _
    rw [hform, iteratedFDeriv_add_const_apply hi1]
    refine (norm_iteratedFDeriv_reExpTerm_le q₀ Ξ₀ hq₀ hΞ₀ (le_trans zero_le_one hCh1) (hC i hi) τ).trans ?_
    have hSi : 0 ≤ S ^ i := by positivity
    have h1 : Ch ≤ ((Nat.factorial 40 : ℝ) * Ch) ^ i := by
      have h2 : Ch ≤ (Nat.factorial 40 : ℝ) * Ch := le_mul_of_one_le_left (by linarith) hfac1
      exact h2.trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hfac1 hCh1) (by omega))
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right h1 hSi).trans (le_mul_of_one_le_right (by positivity) (by norm_num))
end YangMills.Construction.ResponseInTheExpansion
open scoped Quaternion
open MeasureTheory Filter
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps StepSettings RenormalizationStepParameters StepGas StepMarks BondMoves
  MovedTopMarks KernelVariation PolymerCumulant MarkedIntegrals StepCosts TorusBalls WeightedResponses ClusterExpansionOfAStep
namespace ResponseInTheExpansion
open LogMarkedIntegral (nearMarkBound logConstant logConstant_nonneg)
theorem markedSmoothness (hG : ColdGasBounds) (hF : FrameAlongMoveBounds)
    (hD : ParametricIntegral.ContDiffOnIntegralStatement) (hMk : LogMarkSmoothness)
    (hK : KernelAlongPerturbationBounds) (hL : AvoidingParts.AvoidingPartNonnegAntitone)
    (hA : PerturbLocallyReparametrized) (hC : ColdNearStatement) (hCut : QuaternionCutoffSmoothBounded) :
    LogMarkedIntegralDerivativesBounded ∧ FullyMarkedExpectationAlongPerturbation := by
  suffices joint : AtSmallStepRate fun T => ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      ∀ R : StepSetup, R.OnParameters T y → R.IsSymmetricWeight →
      R.LogMarkedIntegralSmooth 201 ∧ FullyMarkedExpectationsSmooth R 201 by
    constructor
    · refine AtSmallStepRate.mono joint ?_; rintro T hT ⟨y₀, h⟩
      exact ⟨201, y₀, by norm_num, fun y hy R hR hA => (h y hy R hR hA).1⟩
    · refine AtSmallStepRate.mono joint ?_; rintro T hT ⟨y₀, h⟩
      exact ⟨201, y₀, by norm_num, fun y hy R hR hA => (h y hy R hR hA).2⟩
  obtain ⟨rt₀, hrt₀, hgas⟩ := hG; refine ⟨rt₀, hrt₀, fun T hT hrt => ?_⟩
  obtain ⟨yg, hgasT⟩ := hgas T hT hrt; obtain ⟨Kf, yf, hKf, hfr⟩ := hF T hT
  obtain ⟨⟨ay, hAy⟩, ⟨Cp, hCp1, hKer⟩⟩ := hA, hK
  have hσ : 0 < T.threshold := hT.σ_pos; have hρ0 : 0 < T.threshold / 64 := by positivity
  have hcutT : IsCutoff (T.threshold / 64) T.cutoff := hT.cut
  obtain ⟨q, hq⟩ := LogMarkedIntegral.cutoffMarkDerivativeBounds hMk hCut hρ0 (by linarith [hT.σ_one]) hcutT
  obtain ⟨Dd, hDd1, hay⟩ := FrameDensity.orderBound ay 40
  have ha1 : 1 ≤ T.coupling := hT.a_ge; have hch : 0 < T.gasRate := hT.gasRate_pos
  let Q₀ : ℝ := nearMarkBound Kf q
  let cB : ℝ := (9 * 13 ^ 4 * (4 * (2 * (T.side : ℝ)) ^ 4) + 1) * (200 * (2 * Cp) * T.coupling * Q₀)
  have hcB1 : 1 ≤ cB := LogMarkedIntegral.one_le_marked_rate (by linarith : 1 ≤ 2 * Cp) ha1 (le_max_left _ _)
  let cost (a : ℝ) := (Nat.factorial 40 : ℝ) * (a * cB ^ 40) * Dd ^ 40
  refine ⟨max (max yg yf) (max 1 (max (1 / T.gasRate) (max (cost quotientConstant) (cost logConstant)))), fun y hy R hR hArr => ?_⟩
  obtain ⟨hyg, hxf, hx1, hxc₃, hchx⟩ := LogMarkedIntegral.marked_threshold_bounds hch hy hR.le_coupling
  obtain ⟨hxc₃, hxc₄⟩ := max_le_iff.mp hxc₃; have hbc := (hgasT y hyg R hR hArr).1
  have he : Real.exp (-(7 * T.gasRate * R.coupling)) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hchx, Real.add_one_le_exp (7 * T.gasRate * R.coupling)])
  obtain ⟨t, x, x', D, f, Λ, Dq, Φ, φ, rfl⟩ := hR.exists_fixed_setup
  let R : StepSetup := ⟨T.stepParameters y, t, x, x', D, f, Λ, Dq, Φ, φ, T.ρA, T.cutoff⟩
  have S : LogMarkedIntegral.KernelJetBounds R Kf q Cp :=
    { hasExpansions := hR.isStep.1
      avoiding := hL
      one_le_coupling := hx1
      threshold_pos := hσ
      anchorRadius_le_one := hT.chain.2.2.2.2.1
      one_le_paramCoupling := ha1
      frameConst_nonneg := hKf
      frames := hfr x y hxf R.depth
      markBounds := hq
      coldNear := hC
      one_le_kernelRate := hCp1
      kernel := fun n _ V k c X hu W =>
        hKer (T.stepParameters y) x ha1 hx1 n (readAtLevel (stepBlockFrame (T.stepParameters y).side n) 0 W)
          V k c X hu
      integral_pos := fun n _ hn V' hV' A => (hbc n hn V' hV' A 0).1
      insert_le := fun n _ hn V' hV' A Y => by
        obtain ⟨h0, h1, -⟩ := hbc n hn V' hV' A Y; nlinarith only [h1, mul_le_mul_of_nonneg_right he h0.le]
      cutoff_mem := fun s hs => ⟨cutoffFactor_nonneg s, CoarseFactorLocality.cutoffFactor_le_one hρ0 hcutT hs⟩ }
  constructor
  · intro n _ hn A V k c X τ hcold
    simpa only [one_mul, mul_one] using LogMarkedIntegral.smooth_perturbation_of_at_zero V c X τ
      (fun W => Real.log (R.markedIntegral A W)) (hAy n V k c X τ) zero_le_one logConstant_nonneg
      hcB1 hDd1 hay hx1 hxc₄ (fun p b Y hY => by
        simpa only [one_mul] using!
          (LogMarkedIntegral.marked_integral_at_zero S hD n hn A (perturb c X τ V) hcold p b Y hY).1)
  intro n _ hn g B hB hgm hgd V k c X τ hcold
  exact LogMarkedIntegral.smooth_perturbation_of_at_zero V c X τ (fun V' => fullyMarkedExpectation R V' (g V'))
    (hAy n V k c X τ) hB quotientConstant_nonneg hcB1 hDd1 hay hx1 hxc₃ (fun p b Y hY =>
    (LogMarkedIntegral.marked_integral_at_zero S hD n hn Finset.univ (perturb c X τ V) hcold p b Y hY).2
    (fun W u => g (perturb b Y u (perturb c X τ V)) W) B hB (fun u => hgm _) (hgd p b Y hY _))
end ResponseInTheExpansion
end YangMills.Construction
