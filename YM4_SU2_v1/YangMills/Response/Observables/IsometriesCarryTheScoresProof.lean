import YangMills.Response.Correlations.ResponsesAreCarriedByAnIsometry
import YangMills.Polymers.Contours.IsometriesCarryTheKernelProof
import YangMills.Response.Observables.ColdImageIsLinearProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Quaternion
namespace YangMills.Construction
namespace TorusSymmetry
open TorusFields TorusLumps StepSettings StepCosts TorusContours BlockAverages LumpContours
-- Scores
open WeightedResponses
variable {R : StepSetup} {n : ℕ} [NeZero n]
def baseChoiceEquiv (R : StepSetup) (n : ℕ) [NeZero n] (g : TorusIsometry) :
    BaseChoice R.params.side n ≃ BaseChoice R.params.side n := TranslationKernel.transportedBases
    (F := stepBlockFrame R.params.side n) stepBlockFrame_period_zero TorusContours.stepBlockFrame_period_one g
def imageTorusBond (g : TorusIsometry) (c : TorusBond n) : TorusBond n :=
  (if g.axisSign (g.imageAxis c.2) = 1 then g.mapSite c.1
    else g.mapSite c.1 - TorusFields.unitStep n (g.imageAxis c.2), g.imageAxis c.2)
theorem cellMap_torusSiteInFrame (L : ℕ) [NeZero L] (g : TorusIsometry) (x : TorusSite n) :
    TranslationKernel.coarseMap g (torusSiteInFrame (stepBlockFrame L n) 1 x) = torusSiteInFrame (stepBlockFrame L n) 1 (g.mapSite x) := by
  show TranslationKernel.siteMap g g.offset (siteOfCoords 1 fun i => ((x i).cast : ℤ) : (stepBlockFrame L n).Site 1) =
    siteOfCoords 1 fun i => ((g.mapSite x i).cast : ℤ)
  rw [TranslationKernel.siteMap_siteOfCoords TorusContours.stepBlockFrame_period_one]
  refine TranslationKernel.siteOfCoords_congr TorusContours.stepBlockFrame_period_one fun i => ?_
  simp [TranslationKernel.linearPart, TorusIsometry.mapSite, ZMod.intCast_zmod_cast]
theorem imageBond_torusSiteInFrame (L : ℕ) [NeZero L] (g : TorusIsometry) (c : TorusBond n) :
    TranslationKernel.imageBond (F := stepBlockFrame L n) g (torusSiteInFrame (stepBlockFrame L n) 1 c.1, c.2) =
      (torusSiteInFrame (stepBlockFrame L n) 1 (imageTorusBond g c).1, (imageTorusBond g c).2) := by
  simp only [TranslationKernel.imageBond, imageTorusBond]
  refine Prod.ext ?_ rfl; rw [cellMap_torusSiteInFrame]
  by_cases h : g.axisSign (g.imageAxis c.2) = 1
  · simp only [if_pos h]; exact if_pos h
  · simp only [if_neg h]; refine (if_neg h).trans ?_
    have hp : ∀ i, (stepBlockFrame L n).period 1 i = n := TorusContours.stepBlockFrame_period_one
    exact ((FrameTorusAction.siteOfTorusSite_sub hp (g.mapSite c.1) (TorusFields.unitStep n (g.imageAxis c.2))).trans
        (congrArg (torusSiteInFrame (stepBlockFrame L n) 1 (g.mapSite c.1) - ·)
          (FrameTorusAction.siteOfTorusSite_unitStep hp _))).symm
end TorusSymmetry
namespace WeightedResponses
open TorusFields TorusLumps StepSettings StepCosts TorusContours TorusSymmetry BlockAverages LumpContours
theorem isometriesPreserveScores (hS : BondScoreProperties) : isometriesPreserveScoresStatement := by
  intro R hfit n _ hn g
  refine ⟨SmallTorusCopies.SharedEstimates.parentBlock_scaledLift (L := R.params.side) (n := n) hfit.L_odd g,
    baseChoiceEquiv R n g, @fun W W' V V' hW hV b => ?_⟩
  classical
  set X := fineLevelField R.params n W; set X' := fineLevelField R.params n W'
  set U := coarseLevelField R.params n V; set U' := coarseLevelField R.params n V'
  have hp₁ : ∀ i, (stepBlockFrame R.params.side n).period (stepBlockFrame R.params.side n).top i = n :=
    TorusContours.stepBlockFrame_period_one
  have hiff := TranslationKernel.transportedBases_mem R.params hfit g W W' hW
  have hcard := (Finset.card_equiv (baseChoiceEquiv R n g) fun b => (hiff b).symm).symm
  have hprod := TranslationKernel.bondKernelProduct_transported R.params hfit R.coupling n hn g W W' V V' hW hV
  by_cases hb : b ∈ baseChoices R.params X
  · have e1 : baseLaw (R := R) W' (baseChoiceEquiv R n g b) = 1 / ((baseChoices R.params X').card : ℝ) :=
      if_pos ((hiff b).mpr hb)
    have e2 : baseLaw (R := R) W b = 1 / ((baseChoices R.params X).card : ℝ) := if_pos hb
    have e := e1.trans ((congrArg (fun k : ℕ => 1 / (k : ℝ)) hcard).trans e2.symm)
    refine ⟨congrArg₂ (· * ·) e (hprod b hb), fun _ Y => ?_⟩
    have himg (c : TorusBond n) : bondScore R.params R.coupling W' V' (TranslationKernel.imageBases hp₁ g b)
      (imageTorusBond g c) = bondScore R.params R.coupling W V b c := by
      have hfr := imageBond_torusSiteInFrame (n := n) R.params.side g c
      let data := fun (q : ℍ[ℝ]) (v : UnitQuaternion) => (‖q‖, (q * ((v⁻¹ : UnitQuaternion) : ℍ[ℝ])).re)
      have hdata := TranslationKernel.bondObservable_transported R.params hfit n hn g W W' V V' hW hV
        b hb (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c.1, c.2) data
        (fun q v => Prod.ext (norm_star q) (re_star_mul_inv_inv q v))
      change data (contourMean _ _ _ X' (TranslationKernel.imageBond g _)) (U' (TranslationKernel.imageBond g _).1 (TranslationKernel.imageBond g _).2) = _ at hdata
      rw [hfr] at hdata
      have hread (Z : TorusField n) (x : TorusSite n) (k : Fin 4) :
          coarseLevelField R.params n Z (torusSiteInFrame (stepBlockFrame R.params.side n) 1 x) k = Z x k := by
        change Z (toTorusSite n (torusSiteInFrame (stepBlockFrame R.params.side n) 1 x)) k = Z x k
        rw [TopLevelSites.toTorusSite_torusSiteInFrame (F := stepBlockFrame R.params.side n) (j := 1) hp₁ x]
      change data (bondMean R.params X' (TranslationKernel.imageBases hp₁ g b) (imageTorusBond g c))
        (coarseLevelField _ _ V' _ _) = data (bondMean R.params X b c) (coarseLevelField _ _ V _ _) at hdata
      rw [hread, hread] at hdata
      refine ((hS R.params hfit R.coupling n (TranslationKernel.imageBases hp₁ g b)
        (imageTorusBond g c)).2.1 W' V').trans (Eq.trans ?_ ((hS R.params hfit R.coupling n b c).2.1 W V).symm)
      let score (p : ℝ × ℝ) := p.1 * (deriv partitionFn (R.params.coupling * R.coupling * p.1) /
        partitionFn (R.params.coupling * R.coupling * p.1)) - p.2
      simpa only [score, data, X, X', fineLevelField, meanNorm, stepHotLumps, bondMean] using! congrArg score hdata
    refine (Fintype.sum_equiv g.axisPerm.symm _ _ fun k => ?_).symm
    show bondScore R.params R.coupling W V b (Y, k) + bondScore R.params R.coupling W V b
      (Y - TorusFields.unitStep n k, k) = bondScore R.params R.coupling W' V'
      (TranslationKernel.imageBases hp₁ g b) (g.mapSite Y, g.imageAxis k) + bondScore R.params R.coupling W' V'
      (TranslationKernel.imageBases hp₁ g b) (g.mapSite Y - TorusFields.unitStep n (g.imageAxis k), g.imageAxis k)
    rw [← himg (Y, k), ← himg (Y - TorusFields.unitStep n k, k)]
    have step := g.mapSite_add_scaled_unitStep Y k (-1 : ZMod n)
    rcases g.axisSign_unit (g.axisPerm.symm k) with hs | hs
    · have hstep : g.mapSite (Y - TorusFields.unitStep n k) = g.mapSite Y - TorusFields.unitStep n (g.imageAxis k) := by
        simpa [TorusIsometry.imageAxis, hs, sub_eq_add_neg] using step
      simp [imageTorusBond, TorusIsometry.imageAxis, hs, hstep]
    · have hstep : g.mapSite (Y - TorusFields.unitStep n k) = g.mapSite Y + TorusFields.unitStep n (g.imageAxis k) := by
        simpa [TorusIsometry.imageAxis, hs, sub_eq_add_neg] using step
      have hne : g.axisSign (g.imageAxis k) ≠ 1 := by change g.axisSign (g.axisPerm.symm k) ≠ 1; omega
      simp only [imageTorusBond, hne, if_false, hstep, add_sub_cancel_right]; exact add_comm _ _
  · have e1 : baseLaw (R := R) W' (baseChoiceEquiv R n g b) = 0 := if_neg fun h => hb ((hiff b).mp h)
    have e2 : baseLaw (R := R) W b = 0 := if_neg hb
    exact ⟨by rw [e1, e2, zero_mul, zero_mul], fun h => (h e2).elim⟩
end WeightedResponses
end YangMills.Construction
end

open scoped Quaternion
open MeasureTheory
namespace YangMills.Construction.WeightedResponses.BondScore
open TorusLumps TorusFields StepCosts BlockAverages ResponseInTheExpansion.ScoreProducts
theorem hasDerivAt_integral_exp_mul (φ : UnitQuaternion → ℝ) (hφ : Continuous φ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ g, Real.exp (t * φ g) ∂haarUnit) (∫ g, φ g * Real.exp (y * φ g) ∂haarUnit) y := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hB' (g) : |φ g| ≤ B := by simpa using hB g (Set.mem_univ g)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 1)
  simpa only [zero_add, one_mul] using
    (DensityMeans.Segment.hasDerivAt_integral_mul_exp_affine (μ := haarUnit) (f := fun _ => 0)
      (integrable_const (1 : ℝ)) aestronglyMeasurable_const hφ.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => by simpa only [abs_zero] using hB0)
      (Filter.Eventually.of_forall hB') y)
theorem hasDerivAt_partitionFn (s : ℝ) : HasDerivAt partitionFn (deriv partitionFn s) s := by
  have h := hasDerivAt_integral_exp_mul (fun g : UnitQuaternion => ((g : UnitQuaternion) : ℍ[ℝ]).re)
    KernelMass.continuous_re_coe_unitQuaternion s
  exact (HasDerivAt.differentiableAt (f := partitionFn) h).hasDerivAt
theorem deriv_logPartitionGap (s : ℝ) : deriv logPartitionGap s = 1 - deriv partitionFn s / partitionFn s := by
  suffices h : HasDerivAt logPartitionGap (1 - deriv partitionFn s / partitionFn s) s from h.deriv
  · exact (hasDerivAt_id s).sub ((hasDerivAt_partitionFn s).log (KernelMass.zero_lt_partitionFn s).ne')
variable {n : ℕ} [NeZero n]
theorem meanNorm_eq_norm_bondMean (ℓ : StepParameters) (W : TorusField (n * ℓ.side)) (b : BaseChoice ℓ.side n)
    (c : TorusBond n) : meanNorm ℓ W b c = ‖bondMean ℓ (readAtLevel (stepBlockFrame ℓ.side n) 0 W) b c‖ := rfl
theorem integral_re_mul_exp (q : ℍ[ℝ]) (y : ℝ) : ∫ g : UnitQuaternion, (q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re *
    Real.exp (y * (q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re) ∂haarUnit = ‖q‖ * deriv partitionFn (y * ‖q‖) := by
  have h1 := hasDerivAt_integral_exp_mul _ (continuous_re_mul_inv q) y
  rw [funext (integral_exp_re_mul_inv q)] at h1
  have h2 : HasDerivAt (fun t : ℝ => partitionFn (t * ‖q‖)) (deriv partitionFn (y * ‖q‖) * ‖q‖) y :=
    HasDerivAt.comp (h₂ := partitionFn) y (hasDerivAt_partitionFn (y * ‖q‖)) (hasDerivAt_mul_const ‖q‖)
  rw [h1.unique h2, mul_comm]
theorem fitConditionalMean_eq (ℓ : StepParameters) (x : ℝ)
    (W : TorusField (n * ℓ.side)) (b : BaseChoice ℓ.side n) (c : TorusBond n) : fitConditionalMean ℓ x W b c =
      meanNorm ℓ W b c * deriv logPartitionGap (ℓ.coupling * x * meanNorm ℓ W b c) := by
  rw [fitConditionalMean_eq_integral, meanNorm_eq_norm_bondMean, deriv_logPartitionGap]
  let w := readAtLevel (stepBlockFrame ℓ.side n) 0 W; have hk := continuous_kernelOfElement ℓ x w b c
  simp only [fitOfElement, sub_mul]
  erw [integral_sub ((integrable_of_continuous_unitQuaternion hk).const_mul _)
      (integrable_of_continuous_unitQuaternion ((continuous_re_mul_inv (bondMean ℓ w b c)).mul hk)),
    integral_const_mul, integral_kernelOfElement_eq_one]
  let q := bondMean ℓ w b c
  change ‖q‖ * 1 - (∫ g : UnitQuaternion, (q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re *
    kernelOfElement ℓ x w b c g ∂haarUnit) = _
  simp only [kernelOfElement, ← mul_div_assoc]
  erw [integral_div, integral_re_mul_exp]; ring!
attribute [local instance] quaternionBorel quaternionBorelSpace
theorem bondScoreProperties_holds (hB : BondKernelBorel) : BondScoreProperties := by
  refine @fun ℓ _ x n _ b c => ⟨fun W => fitConditionalMean_eq ℓ x W b c, fun W V => ?_, fun W V => ?_, ?_⟩
  · rw [bondScore, bondFit_eq_fitOfElement, fitConditionalMean_eq ℓ, deriv_logPartitionGap, meanNorm_eq_norm_bondMean]
    simp only [fitOfElement]; ring
  · set w := readAtLevel (stepBlockFrame ℓ.side n) 0 W with hw
    have hk0 (g) : 0 ≤ kernelOfElement ℓ x w b c g :=
      div_nonneg (Real.exp_pos _).le (KernelMass.zero_lt_partitionFn _).le
    have hf (g) : 0 ≤ fitOfElement ℓ w b c g ∧ fitOfElement ℓ w b c g ≤ 2 := by
      have h1 := abs_le.mp (abs_re_mul_inv_le (bondMean ℓ w b c) g)
      have h2 := norm_bondMean_le ℓ w b c; simp only [fitOfElement]
      constructor <;> linarith [h1.1, h1.2]
    have hkc := continuous_kernelOfElement ℓ x w b c
    have hm := fitConditionalMean_eq_integral ℓ x W b c
    have hm0 : 0 ≤ fitConditionalMean ℓ x W b c := hm.symm ▸ integral_nonneg fun g => mul_nonneg (hf g).1 (hk0 g)
    have hm2 : fitConditionalMean ℓ x W b c ≤ 2 := by
      rw [hm]
      refine (integral_mono (integrable_of_continuous_unitQuaternion ((continuous_fitOfElement ℓ w b c).mul hkc))
        ((integrable_of_continuous_unitQuaternion hkc).const_mul 2)
        (fun g => mul_le_mul_of_nonneg_right (hf g).2 (hk0 g))).trans_eq ?_
      rw [integral_const_mul, integral_kernelOfElement_eq_one, mul_one]
    rw [bondScore, bondFit_eq_fitOfElement, abs_le]
    constructor <;> linarith [(hf (V c.1 c.2)).1, (hf (V c.1 c.2)).2]
  · have hq := hB.mean ℓ n b (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2)
    have hnorm : Measurable fun p : TorusField (n * ℓ.side) × TorusField n =>
        ‖bondMean ℓ (readAtLevel (stepBlockFrame ℓ.side n) 0 p.1) b c‖ := (hq.comp measurable_fst).norm
    have hf := ClusterExpansionOfAStep.BlockActivityMeasurability.measurable_bondFit hB.mean ℓ b c
    simp only [bondScore, fitConditionalMean_eq, meanNorm_eq_norm_bondMean]
    exact hf.sub (hnorm.mul ((measurable_deriv logPartitionGap).comp (measurable_const.mul hnorm)))
end YangMills.Construction.WeightedResponses.BondScore
