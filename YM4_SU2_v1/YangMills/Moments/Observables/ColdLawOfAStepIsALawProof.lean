import YangMills.Response.Contours.ColdExpansionOfFourDensitiesProofForm
import YangMills.Moments.Correlations.MomentsOfTheColdGroundProof
open MeasureTheory Filter
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages LumpContours ColdStepAtMirrorFrames Interpolation TorusFields TorusLumps StepSettings StepCosts
  RenormalizationStepParameters WeightedResponses
open ColdImage.EvaluationMaps Dilation

section
variable {R : StepSetup} {n : ℕ} [NeZero n] {lam : ℝ} {V : TorusField n}
private theorem fieldAboveFrames_freeToStep (c : ColdCoordinateLaw.ColdCoordinateData R n lam V)
    (η : FreeCoords (coldChartSetting R V).free) :
    coldFieldAboveFrames R V (toStepVariable c.odd_side V η) = (coldChartSetting R V).field η := by
  rw [coldFieldAboveFrames, interpolatedField_one, ← readAtLevel_field c.odd_side V η]
  exact restrictToTorus_readAtLevel (TopLevelSites.period_depth_of_extent (F := stepTorusFrame R n) (n := n) fun _ => rfl) _

end

open StepGas ColdCaseGround in
theorem coldStepAboveFrames_holds (himage : coldStepIntegralEqGasMean) (hData : MomentLaw.coldCoordinateDataStatement) :
    coldStepAboveFramesStatement := by
  classical
  obtain ⟨rt₀, hr, g⟩ := himage
  refine ⟨rt₀, hr, fun T hT hrt K => ?_⟩; obtain ⟨y₀, g⟩ := g T hT hrt K
  by_cases hC : T.ColdStepHolds
  swap
  · exact ⟨0, fun y _ R A _ _ h => absurd h hC⟩
  obtain ⟨y₁, hm⟩ := hData T hT hC
  refine ⟨max y₀ (max y₁ T.floorMin), fun y hy R A hK hA _ n _ hn Y V hV h => ?_⟩
  obtain ⟨h0, h1, hfloor⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp; have hOn := hA.onFamily
  obtain ⟨hi, he⟩ := g y h0 R A hK hA n (coldCaseGround R V)
    (ColdStepLinear.coldCaseGround_admissible (hOn.params_admissible hT hfloor) hn hV) Y h
  refine ⟨hi, ?_⟩
  have eq : A.coldStep n Y V h = _ := he; rw [eq]
  have hV' : IsCold (9 / 8 * T.threshold) V :=
    TopFamilyEvaluations.isCold_mono (by rw [hOn.threshold_eq]; linarith [hT.σ_pos]) hV
  have c := hm y h1 R hOn n (hOn.n₀_eq ▸ hn) V hV'
  have mean (G : TorusField (n * R.params.side) → ℝ) : weightedMean (chartDensity (coldChartSetting R V))
    (fun η => G ((coldChartSetting R V).field η)) = coldStepMean R V fun k => G (coldFieldAboveFrames R V k) := by
    simpa only [ColdCoordinateLaw.freeToStep, fieldAboveFrames_freeToStep c] using
      ColdCoordinateLaw.weightedMean_freeToStep c (fun k => G (coldFieldAboveFrames R V k))
  have hsame : ∀ η, ({ coldChartSetting R V with fine := (coldChartSetting R V).field 0 } :
      ChartSetting R n).field η = (coldChartSetting R V).field η := fun η =>
    ColdCaseGround.field_fine_field_zero (coldChartSetting R V) c.odd_side c.two_le (Finset.Subset.refl _) η
  have hden : chartDensity ({ coldChartSetting R V with fine := (coldChartSetting R V).field 0 } :
      ChartSetting R n) = chartDensity (coldChartSetting R V) := funext fun η => by
    unfold chartDensity ChartSetting.potential; rw [hsame]; rfl
  have e1 : ∀ y, chartResponse A (coldCaseGround R V).groundSetting y h =
      coldExpectationAbove R V (fun W => centeredResponse A.cold (n * R.params.side) y W h) := fun y' => by
    have hmn := mean (fun W => centeredResponse A.cold (n * R.params.side) y' W h)
    unfold chartResponse; rw [groundSetting_coldCaseGround, hden]
    refine Eq.trans ?_ hmn; simp only [hsame]
    refine WeightedMean.congr_support fun η hη => ?_
    have hb := ClusterExpansionOfAStep.GainMean.coordNorm_lt_of_cutoffProduct_ne_zero
      (coldChartSetting R V) (η := η) (left_ne_zero_of_mul hη)
    have hc' := c.cold η fun b => by simpa only [coordNorm_eq] using hb b
    exact congrArg (fun z => z - A.cold (n * R.params.side) y' (trivialField (n * R.params.side)) h)
      (hA.admissible.bounds.empty _ (IsBlockTorusSide.of_coarse_floor hn)
        y' _ (coldChartSetting R V).labelling (isLiveState_empty_of_cold hT hOn hn hc' _) h)
  have e2 (c) : chartBondScore (coldCaseGround R V).groundSetting c =
      coldExpectationAbove R V (fun W => bondScore R.params R.coupling W V (coldChartSetting R V).bases c) := by
    have hmn := mean (fun W => bondScore R.params R.coupling W V (coldChartSetting R V).bases c)
    unfold chartBondScore; rw [groundSetting_coldCaseGround, hden]
    refine Eq.trans ?_ hmn; simp only [hsame]; rfl
  unfold gasBlockMean gasTermAtBlock gasResponseShift gasBondScoreShift coldTermAbove
  simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring


theorem coldHalfLawIsLaw (hData : MomentLaw.coldCoordinateDataStatement) :
    coldHalfLawIsLawStatement := fun T hT hC => by
  obtain ⟨y₀, hy⟩ := hData T hT hC; refine ⟨y₀, fun y hy₀ R hR n _ hn V hV => ?_⟩
  have c := hy y hy₀ R hR n hn V hV; have hoddR := c.odd_side
  obtain ⟨M, hreg⟩ := c.regular
  have hcont : Continuous (coldFieldAboveFrames R V) := continuous_pi fun z => continuous_pi fun i => by
    exact (continuous_apply_apply (siteOfCoords (stepTorusFrame R n).depth fun l => ((z l).cast : ℤ)) i).comp
      (continuous_interpolatedField 1 R.params.coupling R.anchorRadius R.frameReach (topField (R := R) V))
  have hpts (k : StepVariable (finiteCells (torusFrame R.params.side R.depth n))) (hk : ∀ b, ‖k b‖ < R.ballRadius) :
      ∃ η : FreeCoords (coldChartSetting R V).free, (∀ b, coordNorm (η b) < R.ballRadius) ∧
        (coldChartSetting R V).field η = coldFieldAboveFrames R V k := by
    refine ⟨fun b => k (freeBondsEquivChord hoddR V b), fun b => ?_, ?_⟩
    · exact lt_of_eq_of_lt (Interpolation.ExponentBoundSteps.norm_toImaginary _) (hk _)
    · have e1 : toStepVariable hoddR V (fun b => k (freeBondsEquivChord hoddR V b)) = k := funext fun b => by
        simp [toStepVariable]
      simpa only [e1] using! (fieldAboveFrames_freeToStep c (fun b => k (freeBondsEquivChord hoddR V b))).symm
  have hfield (k : StepVariable (finiteCells (torusFrame R.params.side R.depth n))) (hk : ∀ b, ‖k b‖ < R.ballRadius) :
      IsCold R.params.threshold (coldFieldAboveFrames R V k) := by
    obtain ⟨η, hη, e⟩ := hpts k hk; rw [← e]
    exact c.cold η fun b => by simpa only [coordNorm_eq] using hη b
  refine ⟨?_, ⟨c.radius_pos, hcont, hpts, hfield, fun k hk => ?_, hoddR, c.two_le⟩⟩
  · -- The two cell sums have bounded measurable extensions. Off the balls
    -- the cutoff vanishes, so these extensions give the same density.
    let F := stepTorusFrame R n
    let a (Z : F.Cell) (k : StepVariable (finiteCells F)) :=
      cellCentredExpansion false R.params.coupling R.anchorRadius R.frameReach
        (localFamilyOfDensity R.density) Z k (topField (R := R) V)
    let b (Z : F.Cell) := cellExponent false R.params.coupling R.anchorRadius R.coupling R.frameReach Z (topField (R := R) V)
    let A (k) := ∑ Z ∈ finiteCells F, a Z k
    let B (k) := ∑ Z ∈ finiteCells F, b Z k
    obtain ⟨hA, KA, bA⟩ := IsBoundedContinuousOn.sum (ι := FrameChordBond F) (ρ := R.ballRadius) (finiteCells F) a fun Z _ =>
      ⟨hreg.continuousOn_cellCentredExpansion Z, M, hreg.abs_cellCentredExpansion_le Z⟩
    obtain ⟨hB, KB, bB⟩ := IsBoundedContinuousOn.sum (ι := FrameChordBond F) (ρ := R.ballRadius) (finiteCells F) b fun Z _ =>
      ⟨hreg.continuousOn_cellExponent Z, M, hreg.abs_cellExponent_le Z⟩
    have e : ballDensity (coldHalfLawOf R).radialWeight ((coldHalfLawOf R).exponent (coldTopField R V)) =
        fun k => cutoffWeight R.ballRadius R.barrierFn k * Real.exp (A k - B k) := by
      funext k
      change cutoffWeight R.ballRadius R.barrierFn k * Real.exp
        (-familyLawExponent 1 R.params.coupling R.anchorRadius R.coupling R.frameReach
          (localFamilyOfDensity R.density) (topField (R := R) V) k) = _
      by_cases hk : k ∈ stepBalls R n
      · have endpt : familyLawExponent 1 R.params.coupling R.anchorRadius R.coupling R.frameReach
            (localFamilyOfDensity R.density) (topField (R := R) V) k = exponentAt R n 1 V k :=
          familyLawExponent_one _ _ _ _ _ _ _
        rw [endpt, exponentAt_eq 1 k, one_mul, ← sum_cellCentredExpansion c k, neg_sub,
          exponentAt, hreg.stepExponent_eq_sum k hk]
      · rw [hreg.cutoffWeight_eq_zero_of_not_mem k hk, zero_mul, zero_mul]
    have hi : Integrable (fun k => cutoffWeight (F := F) R.ballRadius R.barrierFn k * Real.exp (A k - B k)) := by
      have hm := (ColdStepAtMirrorFrames.isOpen_openPolyball (ι := FrameChordBond F) R.ballRadius).measurableSet
      simp_rw [mul_comm (cutoffWeight (F := F) R.ballRadius R.barrierFn _)]
      refine integrable_bounded_mul_supported hm hreg.integrable_cutoffWeight hreg.cutoffWeight_eq_zero_of_not_mem
        ((hA.sub hB).rexp.aestronglyMeasurable hm) (D := Real.exp (KA + KB)) fun k hk => ?_
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (bA k hk) (bB k hk)))
    refine ⟨by rw [e]; exact hi, ?_, fun k hk => ?_⟩
    · rw [e, integral_pos_iff_support_of_nonneg
        (fun k => mul_nonneg (hreg.cutoffWeight_nonneg k) (Real.exp_pos _).le) hi,
        Function.support_mul_of_ne_zero_right _ (fun k => (Real.exp_pos (A k - B k)).ne')]
      exact (integral_pos_iff_support_of_nonneg hreg.cutoffWeight_nonneg
        hreg.integrable_cutoffWeight).mp hreg.integral_cutoffWeight_pos
    · rw [e]; exact mul_eq_zero_of_left (hreg.cutoffWeight_eq_zero_of_not_mem k hk) _
  · obtain ⟨η, hη, e⟩ := hpts k hk; rw [← e]
    exact c.share η fun b => by simpa only [coordNorm_eq] using hη b
end YangMills.Construction.ResponseInTheExpansion
