import YangMills.Expansion.Observables.StoredScoresOfAGround
import YangMills.Polymers.Chains.SmoothWeightsThroughTheCurlProof
import YangMills.Polymers.Contours.GaugeOfACaseProof
namespace YangMills.Construction.FreeEnergies
open MeasureTheory Filter in
open BlockAverages ColdStepAtMirrorFrames WeightedResponses ResponseInTheExpansion StepSettings StepGas TorusLumps
  TorusFields RenormalizationStepParameters StepCosts LumpContours in
theorem supportResponseMean_holds (hMean : MultiScaleMoments.centeredStepScoreBound)
    (hS : siteScoreBounds) (hIR : coldStepIntegralEqGasMean) : supportResponseMeanStatement := by
  classical
  obtain ⟨rt₀, hrt₀, H⟩ := atEveryControlledStep_and hMean (atEveryControlledStep_and hS hIR)
  refine ⟨rt₀, hrt₀, fun T hT hr K => ?_⟩
  obtain ⟨y₀, Y₀⟩ := H T hT hr K; refine ⟨max y₀ T.floorMin, fun y hy R A hKA hA n _ f => ?_⟩
  obtain ⟨meanBound, scores, ir⟩ := Y₀ y ((le_max_left _ _).trans hy) R A hKA hA
  have hy' : T.floorMin ≤ y := (le_max_right _ _).trans hy; have hfit := hA.onFamily.params_admissible hT hy'
  have hrow := hA.onFamily.isStep.1; have hresp := hA.admissible.bounds
  have resp : ∀ G : GasGround R n, G.IsCanonicalGround →
      CaseIntegrable R G.cut G.coarse G.state (supportResponseSum A G.coarse f) ∧
      caseMean R G.cut G.coarse G.state (supportResponseSum A G.coarse f) =
        ∑ Y ∈ weightSupportSites R.params.side (R.depth + 1) n f,
            caseMean R G.cut G.coarse G.state (caseResponse A G.coarse Y f) -
          ∑ y ∈ weightSupportSites R.params.side R.depth (n * R.params.side) f,
            A.cold (n * R.params.side) y (trivialField (n * R.params.side)) f := fun G hG => by
    have hn := GasGround.canonical_side_le hG
    have hbs : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
    have h1 := (scores n G hG).integrable_one
    let S := weightSupportSites R.params.side (R.depth + 1) n f
    let c := ∑ y ∈ weightSupportSites R.params.side R.depth (n * R.params.side) f,
      A.cold (n * R.params.side) y (trivialField (n * R.params.side)) f
    have hF (Y) (_ : Y ∈ S) := (ir n G hG Y f).1
    obtain ⟨hs, hsum⟩ := MultiScaleMoments.cases_sum S hF
    have hc := caseIntegrable_const_mul (-c) h1
    obtain ⟨hint, hmean⟩ := caseMean_congr_live hrow hn (G := supportResponseSum A G.coarse f)
      (caseIntegrable_add hs hc) fun W Yt ωt bad b hl => by
        rw [mul_one, ← sub_eq_add_neg]
        exact (MultiScaleMoments.supportResponseSum_eq_of_bounds hresp hbs G.coarse f _ _ _ bad b hl).symm
    refine ⟨hint, hmean.trans ?_⟩
    rw [caseMean_add_fn hs hc, caseMean_const_mul_fn _ h1, (scores n G hG).mean_one, hsum, mul_one, ← sub_eq_add_neg]
  refine ⟨fun G hG => ?_, fun hn hs0 W V b => meanBound n hn f hs0 W V b⟩
  · have h1 := (scores n G hG).integrable_one
    have hG0 := coldCaseGround_trivialField_isAdmissible R n (GasGround.canonical_side_le hG) hfit
    obtain ⟨hsr, hsrMean⟩ := resp G hG
    have hmean0 := (resp _ hG0).2; simp only [coldCaseGround] at hmean0
    let m := caseMean R ∅ (trivialField n) (emptyCoarseState R) (supportResponseSum A (trivialField n) f)
    have hc := caseIntegrable_const_mul (-m) h1
    have e : centeredSupportResponse A G.coarse f = fun W Yt ωt bad b =>
        supportResponseSum A G.coarse f W Yt ωt bad b + (-m) * 1 := by
      unfold centeredSupportResponse; simp only [m, mul_one, sub_eq_add_neg]
    rw [e]; refine ⟨caseIntegrable_add hsr hc, ?_⟩
    rw [caseMean_add_fn hsr hc, caseMean_const_mul_fn _ h1, (scores n G hG).mean_one, hsrMean,
      show m = _ from hmean0, Finset.sum_sub_distrib]
    ring
open MeasureTheory
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.TorusContours
open YangMills.Construction.StepSettings YangMills.Construction.StepCosts YangMills.Construction.StepGas
open YangMills.Construction.RenormalizationStepParameters YangMills.Construction.WeightedResponses YangMills.Construction.ResponseInTheExpansion
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.ColdStepAtMirrorFrames
open scoped Classical
namespace SupportResponseBound
variable {R : StepSetup} {n : ℕ} [NeZero n]
-- Gauges
open ClusterExpansionOfAStep.GaugeInvariance (contourMean_gauge bondKernel_gaugeTransform)
private theorem bondScore_gauge {u : TorusSite (n * R.params.side) → UnitQuaternion} (x : ℝ) (W : TorusField (n * R.params.side)) (V : TorusField n)
    {b : BaseChoice R.params.side n} (hb : ∀ e, u (toTorusSite (n * R.params.side) (b e)) = 1) (c : TorusBond n) :
    bondScore R.params x (TorusFields.gaugeTransform u W) V b c = bondScore R.params x W V b c := by
  have kernel (V : TorusField n) := bondKernel_gaugeTransform (R := R) x W
    (readAtLevel (stepBlockFrame R.params.side n) 1 V) hb (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c.1, c.2)
  simp only [bondScore, fitConditionalMean, bondFit, contourFit, bondKernelAt, contourMean_gauge W hb, kernel]
alias SharedEstimates.bondScore_gauge := bondScore_gauge
theorem isLiveState_gauge (hfit : R.params.Admissible) (hrow : R.HasExpansions) (hb : IsBlockTorusSide R.params (n * R.params.side))
    (u : TorusSite (n * R.params.side) → UnitQuaternion) {W : TorusField (n * R.params.side)} {Yt : Finset (TorusSite (n * R.params.side))} {ωt : Yt → R.labels.Ω}
    (h : IsLiveState R.params R.coupling R.labelWeight W Yt ωt) : IsLiveState R.params R.coupling R.labelWeight (TorusFields.gaugeTransform u W) Yt (R.labels.act Yt u ωt) := by
  refine ⟨(ClusterExpansionOfAStep.GaugeInvariance.isHullState_gaugeTransform_iff hfit u W _ Yt).mpr h.1, ?_⟩
  rw [hrow.2.gauge _ hb W Yt ωt u h.1]; exact h.2
-- Borel
private theorem measurable_liveCase (hS : BondScoreProperties) (hfit : R.params.Admissible) (hrow : R.HasExpansions) (A : ResponseSetup R)
    (hres : A.HasControl) (hb : IsBlockTorusSide R.params (n * R.params.side)) (V : TorusField n) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
    (Yt : Finset (TorusSite (n * R.params.side))) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) :
    Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => liveCaseFunction (centeredSupportResponse A V f) p.1 Yt p.2 bad b := by
  let E := TorusField (n * R.params.side) × (Yt → R.labels.Ω)
  let live : Set E := {p | IsLiveState R.params R.coupling R.labelWeight p.1 Yt p.2}
  let G (p : E) := supportResponseTotal A f p.1 Yt p.2
  let Q (p : E) := centeredStepScore A V f p.1 b
  have hL : MeasurableSet live := WeightedResponses.measurableSet_isLiveState Yt (hrow.2.borel _ hb Yt).1
  have hG : Measurable (live.indicator G) := by
    change Measurable fun p : E =>
      if IsLiveState R.params R.coupling R.labelWeight p.1 Yt p.2 then supportResponseTotal A f p.1 Yt p.2 else 0
    simpa only [supportResponseTotal, Finset.sum_ite_irrel, Finset.sum_const_zero] using
      Finset.measurable_fun_sum (weightSupportSites R.params.side R.depth (n * R.params.side) f)
        (fun y _ => centeredHullResponse_borel (ℓ := R.params) (Λ := R.labels) (Dq := R.labelWeight)
          (x := R.coupling) (t := R.depth) (P := A.cold) (Q := A.hull) y Yt f hL (hres.bounds.hull_borel _ hb y Yt f))
  have hQ : Measurable Q := by
    unfold Q centeredStepScore
    exact (Measurable.const_mul (Finset.measurable_fun_sum _ fun y _ =>
      ((hS.measurable_incidentBondScores hfit R.coupling b y).comp
        (measurable_fst.prodMk (measurable_const (a := V)))).const_mul _) _).sub_const _
  change Measurable (live.indicator fun p => centeredSupportResponse A V f p.1 Yt p.2 bad b)
  simp only [centeredSupportResponse_eq_total_add_stepScore]
  change Measurable (live.indicator (G + Q)); simpa only [Set.indicator_add'] using! hG.add (hQ.indicator hL)
-- Sizes
theorem abs_caseMean_le_of_live_bound (hrow : R.HasExpansions) (hcut : IsCutoff R.ballRadius R.barrierFn)
    (hb : IsBlockTorusSide R.params (n * R.params.side))
    (C : Finset (TorusSite n)) (V : TorusField n) (q : CoarseState R n) {F B : CaseFunction R n} {c : ℝ}
    (hB : CaseIntegrable R C V q B)
    (hle : ∀ W Yt ωt bad b, IsLiveState R.params R.coupling R.labelWeight W Yt ωt → |F W Yt ωt bad b| ≤ c * B W Yt ωt bad b) :
    |caseMean R C V q F| ≤ c * caseMean R C V q B := by
  have hterm (bad) (Yt) (b) (W) (ν) : ‖caseTerm R C V q F bad Yt b W ν‖ ≤ c * caseTerm R C V q B bad Yt b W ν := by
    unfold caseTerm; split_ifs with hcs
    · by_cases hw : stepWeight R C V (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = 0
      · simp [hw]
      · have h1 := hle _ _ _ bad b (ColdStepLinear.isLiveState_of_stepWeight_ne_zero hrow hb hcs.1 hw)
        have h2 := R.stepWeight_nonneg_of_labelWeight_nonneg hcut C V bad b
          (hrow.2.nonneg _ hb _ _ (q.fillLabels Yt ν) hcs.1)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 h2
    · simp
  have hZ : 0 ≤ coarseStateWeight R C V q := ENNReal.toReal_nonneg
  unfold caseMean; rw [abs_div, abs_of_nonneg hZ, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hZ; simp only [caseIntegral, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun bad hbad => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Yt _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hi := hB bad hbad Yt b; rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.integral_prod_left.const_mul c) ?_
  filter_upwards [hi.prod_right_ae] with W hW
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hW.const_mul c) (Filter.Eventually.of_forall (hterm bad Yt b W))
end SupportResponseBound
open SupportResponseBound in
theorem centeredStepScore_of_scores (hM : meanSiteScoresStepBound) (hS : BondScoreProperties)
    (hW : WeightsCloseToBlockMeans) : MultiScaleMoments.centeredStepScoreBound := by
  obtain ⟨rt₀, hrt₀, hM⟩ := hM; refine ⟨rt₀, hrt₀, fun T hT hrt K => ?_⟩
  obtain ⟨y₁, hM⟩ := hM T hT hrt K; have hch := StepFloors.gasRate_pos hT
  refine ⟨max (max y₁ T.floorMin) (16 / (7 * T.gasRate)), fun y hy R A hK hAt n _ hn f hs0 W V b => ?_⟩
  rcases (lowerSites f).eq_empty_or_nonempty with he | hlo
  · have hp : upperSites f = ∅ := by simp [← parentBlocks_lowerSites, he, parentBlocks]
    unfold lowerSites at he
    unfold upperSites at hp; unfold centeredStepScore stepMeanShift supportResponseSum
    simp only [lowerSites, he, hp, Finset.sum_empty, mul_zero,
      add_zero, caseMean_zero_fn, sub_zero, abs_zero, Finset.card_empty, Nat.cast_zero, le_refl]
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := (max_le_iff.mp hy).imp max_le_iff.mp id
  have hR := hAt.onFamily; have hfit := hR.params_admissible hT hy2
  have hrow : R.HasExpansions := hR.isStep.1; have hres := hAt.admissible
  have hσ : 0 < R.params.threshold := hfit.σ_pos
  have hcut : IsCutoff R.ballRadius R.barrierFn := hR.cutoff_at_ball hT
  have hb : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have hC := hres.params_admissible.C₀_ge
  have ha := hfit.a_ge; have hs := hres.price.nonneg
  obtain ⟨hMi, hMm⟩ := hM y hy1 R A hK hAt n (coldCaseGround R (trivialField n))
    (Or.inl ⟨hn, TorusFields.isCold_trivialField_of_pos (by positivity) n, rfl, rfl, rfl⟩)
    (Fin 1) Finset.univ (fun _ => lowerSites f) (fun _ _ => hlo) (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij)
  let c := A.responseParams.C₀ + 16 * R.params.coupling
  have hc1 : 1 ≤ c := by unfold c; linarith
  -- Only a uniform factor is needed, since the centered score has twice the site budget.
  have hu : Real.exp (-(7 * T.gasRate * R.coupling)) ≤ 1 / 16 := by
    have h := (div_le_iff₀ (by positivity : 0 < 7 * T.gasRate)).mp (hy3.trans hR.le_coupling)
    exact ResponseInTheExpansion.exp_neg_le_one_div (by norm_num) (by linarith)
  have hexp : Real.exp (Real.exp (-(7 * T.gasRate * R.coupling))) ≤ 9 / 8 :=
    (BlockAverages.SmoothWeightCurl.exp_le_one_add_two_mul _ (Real.exp_pos _).le
      (hu.trans (by norm_num))).trans (by linarith)
  have hz (z) : siteScore (coarseLabelScore A.responseParams.s₁ A.score) (coldCaseGround R (trivialField n)).state.1
    (coldCaseGround R (trivialField n)).state.2 z = 0 := dif_neg (Finset.notMem_empty z)
  simp only [Finset.card_univ, Fintype.card_fin, Fin.prod_univ_one] at hMi hMm
  have hEN : caseMean R ∅ (trivialField n) (emptyCoarseState R)
      (fun _ Yt ωt _ _ => meanSiteScore A.score (lowerSites f) Yt ωt) ≤ 9 / 8 := by
    refine hMm.trans ?_; simpa [meanSiteScore, hz] using hexp
  have hv : |caseMean R ∅ (trivialField n) (emptyCoarseState R) (supportResponseSum A (trivialField n) f)| ≤
      c * ((lowerSites f).card : ℝ) * (9 / 8) := by
    refine (abs_caseMean_le_of_live_bound hrow hcut hb ∅ (trivialField n) (emptyCoarseState R) hMi
      fun W Y ω bad b hl => ?_).trans (mul_le_mul_of_nonneg_left hEN (mul_nonneg (zero_le_one.trans hc1) (Nat.cast_nonneg _)))
    have hsum := SharedProofs.abs_supportResponseTotal_le (A := A) hres (by linarith) hb f hs0 W Y ω hl
    have hw := MultiScaleMoments.abs_weightedScoreTerm_le A hS hW hfit hres.abs_coeff_le (trivialField n) f
      ((le_max_left _ _).trans hs0) W b
    have h1 := one_le_meanSiteScore_of_nonneg hs (lowerSites f) Y ω
    have hw' := hw.trans (le_mul_of_one_le_right
      (by positivity : 0 ≤ 16 * R.params.coupling * ((lowerSites f).card : ℝ)) h1)
    unfold c; rw [add_mul, add_mul]; exact (abs_add_le _ _).trans (add_le_add hsum hw')
  have hw := MultiScaleMoments.abs_weightedScoreTerm_le A hS hW hfit hres.abs_coeff_le V f
    ((le_max_left _ _).trans hs0) W b
  refine (abs_sub _ _).trans ((add_le_add hw hv).trans ?_)
  have h : 16 * R.params.coupling + c * (9 / 8) ≤ 2 * A.responseParams.C₀ := by unfold c; linarith
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (lowerSites f).card)]
open SupportResponseBound in
theorem centeredSupportResponseBounds_of_scores (hM : MultiScaleMoments.centeredStepScoreBound)
    (hS : BondScoreProperties) : centeredSupportResponseBounds := by
  obtain ⟨rt₀, hrt₀, hmean⟩ := hM; refine ⟨rt₀, hrt₀, fun T hT hrt K => ?_⟩
  obtain ⟨y₁, hmean⟩ := hmean T hT hrt K
  refine ⟨max y₁ T.floorMin, fun y hy R A hK hAt n _ hn V f hs0 hne => ?_⟩
  obtain ⟨hy1, hy2⟩ := max_le_iff.mp hy
  have hR := hAt.onFamily; have hfit := hR.params_admissible hT hy2
  have hrow : R.HasExpansions := hR.isStep.1; have hres := hAt.admissible
  have hb : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  refine ⟨fun Yt bad b => measurable_liveCase hS hfit hrow A hres hb V f Yt bad b, ?_, ?_⟩
  · intro W Yt ωt bad b u hl hu _; unfold liveCaseFunction
    rw [if_pos (isLiveState_gauge hfit hrow hb u hl), if_pos hl]
    have hg (y) := hres.bounds.hull_gauge _ hb y u W Yt ωt hl f
    simp only [centeredSupportResponse, supportResponseSum, centeredHullResponse, blockBondScores,
      bondScore_gauge _ _ _ hu, hg]
  · intro W Yt ωt bad b hl; have hC : 1 ≤ A.responseParams.C₀ := hres.params_admissible.one_le_C₀ hfit.a_ge
    have hF := SharedProofs.abs_supportResponseTotal_le (A := A) hres hC hb f hs0 W Yt ωt hl
    have hs := hmean y hy1 R A hK hAt n hn f hs0 W V b
    have h1 := one_le_meanSiteScore_of_nonneg hres.price.nonneg (lowerSites f) Yt ωt
    rw [centeredSupportResponse_eq_total_add_stepScore]
    refine (abs_add_le _ _).trans ((add_le_add hF hs).trans ?_)
    change lowerSizeConst A f * meanSiteScore A.score (lowerSites f) Yt ωt + 2 * lowerSizeConst A f ≤ _
    have hsize : 0 ≤ lowerSizeConst A f := mul_nonneg (zero_le_one.trans hC) (Nat.cast_nonneg _)
    linarith only [hsize, mul_le_mul_of_nonneg_left h1 hsize]
end YangMills.Construction.FreeEnergies
