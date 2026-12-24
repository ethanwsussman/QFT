import YangMills.Expansion.FreeEnergy.SupportVariablesHaveTheirSizesProof
import YangMills.Expansion.Observables.GasResponseReadsItsSiteProof
noncomputable section
namespace YangMills.Construction.WeightedResponses
open MeasureTheory
open Dobrushin ColdStepAtMirrorFrames TorusFields TorusLumps StepSettings StepGas StepCosts RenormalizationStepParameters ClusterExpansionOfAStep
namespace GasMeanOfResponse
open scoped Classical
variable {R : StepSetup} {n : ℕ} [NeZero n]
-- Cases
structure IsRealCase (H : CaseFunction R n) : Prop where
  borel : IsMeasurableCaseFunction H
  gauge : IsGaugeInvariantCase H
def readInChart (G : GasGround R n) (H : CaseFunction R n) (σ : G.Config)
    (η : FreeCoords (configSetting G σ).free) : ℝ := H ((configSetting G σ).field η)
    (configSetting G σ).support (configSetting G σ).labelling (G.badBondsOf σ) (configSetting G σ).bases
-- Response
variable (A : ResponseSetup R)
def centeredCase (y : TorusSite (n * R.params.side))
    (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))) : CaseFunction R n :=
  fun W Yt ωt _ _ => liveCenteredResponse A y h Yt (W, ωt)
private def liveHullResponse (y : TorusSite (n * R.params.side)) (h : PlaquetteWeight
    (fineSide R.params.side R.depth (n * R.params.side))) : CaseFunction R n := fun W Yt ωt bad b =>
    centeredCase A y h W Yt ωt bad b + A.cold (n * R.params.side) y (trivialField (n * R.params.side)) h * 1
private def scoreCase (V : TorusField n) (c : TorusBond n) : CaseFunction R n :=
  fun W _ _ _ b => bondScore R.params R.coupling W V b c
private def liveBlockCase (V : TorusField n) (Y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : CaseFunction R n :=
  fun W Yt ωt bad b => ∑ y ∈ sitesInBlocks R.params.side {Y}, liveHullResponse A y h W Yt ωt bad b +
    R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h * ∑ i : Fin 4,
    (scoreCase (R := R) V (Y, i) W Yt ωt bad b + scoreCase (R := R) V (Y - unitStep n i, i) W Yt ωt bad b)
variable {A}
theorem isRealCase_centeredCase (hrow : R.HasExpansions) (hfit : R.params.Admissible) (hbs : IsBlockTorusSide R.params
    (n * R.params.side)) (hA : A.HasControl) (y : TorusSite (n * R.params.side)) (h : PlaquetteWeight
    (fineSide R.params.side R.depth (n * R.params.side))) : IsRealCase (centeredCase A y h : CaseFunction R n) := by
  refine ⟨fun Yt bad b => ?_, ?_⟩
  · exact centeredHullResponse_borel y Yt h (measurableSet_isLiveState Yt (hrow.2.borel _ hbs Yt).1)
      (hA.bounds.hull_borel _ hbs y Yt h)
  · intro W Yt ωt bad b u hl _ _
    have hl' := FreeEnergies.SupportResponseBound.isLiveState_gauge hfit hrow hbs u hl
    simp only [centeredCase, liveCenteredResponse, ite_eq_left hl', ite_eq_left hl, centeredHullResponse,
      hA.bounds.hull_gauge _ hbs y u W Yt ωt hl h]
theorem isRealCase_scoreCase (hsb : BondScoreProperties) (hfit : R.params.Admissible) (V : TorusField n)
    (c : TorusBond n) : IsRealCase (scoreCase V c : CaseFunction R n) := by
  refine ⟨fun Yt bad b => ?_, ?_⟩
  · have h1 := (hsb R.params hfit R.coupling n b c).2.2.2
    have h2 : Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => (p.1, V) :=
      measurable_fst.prodMk measurable_const
    exact (h1.comp h2 :)
  · exact @fun W Yt ωt bad b u _ h1 _ => FreeEnergies.SupportResponseBound.SharedEstimates.bondScore_gauge
      (R := R) (n := n) (u := u) R.coupling W V (b := b) h1 c
theorem integrable_scoreCase (hsb : BondScoreProperties) (hfit : R.params.Admissible) {G : GasGround R n}
    (hone : CaseIntegrable R G.cut G.coarse G.state (fun _ _ _ _ _ => 1)) (c : TorusBond n) :
    CaseIntegrable R G.cut G.coarse G.state (scoreCase G.coarse c) :=
  caseIntegrable_of_domination (G := G) hone (caseIntegrable_const_mul 2 hone)
    (isRealCase_scoreCase hsb hfit G.coarse c).borel fun W Y ω bad b => by
      rw [mul_one]; exact (hsb R.params hfit R.coupling n b c).2.2.1 _ _
theorem centeredCase_bounds {G : GasGround R n} (hs : ResponseInTheExpansion.GroundScoreBounds A G)
    (hrow : R.HasExpansions) (hcut : IsCutoff R.ballRadius R.barrierFn)
    (hbs : IsBlockTorusSide R.params (n * R.params.side)) (hA : A.HasControl) (hfit : R.params.Admissible)
    (y : TorusSite (n * R.params.side)) (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side)))
    (hm : IsMeasurableCaseFunction (centeredCase A y h : CaseFunction R n)) :
    CaseIntegrable R G.cut G.coarse G.state (centeredCase A y h) ∧
    CaseIntegrable R G.cut G.coarse G.state (fun W Y ω d b => |centeredCase A y h W Y ω d b|) ∧
    (G.state.1 = ∅ → caseMean R G.cut G.coarse G.state (fun W Y ω d b => |centeredCase A y h W Y ω d b|) ≤
      (A.responseParams.C₀ + 1) * weightNorm R.params.side R.depth h) := by
  obtain ⟨hi, he⟩ := hs.score y
  have hc := caseIntegrable_const_mul (A.responseParams.C₀ - 1) hs.integrable_one
  have hb := caseIntegrable_add hc hi
  let sz := weightNorm R.params.side R.depth h
  have hle (W Y ω bad b) : |centeredCase A y h W Y ω bad b| ≤
      sz * ((A.responseParams.C₀ - 1) * 1 + (1 + siteScore A.score Y ω y)) := by
    rw [mul_one, ← add_assoc, sub_add_cancel, mul_comm]; unfold centeredCase liveCenteredResponse
    dsimp only; split_ifs with hl
    · exact hA.bounds.size_hull (n * R.params.side) hbs y W Y ω hl h
    · rw [abs_zero]; have hC₀ := zero_le_one.trans (hA.params_admissible.one_le_C₀ hfit.a_ge)
      exact mul_nonneg (add_nonneg hC₀ (siteScore_nonneg_of_nonneg hA.price.nonneg _ _ _)) (weightNorm_nonneg _ _ _)
  have hi' := caseIntegrable_const_mul sz hb
  refine ⟨caseIntegrable_of_domination (G := G) hs.integrable_one hi' hm hle,
    caseIntegrable_of_domination (G := G) hs.integrable_one hi' (fun Y d b => (hm Y d b).abs)
      (fun W Y ω d b => by rw [abs_abs]; exact hle W Y ω d b), fun h0 => ?_⟩
  refine (le_abs_self _).trans ((FreeEnergies.SupportResponseBound.abs_caseMean_le_of_live_bound
    hrow hcut hbs G.cut G.coarse G.state (c := sz) hb
    (fun W Y ω d b _ => by rw [abs_abs]; exact hle W Y ω d b)).trans ?_)
  rw [caseMean_add_fn hc hi, caseMean_const_mul_fn _ hs.integrable_one, hs.mean_one, mul_comm sz]
  exact mul_le_mul_of_nonneg_right (by linarith [he h0]) (weightNorm_nonneg _ _ _)
theorem chartResponse_eq_centeredCase (hrow : R.HasExpansions) (hfit : R.params.Admissible)
    (hn : R.params.n₀ ≤ n) {G : GasGround R n} {σ : G.Config} (hs : (configSetting G σ).IsAdmissible)
    (y : TorusSite (n * R.params.side)) (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))) :
    chartResponse A (configSetting G σ) y h =
      weightedMean (chartDensity (configSetting G σ)) (readInChart G (centeredCase A y h) σ) := by
  refine WeightedMean.congr_support fun η hη => ?_
  have hl := isLiveState_chartField hrow hfit hn hs (SharedProofs.inBalls_of_chartDensity_ne_zero _ hη)
  unfold readInChart centeredCase liveCenteredResponse; dsimp only; rw [ite_eq_left hl]
end GasMeanOfResponse
open GasMeanOfResponse
open ResponseInTheExpansion.MultiScaleMoments (cases_sum) in
theorem coldStepIntegralEqGasMean_holds (hS : ResponseInTheExpansion.siteScoreBounds)
    (hsb : BondScoreProperties) : coldStepIntegralEqGasMean := by
  refine AtSmallStepRate.mono hS ?_; rintro T hD hS K; obtain ⟨y₁, G₁⟩ := hS K
  refine ⟨max y₁ T.floorMin, fun y hy R A hKA hAt n _ G hG Y h => ?_⟩
  obtain ⟨hy1, hy0⟩ := max_le_iff.mp hy; have hs := G₁ y hy1 R A hKA hAt n G hG
  have hR := hAt.onFamily; have hfit := hR.params_admissible hD hy0
  have hrow : R.HasExpansions := hR.isStep.1
  have hn : R.params.n₀ ≤ n := _root_.YangMills.Construction.StepGas.GasGround.canonical_side_le hG
  have hbs : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have hAr := hAt.admissible
  let cc := R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h
  let Pf := fun y => A.cold (n * R.params.side) y (trivialField (n * R.params.side)) h
  have hcr (y) := isRealCase_centeredCase hrow hfit hbs hAr y h
  have hIc (y) := (centeredCase_bounds hs hrow (hR.cutoff_at_ball hD) hbs hAr hfit y h (hcr y).borel).1
  have hIr (y) : CaseIntegrable R G.cut G.coarse G.state (liveHullResponse A y h) :=
    caseIntegrable_add (hIc y) (caseIntegrable_const_mul (Pf y) hs.integrable_one)
  have hIs := integrable_scoreCase hsb hfit (G := G) hs.integrable_one
  let pair (i : Fin 4) : CaseFunction R n := fun W Yt ωt bad b =>
    scoreCase (R := R) G.coarse (Y, i) W Yt ωt bad b + scoreCase (R := R) G.coarse (Y - unitStep n i, i) W Yt ωt bad b
  obtain ⟨hL, hLmean⟩ := cases_sum (sitesInBlocks R.params.side {Y})
    (F := fun y => liveHullResponse A y h) (fun y _ => hIr y)
  obtain ⟨hP, hPmean⟩ := cases_sum Finset.univ (F := pair)
    (fun i _ => caseIntegrable_add (hIs (Y, i)) (hIs (Y - unitStep n i, i)))
  have hIF : CaseIntegrable R G.cut G.coarse G.state (liveBlockCase A G.coarse Y h) :=
    caseIntegrable_add hL (caseIntegrable_const_mul cc hP)
  obtain ⟨hint, hmean⟩ := FreeEnergies.caseMean_congr_live hrow hn (G := caseResponse A G.coarse Y h) hIF
    fun W Yt ωt bad b hl => by
      unfold caseResponse liveBlockCase liveHullResponse centeredCase liveCenteredResponse scoreCase blockBondScores
      simp only [ite_eq_left hl, centeredHullResponse, mul_one, sub_add_cancel]
  refine ⟨hint, hmean.trans ?_⟩; unfold liveBlockCase
  rw [caseMean_add_fn hL (caseIntegrable_const_mul cc hP), caseMean_const_mul_fn cc hP, hLmean, hPmean]
  have hbond (c) : caseMean R G.cut G.coarse G.state (scoreCase G.coarse c) =
      G.expectation ∅ (fun σ => chartBondScore (configSetting G σ) c) :=
    let hsc := isRealCase_scoreCase (R := R) hsb hfit G.coarse c
    (hs.mean.expectation _ hsc.borel hsc.gauge (hIs c)).2
  have hpairMean (i) := caseMean_add_fn (hIs (Y, i)) (hIs (Y - unitStep n i, i))
  have hresp (y) : caseMean R G.cut G.coarse G.state (liveHullResponse A y h) =
      G.expectation ∅ (fun σ => chartResponse A (configSetting G σ) y h) + Pf y := by
    unfold liveHullResponse
    rw [caseMean_add_fn (hIc y) (caseIntegrable_const_mul _ hs.integrable_one),
      caseMean_const_mul_fn _ hs.integrable_one, hs.mean_one, mul_one,
      (hs.mean.expectation _ (hcr y).borel (hcr y).gauge (hIc y)).2]
    refine congrArg (· + Pf y) (integral_congr_ae ?_); filter_upwards [hs.mean.ae] with σ hσ
    exact (chartResponse_eq_centeredCase (A := A) hrow hfit hn (hs.mean.settings σ hσ.1) y h).symm
  simp only [gasBlockMean, pair, hpairMean, hbond, hresp, Finset.sum_add_distrib, Pf, cc]; ring
end YangMills.Construction.WeightedResponses
end
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Quaternion ENNReal
open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open StepSettings StepGas TorusLumps TorusFields WeightedResponses RenormalizationStepParameters BlockAverages LumpContours
  ColdStepAtMirrorFrames Dobrushin TorusContours TopLevelSites StepCosts MarkedIntegrals ClusterExpansionOfAStep
open scoped Classical
namespace ColdShiftLemmas
variable {R : StepSetup} {n : ℕ} [NeZero n]
-- Cases
private noncomputable def lift (f : ConfigFunction R n) : CaseFunction R n := fun W Yt ωt _ b => f Yt b (W, ωt)
-- Cold Cases
private theorem integral_reindex {Y' Y : Finset (TorusSite (n * R.params.side))} (e : Y' = Y)
    (lab : (Y' → R.labels.Ω) → (Y → R.labels.Ω)) (h : ∀ ν z, lab ν z = ν ⟨z.1, e ▸ z.2⟩)
    (f : TorusField (n * R.params.side) × (Y → R.labels.Ω) → ℝ)
    (hi : Integrable (fun p => f (p.1, lab p.2)) (fieldLabelMeasure R n Y')) : Integrable f (fieldLabelMeasure R n Y) ∧
      (∫ p, f p ∂fieldLabelMeasure R n Y) = ∫ p, f (p.1, lab p.2) ∂fieldLabelMeasure R n Y' := by
  subst e; have hl : lab = id := funext fun ν => funext fun z => h ν z
  subst lab; exact ⟨hi, rfl⟩

/-- With no recorded sites the sum over the bad bonds removes the marks.
This projects both the integral and its integrability onto the cold variables. -/
private theorem coldWeightedIntegral_lift (V : TorusField n) {f : ConfigFunction R n}
    (hi : CaseIntegrable R ∅ V (emptyCoarseState R) (lift f)) : (∀ Yt b, Integrable (coldIntegrand R V f Yt b)
    (fieldLabelMeasure R n Yt)) ∧ coldWeightedIntegral R V f = caseIntegral R ∅ V (emptyCoarseState R) (lift f) := by
  let q := emptyCoarseState R (n := n)
  have part (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) :
      Integrable (coldIntegrand R V f Yt b) (fieldLabelMeasure R n Yt) ∧
        (∫ p, coldIntegrand R V f Yt b p ∂fieldLabelMeasure R n Yt) =
        ∑ bad ∈ (markedBonds R (∅ : Finset (TorusSite n))).powerset,
          ∫ p, caseTerm R ∅ V q (lift f) bad Yt b p.1 p.2 ∂fieldLabelMeasure R n (q.unlabelled Yt) := by
    have eq : (fun p : TorusField (n * R.params.side) × (q.unlabelled Yt → R.labels.Ω) =>
          coldIntegrand R V f Yt b (p.1, q.fillLabels Yt p.2)) = fun p =>
        ∑ bad ∈ (markedBonds R (∅ : Finset (TorusSite n))).powerset,
          caseTerm R ∅ V q (lift f) bad Yt b p.1 p.2 := funext fun p => by
      simp only [caseTerm, q, ColdGasIdentity.fieldWithStoredLinks_empty, ColdGasIdentity.coarseStateOf_empty,
        and_true, coldIntegrand, hullBaseDensity, lift]
      by_cases hh : IsHullState R.params R.range p.1 Yt
      · simp only [ite_eq_left hh, stepWeight, ← Finset.mul_sum, ClusterExpansionOfAStep.sum_markProduct_real, mul_one]
        rfl
      · simp [hh]
    rw [← integral_finsetSum _ fun bad hb => hi bad hb Yt b, ← eq]
    refine integral_reindex (ColdGasIdentity.unlabelled_empty R Yt) _ (ColdGasIdentity.fillLabels_empty R)
      (coldIntegrand R V f Yt b) ?_
    rw [eq]; exact integrable_finsetSum _ fun bad hb => hi bad hb Yt b
  refine ⟨fun Yt b => (part Yt b).1, ?_⟩
  rw [caseIntegral_eq_sum_integral hi, Finset.sum_comm]; refine Finset.sum_congr rfl fun Yt _ => ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => (part Yt b).2
-- Settings
open FarSpin (chartDensity_nonneg)
-- Centred
private theorem avoids_all_bad (bad : Finset (TorusBond (n * R.params.side))) :
    (∀ c ∈ bad, parentBlock R.params.side c.1 ∉ (Finset.univ : Finset (TorusSite n))) ↔ bad = ∅ := by
  simp [Finset.eq_empty_iff_forall_notMem]
private theorem avoids_all_sites (Y : Finset (TorusSite (n * R.params.side))) :
    Disjoint Y (sitesInBlocks R.params.side (Finset.univ : Finset (TorusSite n))) ↔ Y = ∅ := by
  rw [MarkedIntegralIdentity.sitesInBlocks_univ]; simp [Finset.disjoint_left, Finset.eq_empty_iff_forall_notMem]
private theorem integral_empty_label (f : (↥(∅ : Finset (TorusSite (n * R.params.side))) → R.labels.Ω) → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂(Measure.pi fun _ => R.labels.μ) = f (emptyLabeling R) := by
  have h : (Measure.pi fun _ : ↥(∅ : Finset (TorusSite (n * R.params.side))) => R.labels.μ) =
      Measure.dirac (emptyLabeling R) := Measure.pi_of_empty _ _
  rw [h, lintegral_dirac' _ ?_]; exact measurable_const' fun a b => by rw [Subsingleton.elim a b]
section ColdFacts
private structure ColdFacts (R : StepSetup) {n : ℕ} [NeZero n] (V : TorusField n) : Prop where
  fits : R.params.Admissible
  data : GasAtStep.CutoffData R
  side : IsBlockTorusSide R.params (n * R.params.side)
  one : CaseIntegrable R ∅ V (emptyCoarseState R) (fun _ _ _ _ _ => 1)
  mean_one : caseMean R ∅ V (emptyCoarseState R) (fun _ _ _ _ _ => 1) = 1
  gas : GroundCaseMeanIdentities (coldCaseGround R V)
  cases : ∀ F : CaseFunctional R n, IsCaseFunctional F → ∀ (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n),
    Measurable fun p : TorusField (n * R.params.side) × ((coldCaseGround R V).state.unlabelled Yt → R.labels.Ω) =>
      (coldCaseGround R V).caseIntegrand F bad Yt b p.1 p.2
  D_pos : 0 < R.functional (n * R.params.side) (trivialField (n * R.params.side))
variable {V : TorusField n}
private theorem weight_pos (hC : ColdFacts R V) : 0 < coarseStateWeight R ∅ V (emptyCoarseState R) := by
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => ?_
  have he := hC.mean_one; unfold caseMean at he
  rw [← h0, div_zero] at he; exact zero_ne_one he
private theorem coldWeightedIntegral_one (hC : ColdFacts R V) :
    (∀ Yt b, Integrable (coldIntegrand R V (fun _ _ _ => 1) Yt b) (fieldLabelMeasure R n Yt)) ∧
    coldWeightedIntegral R V (fun _ _ _ => 1) = coarseStateWeight R ∅ V (emptyCoarseState R) := by
  obtain ⟨h, e⟩ := coldWeightedIntegral_lift V (f := fun _ _ _ => 1) hC.one
  exact ⟨h, e.trans (((div_eq_iff (weight_pos hC).ne').mp hC.mean_one).trans (one_mul _))⟩
private theorem coldExpectation_lift (hC : ColdFacts R V) {f : ConfigFunction R n}
    (hH : GasMeanOfResponse.IsRealCase (lift f)) (hCI : CaseIntegrable R ∅ V (emptyCoarseState R) (lift f)) :
    (∀ Yt b, Integrable (coldIntegrand R V f Yt b) (fieldLabelMeasure R n Yt)) ∧
      coldExpectation R V f = gasExpectationOfCase (coldCaseGround R V) (lift f) := by
  obtain ⟨hi, e⟩ := coldWeightedIntegral_lift V hCI; refine ⟨hi, ?_⟩
  rw [← (hC.gas.expectation _ hH.borel hH.gauge hCI).2]; unfold coldExpectation caseMean
  rw [e, (coldWeightedIntegral_one hC).2]; rfl

private theorem measurable_empty_term (hC : ColdFacts R V) {F : CaseFunctional R n} (hF : IsCaseFunctional F)
    (b : BaseChoice R.params.side n) :
    Measurable fun W => F W ∅ (emptyLabeling R) ∅ b * configurationWeight R ∅ V ∅ ∅ b W (emptyLabeling R) := by
  let ν : (coldCaseGround R V).state.unlabelled ∅ → R.labels.Ω :=
    fun z => by
      have hz : z.1 ∈ (emptyCoarseState R (n := n)).unlabelled ∅ := z.2
      rw [ColdGasIdentity.unlabelled_empty] at hz; exact absurd hz (Finset.notMem_empty _)
  have h := (hC.cases F hF ∅ ∅ b).comp (measurable_prodMk_right (y := ν))
  simpa only [Function.comp_def, ColdGasIdentity.caseIntegrand_functional,
    Subsingleton.elim ((emptyCoarseState R (n := n)).fillLabels ∅ ν) (emptyLabeling R)] using h

private noncomputable def emptyDensity (V : TorusField n) (W : TorusField (n * R.params.side)) :=
  ∑ b : BaseChoice R.params.side n, configurationWeight R ∅ V ∅ ∅ b W (emptyLabeling R)
private theorem caseMass_univ (hC : ColdFacts R V) (F : CaseFunctional R n) (hF : IsCaseFunctional F) :
    (coldCaseGround R V).caseMass Finset.univ F = ∫⁻ W, F W ∅ (emptyLabeling R) ∅
    (centreBases R.params.side n) * emptyDensity V W ∂fieldHaar (n * R.params.side) := by
  simp only [GasGround.caseMass, ColdGasIdentity.caseAvoids_coldCase_iff, avoids_all_bad (R := R), avoids_all_sites (R := R)]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.empty_mem_powerset, ColdGasIdentity.caseIntegral_functional, integral_empty_label (R := R) (n := n)]
  rw [← lintegral_finsetSum _ fun b _ => measurable_empty_term hC hF b]; refine lintegral_congr fun W => ?_
  rw [emptyDensity, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hh : IsHullState R.params R.range W ∅
  · have hc := TorusLumps.isCold_of_isHullState_empty hC.fits (Dvd.intro_left n rfl) hh
    by_cases hb : b = centreBases R.params.side n
    · rw [hb]
    · have hz : baseLaw (R := R) W b = 0 := if_neg fun hm => by
        rw [MarkedIntegralIdentity.baseChoices_eq_singleton R.params W hc] at hm
        exact hb (Finset.mem_singleton.mp hm)
      simp [configurationWeight, stepWeight, hz]
  · simp [configurationWeight, hh]
private theorem emptyDensity_eq (hC : ColdFacts R V) (W) : (emptyDensity V W).toReal = R.avoidingPart Finset.univ W *
    averagedKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
      (readAtLevel (stepBlockFrame R.params.side n) 1 V) *
    ∏ b ∈ chartBondsInBlocks R.params.side (Finset.univ : Finset (TorusSite n)), R.bondMark V W b := by
  have h := GasAtStep.sum_configurationWeights_avoiding hC.data hC.side ∅ Finset.univ V W
  simp only [Finset.sum_filter, avoids_all_bad (R := R), avoids_all_sites (R := R)] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.empty_mem_powerset,
    integral_empty_label (R := R) (n := n), ColdGasIdentity.markedBonds_empty] at h
  have hm : 0 ≤ ∏ b ∈ chartBondsInBlocks R.params.side (Finset.univ : Finset (TorusSite n)), R.bondMark V W b :=
    Finset.prod_nonneg fun b _ => (GasAtStep.bondMark_mem hC.data V W b).1
  simp only [chartBondsInBlocks, Finset.mem_univ] at hm ⊢
  erw [show emptyDensity V W = _ from h, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm,
    ENNReal.toReal_ofReal (GasAtStep.averagedKernel_nonneg W V)]
  rfl
private theorem normalized_mean_eq_of_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {d : X → ℝ≥0∞} {e : Y → ℝ} {g : X → ℝ} {f : Y → ℝ} {D : ℝ} (hD : 0 < D) (hd : Measurable d)
    (ht : ∀ᵐ x ∂μ, d x < ⊤) (he : Integrable e ν) (he0 : ∀ y, 0 ≤ e y) (hg : Measurable g) (hf : Measurable f)
    (law : (μ.withDensity d).map g = ENNReal.ofReal D • (ν.withDensity fun y => ENNReal.ofReal (e y)).map f) :
    (∫ x, g x * (d x).toReal ∂μ) / (∫ x, (d x).toReal ∂μ) = (∫ y, f y * e y ∂ν) / (∫ y, e y ∂ν) := by
  have project (u : ℝ → ℝ) (hu : Measurable u) : (∫ W, u (g W) * (d W).toReal ∂μ) = D * ∫ η, u (f η) * e η ∂ν := by
    have h := congrArg (fun μ => ∫ x, u x ∂μ) law
    rw [integral_smul_measure, integral_map hg.aemeasurable hu.aestronglyMeasurable,
      integral_map hf.aemeasurable hu.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hd ht,
      integral_withDensity_eq_integral_toReal_smul₀ he.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (he0 _), mul_comm] using h
  have num := project id measurable_id
  have den := project (fun _ => 1) measurable_const; simp only [id_eq, one_mul] at num den
  rw [num, den, mul_div_mul_left _ _ hD.ne']

/-- Project the empty case and the vacant chart onto the value of the observable.
Their pushforward measures differ by one constant, so it cancels on normalization. -/
private theorem fullyMarkedExpectation_eq (hC : ColdFacts R V) {H : CaseFunction R n}
    (hH : GasMeanOfResponse.IsRealCase H) :
    fullyMarkedExpectation R V (fun W => H W ∅ (emptyLabeling R) ∅ (centreBases R.params.side n)) =
      weightedMean (chartDensity (configSetting (coldCaseGround R V) (coldCaseGround R V).allVacant))
        (GasMeanOfResponse.readInChart (coldCaseGround R V) H (coldCaseGround R V).allVacant) := by
  let G := coldCaseGround R V
  let D := R.functional (n * R.params.side) (trivialField (n * R.params.side))
  let c := centreBases R.params.side n
  let g := fun W => H W ∅ (emptyLabeling R) ∅ c
  let d := emptyDensity (R := R) V
  let f := GasMeanOfResponse.readInChart G H G.allVacant
  let e := chartDensity (configSetting G G.allVacant)
  have hg : Measurable g := (hH.borel ∅ ∅ c).comp (measurable_prodMk_right (y := emptyLabeling R))
  have hf : Measurable f := (hH.borel _ _ _).comp
    ((ClusterExpansionOfAStep.ChartSetting.measurable_field _).prodMk measurable_const)
  have ha := GasObservables.allVacant_admissible G
  have he : Integrable e := hC.gas.density_int _ ha
  have hd : Measurable d := Finset.measurable_sum _ fun b _ => by
    simpa only [one_mul] using measurable_empty_term hC isCaseFunctional_one b
  have ht : ∀ᵐ W ∂fieldHaar (n * R.params.side), d W < ⊤ := ae_of_all _ fun W =>
    lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr (fun b _ => by
      unfold configurationWeight
      split <;> simp))
  have law : ((fieldHaar (n * R.params.side)).withDensity d).map g =
      ENNReal.ofReal D • (volume.withDensity (fun η => ENNReal.ofReal (e η))).map f := by
    ext S hS
    let F : CaseFunctional R n := fun W Y ω bad b => if H W Y ω bad b ∈ S then 1 else 0
    have hF : IsCaseFunctional F := by
      refine ⟨fun Y bad b => Measurable.ite (hH.borel Y bad b hS) measurable_const measurable_const,
        fun W Y ω bad b u hh hl h₁ h₂ => ?_⟩
      unfold F; rw [hH.gauge W Y ω bad b u ⟨hh, hl⟩ h₁ h₂]
    rw [Measure.map_apply hg hS, smul_apply, Measure.map_apply hf hS, withDensity_apply _ (hg hS),
      withDensity_apply _ (hf hS), ← lintegral_indicator (hg hS), ← lintegral_indicator (hf hS)]
    refine Eq.trans ?_ ((hC.gas.allVacant rfl F hF).trans ?_)
    · rw [caseMass_univ hC F hF]; refine lintegral_congr fun W => ?_
      simp [Set.indicator, F, g, c, d, ite_mul]
    · change ENNReal.ofReal D * G.gasIntegrand F G.allVacant = ENNReal.ofReal D * _
      rw [GasGround.gasIntegrand, ite_eq_left ha]; congr 1
      refine lintegral_congr fun η => ?_
      simp only [Set.indicator, F, ite_mul, one_mul, zero_mul]; rfl
  have eq := normalized_mean_eq_of_map (D := D) hC.D_pos hd ht he (chartDensity_nonneg _) hg hf law
  simp only [d, emptyDensity_eq hC] at eq
  refine Eq.trans ?_ eq; unfold fullyMarkedExpectation StepSetup.markedIntegral
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun W => ?_)); unfold g c; ring
end ColdFacts
end ColdShiftLemmas
open ColdShiftLemmas in
theorem gasShiftsAreColdExpectations_holds (hP : siteScoreBounds)
    (hBo : CaseIntegrandMeasurable) (hsb : BondScoreProperties) : GasShiftsAreColdExpectations := by
  refine AtSmallStepRate.mono hP ?_; rintro T hD g K; obtain ⟨y₀, G⟩ := g K
  refine ⟨max y₀ T.floorMin, fun y hy R A hKA hAt hArr n _ hn V hV => ?_⟩
  obtain ⟨hy₀, hyT⟩ := max_le_iff.mp hy
  have hR := hAt.onFamily; have hfit : R.params.Admissible := hR.params_admissible hD hyT
  have hrow : R.HasExpansions := hR.isStep.1
  have hcut : IsCutoff R.ballRadius R.barrierFn := hR.cutoff_at_ball hD
  have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have hG : (coldCaseGround R V).IsCanonicalGround := Or.inl ⟨hn, hV, rfl, rfl, rfl⟩
  have hs := G y hy₀ R A hKA hAt n _ hG
  have hC : ColdFacts R V :=
    { fits := hfit
      data := ⟨hcut, hrow⟩
      side := hside
      one := hs.integrable_one
      mean_one := hs.mean_one
      gas := hs.mean
      cases := (hBo R hfit hrow hcut n _ hG).1
      D_pos := hR.functional_trivial_pos hD hside.coarse_floor }
  have hA := hAt.admissible
  refine ⟨(coldWeightedIntegral_one hC).1, ?_, fun y h => ?_, fun c => ?_⟩
  · simpa only [(coldWeightedIntegral_one hC).2] using! weight_pos hC
  · have hH := GasMeanOfResponse.isRealCase_centeredCase hrow hfit hside hA y h
    obtain ⟨hi, ha, hb⟩ := GasMeanOfResponse.centeredCase_bounds hs hrow hcut hside hA hfit y h hH.borel
    obtain ⟨hInt, hmean⟩ := coldExpectation_lift hC hH hi; refine ⟨hInt, ?_, ?_⟩
    · rw [(coldWeightedIntegral_lift V (f := fun Y _ p => |liveCenteredResponse A y h Y p|) ha).2,
        (coldWeightedIntegral_one hC).2]
      exact (div_le_iff₀ (weight_pos hC)).mp (hb rfl)
    · have ha := GasObservables.allVacant_admissible (coldCaseGround R V)
      have hread (σ) (hσ : (coldCaseGround R V).pairConstraint.IsAdmissible σ) :=
        GasMeanOfResponse.chartResponse_eq_centeredCase (A := A) hrow hfit hn (hC.gas.settings σ hσ) y h
      unfold gasResponseShift
      erw [hmean, ← SharedProofs.configSetting_allVacant, fullyMarkedExpectation_eq hC hH, hread _ ha]
      exact congrArg (fun x => x - _) (integral_congr_ae (hC.gas.ae.mono fun σ hσ => hread σ hσ.1))
  · have hH : GasMeanOfResponse.IsRealCase
        (lift (fun _ b p => bondScore R.params R.coupling p.1 V b c) : CaseFunction R n) :=
      GasMeanOfResponse.isRealCase_scoreCase hsb hfit V c
    obtain ⟨hInt, hmean⟩ := coldExpectation_lift hC hH
      (GasMeanOfResponse.integrable_scoreCase hsb hfit (G := coldCaseGround R V) hC.one c)
    refine ⟨hInt, ?_⟩; unfold gasBondScoreShift
    erw [← SharedProofs.configSetting_allVacant, fullyMarkedExpectation_eq hC hH, hmean]; rfl
end YangMills.Construction.ResponseInTheExpansion
