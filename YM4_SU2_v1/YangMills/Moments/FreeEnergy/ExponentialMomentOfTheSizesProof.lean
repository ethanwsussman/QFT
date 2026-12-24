import YangMills.Moments.FreeEnergy.ResponseParameterFilter
import YangMills.Flow.Towers.TheDrawsStandOnGroundsProof
import YangMills.Flow.FreeEnergy.FreeEnergyBeforeTheFloor
namespace YangMills.Construction.HullTrees
open RenormalizationStepParameters TorusLumps TorusFields WeightedResponses FreeEnergies
  ClusterExpansionOfAStep ResponseInTheExpansion

open Filter MeasureTheory

def largeTorusHullRarityAt (Tb : ParameterAssignment) (y : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (T : StageTower (Tb.stepParameters y)) (β : ℝ) (K m u n : ℕ) [NeZero n],
    HullChainAtLevel Tb y 1 β K m T u n → ∀ z : TorusSite n,
      (markedSampleLaw T β u n).real {w | z ∈ (stageState T u n w).2.1} ≤ Real.exp (-(c * (T.stage u).coupling))

theorem largeTorusHullRarity (hTail : hullClassRadiusTailStatement) (hRet : responseReturnsStatement) :
    HoldsOnParameterFamilies largeTorusHullRarityAt := by
  have h := hullFamily_has_response hTail hRet; change ∀ᶠ T in assignmentFilter, _ at h ⊢
  refine assignmentFilterWith.mono_admissible h ?_; rintro Tb hTb ⟨y₀, h₀⟩
  refine ⟨y₀, fun y hy hR hW => ?_⟩; obtain ⟨_, _, hTailY⟩ := h₀ y hy hR hW
  refine ⟨hullDecayRate Tb, hullDecayRate_pos_of_admissible hTb, fun T β K m u n _ hAt z => ?_⟩
  simpa only [Nat.zero_le, Nat.cast_zero, and_true, zero_div, add_zero, mul_one, hullSet, stageCoupling] using
    hTailY 1 β K m T u n hAt z 0

open StepSettings StepGas BlockAverages BlockPlaces StepReturn
open scoped Classical
theorem totalSizeExpMoment (hD : StageDensity.stageStateDensityStatement)
    (hB : freeEnergyLowerBoundStatement) (hM : flowFunctionalIntegral)
    (hb : scoredComponentPriceBound) (hsum : ClassExponentLePrice) : totalSizeExpMomentStatement := by
  unfold freeEnergyLowerBoundStatement at hB
  choose! Cb hCb using hB
  refine ⟨fun Tb => 2 * (|Cb Tb| + Real.log 2 + 2 * Tb.E + 6), fun a ha => ?_⟩
  obtain ⟨L₁, rtD, hrtD, hD'⟩ := hD a ha
  obtain ⟨rtP, hrtP, hP'⟩ := CoarseScore.priceBoundsScore_coarse hb hsum parameterFamilyMeetsClassSum_holds
  refine ⟨L₁, fun c => min (rtD c) (rtP c), 0, fun c => lt_min (hrtD c) (hrtP c), ?_⟩
  intro L hL hLL Tb hTa hTL hDr _ _ hrt _; obtain ⟨hrtD', hrtP'⟩ := le_min_iff.mp hrt
  refine ⟨0, fun Kr _ _ _ hKadm _ => ?_⟩
  have hs₁ := ((hKadm 0).s₁_pos hDr.a_ge).le; obtain ⟨yD, hyD⟩ := hD' L hL hLL Tb hTa hTL hDr hrtD'
  obtain ⟨yP, hyP⟩ := hP' Tb hDr hrtP' Kr.s₁ hs₁; obtain ⟨yB, hyB⟩ := hCb Tb hDr
  have hCpos : (0 : ℝ) < 2 ^ 40 * Tb.side + 4 * Tb.n₀ + 2 ^ 17 := by positivity
  obtain ⟨yF, hyF⟩ := StepFloors.eventuallyAbove Tb hDr _ 1 hCpos one_pos
  refine ⟨max (max yD (max yP yB)) (max yF (max Tb.floorMin 3)), fun y hy hret hwil => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨hyD', hyP', hyB'⟩, hyF', hyT, hy3⟩ := hy
  have hadm : (Tb.stepParameters y).Admissible := hDr.fits y hyT
  have hholds : ExpansionHolds (Tb.stepParameters y) := ⟨hret, hwil⟩
  have hDens := hyD y hyD' hret hwil; have hFree := hyB y hyB' hholds
  intro g β K m T u n _ hAt; have hr : IsImageTower Tb y T β K := hAt.chain.reads_flow
  have hu : u ≤ K := hAt.le; have hn := (hAt.dimensions hDr).2.2.2.1
  have hwell (j : ℕ) (hj : j ≤ K) : (T.stage j).toStepSetup.IsWellPosed := by
    have hon := hr.onFamily j hj; obtain ⟨hsym, -, hmove⟩ := hr.step_data j hj
    exact ImageDensities.wellPosed_of_floor hDr hyT (by linarith) hon hmove hsym (hyF _ (hyF'.trans hon.le_coupling))
  have hprice (j : ℕ) : j ≤ K → PriceBoundsScore (Tb.stepParameters y) (T.stage j).coupling
      (T.stage j).labels (T.stage j).clusterFactor (T.stage j).siteDensity (labelSize T Kr.s₁ j) := by
    induction j with
    | zero => exact fun _ => PriceBoundsScore.zero_of_hull (hr.onFamily 0 (Nat.zero_le _)).isStep.1.2
    | succ j ih =>
      intro hj; have hj' : j ≤ K := by omega
      obtain ⟨-, hx', hmove⟩ := hr.step_data j hj'
      have h := hyP y hyP' _ (hr.onFamily j hj') (hwell j hj') hx' hmove _ (ih hj') (T.labelFacts _ T.two_le_side)
      rwa [← hr.siteDensities_eq j (by omega)] at h
  have htower := hr.toIsTowerAtParameters.mono hu
  have hxu : (T.stage u).coupling = flowCoupling (Tb.stepParameters y) β u := hr.coupling_eq u (by omega)
  have hxy : y ≤ (T.stage u).coupling := (hr.onFamily u hu).le_coupling
  have hx0 : 0 < (T.stage u).coupling := by linarith
  have hbase := (hwell u hu).range_ge_base; obtain ⟨-, -, -, hZ⟩ := hM _ hadm β u n
  have hscore (v) : totalSize T Kr.s₁ u n v = CellWindows.stageLabelScore (labelSize T Kr.s₁ u) (stageState T u n v) :=
    (Finset.sum_attach_eq_sum_dite (stageState T u n v).2.1 fun z =>
      labelSize T Kr.s₁ u ((stageState T u n v).2.2 z)).symm
  have hf : Measurable fun v => Real.exp (totalSize T Kr.s₁ u n v) := by
    simp only [hscore]
    exact Real.measurable_exp.comp ((CellWindows.measurable_stageLabelScore (hprice u hu).borel).comp (stageStates_measurable _ hadm T u n))
  have hI := CellWindows.stageLabelScore_expMoment_le hDens hadm htower hAt.chain.marks hn hbase (hprice u hu) hZ
    (hFree β u (fun _ hj => htower.le_flowCouplings hj) n hn)
  simp only [← hscore] at hI; obtain ⟨hint, hub⟩ := CellWindows.integrable_exp_and_integral_le hf hI
  refine ⟨hint, hub.trans (Real.exp_le_exp.mpr ?_)⟩
  have hl1 : 1 ≤ Real.log (flowCoupling (Tb.stepParameters y) β u) := by
    rw [← hxu, Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hCf0 : 0 ≤ |Cb Tb| + Real.log 2 + 2 * (Tb.stepParameters y).E + 6 := by
    linarith [hadm.E_ge, abs_nonneg (Cb Tb), (Real.log_nonneg one_le_two : 0 ≤ Real.log 2)]
  have hcu : stageCoupling T u = flowCoupling (Tb.stepParameters y) β u := hxu; rw [hcu]
  have h1 : 1 + Real.log (flowCoupling (Tb.stepParameters y) β u) ≤
      2 * Real.log (flowCoupling (Tb.stepParameters y) β u) := by linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCf0)
    (show 0 ≤ (n : ℝ) ^ 4 by positivity)).trans_eq ?_
  change _ = 2 * (|Cb Tb| + Real.log 2 + 2 * (Tb.stepParameters y).E + 6) *
    Real.log (flowCoupling (Tb.stepParameters y) β u) * (n : ℝ) ^ 4
  ring
end YangMills.Construction.HullTrees
