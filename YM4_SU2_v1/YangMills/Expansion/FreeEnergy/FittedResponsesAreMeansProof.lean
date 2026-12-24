import YangMills.Response.States.ProductsOfMarksAtOneLevelProof
import YangMills.Expansion.FreeEnergy.MassOfTheFlow
import YangMills.Expansion.FreeEnergy.MeansOverTheCases
namespace YangMills.Construction.FreeEnergiesOfTheFlow
open MeasureTheory
section
open TorusLumps StepSettings WeightedResponses
def MeasurableNextStageState : Prop := ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (T : StageTower ℓ) (s n : ℕ) [NeZero n],
    Measurable fun p : StageState T s (n * ℓ.side) × StepOutcome ℓ n =>
      ((p.2.2.1, coarseStateOf (T.stage s).toStepSetup (hotCoreSites (T.stage s).toStepSetup p.2.2.1) p.1.1 p.1.2.1
          p.1.2.2 p.2.2.2 p.2.1) :
        StageState T (s + 1) n)

open ColdStepAtMirrorFrames
def MarkovPropertyOfStageStates : Prop :=
  ∀ (ℓ : TorusLumps.StepParameters), ℓ.Admissible → 11 * 2 ^ 12 * ℓ.baseDepth < ℓ.side → ∀ T : StageTower ℓ,
    IsCutoff (ℓ.threshold / 64) T.base.barrierFn → T.MarksMeasurable → ∀ (β : ℝ) (s n : ℕ) [NeZero n],
      MeasurePreserving (fun u : MarkedSample ℓ (s + 1) n => u.1) (markedSampleLaw T β (s + 1) n)
        (markedSampleLaw T β s (n * ℓ.side)) ∧
      ∀ (f : MarkedSample ℓ s (n * ℓ.side) → ℝ) (g : StageState T s (n * ℓ.side) × StepOutcome ℓ n → ℝ) (C : ℝ),
        Measurable f → Measurable g → (∀ a, |f a| ≤ C) → (∀ p, |g p| ≤ C) →
        (markedSampleLaw T β (s + 1) n)[fun u : MarkedSample ℓ (s + 1) n =>
            f u.1 * g (stageState T s (n * ℓ.side) u.1, u.2) |
            stageSigma T (s + 1) n] =ᵐ[markedSampleLaw T β (s + 1) n]
          (markedSampleLaw T β (s + 1) n)[fun u : MarkedSample ℓ (s + 1) n =>
              ((markedSampleLaw T β s (n * ℓ.side))[f | stageSigma T s (n * ℓ.side)]) u.1 *
                g (stageState T s (n * ℓ.side) u.1, u.2) |
            stageSigma T (s + 1) n]
end
open StepSettings TorusLumps TorusFields StepCosts WeightedResponses BlockAverages LumpContours
theorem measurableSet_torusHotSites_eq (ℓ : StepParameters) (n : ℕ) [NeZero n] (H : Finset (TorusSite n)) :
    MeasurableSet {V : TorusField n | torusHotSites ℓ V = H} :=
  measurableSet_hotLumpPredicate ℓ n (fun h => h.biUnion id = H)
section CoarseState
variable (R : StepSetup) {n : ℕ} [NeZero n]
private theorem coarseStateOf_measurable (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) :
    Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => coarseStateOf R C p.1 Yt p.2 bad b := by
  classical
  unfold coarseStateOf
  refine (MeasurableFibres.measurable_sigmaMk (β := fun Y : Finset (TorusSite n) => Y → CoarseLabel R.labels.Ω R.params.side)
    (coarseHull R.params.side R.range R.nextRange bad Yt C)).comp (Measurable.of_eval fun y => ?_)
  by_cases hy : (y : TorusSite n) ∈ storedBlocks R.params.side R.range bad Yt C
  · simp only [if_pos hy]
    exact measurable_inr.comp (CoarseMeasurability.measurable_blockConfigAt _ _ measurable_fst Yt measurable_snd bad b _)
  · simp only [if_neg hy]; exact measurable_const
theorem measurableSet_hotCore (a : Finset (TorusSite n)) :
    MeasurableSet {V : TorusField n | hotCoreSites R V = a} :=
  MeasurableFibres.measurableSet_predicate (torusHotSites R.params) (measurableSet_torusHotSites_eq R.params n)
    (fun H => thickening (2 * R.nextRange) H = a)
theorem measurable_stepImage :
    Measurable fun x : StepCaseState R (n * R.params.side) × StepOutcome R.params n => stepImage R x.1 x.2 := by
  refine WeightedResponses.measurable_stepOutcome_of_sections fun b bad => measurable_snd.prodMk ?_
  exact MeasurableFibres.measurable_of_countable_fibres (X := StepCaseState R (n * R.params.side) × TorusField n)
    (fun p => hotCoreSites R p.2) (fun a => measurable_snd (measurableSet_hotCore R a)) (fun C p =>
    coarseStateOf R C p.1.1 p.1.2.1 p.1.2.2 bad b) (fun C => MeasurableFibres.measurable_prod_sigma_of_forall fun Y =>
    (coarseStateOf_measurable R C bad Y b).comp measurable_fst)
theorem measurable_caseInput (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) :
    Measurable fun p : TorusField n × TorusField (n * R.params.side) × (Yt → R.labels.Ω) =>
      (((p.2.1, ⟨Yt, p.2.2⟩), b, p.1, bad) : StepCaseState R (n * R.params.side) × StepOutcome R.params n) :=
  ((measurable_fst.comp measurable_snd).prodMk
    ((MeasurableFibres.measurable_sigmaMk (β := fun Y : Finset (TorusSite (n * R.params.side)) => Y → R.labels.Ω) Yt).comp
      (measurable_snd.comp measurable_snd))).prodMk
    (measurable_const.prodMk (measurable_fst.prodMk measurable_const))
end CoarseState
theorem measurableNextStageState_holds : MeasurableNextStageState := by
  exact @fun ℓ _ T s n _ => measurable_stepImage (T.stage s).toStepSetup (n := n)
end YangMills.Construction.FreeEnergiesOfTheFlow
namespace YangMills.Construction.FreeEnergies
open YangMills.Construction.TorusLumps YangMills.Construction.TorusFields YangMills.Construction.WeightedResponses
def completedObservablesBounded : Prop :=
  ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (T : StageTower ℓ) (al : ℕ → ℝ) (s n : ℕ) [NeZero n],
    (∀ h : PlaquetteWeight (fineSide ℓ.side s n), Measurable (completedObservable T al s n h) ∧
      ∃ C : ℝ, ∀ u, |completedObservable T al s n h u| ≤ C) ∧
    ∀ (x a : ℝ) (h : PlaquetteWeight (fineSide ℓ.side (s + 1) n)),
      (Measurable fun p : TorusField (n * ℓ.side) × StepOutcome ℓ n => stepSourceTerm ℓ x a s h p.1 p.2) ∧
        ∃ C : ℝ, ∀ W d, |stepSourceTerm ℓ x a s h W d| ≤ C
end YangMills.Construction.FreeEnergies
noncomputable section
open MeasureTheory
namespace YangMills.Construction.FreeEnergies
open TorusFields TorusLumps StepCosts WeightedResponses StepSettings
section Samples
variable {ℓ : StepParameters}
def bondSourceCoeff (ℓ : StepParameters) (al : ℝ) (s : ℕ) {n : ℕ} [NeZero n]
    (h : PlaquetteWeight (fineSide ℓ.side (s + 1) n)) (c : TorusBond n) : ℝ :=
  ℓ.coupling / 2 * al * (blockMean ℓ.side (s + 1) n c.1 h + blockMean ℓ.side (s + 1) n (c.1 + unitStep n c.2) h)
theorem stepSourceTerm_eq_sum (x al : ℝ) (s : ℕ) {n : ℕ} [NeZero n]
    (h : PlaquetteWeight (fineSide ℓ.side (s + 1) n)) (W : TorusField (n * ℓ.side)) (d : StepOutcome ℓ n) :
    stepSourceTerm ℓ x al s h W d = ∑ c : TorusBond n, bondSourceCoeff ℓ al s h c * bondScore ℓ x W d.2.1 d.1 c := by
  unfold stepSourceTerm bondSourceCoeff
  rw [StateLaws.sum_mul_sum_bond_ends (fun Y => blockMean ℓ.side (s + 1) n Y h)
    (fun c => bondScore ℓ x W d.2.1 d.1 c), Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring
private theorem measurable_stepSourceTerm (hSc : BondScoreProperties) (hf : ℓ.Admissible) (x al : ℝ) (s : ℕ)
    {n : ℕ} [NeZero n] (h : PlaquetteWeight (fineSide ℓ.side (s + 1) n)) :
    Measurable fun p : TorusField (n * ℓ.side) × StepOutcome ℓ n => stepSourceTerm ℓ x al s h p.1 p.2 := by
  refine WeightedResponses.measurable_stepOutcome_of_sections fun b bad => ?_
  have e : (fun p : TorusField (n * ℓ.side) × TorusField n => stepSourceTerm ℓ x al s h p.1 (b, p.2, bad)) =
      fun p => ∑ c : TorusBond n, bondSourceCoeff ℓ al s h c * bondScore ℓ x p.1 p.2 b c := funext fun p =>
    stepSourceTerm_eq_sum x al s h p.1 (b, p.2, bad)
  exact e.symm ▸ Finset.measurable_sum _ fun c _ => ((hSc ℓ hf x n b c).2.2.2).const_mul _
private theorem abs_stepSourceTerm_le (hSc : BondScoreProperties) (hf : ℓ.Admissible) (x al : ℝ) (s : ℕ)
    {n : ℕ} [NeZero n] (h : PlaquetteWeight (fineSide ℓ.side (s + 1) n))
    (W : TorusField (n * ℓ.side)) (d : StepOutcome ℓ n) :
    |stepSourceTerm ℓ x al s h W d| ≤ ∑ c : TorusBond n, |bondSourceCoeff ℓ al s h c| * 2 := by
  rw [stepSourceTerm_eq_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hSc ℓ hf x n d.1 c).2.2.1 W d.2.1) (abs_nonneg _)
private theorem sourceTerm_measurable_bounded (hSc : BondScoreProperties) (hf : ℓ.Admissible) (T : StageTower ℓ)
    (al : ℕ → ℝ) (s n : ℕ) [NeZero n] (h : PlaquetteWeight (fineSide ℓ.side (s + 1) n)) :
    Measurable (sourceTerm T al s n h) ∧ ∃ C : ℝ, ∀ u, |sourceTerm T al s n h u| ≤ C := by
  let pull : MarkedSample ℓ (s + 1) n → TorusField (n * ℓ.side) × StepOutcome ℓ n :=
    fun u => (topField ℓ s (n * ℓ.side) u.1, u.2)
  let g : TorusField (n * ℓ.side) × StepOutcome ℓ n → ℝ :=
    fun p => stepSourceTerm ℓ (T.stage s).coupling (al s) s h p.1 p.2
  change Measurable (g ∘ pull) ∧ ∃ C : ℝ, ∀ u, |(g ∘ pull) u| ≤ C
  have htop : Measurable fun u : MarkedSample ℓ (s + 1) n => topField ℓ s (n * ℓ.side) u.1 :=
    (MarkedSample.measurable_topField ℓ s (n * ℓ.side)).comp measurable_fst
  have hpull : Measurable pull := htop.prodMk measurable_snd
  have hg : Measurable g := measurable_stepSourceTerm hSc hf (T.stage s).coupling (al s) s h
  exact ⟨hg.comp hpull, ∑ c : TorusBond n, |bondSourceCoeff ℓ (al s) s h c| * 2,
    fun u => abs_stepSourceTerm_le hSc hf (T.stage s).coupling (al s) s h (pull u).1 (pull u).2⟩
private theorem cumulativeSource_measurable_bounded (hSc : BondScoreProperties) (hf : ℓ.Admissible)
    (T : StageTower ℓ) (al : ℕ → ℝ) (s : ℕ) : ∀ (n : ℕ) [NeZero n] (h : PlaquetteWeight (fineSide ℓ.side s n)),
      Measurable (cumulativeSource T al s n h) ∧ ∃ C : ℝ, ∀ u, |cumulativeSource T al s n h u| ≤ C := by
  induction s with
  | zero =>
    exact @fun n _ h => ⟨measurable_const, 0, fun _ => by simp [cumulativeSource]⟩
  | succ s ih =>
    intro n _ h; obtain ⟨hm1, C₁, hC₁⟩ := ih (n * ℓ.side) h
    obtain ⟨hm2, C₂, hC₂⟩ := sourceTerm_measurable_bounded hSc hf T al s n h
    have hm : Measurable fun u : MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n =>
        cumulativeSource T al s (n * ℓ.side) h u.1 :=
      hm1.comp measurable_fst
    refine ⟨hm.add hm2, C₁ + C₂, fun u => ?_⟩
    · show |cumulativeSource T al s (n * ℓ.side) h u.1 + sourceTerm T al s n h u| ≤ _
      exact (abs_add_le _ _).trans (add_le_add (hC₁ _) (hC₂ _))
end Samples
theorem completedObservablesBounded_holds (hSc : BondScoreProperties) : completedObservablesBounded := by
  refine @fun ℓ hf T al s n _ => ⟨fun h => ?_, fun x a h => ⟨measurable_stepSourceTerm hSc hf x a s h,
    _, abs_stepSourceTerm_le hSc hf x a s h⟩⟩
  obtain ⟨hm, C, hC⟩ := cumulativeSource_measurable_bounded hSc hf T al s n h
  have hc := StateLaws.continuous_curvatureObservable h
  obtain ⟨C', hC'⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨(hc.measurable.comp (_root_.YangMills.Construction.StateLaws.measurable_bottomField s n)).add hm, C' + C, fun u => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ (hC u))
  have := hC' (bottomField ℓ s n u) (Set.mem_univ _); simpa only [Real.norm_eq_abs] using! this
end YangMills.Construction.FreeEnergies
end
open MeasureTheory ProbabilityTheory Filter
namespace YangMills.Construction.FreeEnergies
open TorusFields TorusLumps StepSettings StepGas StepCosts WeightedResponses ResponseInTheExpansion
open scoped Classical
section Levels
variable {ℓ : StepParameters}
theorem stageState_fst (T : StageTower ℓ) (s n : ℕ) [NeZero n] (a : MarkedSample ℓ s n) :
    (stageState T s n a).1 = topField ℓ s n a := WeightedResponses.MarkedSample.stageState_fst T s n a
theorem weightSupportSites_fineWeight (L : ℕ) [NeZero L] (f : FinePlaquetteFunction) {t s : ℕ} (ht : t = s) (m : ℕ) [NeZero m] :
    weightSupportSites L t m (fineWeight f (fineSide L t m)) = functionSites L f s m := by subst ht; rfl
theorem stepSourceTerm_eq {T : StageTower ℓ} (S : ScoredStageTower T) (f : FinePlaquetteFunction) {s : ℕ}
    (ht : (T.stage s).depth = s) (n : ℕ) [NeZero n] (V : TorusField n) (W : TorusField (n * ℓ.side))
    (bad : Finset (TorusBond (n * ℓ.side))) (b : BaseChoice ℓ.side n) :
    stepSourceTerm ℓ (T.stage s).coupling (S.coeffs s) s (fineWeight f _) W (b, V, bad) =
      ℓ.coupling / 2 * (S.setup s).coeff * ∑ Y ∈ weightSupportSites ℓ.side ((T.stage s).depth + 1) n (fineWeight f _),
        blockMean ℓ.side ((T.stage s).depth + 1) n Y (fineWeight f _) * blockBondScores (R := (T.stage s).toStepSetup) W V b Y := by
  let g := blockBondScores (R := (T.stage s).toStepSetup) W V b
  let total (u : ℕ) := ∑ Y ∈ weightSupportSites ℓ.side (u + 1) n (fineWeight f _),
    blockMean ℓ.side (u + 1) n Y (fineWeight f _) * g Y
  change ℓ.coupling / 2 * (S.setup s).coeff * (∑ Y : TorusSite n, blockMean ℓ.side (s + 1) n Y (fineWeight f _) * g Y) =
    ℓ.coupling / 2 * (S.setup s).coeff * total (T.stage s).depth
  rw [congrArg total ht]; refine congrArg (ℓ.coupling / 2 * (S.setup s).coeff * ·) ?_
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun Y _ hY => ?_
  rw [show blockMean ℓ.side (s + 1) n Y (fineWeight f _) = 0 by
    by_contra hne
    exact hY (StateLaws.mem_weightSupportSites_of_blockMean_ne_zero ℓ.side (s + 1) n Y _ hne), zero_mul]
end Levels
section Core
variable {Tb₀ : RenormalizationStepParameters.ParameterAssignment} {y₀ : ℝ}
local notation "ℓ" => (Tb₀.stepParameters y₀)
variable {T : StageTower (Tb₀.stepParameters y₀)}
private theorem fittedResponse_zero {S : ScoredStageTower T} {β : ℝ} {tp : ℕ} (hF : S.ControlledFlow β tp)
    (f : FinePlaquetteFunction) (n : ℕ) [NeZero n]
    (q : StageState T 0 n) : fittedResponse S f 0 n q = curvatureObservable (fineWeight f n) q.1 := by
  have e : ∀ z : TorusSite n, centeredHullResponse (S.setup 0).cold (S.setup 0).hull n z q.1 q.2.1 q.2.2 (fineWeight f _) =
      siteResponse z q.1 (fineWeight f n) - siteResponse z (trivialField n) (fineWeight f n) := fun z => by
    unfold centeredHullResponse; rw [hF.hull_zero, hF.cold_zero]
  simp only [fittedResponse, functionSites, e]
  exact sum_centeredSiteResponse_eq_curvatureObservable (ℓ).side _ _

private theorem condExp_stageZero (hT : MarkedChainFacts) (hf : (ℓ).Admissible)
    {S : ScoredStageTower T} {β : ℝ} {tp n : ℕ} [NeZero n] (h : S.ControlledFlow β tp)
    (F : MarkedSample ℓ 0 n → ℝ) (hF : Continuous fun W : TorusField n => F W) :
    (markedSampleLaw T β 0 n)[F | stageSigma T 0 n] = F := by
  obtain ⟨hμ, hle, -⟩ := hT ℓ hf hf.depth_lt T h.isCutoff_bottom h.marksMeasurable β (fun _ => 0) 0 n
  have hp : IsProbabilityMeasure (wilsonLaw β n) := hμ
  have hm : Measurable fun q : StageState T 0 n => F q.1 := hF.measurable.comp measurable_fst
  have hs : StronglyMeasurable[stageSigma T 0 n] F := (hm.comp (comap_measurable (stageState T 0 n))).stronglyMeasurable
  have hi : Integrable (fun W : TorusField n => F W) (wilsonLaw β n) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact condExp_of_stronglyMeasurable hle hs hi

private theorem completedCentered_zero (S : ScoredStageTower T) (f : FinePlaquetteFunction)
    (n : ℕ) [NeZero n] (W : TorusField n) : completedCentered S f 0 n W = curvatureObservable (fineWeight f n) W := by
  exact (sub_zero (curvatureObservable (fineWeight f n) W + 0)).trans (add_zero _)

theorem conditionalProduct_zero (hT : MarkedChainFacts) (hf : (ℓ).Admissible)
    {S : ScoredStageTower T} {β : ℝ} {tp k : ℕ} (h : S.ControlledFlow β tp)
    (f : Fin k → FinePlaquetteFunction) (I : Finset (Fin k)) (n : ℕ) [NeZero n] (u : MarkedSample ℓ 0 n) :
    conditionalProduct S β f I 0 n u = ∏ i ∈ I, fittedResponse S (f i) 0 n (stageState T 0 n u) := by
  have hc (i) : Continuous (fun W : TorusField n => completedCentered S (f i) 0 n W) := by
    simp_rw [completedCentered_zero]; exact StateLaws.continuous_curvatureObservable _
  unfold conditionalProduct
  rw [condExp_stageZero (n := n) hT hf h (fun u => ∏ i ∈ I, completedCentered S (f i) 0 n u)
    (continuous_finsetProd I fun i _ => hc i)]
  exact Finset.prod_congr rfl fun i _ =>
    (completedCentered_zero S (f i) n u).trans (fittedResponse_zero h (f i) n (stageState T 0 n u)).symm

variable (hSt : StageStatesMeasurableStatement) (hB : completedObservablesBounded)
  (hT : MarkedChainFacts) (hPast : FreeEnergiesOfTheFlow.MarkovPropertyOfStageStates)
include hT in
theorem fittedIsConditionalMean_zero {S : ScoredStageTower T} {β : ℝ} {tp : ℕ} (hF : StageFacts S β tp)
    (f : FinePlaquetteFunction) (n : ℕ) [NeZero n] : FittedIsConditionalMean S β f 0 n := by
  have hfm : Measurable (fittedResponse S f 0 n) := by
    have e : fittedResponse S f 0 n = fun q => curvatureObservable (fineWeight f n) q.1 :=
      funext (fittedResponse_zero hF.flow f n)
    rw [e]; exact (StateLaws.continuous_curvatureObservable _).measurable.comp measurable_fst
  refine ⟨⟨fittedResponse S f 0 n, hfm, fun _ _ _ _ => rfl, Filter.Eventually.of_forall fun _ => rfl⟩, ?_⟩
  have hc : Continuous (fun W : TorusField n => completedCentered S f 0 n W) := by
    simp_rw [completedCentered_zero]; exact StateLaws.continuous_curvatureObservable _
  rw [condExp_stageZero (n := n) hT hF.fit hF.flow (completedCentered S f 0 n) hc]
  exact Filter.Eventually.of_forall fun a =>
    (fittedResponse_zero hF.flow f n (stageState T 0 n a)).trans (completedCentered_zero S f n a).symm
noncomputable def liveFittedResponse (S : ScoredStageTower T) (f : FinePlaquetteFunction) (s n : ℕ) [NeZero n]
    (q : StageState T s n) : ℝ :=
  ∑ z ∈ functionSites (ℓ).side f s n,
    ((if IsLiveState ℓ (T.stage s).coupling (T.stage s).labelWeight q.1 q.2.1 q.2.2 then
      (S.setup s).hull n z q.1 q.2.1 q.2.2 (fineWeight f _) else 0) -
      (S.setup s).cold n z (trivialField n) (fineWeight f _))
theorem liveFittedResponse_of_live (S : ScoredStageTower T) (f : FinePlaquetteFunction) {s n : ℕ} [NeZero n]
    {q : StageState T s n} (hl : IsLiveState ℓ (T.stage s).coupling (T.stage s).labelWeight q.1 q.2.1 q.2.2) :
    liveFittedResponse S f s n q = fittedResponse S f s n q := by
  unfold liveFittedResponse fittedResponse centeredHullResponse
  exact Finset.sum_congr rfl fun z _ => by rw [if_pos hl]
theorem caseMean_eq_fittedResponse_of_ground {S : ScoredStageTower T} {β : ℝ} {tp : ℕ} (hF : StageFacts S β tp)
    (f : FinePlaquetteFunction) {s : ℕ} (hs : s < tp) (n : ℕ) [NeZero n] (V : TorusField n)
    (q : CoarseState (T.stage s).toStepSetup n) (hG : (hotCaseGround (T.stage s).toStepSetup V q).IsCanonicalGround) :
    caseMean (T.stage s).toStepSetup (hotCoreSites (T.stage s).toStepSetup V) V q
    (centeredSupportResponse (S.setup s) V (fineWeight f _)) = fittedResponse S f (s + 1) n (V, q) := by
  refine (((hF.variable_mean s hs n (fineWeight f _)).1 _ hG).2 :).trans ?_
  have ht1 : (T.stage s).depth + 1 = s + 1 := by rw [T.stage_depth_of_zero hF.flow.startsAtWilson.depth_eq s]
  unfold fittedResponse; refine (Finset.sum_congr (weightSupportSites_fineWeight (ℓ).side f ht1 n) fun Y _ => ?_)
  unfold centeredHullResponse; rw [hF.flow.hull_succ s hs, hF.flow.cold_succ s hs]; rfl
end Core
end YangMills.Construction.FreeEnergies
