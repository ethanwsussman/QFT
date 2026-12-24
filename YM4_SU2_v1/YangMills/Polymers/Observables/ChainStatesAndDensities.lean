import YangMills.Polymers.Observables.JointLawOfTheChain
import YangMills.Polymers.Contours.FactorsOfAStep
import YangMills.Polymers.Contours.LabelDataOfAStep
import YangMills.Polymers.Observables.CurvatureOnTheBareTorus
noncomputable section
open MeasureTheory
open ProbabilityTheory

namespace YangMills.Construction.WeightedResponses
open TorusFields TorusLumps StepCosts BlockAverages
def StepTransitionDensityBounds : Prop := ∀ (p : StepParameters) (x : ℝ) (n : ℕ) [NeZero n],
    (∀ b : BaseChoice p.side n, Measurable fun q : TorusField (n * p.side) × TorusField n =>
    stepTransitionDensity p x q.1 b q.2) ∧ ∃ C : ℝ, ∀ (W : TorusField (n * p.side)) (b : BaseChoice p.side n)
    (V : TorusField n), 0 ≤ stepTransitionDensity p x W b V ∧ stepTransitionDensity p x W b V ≤ C
theorem averagedKernel_eq_sum_transition {p : StepParameters} {n : ℕ} [NeZero n] (x : ℝ)
    (W : TorusField (n * p.side)) (V : TorusField n) : averagedKernel p x (readAtLevel (stepBlockFrame p.side n) 0 W)
    (readAtLevel (stepBlockFrame p.side n) 1 V) = ∑ b : BaseChoice p.side n, stepTransitionDensity p x W b V := by
  classical
  unfold averagedKernel stepTransitionDensity
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
theorem sum_integral_weightedStepTransitionDensity_eq (hS : StepTransitionDensityBounds)
    {p : StepParameters} {n : ℕ} [NeZero n] (x : ℝ) (W : TorusField (n * p.side))
    {G : TorusField n → ℝ} (hG : Measurable G) (hb : ∃ M : ℝ, ∀ V, |G V| ≤ M) :
    ∑ b : BaseChoice p.side n, ∫ V, G V * stepTransitionDensity p x W b V ∂(fieldHaar n) =
      ∫ V, G V * averagedKernel p x (readAtLevel (stepBlockFrame p.side n) 0 W)
        (readAtLevel (stepBlockFrame p.side n) 1 V) ∂(fieldHaar n) := by
  obtain ⟨C, hC⟩ := (hS p x n).2; obtain ⟨M, hM⟩ := hb
  have hint (b : BaseChoice p.side n) : Integrable (fun V => G V * stepTransitionDensity p x W b V) (fieldHaar n) := by
    refine Integrable.of_bound (hG.mul (((hS p x n).1 b).comp measurable_prodMk_left)).aestronglyMeasurable (M * C)
      (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hC W b V).1]
    exact mul_le_mul (hM V) (hC W b V).2 (hC W b V).1 ((abs_nonneg (G (trivialField n))).trans (hM _))
  rw [← integral_finsetSum _ fun b _ => hint b]; simp only [averagedKernel_eq_sum_transition, Finset.mul_sum]

open TorusFields TorusLumps StepSettings StepCosts
variable {ℓ : TorusLumps.StepParameters}
structure ChainStage (ℓ : TorusLumps.StepParameters) where
  depth : ℕ
  coupling : ℝ
  nextCoupling : ℝ
  functional : TorusFunctional
  density : LocalDensity
  labels : LabelSpace
  labelWeight : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → ℝ
  clusterFactor : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → Finset (TorusSite n) → ℝ
  siteDensity : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → ℝ
  anchorRadius : ℝ
  barrierFn : ℝ → ℝ
@[reducible] def ChainStage.toStepSetup (c : ChainStage ℓ) : StepSetup := ⟨ℓ, c.depth, c.coupling, c.nextCoupling,
    c.functional, c.density, c.labels, c.labelWeight, c.clusterFactor, c.siteDensity, c.anchorRadius, c.barrierFn⟩
def ChainStage.next (c : ChainStage ℓ) (h : ClusterExpansionOfAStep.CoarseLabelFacts c.toStepSetup) (x'' : ℝ) (f' : LocalDensity)
    (φ' : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → CoarseLabel c.labels.Ω ℓ.side) → ℝ) :
    ChainStage ℓ where
  depth := c.depth + 1
  coupling := c.nextCoupling
  nextCoupling := x''
  functional := kernelImage ℓ c.coupling c.functional
  density := f'
  labels := ClusterExpansionOfAStep.coarseLabelSpace c.toStepSetup h
  labelWeight := coarseWeightExpansion c.toStepSetup
  clusterFactor := coarseFactorExpansion c.toStepSetup
  siteDensity := φ'
  anchorRadius := c.anchorRadius
  barrierFn := c.barrierFn
structure StageTower (ℓ : TorusLumps.StepParameters) where
  base : ChainStage ℓ
  basePoint : base.labels.Ω
  couplings : ℕ → ℝ
  densities : ℕ → LocalDensity
  siteDensities : (R : StepSetup) → (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) →
    (Y → CoarseLabel R.labels.Ω R.params.side) → ℝ
  labelFacts : ClusterExpansionOfAStep.CoarseLabelsStandard
  two_le_side : 2 ≤ ℓ.side
def StageTower.stage (T : StageTower ℓ) : ℕ → ChainStage ℓ
  | 0 => T.base
  | t + 1 => (T.stage t).next (T.labelFacts _ T.two_le_side) (T.couplings t) (T.densities t)
      (T.siteDensities (T.stage t).toStepSetup)
theorem StageTower.stage_depth_eq_add (T : StageTower ℓ) : ∀ u, (T.stage u).depth = T.base.depth + u
  | 0 => rfl
  | u + 1 => congrArg Nat.succ (T.stage_depth_eq_add u)
theorem StageTower.stage_depth_of_zero (T : StageTower ℓ) (h : T.base.depth = 0) (u : ℕ) :
    (T.stage u).depth = u := by rw [T.stage_depth_eq_add, h, Nat.zero_add]
theorem StageTower.stage_anchorRadius_eq_base (T : StageTower ℓ) : ∀ t, (T.stage t).anchorRadius = T.base.anchorRadius
  | 0 => rfl
  | t + 1 => T.stage_anchorRadius_eq_base t
theorem StageTower.stage_barrierFn_eq_base (T : StageTower ℓ) : ∀ t, (T.stage t).barrierFn = T.base.barrierFn
  | 0 => rfl
  | t + 1 => T.stage_barrierFn_eq_base t
def BondSet (m : ℕ) : Type := Finset (TorusBond m)
instance bondSetMeasurableSpace (m : ℕ) : MeasurableSpace (BondSet m) := ⊤
instance (m : ℕ) : DiscreteMeasurableSpace (BondSet m) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance (m : ℕ) [NeZero m] : Fintype (BondSet m) := inferInstanceAs (Fintype (Finset (TorusBond m)))
def markLaw (R : StepSetup) {n : ℕ} [NeZero n] (W : TorusField (n * R.params.side)) (V : TorusField n)
    (bad : Finset (TorusBond (n * R.params.side))) : ℝ :=
  open Classical in
  if R.params.side ∣ n ∧ 64 ≤ n then
    if bad ⊆ markedBonds R (hotCoreSites R V) then markProduct R (hotCoreSites R V) V W bad else 0
  else if bad = ∅ then 1 else 0
abbrev _root_.YangMills.Construction.StepSettings.StepSetup.HasMeasurableMarkLaw
    (R : StepSetup) (n : ℕ) [NeZero n] : Prop := ∀ bad : Finset (TorusBond (n * R.params.side)),
    Measurable fun p : TorusField (n * R.params.side) × TorusField n => markLaw R p.1 p.2 bad
def StageTower.MarksMeasurable (T : StageTower ℓ) : Prop :=
  ∀ (s n : ℕ) [NeZero n] (bad : Finset (TorusBond (n * ℓ.side))),
    Measurable fun p : TorusField (n * ℓ.side) × TorusField n => markLaw (T.stage s).toStepSetup p.1 p.2 bad
abbrev StepOutcome (ℓ : TorusLumps.StepParameters) (n : ℕ) : Type :=
  BaseChoice ℓ.side n × TorusField n × BondSet (n * ℓ.side)
theorem measurable_stepOutcome_of_sections {X γ : Type} [MeasurableSpace X] [MeasurableSpace γ] {n : ℕ} [NeZero n]
    {f : X × StepOutcome ℓ n → γ} (h : ∀ (b : BaseChoice ℓ.side n) (bad : BondSet (n * ℓ.side)),
      Measurable fun p : X × TorusField n => f (p.1, (b, p.2, bad))) : Measurable f := by
  have h1 : Measurable fun z : (BaseChoice ℓ.side n × BondSet (n * ℓ.side)) × (X × TorusField n) =>
      f (z.2.1, (z.1.1, z.2.2, z.1.2)) :=
    measurable_from_prod_countable_right fun x => h x.1 x.2
  have h2 : Measurable fun u : X × StepOutcome ℓ n =>
      (((u.2.1, u.2.2.2), (u.1, u.2.2.1)) : (BaseChoice ℓ.side n × BondSet (n * ℓ.side)) × (X × TorusField n)) :=
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  exact h1.comp h2
def stepReferenceMeasure (ℓ : TorusLumps.StepParameters) (n : ℕ) [NeZero n] : Measure (StepOutcome ℓ n) :=
  (Measure.count : Measure (BaseChoice ℓ.side n)).prod
    ((fieldHaar n).prod (Measure.count : Measure (BondSet (n * ℓ.side))))
def stepOutcomeDensity (R : StepSetup) {n : ℕ} [NeZero n] (W : TorusField (n * R.params.side))
    (d : StepOutcome R.params n) : ℝ :=
  stepTransitionDensity R.params R.coupling W d.1 d.2.1 * markLaw R W d.2.1 d.2.2
theorem measurable_stepOutcomeDensity (R : StepSettings.StepSetup) {n : ℕ} [NeZero n]
    (hS : StepTransitionDensityBounds) (hB : R.HasMeasurableMarkLaw n) :
    Measurable fun p : TorusField (n * R.params.side) × StepOutcome R.params n => stepOutcomeDensity R p.1 p.2 := by
  let D (p : TorusField (n * R.params.side) × StepOutcome R.params n) := stepOutcomeDensity R p.1 p.2
  refine measurable_stepOutcome_of_sections (f := D) fun b bad => ?_
  change Measurable fun p : TorusField (n * R.params.side) × TorusField n =>
    stepTransitionDensity R.params R.coupling p.1 b p.2 * markLaw R p.1 p.2 bad
  exact ((hS R.params R.coupling n).1 b).mul (hB bad)
def MarkedSample (ℓ : TorusLumps.StepParameters) : ℕ → ℕ → Type
  | 0, n => TorusField n
  | s + 1, n => MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n
instance markedSampleMeasurableSpace (ℓ : TorusLumps.StepParameters) : (s n : ℕ) → MeasurableSpace (MarkedSample ℓ s n)
  | 0, n => inferInstanceAs (MeasurableSpace (TorusField n))
  | s + 1, n =>
    letI := markedSampleMeasurableSpace ℓ s (n * ℓ.side)
    inferInstanceAs (MeasurableSpace (MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n))
def topField (ℓ : TorusLumps.StepParameters) : (s n : ℕ) → MarkedSample ℓ s n → TorusField n
  | 0, _, W => W
  | _ + 1, _, u => u.2.2.1
def bottomField (ℓ : TorusLumps.StepParameters) : (s n : ℕ) → MarkedSample ℓ s n → TorusField (fineSide ℓ.side s n)
  | 0, _, W => W
  | s + 1, n, u => bottomField ℓ s (n * ℓ.side) u.1
def markedSampleLaw (T : StageTower ℓ) (β : ℝ) : (s n : ℕ) → [NeZero n] → Measure (MarkedSample ℓ s n)
  | 0, n, _ => wilsonLaw β n
  | s + 1, n, _ =>
    letI := markedSampleMeasurableSpace ℓ s (n * ℓ.side)
    ((markedSampleLaw T β s (n * ℓ.side)).prod (stepReferenceMeasure ℓ n)).withDensity fun u =>
      ENNReal.ofReal (stepOutcomeDensity (T.stage s).toStepSetup (topField ℓ s (n * ℓ.side) u.1) u.2)
abbrev StageState (T : StageTower ℓ) (s n : ℕ) : Type :=
  TorusField n × (Σ Y : Finset (TorusSite n), (Y → (T.stage s).labels.Ω))
def stageState (T : StageTower ℓ) : (s n : ℕ) → [NeZero n] → MarkedSample ℓ s n → StageState T s n
  | 0, _, _, W => (W, ⟨thickening (2 * clusterRange T.base.coupling) (torusHotSites ℓ W), fun _ => T.basePoint⟩)
  | s + 1, n, _, u =>
    (u.2.2.1, coarseStateOf (T.stage s).toStepSetup (hotCoreSites (T.stage s).toStepSetup u.2.2.1)
      (stageState T s (n * ℓ.side) u.1).1 (stageState T s (n * ℓ.side) u.1).2.1
      (stageState T s (n * ℓ.side) u.1).2.2 u.2.2.2 u.2.1)
@[reducible] def stageSigma (T : StageTower ℓ) (s n : ℕ) [NeZero n] : MeasurableSpace (MarkedSample ℓ s n) :=
  MeasurableSpace.comap (stageState T s n) inferInstance
def stepSourceTerm (ℓ : TorusLumps.StepParameters) (x al : ℝ) (s : ℕ) {n : ℕ} [NeZero n]
    (h : PlaquetteWeight (fineSide ℓ.side (s + 1) n)) (W : TorusField (n * ℓ.side)) (d : StepOutcome ℓ n) : ℝ :=
  ℓ.coupling / 2 * al * ∑ Y : TorusSite n, blockMean ℓ.side (s + 1) n Y h *
    ∑ i : Fin 4, (bondScore ℓ x W d.2.1 d.1 (Y, i) + bondScore ℓ x W d.2.1 d.1 (Y - TorusFields.unitStep n i, i))
def sourceTerm (T : StageTower ℓ) (al : ℕ → ℝ) (s n : ℕ) [NeZero n] (h : PlaquetteWeight (fineSide ℓ.side (s + 1) n))
    (u : MarkedSample ℓ (s + 1) n) : ℝ :=
  stepSourceTerm ℓ (T.stage s).coupling (al s) s h (topField ℓ s (n * ℓ.side) u.1) u.2
namespace MarkedSample
theorem measurable_topField (ℓ : TorusLumps.StepParameters) : ∀ (s n : ℕ), Measurable (topField ℓ s n)
  | 0, _ => measurable_id
  | _ + 1, _ => measurable_fst.comp (measurable_snd.comp measurable_snd)
theorem measurable_bottomField (ℓ : TorusLumps.StepParameters) : ∀ (s n : ℕ), Measurable (bottomField ℓ s n)
  | 0, _ => measurable_id
  | s + 1, n => by
      let _ := markedSampleMeasurableSpace ℓ s (n * ℓ.side)
      exact (measurable_bottomField ℓ s (n * ℓ.side)).comp measurable_fst
theorem stageState_fst (T : StageTower ℓ) :
    ∀ (s n : ℕ) [NeZero n] (u : MarkedSample ℓ s n), (stageState T s n u).1 = topField ℓ s n u
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl
end MarkedSample
end YangMills.Construction.WeightedResponses
