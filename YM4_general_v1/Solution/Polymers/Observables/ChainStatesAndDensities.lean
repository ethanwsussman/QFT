import Solution.Polymers.Contours.TheFlowIsTheLawOfTheChain  import Solution.Polymers.Observables.CurvatureOnTheBareTorus  set_option autoImplicit false
noncomputable section  open MeasureTheory ProbabilityTheory  namespace YangMills.Construction.WeightedResponses  open TorusFields TorusLumps StepCosts TorusFields TorusLumps StepSettings StepCosts  variable {ℓ : TorusLumps.StepParameters}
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
@[reducible] def ChainStage.toStepSetup (c : ChainStage ℓ) : StepSetup := ⟨ℓ, c.depth, c.coupling, c.nextCoupling, c.functional, c.density, c.labels, c.labelWeight, c.clusterFactor, c.siteDensity, c.anchorRadius, c.barrierFn⟩
def ChainStage.next (c : ChainStage ℓ) (h : ClusterExpansionOfAStep.CoarseLabelFacts c.toStepSetup) (x'' : ℝ) (f' : LocalDensity) (φ' : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → CoarseLabel c.labels.Ω ℓ.side) → ℝ) : ChainStage ℓ := ⟨c.depth + 1, c.nextCoupling, x'', kernelImage ℓ c.coupling c.functional, f', ClusterExpansionOfAStep.coarseLabelSpace c.toStepSetup h, coarseWeightExpansion c.toStepSetup, coarseFactorExpansion c.toStepSetup, φ', c.anchorRadius, c.barrierFn⟩
structure StageTower (ℓ : TorusLumps.StepParameters) where
  base : ChainStage ℓ
  basePoint : base.labels.Ω
  couplings : ℕ → ℝ
  densities : ℕ → LocalDensity
  siteDensities : (R : StepSetup) → (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → CoarseLabel R.labels.Ω R.params.side) → ℝ
  labelFacts : ClusterExpansionOfAStep.CoarseLabelsStandard
  two_le_side : 2 ≤ ℓ.side
def StageTower.stage (T : StageTower ℓ) : ℕ → ChainStage ℓ
  | 0 => T.base
  | t + 1 => (T.stage t).next (T.labelFacts _ T.two_le_side) (T.couplings t) (T.densities t)
      (T.siteDensities (T.stage t).toStepSetup)
def BondSet (m : ℕ) : Type := Finset (TorusBond m)
instance bondSetMeasurableSpace (m : ℕ) : MeasurableSpace (BondSet m) := ⊤
instance (m : ℕ) : DiscreteMeasurableSpace (BondSet m) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance (m : ℕ) [NeZero m] : Fintype (BondSet m) := inferInstanceAs (Fintype (Finset (TorusBond m)))
abbrev StepOutcome (ℓ : TorusLumps.StepParameters) (n : ℕ) : Type := BaseChoice ℓ.side n × TorusField n × BondSet (n * ℓ.side)
def stepReferenceMeasure (ℓ : TorusLumps.StepParameters) (n : ℕ) [NeZero n] : Measure (StepOutcome ℓ n) := (Measure.count : Measure (BaseChoice ℓ.side n)).prod ((fieldHaar n).prod (Measure.count : Measure (BondSet (n * ℓ.side))))
def MarkedSample (ℓ : TorusLumps.StepParameters) : ℕ → ℕ → Type
  | 0, n => TorusField n
  | s + 1, n => MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n
instance markedSampleMeasurableSpace (ℓ : TorusLumps.StepParameters) : (s n : ℕ) → MeasurableSpace (MarkedSample ℓ s n)
  | 0, n => inferInstanceAs (MeasurableSpace (TorusField n))
  | s + 1, n =>
    letI := markedSampleMeasurableSpace ℓ s (n * ℓ.side)
    inferInstanceAs (MeasurableSpace (MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n))
abbrev StageState (T : StageTower ℓ) (s n : ℕ) : Type := TorusField n × (Σ Y : Finset (TorusSite n), (Y → (T.stage s).labels.Ω))
def stageState (T : StageTower ℓ) : (s n : ℕ) → [NeZero n] → MarkedSample ℓ s n → StageState T s n
  | 0, _, _, W => (W, ⟨thickening (2 * clusterRange T.base.coupling) (torusHotSites ℓ W), fun _ => T.basePoint⟩)
  | s + 1, n, _, u => (u.2.2.1, coarseStateOf (T.stage s).toStepSetup (hotCoreSites (T.stage s).toStepSetup u.2.2.1) (stageState T s (n * ℓ.side) u.1).1 (stageState T s (n * ℓ.side) u.1).2.1 (stageState T s (n * ℓ.side) u.1).2.2 u.2.2.2 u.2.1)
@[reducible] def stageSigma (T : StageTower ℓ) (s n : ℕ) [NeZero n] : MeasurableSpace (MarkedSample ℓ s n) := MeasurableSpace.comap (stageState T s n) inferInstance
