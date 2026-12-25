import Solution.Ultraviolet.MarkedExpansions.UVCompactWalks
noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG  open scoped Classical  open MeasureTheory Set Construction TorusFields Blocking  open TorusLumps (BlockOffset BlockBond BlockShape WithNone storedOffsets storedBonds ShapeLabelData valuesOn valuesOn_embedding valuesOn_eq range_valuesOn inrEmbedding standardBorelSpace_of_measurableEquiv standardBorelSpace_sum_unit StepParameters parentBlock clusterRange)  variable {S : SimpleModel}  section
structure BlockLabels (S : SimpleModel) (Ω : Type) (L : ℕ) where
  isCore : Bool
  badBond : BlockBond L → Bool
  siteLabel : BlockOffset L → WithNone Ω
  basePoint : BlockOffset L
  linkValue : BlockBond L → WithNone S.D.G
abbrev CoarseLabel (S : SimpleModel) (Ω : Type) (L : ℕ) : Type := WithNone (BlockLabels S Ω L)
def BlockLabels.toProd {Ω : Type} {L : ℕ} (s : BlockLabels S Ω L) : Bool × (BlockBond L → Bool) × (BlockOffset L → WithNone Ω) × BlockOffset L × (BlockBond L → WithNone S.D.G) := (s.isCore, s.badBond, s.siteLabel, s.basePoint, s.linkValue)
def BlockLabels.ofProd {Ω : Type} {L : ℕ} (p : Bool × (BlockBond L → Bool) × (BlockOffset L → WithNone Ω) × BlockOffset L × (BlockBond L → WithNone S.D.G)) : BlockLabels S Ω L := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
instance instMeasurableSpaceBlockData {Ω : Type} [MeasurableSpace Ω] {L : ℕ} : MeasurableSpace (BlockLabels S Ω L) := MeasurableSpace.comap BlockLabels.toProd inferInstance
variable {Ω : Type} {L : ℕ}
def BlockLabels.shape (s : BlockLabels S Ω L) : BlockShape L := (s.isCore, s.badBond, Finset.univ.filter (fun o => s.siteLabel o ≠ Sum.inl ()), s.basePoint, Finset.univ.filter fun c => s.linkValue c ≠ Sum.inl ())
def labelShape (l : CoarseLabel S Ω L) : Option (BlockShape L) := match l with
  | Sum.inl _ => none
  | Sum.inr s => some s.shape
def markOfShape (sh : BlockShape L) (a : sh.2.2.1 → Ω) (g : sh.2.2.2.2 → S.D.G) : BlockLabels S Ω L where
  isCore := sh.1
  badBond := sh.2.1
  siteLabel := fun o => if h : o ∈ sh.2.2.1 then Sum.inr (a ⟨o, h⟩) else Sum.inl ()
  basePoint := sh.2.2.2.1
  linkValue := fun c => if h : c ∈ sh.2.2.2.2 then Sum.inr (g ⟨c, h⟩) else Sum.inl ()
def labelOfShape : (sh : Option (BlockShape L)) → (storedOffsets sh → Ω) × (storedBonds sh → S.D.G) → CoarseLabel S Ω L
  | none, _ => Sum.inl ()
  | some sh, q => Sum.inr (markOfShape sh q.1 q.2)
def shapeMeasure (S : SimpleModel) [MeasurableSpace Ω] (μ : Measure Ω) (sh : Option (BlockShape L)) := (Measure.pi fun _ : storedOffsets sh => μ).prod (Measure.pi fun _ : storedBonds sh => S.D.haar)
/-- Partition the coarse label law by the discrete shape. Only the occupied sites and stored links carry continuous variables. -/ def coarseLabelMeasure (S : SimpleModel) [MeasurableSpace Ω] (μ : Measure Ω) (L : ℕ) : Measure (CoarseLabel S Ω L) := Measure.sum fun sh : Option (BlockShape L) => (shapeMeasure S μ sh).map (labelOfShape sh)
abbrev ShapeLinkData (S : SimpleModel) {L : ℕ} {Y : Type} (σ : Y → Option (BlockShape L)) : Type := (Σ y, storedBonds (σ y)) → S.D.G
def labelsOfShapes {Y : Type} (σ : Y → Option (BlockShape L)) (q : ShapeLabelData Ω σ × ShapeLinkData S σ) : Y → CoarseLabel S Ω L := fun y => labelOfShape (σ y) (fun o => q.1 ⟨y, o⟩, fun c => q.2 ⟨y, c⟩)
def CoarseLabelMeasureByShapes (S : SimpleModel) : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (L : ℕ), SigmaFinite (coarseLabelMeasure S μ L) ∧ (StandardBorelSpace Ω → StandardBorelSpace (CoarseLabel S Ω L)) ∧ ∀ (Y : Type) [Fintype Y] (σ : Y → Option (BlockShape L)), Measurable (labelsOfShapes (S := S) (Ω := Ω) σ) ∧ Function.Injective (labelsOfShapes (S := S) (Ω := Ω) σ) ∧ Set.range (labelsOfShapes (S := S) (Ω := Ω) σ) = {ω | ∀ y, labelShape (ω y) = σ y} ∧ (Measure.pi fun _ : Y => coarseLabelMeasure S μ L).restrict {ω | ∀ y, labelShape (ω y) = σ y} = ((Measure.pi fun _ : Σ y, storedOffsets (σ y) => μ).prod (Measure.pi fun _ : Σ y, storedBonds (σ y) => S.D.haar)).map (labelsOfShapes σ)
section Configurations  variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ}
def blockConfigEquivProd : BlockLabels S Ω L ≃ᵐ Bool × (BlockBond L → Bool) × (BlockOffset L → WithNone Ω) × BlockOffset L × (BlockBond L → WithNone S.D.G) where
  toFun := BlockLabels.toProd
  invFun := BlockLabels.ofProd
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := comap_measurable _
  measurable_invFun := by rintro s ⟨t, ht, rfl⟩; exact ht
private theorem labelOfShape_embedding (sh : Option (BlockShape L)) : MeasurableEmbedding (labelOfShape (S := S) (Ω := Ω) sh) := by
  cases sh with
  | none =>
    have : IsEmpty (storedOffsets (none : Option (BlockShape L))) := ⟨fun i => Finset.notMem_empty _ i.2⟩; have : IsEmpty (storedBonds (none : Option (BlockShape L))) := ⟨fun i => Finset.notMem_empty _ i.2⟩; let t : (storedOffsets (none : Option (BlockShape L)) → Ω) × (storedBonds (none : Option (BlockShape L)) → S.D.G) := (isEmptyElim, isEmptyElim); refine MeasurableEmbedding.of_measurable_inverse (g := fun _ => t) measurable_const ?_ measurable_const (fun _ => Subsingleton.elim _ _); change MeasurableSet (range fun _ : _ => (Sum.inl () : CoarseLabel S Ω L)); rw [Set.range_const]; exact measurableSet_range_inl.congr (by ext x; cases x <;> simp)
  | some sh =>
    obtain ⟨hv, hw⟩ := valuesOn_embedding (S := fun _ => Ω) sh.2.2.1, valuesOn_embedding (S := fun _ => S.D.G) sh.2.2.2.2; rw [valuesOn_eq] at hv hw; exact inrEmbedding.comp ((blockConfigEquivProd (S := S)).symm.measurableEmbedding.comp ((hv.prodMap (hw.prodMk_left sh.2.2.2.1)).prodMk_left sh.2.1 |>.prodMk_left sh.1))
instance sigmaFinite_coarseLabelMeasure (μ : Measure Ω) [SigmaFinite μ] : SigmaFinite (coarseLabelMeasure S μ L) := by
  have sf (sh : Option (BlockShape L)) : SigmaFinite ((shapeMeasure S μ sh).map (labelOfShape sh)) := by unfold shapeMeasure; exact (labelOfShape_embedding (S := S) sh).sigmaFinite_map
  unfold coarseLabelMeasure; infer_instance
theorem measurable_labelOfShape (sh : Option (BlockShape L)) : Measurable (labelOfShape (S := S) (Ω := Ω) sh) := (labelOfShape_embedding (S := S) sh).measurable
omit [MeasurableSpace Ω] in
theorem labelShape_labelOfShape (sh : Option (BlockShape L)) (p : (storedOffsets sh → Ω) × (storedBonds sh → S.D.G)) : labelShape (labelOfShape sh p) = sh := by
  rcases sh with ⟨⟩ | ⟨c, β, A, o, B⟩
  · rfl
  · simp only [labelOfShape, labelShape, BlockLabels.shape, markOfShape, Option.some.injEq, Prod.mk.injEq, true_and]; refine ⟨?_, ?_⟩
    · ext x
      by_cases h : x ∈ A <;> simp [h]
    · ext x
      by_cases h : x ∈ B <;> simp [h]
theorem coarseLabelMeasure_restrict_shape (μ : Measure Ω) [SigmaFinite μ] (sh : Option (BlockShape L)) : (coarseLabelMeasure S μ L).restrict (labelShape ⁻¹' {sh}) = (shapeMeasure S μ sh).map (labelOfShape sh) := by
  rw [coarseLabelMeasure, Measure.restrict_sum_of_countable]; have cut (s : Option (BlockShape L)) : labelOfShape (S := S) (Ω := Ω) s ⁻¹' (labelShape ⁻¹' {sh}) = if s = sh then univ else ∅ := by ext p; by_cases h : s = sh <;> simp [labelShape_labelOfShape, h]
  ext U hU; rw [Measure.sum_apply _ hU, tsum_eq_single sh]
  · { rw [(labelOfShape_embedding (S := S) sh).restrict_map, cut, ite_eq_left rfl, Measure.restrict_univ] }; · { intro s hs; simp [(labelOfShape_embedding (S := S) s).restrict_map, cut, hs] }
variable {Y : Type} [Fintype Y]
theorem pi_coarseLabelMeasure_restrict_shapes (μ : Measure Ω) [SigmaFinite μ] (σ : Y → Option (BlockShape L)) : (Measure.pi fun _ : Y => coarseLabelMeasure S μ L).restrict {ω | ∀ y, labelShape (ω y) = σ y} = ((Measure.pi fun _ : Σ y, storedOffsets (σ y) => μ).prod (Measure.pi fun _ : Σ y, storedBonds (σ y) => S.D.haar)).map (labelsOfShapes σ) := by
  rw [(show {ω : Y → CoarseLabel S Ω L | ∀ y, labelShape (ω y) = σ y} = Set.pi univ fun y => labelShape ⁻¹' {σ y} by ext ω; simp), Measure.restrict_pi_pi]; simp_rw [coarseLabelMeasure_restrict_shape, shapeMeasure]; have hsf (y) : SigmaFinite (((Measure.pi fun _ : storedOffsets (σ y) => μ).prod (Measure.pi fun _ : storedBonds (σ y) => S.D.haar)).map (labelOfShape (σ y))) := (by exact (labelOfShape_embedding (S := S) (σ y)).sigmaFinite_map); rw [← Measure.pi_map_pi fun y => (measurable_labelOfShape (S := S) (σ y)).aemeasurable]; have hc1 := FiniteProductMeasures.measurePreserving_piSigmaUncurry (fun (y : Y) (_ : storedOffsets (σ y)) => μ); have hc2 := FiniteProductMeasures.measurePreserving_piSigmaUncurry (fun (y : Y) (_ : storedBonds (σ y)) => (S.D.haar : Measure S.D.G)); have hall := (FiniteProductMeasures.measurePreserving_piProdSplit (fun y : Y => Measure.pi fun _ : storedOffsets (σ y) => μ) (fun y : Y => Measure.pi fun _ : storedBonds (σ y) => (S.D.haar : Measure S.D.G))).comp (hc1.symm.prod hc2.symm); rw [← hall.map_eq, Measure.map_map (show Measurable (fun (x : ∀ y, (storedOffsets (σ y) → Ω) × (storedBonds (σ y) → S.D.G)) i => labelOfShape (σ i) (x i)) from Measurable.of_eval fun y => (measurable_labelOfShape (S := S) (σ y)).comp (measurable_pi_apply y)) hall.measurable]; rfl
end Configurations
theorem standardBorelSpace_coarseLabel {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {L : ℕ} : StandardBorelSpace (CoarseLabel S Ω L) := by let : PolishSpace S.D.G := ((GaugeDatum.ExponentialNeighbourhood.continuous_toSpace S.D).isClosedEmbedding (GaugeDatum.ExponentialNeighbourhood.toSpace_injective S.D)).polishSpace; have h1 : StandardBorelSpace (WithNone Ω) := standardBorelSpace_sum_unit; have h2 : StandardBorelSpace (WithNone S.D.G) := standardBorelSpace_sum_unit; have h3 : StandardBorelSpace (BlockLabels S Ω L) := standardBorelSpace_of_measurableEquiv blockConfigEquivProd; exact standardBorelSpace_sum_unit
section Shapes  variable {Ω : Type} {L : ℕ}
theorem exists_labelOfShape_eq (sh : Option (BlockShape L)) (l : CoarseLabel S Ω L) (h : labelShape l = sh) : ∃ p, labelOfShape sh p = l := by
  subst h; rcases l with ⟨⟩ | s
  · exact ⟨(fun x => (Finset.notMem_empty _ x.2).elim, fun x => (Finset.notMem_empty _ x.2).elim), rfl⟩
  obtain ⟨a, ha⟩ : s.siteLabel ∈ range (valuesOn (S := fun _ => Ω) s.shape.2.2.1) := (by simp [range_valuesOn, BlockLabels.shape]); obtain ⟨g, hg⟩ : s.linkValue ∈ range (valuesOn (S := fun _ => S.D.G) s.shape.2.2.2.2) := (by simp [range_valuesOn, BlockLabels.shape]); rw [valuesOn_eq] at ha hg; refine ⟨(a, g), show Sum.inr (markOfShape s.shape a g) = Sum.inr s from congrArg Sum.inr ?_⟩; exact congrArg₂ (fun f l => (⟨s.isCore, s.badBond, f, s.basePoint, l⟩ : BlockLabels S Ω L)) ha hg
theorem labelOfShape_injective (sh : Option (BlockShape L)) : Function.Injective (labelOfShape (S := S) (Ω := Ω) sh) := by let : MeasurableSpace Ω := ⊤; exact (labelOfShape_embedding (S := S) sh).injective
theorem labelsOfShapes_injective {Y : Type} (σ : Y → Option (BlockShape L)) : Function.Injective (labelsOfShapes (S := S) (Ω := Ω) σ) := fun ⦃p⦄ ⦃p'⦄ h => Prod.ext (funext fun x => (congrFun (congrArg Prod.fst (labelOfShape_injective _ (congrFun h x.1))) x.2)) (funext fun x => (congrFun (congrArg Prod.snd (labelOfShape_injective _ (congrFun h x.1))) x.2))
theorem range_labelsOfShapes {Y : Type} (σ : Y → Option (BlockShape L)) : range (labelsOfShapes (S := S) (Ω := Ω) σ) = {ω | ∀ y, labelShape (ω y) = σ y} := by ext ω; refine ⟨by rintro ⟨p, rfl⟩ y; exact labelShape_labelOfShape _ _, fun h => ?_⟩; · choose p hp using fun y => exists_labelOfShape_eq (σ y) (ω y) (h y); exact ⟨(fun x => (p x.1).1 x.2, fun x => (p x.1).2 x.2), funext fun y => hp y⟩
end Shapes
theorem coarseLabelMeasureByShapes_holds (S : SimpleModel) : CoarseLabelMeasureByShapes S := @fun Ω _ μ _ L => by
  refine ⟨sigmaFinite_coarseLabelMeasure μ, fun h => standardBorelSpace_coarseLabel, fun Y _ σ => ⟨?_, labelsOfShapes_injective σ, range_labelsOfShapes σ, pi_coarseLabelMeasure_restrict_shapes μ σ⟩⟩
  exact Measurable.of_eval fun y => (measurable_labelOfShape (S := S) (σ y)).comp
    (((Measurable.of_eval fun o => (measurable_pi_apply _).comp measurable_fst)).prodMk (Measurable.of_eval fun c => (measurable_pi_apply _).comp measurable_snd))
end  open TorusLumps (coarseHull storedBlocks toTorusSite stepBlockFrame thickening)  open StepSettings (siteOffset blockSite)  open StepCosts (BaseChoice torusSiteInFrame)  open StateMeasurability (getOrDefault measurable_getOrDefault)
structure StepSetup (S : SimpleModel) where
  params : StepParameters
  depth : ℕ
  coupling : ℝ
  nextCoupling : ℝ
  functional : TorusFunctional S
  density : LocalDensity S
  labels : LabelSpace S
  labelWeight : (n : ℕ) → S.Links n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → ℝ
  clusterFactor : (n : ℕ) → S.Links n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → Finset (TorusSite n) → ℝ
  siteDensity : (n : ℕ) → TorusSite n → S.Links n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → ℝ
  anchorRadius : ℝ
  barrierFn : ℝ → ℝ
variable (R : StepSetup S)
def StepSetup.range : ℕ := clusterRange R.coupling
def StepSetup.frameReach : ℕ := R.range / 2 ^ 11
def StepSetup.ballRadius : ℝ := R.params.threshold / 64
theorem StepSetup.ballRadius_pos_of_threshold (h : 0 < R.params.threshold) : 0 < R.ballRadius := div_pos h (by norm_num)
variable {n : ℕ}
def StepSetup.nextRange (R : StepSetup S) : ℕ := clusterRange R.nextCoupling
def StepSetup.HasExpansions (R : StepSetup S) : Prop := ColdExpansion S R.params R.depth R.coupling R.functional R.density ∧ HullExpansion S R.params R.depth R.coupling R.functional R.density R.labels R.labelWeight R.clusterFactor R.siteDensity
def hotCoreSites [NeZero n] (V : S.Links n) : Finset (TorusSite n) := thickening (2 * R.nextRange) (torusHotSites S R.params V)
theorem HasExpansion.setup {p : StepParameters} {t : ℕ} {x : ℝ} {D : TorusFunctional S} (h : HasExpansion S p t x D) (x' r : ℝ) (f : ℝ → ℝ) : ∃ R : StepSetup S, R.params = p ∧ R.depth = t ∧ R.coupling = x ∧ R.nextCoupling = x' ∧ R.functional = D ∧ R.anchorRadius = r ∧ R.barrierFn = f ∧ R.HasExpansions := by obtain ⟨φ,hc,Λ,G,H,K,hh⟩ := h.2; exact ⟨⟨p,t,x,x',D,φ,Λ,G,H,K,r,f⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hc,hh⟩
variable [NeZero n]
def baseOffset (b : BaseChoice R.params.side n) (y : TorusSite n) : BlockOffset R.params.side := siteOffset (toTorusSite (n * R.params.side) (b (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y)))
def blockConfigAt (C Z : Finset (TorusSite n)) (W : S.Links (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) (y : TorusSite n) : BlockLabels S R.labels.Ω R.params.side := open Classical in
  { isCore := decide (y ∈ C), badBond := fun q => decide ((blockSite y q.1, q.2) ∈ bad)
    siteLabel := fun o => if h : blockSite y o ∈ Yt then Sum.inr (ωt ⟨_, h⟩) else Sum.inl ()
    basePoint := baseOffset R b y
    linkValue := fun q => if parentBlock R.params.side (blockSite (L := R.params.side) y q.1 + TorusFields.unitStep (n * R.params.side) q.2) ∈ Z
      then Sum.inr (W (blockSite y q.1) q.2) else Sum.inl () }
abbrev CoarseState (n : ℕ) : Type := Σ Y : Finset (TorusSite n), (Y → CoarseLabel S R.labels.Ω R.params.side)
def coarseStateOf (C : Finset (TorusSite n)) (W : S.Links (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) : CoarseState R n := open Classical in
  ⟨coarseHull R.params.side R.range R.nextRange bad Yt C, fun y => if (y : TorusSite n) ∈ storedBlocks R.params.side R.range bad Yt C then
      Sum.inr (blockConfigAt R C (storedBlocks R.params.side R.range bad Yt C) W Yt ωt bad b y)
    else Sum.inl ()⟩
variable {R}
def CoarseState.markAt (q : CoarseState R n) (y : TorusSite n) : Option (BlockLabels S R.labels.Ω R.params.side) := open Classical in
  if h : y ∈ q.1 then (match q.2 ⟨y, h⟩ with
    | Sum.inr s => some s
    | Sum.inl _ => none) else none
def CoarseState.fieldWithStoredLinks (q : CoarseState R n) (W : S.Links (n * R.params.side)) : S.Links (n * R.params.side) := fun x i =>
  match q.markAt (parentBlock R.params.side x) with
  | some s => (match s.linkValue (siteOffset x, i) with
    | Sum.inr g => g
    | Sum.inl _ => W x i)
  | none => W x i
def CoarseState.labelAt (q : CoarseState R n) (z : TorusSite (n * R.params.side)) : WithNone R.labels.Ω := match q.markAt (parentBlock R.params.side z) with
  | some s => s.siteLabel (siteOffset z)
  | none => Sum.inl ()
open Classical in
def CoarseState.unlabelled (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side))) : Finset (TorusSite (n * R.params.side)) := Yt.filter fun z => q.labelAt z = Sum.inl ()
def CoarseState.fillLabels (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side))) (ν : q.unlabelled Yt → R.labels.Ω) : Yt → R.labels.Ω :=
  open Classical in fun z => match hz : q.labelAt (z : TorusSite (n * R.params.side)) with
    | Sum.inr a => a
    | Sum.inl _ => ν ⟨z, Finset.mem_filter.mpr ⟨z.2, by rw [hz]⟩⟩
open Classical in
def CoarseState.labelSet (q : CoarseState R n) : Finset (TorusSite (n * R.params.side)) := Finset.univ.filter fun z => q.labelAt z ≠ Sum.inl ()
open Classical in
def CoarseState.labeling (q : CoarseState R n) : q.labelSet → R.labels.Ω := fun z => match hz : q.labelAt (z : TorusSite (n * R.params.side)) with
  | Sum.inr a => a
  | Sum.inl _ => absurd hz (Finset.mem_filter.mp z.2).2
def blockConstantGauge {G : Type} (L : ℕ) (g : TorusSite n → G) : TorusSite (n * L) → G := fun x => g (parentBlock L x)
def gaugeOnCoarseState (q : CoarseState R n) (g : TorusSite n → S.D.G) (y : TorusSite n) (s : BlockLabels S R.labels.Ω R.params.side) : BlockLabels S R.labels.Ω R.params.side := open Classical in
  { s with
    siteLabel := fun o => if h : blockSite y o ∈ q.labelSet then
        Sum.inr (R.labels.act q.labelSet (blockConstantGauge R.params.side g) q.labeling ⟨_, h⟩)
      else s.siteLabel o
    linkValue := fun c => match s.linkValue c with
      | Sum.inr w => Sum.inr (blockConstantGauge R.params.side g (blockSite y c.1) * w *
          (blockConstantGauge R.params.side g (blockSite y c.1 + TorusFields.unitStep (n * R.params.side) c.2))⁻¹)
      | Sum.inl u => Sum.inl u }
def coarseGaugeAct (Y : Finset (TorusSite n)) (g : TorusSite n → S.D.G) (ω : Y → CoarseLabel S R.labels.Ω R.params.side) : Y → CoarseLabel S R.labels.Ω R.params.side := fun y =>
  match ω y with
  | Sum.inr s => Sum.inr (gaugeOnCoarseState (R := R) ⟨Y, ω⟩ g y s)
  | Sum.inl u => Sum.inl u
section  variable {Ω : Type} {L : ℕ}
def storedLink (ℓ : CoarseLabel S Ω L) (b : BlockBond L) : WithNone S.D.G := Sum.elim (fun _ => Sum.inl ()) (fun s => s.linkValue b) ℓ
def storedSiteLabel (ℓ : CoarseLabel S Ω L) (o : BlockOffset L) : WithNone Ω := Sum.elim (fun _ => Sum.inl ()) (fun s => s.siteLabel o) ℓ
variable [MeasurableSpace Ω]
theorem measurable_blockConfig_toProd : Measurable (BlockLabels.toProd : BlockLabels S Ω L → _) := comap_measurable _
theorem measurable_siteLabel (o : BlockOffset L) : Measurable fun s : BlockLabels S Ω L => s.siteLabel o := (measurable_pi_apply o).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_blockConfig_toProd)))
theorem measurable_linkValue (b : BlockBond L) : Measurable fun s : BlockLabels S Ω L => s.linkValue b := (measurable_pi_apply b).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_blockConfig_toProd))))
end
def coarseLabelAt (q : CoarseState R n) (y : TorusSite n) : CoarseLabel S R.labels.Ω R.params.side := if h : y ∈ q.1 then q.2 ⟨y, h⟩ else Sum.inl ()
omit [NeZero n] in
theorem markAt_eq_elim (q : CoarseState R n) (y : TorusSite n) : q.markAt y = Sum.elim (fun _ => none) some (coarseLabelAt q y) := by
  unfold CoarseState.markAt coarseLabelAt; split_ifs with h
  · rcases q.2 ⟨y, h⟩ with u | s <;> rfl
  · rfl
omit [NeZero n] in
theorem measurable_coarseLabelAt (Y : Finset (TorusSite n)) (y : TorusSite n) : Measurable fun ω : Y → CoarseLabel S R.labels.Ω R.params.side => coarseLabelAt (⟨Y, ω⟩ : CoarseState R n) y := by unfold coarseLabelAt; by_cases h : y ∈ Y; · { simp only [dite_eq_left h]; exact measurable_pi_apply (⟨y, h⟩ : Y) }; · { simp only [dite_eq_right h]; exact measurable_const }
theorem fieldWithStoredLinks_eq (q : CoarseState R n) (W : S.Links (n * R.params.side)) (x : TorusSite (n * R.params.side)) (i : Fin 4) : q.fieldWithStoredLinks W x i = getOrDefault (storedLink (coarseLabelAt q (parentBlock R.params.side x)) (siteOffset x, i)) (W x i) := by
  rw [CoarseState.fieldWithStoredLinks, markAt_eq_elim]; rcases coarseLabelAt q (parentBlock R.params.side x) with u | s
  · rfl
  · simp only [Sum.elim_inr, storedLink]
    rcases s.linkValue (siteOffset x, i) with u | g <;> rfl
theorem labelAt_eq_storedSiteLabel (q : CoarseState R n) (z : TorusSite (n * R.params.side)) : q.labelAt z = storedSiteLabel (coarseLabelAt q (parentBlock R.params.side z)) (siteOffset z) := by rw [CoarseState.labelAt, markAt_eq_elim]; rcases coarseLabelAt q (parentBlock R.params.side z) with u | s <;> rfl
theorem measurable_fieldWithStoredLinks (Y : Finset (TorusSite n)) : Measurable fun p : (Y → CoarseLabel S R.labels.Ω R.params.side) × S.Links (n * R.params.side) => CoarseState.fieldWithStoredLinks (⟨Y, p.1⟩ : CoarseState R n) p.2 := by
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i => ?_; simp only [fieldWithStoredLinks_eq]
  suffices h2 : Measurable fun p : (Y → CoarseLabel S R.labels.Ω R.params.side) × S.Links (n * R.params.side) => p.2 x i from measurable_getOrDefault.comp ((show Measurable fun p : (Y → CoarseLabel S R.labels.Ω R.params.side) × S.Links (n * R.params.side) => storedLink (coarseLabelAt (⟨Y, p.1⟩ : CoarseState R n) (parentBlock R.params.side x)) (siteOffset x, i) from ((measurable_const (a := Sum.inl ())).sumElim (measurable_linkValue (siteOffset x, i))).comp ((measurable_coarseLabelAt Y _).comp measurable_fst)).prodMk h2)
  · exact (measurable_pi_apply i).comp ((measurable_pi_apply x).comp measurable_snd)
end YangMills.GaugeGroups.SimpleModel.RG  end  /-! The inverse coupling absorbs every fixed volume power on a logarithmic torus, which fits inside the actual frame radius. -/  section  set_option autoImplicit false  open Filter  namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction TorusLumps
theorem uvShort_scaling (A C : ℝ) (hA : 1 ≤ A) (hC : 0 < C) (M : ℕ) : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ C*Real.log x →
      2*A*(n:ℝ)^M * (Real.sqrt x)⁻¹^2 ≤ x^(-(31/32):ℝ) ∧ n ≤ 4*(clusterRange x / 2^11)+5 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), ResponseInTheExpansion.LocalChainFloorsAux.eventually_mul_log_pow_le_rpow M (by norm_num : (0:ℝ) < 1/32) (2*A*C^M), ResponseInTheExpansion.LocalChainFloorsAux.eventually_mul_log_pow_le_rpow 1 (by norm_num : (0:ℝ) < 1/100) (C*2^11)]
    with x hx hpow hlog n hn
  constructor
  · have ha := zero_le_one.trans hA; have hh : 2*A*(n:ℝ)^M ≤ x^((1:ℝ)/32) := by exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn M) (by positivity : 0 ≤ 2*A)).trans (by rw [mul_pow,← mul_assoc]; exact hpow)
    rw [inv_pow,Real.sq_sqrt hx.le,← div_eq_mul_inv,
      show (-(31/32):ℝ) = 1/32-1 by norm_num,Real.rpow_sub_one hx.ne']
    exact div_le_div_of_nonneg_right hh hx.le
  rw [pow_one,mul_right_comm] at hlog
  suffices hh : n*2^11 ≤ clusterRange x by omega
  apply (Nat.cast_le (α:=ℝ)).mp; rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (2:ℝ)^11)).trans (hlog.trans (Nat.le_ceil (x^((1:ℝ)/100))))
