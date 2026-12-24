import YangMills.Polymers.Contours.AZeroFactorKillsTheState
import YangMills.Polymers.Observables.SizeOfTheMeanOfABond
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Set
namespace YangMills.Construction.ClusterExpansionOfAStep
open TorusFields TorusLumps StepSettings BlockPlaces
open BlockAverages hiding unitStep
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem blockConfig_ext {Ω : Type} {L : ℕ} {s s' : BlockLabels Ω L} (h1 : s.isCore = s'.isCore)
    (h2 : s.badBond = s'.badBond) (h3 : s.siteLabel = s'.siteLabel) (h4 : s.basePoint = s'.basePoint)
    (h5 : s.linkValue = s'.linkValue) : s = s' := by
  cases s
  cases s'
  simp_all
theorem markAt_of_inr {q : CoarseState R n} {y : TorusSite n} (hy : y ∈ q.1)
    {s : BlockLabels R.labels.Ω R.params.side} (h : q.2 ⟨y, hy⟩ = Sum.inr s) : q.markAt y = some s := by
  simp [CoarseState.markAt, hy, h]
theorem markAt_of_inl {q : CoarseState R n} {y : TorusSite n} (hy : y ∈ q.1)
    (h : q.2 ⟨y, hy⟩ = Sum.inl ()) : q.markAt y = none := by simp [CoarseState.markAt, hy, h]
theorem markAt_of_not_mem {q : CoarseState R n} {y : TorusSite n} (hy : y ∉ q.1) : q.markAt y = none := by
  simp [CoarseState.markAt, hy]
theorem labelAt_blockSite {q : CoarseState R n} {y : TorusSite n} {s : BlockLabels R.labels.Ω R.params.side}
    (h : q.markAt y = some s) (o : BlockOffset R.params.side) : q.labelAt (blockSite y o) = s.siteLabel o := by
  simp only [CoarseState.labelAt]; rw [parentBlock_blockSite, h, siteOffset_blockSite]
theorem labelAt_of_decorationAt_none {q : CoarseState R n} {z : TorusSite (n * R.params.side)}
    (h : q.markAt (parentBlock R.params.side z) = none) : q.labelAt z = Sum.inl () := by
  simp only [CoarseState.labelAt]; rw [h]
theorem mem_labelSet {q : CoarseState R n} {z : TorusSite (n * R.params.side)} :
    z ∈ q.labelSet ↔ q.labelAt z ≠ Sum.inl () := by simp [CoarseState.labelSet]
theorem labelAt_eq_inr_labeling (q : CoarseState R n) (z : q.labelSet) : q.labelAt z = Sum.inr (q.labeling z) := by
  unfold CoarseState.labeling; split
  · rename_i a h
    exact h
  · rename_i u h
    exact absurd h (mem_labelSet.mp z.2)
def _root_.YangMills.Construction.StepSettings.CoarseState.gaugeTransform (q : CoarseState R n)
    (g : TorusSite n → UnitQuaternion) : CoarseState R n := ⟨q.1, coarseGaugeAct (R := R) q.1 g q.2⟩
theorem markAt_gaugeTransform (q : CoarseState R n) (g : TorusSite n → UnitQuaternion) (y : TorusSite n) :
    (q.gaugeTransform g).markAt y = (q.markAt y).map (gaugeOnCoarseState q g y) := by
  by_cases hy : y ∈ q.1
  · simp only [CoarseState.gaugeTransform, CoarseState.markAt, dif_pos hy, coarseGaugeAct]; erw [dif_pos hy]
    cases q.2 ⟨y, hy⟩ <;> rfl
  · simp [CoarseState.gaugeTransform, CoarseState.markAt, hy]
theorem labelAt_gaugeTransform (q : CoarseState R n) (g : TorusSite n → UnitQuaternion)
    (z : TorusSite (n * R.params.side)) :
    (q.gaugeTransform g).labelAt z = if hz : z ∈ q.labelSet then
      Sum.inr (R.labels.act q.labelSet (blockConstantGauge R.params.side g) q.labeling ⟨z, hz⟩)
    else Sum.inl () := by
  have hnone (hz : z ∉ q.labelSet) : q.labelAt z = Sum.inl () := not_not.mp (mt mem_labelSet.mpr hz)
  simp only [CoarseState.labelAt, markAt_gaugeTransform]
  rcases h : q.markAt (parentBlock R.params.side z) with _ | s
  · rw [dif_neg (fun hz => mem_labelSet.mp hz (labelAt_of_decorationAt_none h))]; rfl
  · simp only [Option.map_some, gaugeOnCoarseState, blockSite_parentBlock_siteOffset]
    split_ifs with hz
    · rfl
    · simpa only [CoarseState.labelAt, h] using hnone hz
theorem labelSet_gaugeTransform (q : CoarseState R n) (g : TorusSite n → UnitQuaternion) :
    (q.gaugeTransform g).labelSet = q.labelSet := by
  ext z; rw [mem_labelSet, labelAt_gaugeTransform]
  by_cases hz : z ∈ q.labelSet <;> simp [hz]
theorem coarseGaugeAct_of_inr {Y : Finset (TorusSite n)} {g : TorusSite n → UnitQuaternion}
    {ω : Y → CoarseLabel R.labels.Ω R.params.side} {y : Y} {s : BlockLabels R.labels.Ω R.params.side}
    (h : ω y = Sum.inr s) : coarseGaugeAct (R := R) Y g ω y = Sum.inr (gaugeOnCoarseState (R := R) ⟨Y, ω⟩ g y s) := by
  simp only [coarseGaugeAct, h]
theorem coarseGaugeAct_of_inl {Y : Finset (TorusSite n)} {g : TorusSite n → UnitQuaternion}
    {ω : Y → CoarseLabel R.labels.Ω R.params.side} {y : Y}
    (h : ω y = Sum.inl ()) : coarseGaugeAct (R := R) Y g ω y = Sum.inl () := by
  simp only [coarseGaugeAct, h]
theorem coarseGaugeAct_local (hL : 2 ≤ R.params.side) (Y Y' : Finset (TorusSite n)) (g g' : TorusSite n →
    UnitQuaternion) (ω : Y → CoarseLabel R.labels.Ω R.params.side) (ω' : Y' → CoarseLabel R.labels.Ω R.params.side)
    (y : TorusSite n) (hy : y ∈ Y) (hy' : y ∈ Y') (hg : ∀ z, supDist z y ≤ 1 → g z = g' z)
    (hY : ∀ z, supDist z y ≤ 1 → (z ∈ Y ↔ z ∈ Y')) (hω : ∀ z (hz : z ∈ Y) (hz' : z ∈ Y'), supDist z y ≤ 1 →
    ω ⟨z, hz⟩ = ω' ⟨z, hz'⟩) : coarseGaugeAct (R := R) Y g ω ⟨y, hy⟩ = coarseGaugeAct (R := R) Y' g' ω' ⟨y, hy'⟩ := by
  have hy0 : supDist y y ≤ 1 := by simp [supDist_self]
  have h0 : ω ⟨y, hy⟩ = ω' ⟨y, hy'⟩ := hω y hy hy' hy0
  rcases h : ω ⟨y, hy⟩ with ⟨⟩ | s
  · rw [coarseGaugeAct_of_inl h, coarseGaugeAct_of_inl (h0 ▸ h)]
  · have h' : ω' ⟨y, hy'⟩ = Sum.inr s := h0 ▸ h
    rw [coarseGaugeAct_of_inr h, coarseGaugeAct_of_inr h']; congr 1
    set q : CoarseState R n := ⟨Y, ω⟩ with hq; set q' : CoarseState R n := ⟨Y', ω'⟩ with hq'
    have hst (u) (hu : supDist u y ≤ 1) : q.markAt u = q'.markAt u := by
      by_cases hm : u ∈ Y
      · have hm' := (hY u hu).mp hm
        rw [hq, hq']; simp only [CoarseState.markAt, dif_pos hm, dif_pos hm', hω u hm hm' hu]
      · have hm' : u ∉ Y' := fun h3 => hm ((hY u hu).mpr h3)
        rw [markAt_of_not_mem (q := q) hm, markAt_of_not_mem (q := q') hm']
    have hlab (z) (hz : supDist (parentBlock R.params.side z) y ≤ 1) : q.labelAt z = q'.labelAt z := by
      simp only [CoarseState.labelAt]; rw [hst _ hz]
    have hnear (o : BlockOffset R.params.side) (u : TorusSite (n * R.params.side))
        (hu : supDist u (blockSite y o) ≤ 1) : supDist (parentBlock R.params.side u) y ≤ 1 := by
      simpa only [parentBlock_blockSite] using supDist_parentBlock_le_one hL u (blockSite y o) hu
    refine blockConfig_ext rfl rfl ?_ rfl ?_
    · funext o; simp only [gaugeOnCoarseState]
      have hmem (u) (hu : supDist u (blockSite y o) ≤ 1) : (u ∈ q.labelSet ↔ u ∈ q'.labelSet) := by
        rw [mem_labelSet, mem_labelSet, hlab u (hnear o u hu)]
      by_cases hz : blockSite y o ∈ q.labelSet
      · have hz' := (hmem _ (by rw [supDist_self]; omega)).mp hz
        rw [dif_pos hz, dif_pos hz']; congr 1
        refine R.labels.act_local q.labelSet q'.labelSet _ _ _ _ _ hz hz' (fun u hu => ?_) hmem (fun u h1 h2 hu => ?_)
        · exact hg _ (hnear o u hu)
        · exact Sum.inr_injective ((labelAt_eq_inr_labeling q ⟨u, h1⟩).symm.trans
            ((hlab u (hnear o u hu)).trans (labelAt_eq_inr_labeling q' ⟨u, h2⟩)))
      · have hz' : blockSite y o ∉ q'.labelSet := fun h3 =>
          hz ((hmem _ (by rw [supDist_self]; omega)).mpr h3)
        rw [dif_neg hz, dif_neg hz']
    · funext c; simp only [gaugeOnCoarseState]
      rcases s.linkValue c with ⟨⟩ | w
      · rfl
      · have hend := hg _ (hnear c.1 (blockSite y c.1 + unitStep (n * R.params.side) c.2)
          (by rw [supDist_comm]; exact supDist_add_unitStep_le _ _))
        simp only [blockConstantGauge, parentBlock_blockSite, hg y hy0, hend]
section Shapes
theorem measurePreserving_mul_mul (g h : UnitQuaternion) : MeasurePreserving (fun u : UnitQuaternion => g *
    u * h) haarUnit haarUnit := (measurePreserving_mul_right haarUnit h).comp (measurePreserving_mul_left haarUnit g)
theorem measurePreserving_comp_equiv {ι κ X : Type} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (e : ι ≃ κ) : MeasurePreserving (fun (a : κ → X) i => a (e i)) (Measure.pi fun _ : κ => μ)
    (Measure.pi fun _ : ι => μ) := (measurePreserving_piCongrLeft (α := fun _ : κ => X) (fun _ => μ) e).symm
theorem TranslationInvariance.lintegral_pi_comp_equiv {ι κ X : Type} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (e : ι ≃ κ) (f : (ι → X) → ENNReal) :
    ∫⁻ a, f (fun i => a (e i)) ∂(Measure.pi fun _ : κ => μ) = ∫⁻ b, f b ∂(Measure.pi fun _ : ι => μ) := by
  let E := (MeasurableEquiv.piCongrLeft (fun _ : κ => X) e).symm
  exact (measurePreserving_comp_equiv μ e).lintegral_comp_emb E.measurableEmbedding f
variable (Y : Finset (TorusSite n)) (σ : Y → Option (BlockShape R.params.side))
open StateMeasurability
private theorem storedSiteLabel_of_shape {L : ℕ} {Ω : Type} (sh : Option (BlockShape L))
    (pr : (storedOffsets sh → Ω) × (storedBonds sh → UnitQuaternion)) (o : BlockOffset L) :
    storedSiteLabel (labelOfShape sh pr) o =
      if h : o ∈ storedOffsets sh then Sum.inr (pr.1 ⟨o, h⟩) else Sum.inl () := by
  rcases sh with _ | sh
  · simp [storedSiteLabel, labelOfShape, storedOffsets]
  · simp only [storedSiteLabel, labelOfShape, markOfShape, storedOffsets, Sum.elim_inr]; rfl
abbrev shapeState (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) : CoarseState R n := ⟨Y, labelsOfShapes σ p⟩
theorem labelAt_shapeState (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) (y : Y)
    (o : BlockOffset R.params.side) : (shapeState Y σ p).labelAt (blockSite (y : TorusSite n) o) =
      open Classical in if h : o ∈ storedOffsets (σ y) then Sum.inr (p.1 ⟨y, ⟨o, h⟩⟩) else Sum.inl () := by
  rw [labelAt_eq_storedSiteLabel, parentBlock_blockSite, siteOffset_blockSite]
  simp only [coarseLabelAt, shapeState, dif_pos y.2, labelsOfShapes, storedSiteLabel_of_shape]
def shapeLabelSites : Finset (TorusSite (n * R.params.side)) :=
  Finset.univ.filter fun z => ∃ y : Y, parentBlock R.params.side z = y ∧ siteOffset z ∈ storedOffsets (σ y)
theorem labelSet_shapeState (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) :
    (shapeState Y σ p).labelSet = shapeLabelSites Y σ := by
  ext z; simp only [mem_labelSet, shapeLabelSites, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ?_, fun ⟨y, hy, hm⟩ => ?_⟩
  · by_cases hy : parentBlock R.params.side z ∈ Y
    · refine ⟨⟨_, hy⟩, rfl, ?_⟩; by_contra hn
      have h1 := labelAt_shapeState Y σ p ⟨_, hy⟩ (siteOffset z)
      simp only [blockSite_parentBlock_siteOffset] at h1; rw [dif_neg hn] at h1; exact h h1
    · exact absurd (labelAt_of_decorationAt_none (markAt_of_not_mem (q := ⟨Y, labelsOfShapes σ p⟩) hy)) h
  · have h1 := labelAt_shapeState Y σ p y (siteOffset z)
    rw [← hy, blockSite_parentBlock_siteOffset, dif_pos hm] at h1
    rw [h1]; simp
/-- Both stored labels and stored links are indexed by a block and an offset. -/
private noncomputable def shapeIndexEquiv {α β : Type} [DecidableEq α] (S : Y → Finset α) (Z : Finset β)
    (pack : TorusSite n → α → β) (parent : β → TorusSite n) (offset : β → α) (hp : ∀ y a, parent (pack y a) = y)
    (ho : ∀ y a, offset (pack y a) = a) (he : ∀ z, pack (parent z) (offset z) = z)
    (hz : ∀ z, z ∈ Z ↔ ∃ y : Y, parent z = y ∧ offset z ∈ S y) : (Σ y : Y, S y) ≃ Z := by
  let f (p : Σ y : Y, S y) : Z := ⟨pack p.1 p.2, (hz _).mpr ⟨p.1, hp _ _, by rw [ho]; exact p.2.2⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨y, o⟩ ⟨y', o'⟩ h; have eq : pack y o = pack y' o' := congrArg Subtype.val h
    have hy : y = y' := Subtype.ext (by simpa only [hp] using congrArg parent eq); subst hy
    have ha : o = o' := Subtype.ext (by simpa only [ho] using congrArg offset eq)
    subst ha; rfl
  · rintro ⟨z, hm⟩; obtain ⟨y, hy, ho⟩ := (hz z).mp hm
    refine ⟨⟨y, ⟨offset z, ho⟩⟩, Subtype.ext (show pack y (offset z) = z from ?_)⟩; rw [← hy, he]
noncomputable def shapeLabelEquiv : (Σ y : Y, storedOffsets (σ y)) ≃ shapeLabelSites Y σ :=
  shapeIndexEquiv Y (fun y => storedOffsets (σ y)) (shapeLabelSites Y σ) blockSite
    (parentBlock R.params.side) siteOffset parentBlock_blockSite siteOffset_blockSite
    blockSite_parentBlock_siteOffset (by intro z; simp only [shapeLabelSites, Finset.mem_filter, Finset.mem_univ, true_and])
theorem labeling_shapeState (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ)
    (z : TorusSite (n * R.params.side)) (h : z ∈ (shapeState Y σ p).labelSet) (hz : z ∈ shapeLabelSites Y σ) :
    (shapeState Y σ p).labeling ⟨_, h⟩ = p.1 ((shapeLabelEquiv Y σ).symm ⟨z, hz⟩) := by
  obtain ⟨x, hx⟩ := (shapeLabelEquiv Y σ).surjective ⟨z, hz⟩
  have hz2 : z = blockSite (x.1 : TorusSite n) x.2.1 := (congrArg Subtype.val hx).symm
  subst hz2; rw [(shapeLabelEquiv Y σ).symm_apply_eq.mpr hx.symm]
  have h1 := labelAt_eq_inr_labeling (⟨Y, labelsOfShapes σ p⟩ : CoarseState R n) ⟨_, h⟩
  have h2 := labelAt_shapeState Y σ p x.1 x.2.1; simp only at h1
  rw [dif_pos x.2.2, h1] at h2; exact Sum.inr_injective h2
def storedBondSite (c : Σ y : Y, storedBonds (σ y)) : TorusSite (n * R.params.side) :=
  blockSite (c.1 : TorusSite n) c.2.1.1
def shapeGaugeAct (g : TorusSite n → UnitQuaternion) (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) :
    ShapeLabelData R.labels.Ω σ × ShapeLinkData σ := (fun x => R.labels.act (shapeLabelSites Y σ)
    (blockConstantGauge R.params.side g) (fun z => p.1 ((shapeLabelEquiv Y σ).symm z)) (shapeLabelEquiv Y σ x),
    fun c => blockConstantGauge R.params.side g (storedBondSite Y σ c) * p.2 c *
    (blockConstantGauge R.params.side g (storedBondSite Y σ c + unitStep (n * R.params.side) c.2.1.2))⁻¹)
theorem gaugeOnCoarseState_labelOfShape (q : CoarseState R n) (g : TorusSite n → UnitQuaternion) (y : TorusSite n)
    (sh : Option (BlockShape R.params.side))
    (pr : (storedOffsets sh → R.labels.Ω) × (storedBonds sh → UnitQuaternion)) (a' : storedOffsets sh → R.labels.Ω)
    (h1 : ∀ o (ho : o ∈ storedOffsets sh), ∃ hz : blockSite y o ∈ q.labelSet,
      R.labels.act q.labelSet (blockConstantGauge R.params.side g) q.labeling ⟨_, hz⟩ = a' ⟨o, ho⟩)
    (h2 : ∀ o, o ∉ storedOffsets sh → blockSite y o ∉ q.labelSet) :
    (match labelOfShape sh pr with
      | Sum.inr s => (Sum.inr (gaugeOnCoarseState q g y s) : CoarseLabel R.labels.Ω R.params.side)
      | Sum.inl u => Sum.inl u) =
      labelOfShape sh (a', fun c => blockConstantGauge R.params.side g (blockSite y c.1.1) * pr.2 c *
        (blockConstantGauge R.params.side g (blockSite y c.1.1 + unitStep (n * R.params.side) c.1.2))⁻¹) := by
  rcases sh with ⟨⟩ | sh
  · rfl
  · show Sum.inr (gaugeOnCoarseState q g y (markOfShape sh pr.1 pr.2)) = Sum.inr (markOfShape sh a' _)
    congr 1; refine blockConfig_ext rfl rfl ?_ rfl ?_
    · funext o; simp only [gaugeOnCoarseState, markOfShape]
      by_cases ho : o ∈ sh.2.2.1
      · obtain ⟨hz, e⟩ := h1 o ho; rw [dif_pos hz, dif_pos ho, e]; rfl
      · rw [dif_neg (h2 o ho :), dif_neg ho, dif_neg ho]
    · funext c; simp only [gaugeOnCoarseState, markOfShape]
      split_ifs <;> rfl
theorem coarseGaugeAct_labelsOfShapes (g : TorusSite n → UnitQuaternion)
    (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) :
    coarseGaugeAct (R := R) Y g (labelsOfShapes σ p) = labelsOfShapes σ (shapeGaugeAct Y σ g p) := by
  funext y; set q : CoarseState R n := shapeState Y σ p with hq
  have hS := labelSet_shapeState Y σ p
  refine gaugeOnCoarseState_labelOfShape q g y (σ y) (fun o => p.1 ⟨y, o⟩, fun c => p.2 ⟨y, c⟩)
    (fun o => (shapeGaugeAct Y σ g p).1 ⟨y, o⟩) ?_ ?_
  · intro o ho
    have hz : blockSite (y : TorusSite n) o ∈ q.labelSet := hS.symm ▸ (shapeLabelEquiv Y σ ⟨y, ⟨o, ho⟩⟩).2
    refine ⟨hz, ?_⟩
    exact R.labels.act_local _ _ _ _ _ _ _ _ _ (fun _ _ => rfl)
      (fun z _ => Iff.of_eq (congrArg (z ∈ ·) hS)) (fun z h1 h2 _ => labeling_shapeState Y σ p z h1 h2)
  · intro o ho hz; apply mem_labelSet.mp hz; rw [labelAt_shapeState, dif_neg ho]
theorem measurePreserving_shapeGaugeAct (g : TorusSite n → UnitQuaternion) : MeasurePreserving
    (shapeGaugeAct Y σ g) ((Measure.pi fun _ : Σ y : Y, storedOffsets (σ y) => R.labels.μ).prod
    (Measure.pi fun _ : Σ y : Y, storedBonds (σ y) => haarUnit)) ((Measure.pi fun _ : Σ y : Y,
    storedOffsets (σ y) => R.labels.μ).prod (Measure.pi fun _ : Σ y : Y, storedBonds (σ y) => haarUnit)) := by
  have h1 := measurePreserving_comp_equiv R.labels.μ (shapeLabelEquiv Y σ).symm
  have h2 := R.labels.act_keeps (shapeLabelSites Y σ) (blockConstantGauge R.params.side g)
  have h3 := measurePreserving_comp_equiv R.labels.μ (shapeLabelEquiv Y σ)
  have h4 := measurePreserving_pi (fun _ : Σ y : Y, storedBonds (σ y) => (haarUnit : Measure UnitQuaternion))
    (fun _ => (haarUnit : Measure UnitQuaternion)) (fun c => measurePreserving_mul_mul
      (blockConstantGauge R.params.side g (storedBondSite Y σ c))
      (blockConstantGauge R.params.side g (storedBondSite Y σ c + unitStep (n * R.params.side) c.2.1.2))⁻¹)
  exact (h3.comp (h2.comp h1)).prod h4
theorem measurable_shapeGaugeAct : Measurable fun r : (TorusSite n → UnitQuaternion) ×
    (ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) => shapeGaugeAct Y σ r.1 r.2 := by
  have hg : Measurable fun r : (TorusSite n → UnitQuaternion) × (ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) =>
      blockConstantGauge R.params.side r.1 :=
    Measurable.of_eval fun z => (measurable_pi_apply _).comp measurable_fst
  have ha : Measurable fun r : (TorusSite n → UnitQuaternion) × (ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) =>
      fun z => r.2.1 ((shapeLabelEquiv Y σ).symm z) :=
    Measurable.of_eval fun z => (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun x => ?_
    exact (measurable_pi_apply _).comp ((R.labels.act_borel (shapeLabelSites Y σ)).comp (hg.prodMk ha))
  · exact Measurable.of_eval fun c =>
      (((measurable_pi_apply _).comp hg).mul ((measurable_pi_apply c).comp (measurable_snd.comp measurable_snd))).mul
          ((measurable_pi_apply _).comp hg).inv
end Shapes
-- Merge
theorem measurePreserving_readPair {ι κ X : Type} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {read : ι → κ ⊕ ι} (hread : Function.Injective read) :
    MeasurePreserving (fun (p : (κ → X) × (ι → X)) i => Sum.elim p.1 p.2 (read i))
      ((Measure.pi fun _ : κ => μ).prod (Measure.pi fun _ : ι => μ)) (Measure.pi fun _ : ι => μ) := by
  have hJoin := measurePreserving_sumPiEquivProdPi_symm (fun _ : κ ⊕ ι => μ)
  have hMap : (Measure.pi fun _ : κ ⊕ ι => μ).map
      (fun (w : κ ⊕ ι → X) i => w (read i)) = Measure.pi (fun _ : ι => μ) := by
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : κ ⊕ ι => μ) hread)
  have hRead : MeasurePreserving (fun (w : κ ⊕ ι → X) i => w (read i)) _ _ :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply _, hMap⟩
  exact hRead.comp hJoin
theorem measurePreserving_overwrite {ι X : Type} [Fintype ι] [MeasurableSpace X] (S : Finset ι)
    [DecidablePred (· ∈ S)] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (p : (S → X) × (ι → X)) i => if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 i)
      ((Measure.pi fun _ : S => μ).prod (Measure.pi fun _ : ι => μ)) (Measure.pi fun _ : ι => μ) := by
  let read : ι → S ⊕ ι := fun i => if h : i ∈ S then .inl ⟨i, h⟩ else .inr i
  have hread : Function.Injective read :=
    Function.LeftInverse.injective (g := Sum.elim Subtype.val id) fun i => by
      by_cases hi : i ∈ S <;> simp [read, hi]
  convert measurePreserving_readPair μ hread using 1
  funext p i
  change (if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 i) = Sum.elim p.1 p.2 (read i)
  by_cases hi : i ∈ S <;> simp [read, hi]
theorem measurePreserving_uncurry_fieldHaar : MeasurePreserving (MeasurableEquiv.curry (TorusSite n)
    (Fin 4) UnitQuaternion).symm (fieldHaar n) (Measure.pi fun _ : TorusBond n => haarUnit) :=
  FiniteProductMeasures.measurePreserving_uncurry (fun (_ : TorusSite n) (_ : Fin 4) => haarUnit)
def overwriteBonds {m : ℕ} (S : Finset (TorusBond m)) (p : (S → UnitQuaternion) × TorusField m) : TorusField m :=
  fun x i => if h : (x, i) ∈ S then p.1 ⟨(x, i), h⟩ else p.2 x i
theorem measurePreserving_overwriteBonds {m : ℕ} [NeZero m] (S : Finset (TorusBond m)) :
    MeasurePreserving (overwriteBonds S) ((Measure.pi fun _ : S => haarUnit).prod (fieldHaar m)) (fieldHaar m) := by
  have h1 := measurePreserving_uncurry_fieldHaar (n := m)
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : S => (haarUnit : Measure UnitQuaternion))).prod h1
  exact (h1.symm.comp ((measurePreserving_overwrite S (haarUnit : Measure UnitQuaternion) :).comp h3))
def joinOnSubset {ι X : Type} [DecidableEq ι] (U A : Finset ι) (p : (A → X) × ((U \ A : Finset ι) → X)) : U → X :=
  fun z => if h : (z : ι) ∈ A then p.1 ⟨z, h⟩ else p.2 ⟨z, Finset.mem_sdiff.mpr ⟨z.2, h⟩⟩
theorem measurePreserving_joinOnSubset {ι X : Type} [DecidableEq ι] [MeasurableSpace X] (U A : Finset ι)
    (hA : A ⊆ U) (μ : Measure X) [SigmaFinite μ] : MeasurePreserving (joinOnSubset U A)
    ((Measure.pi fun _ : A => μ).prod (Measure.pi fun _ : (U \ A : Finset ι) => μ)) (Measure.pi fun _ : U => μ) := by
  have hd : Disjoint A (U \ A) := Finset.disjoint_left.mpr fun _ ha h => (Finset.mem_sdiff.mp h).2 ha
  let e : A ⊕ ↥(U \ A) ≃ U := (Equiv.Finset.union A (U \ A) hd).trans
    (Set.equivOfEq (congrArg (fun s : Finset ι => (s : Set ι)) (Finset.union_sdiff_of_subset hA)))
  have hjoin := measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ ↥(U \ A) => μ)
  convert (measurePreserving_comp_equiv μ e.symm).comp hjoin using 1
  funext p z; change joinOnSubset U A p z = Sum.elim p.1 p.2 (e.symm z)
  unfold joinOnSubset; by_cases hz : (z : ι) ∈ A
  · have he : e.symm z = Sum.inl ⟨z, hz⟩ := (Equiv.symm_apply_eq _).mpr rfl
    rw [dif_pos hz, he]; rfl
  · have he : e.symm z = Sum.inr ⟨z, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩ := (Equiv.symm_apply_eq _).mpr rfl
    rw [dif_neg hz, he]; rfl
theorem lintegral_joint {X₁ X₂ Wd Bd Ud : Type} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Wd]
    [MeasurableSpace Bd] [MeasurableSpace Ud] {m₁ : Measure X₁} {m₂ : Measure X₂} {mW : Measure Wd}
    {mB : Measure Bd} {mU : Measure Ud} [SFinite m₁] [SFinite m₂] [SFinite mW] [SFinite mB] [SFinite mU]
    {fm : X₂ × Wd → Wd} {um : X₁ × Bd → Ud} (hf : MeasurePreserving fm (m₂.prod mW) mW)
    (hu : MeasurePreserving um (m₁.prod mB) mU) {G : Wd → Ud → ENNReal} (hG : Measurable fun p : Wd × Ud => G p.1 p.2) :
    ∫⁻ r : X₁ × X₂, ∫⁻ W, ∫⁻ ν, G (fm (r.2, W)) (um (r.1, ν)) ∂mB ∂mW ∂(m₁.prod m₂) = ∫⁻ W, ∫⁻ u, G W u ∂mU ∂mW := by
  -- Regroup the independent inputs as (link, field) and (shape, label).
  have perm := (measurePreserving_prodAssoc (m₂.prod mW) m₁ mB).comp
    ((Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc m₁ m₂ mW)).prod (MeasurePreserving.id mB))
  have tr := (hf.prod hu).comp perm
  have h := tr.lintegral_comp hG
  have hm := hG.comp tr.measurable
  erw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hG.aemeasurable,
    lintegral_prod _ (hm.lintegral_prod_right' (ν := mB)).aemeasurable] at h
  exact h
-- Fields
open StateMeasurability
variable (Y : Finset (TorusSite n)) (σ : Y → Option (BlockShape R.params.side))
private theorem storedLink_of_shape {L : ℕ} {Ω : Type} (sh : Option (BlockShape L))
    (pr : (storedOffsets sh → Ω) × (storedBonds sh → UnitQuaternion)) (c : BlockBond L) :
    storedLink (labelOfShape sh pr) c =
      if h : c ∈ storedBonds sh then Sum.inr (pr.2 ⟨c, h⟩) else Sum.inl () := by
  rcases sh with _ | sh
  · simp [storedLink, labelOfShape, storedBonds]
  · simp only [storedLink, labelOfShape, markOfShape, storedBonds, Sum.elim_inr]; rfl
def shapeLinkBonds : Finset (TorusBond (n * R.params.side)) :=
  Finset.univ.filter fun b => ∃ y : Y, parentBlock R.params.side b.1 = y ∧ (siteOffset b.1, b.2) ∈ storedBonds (σ y)
noncomputable def shapeLinkEquiv : (Σ y : Y, storedBonds (σ y)) ≃ shapeLinkBonds Y σ :=
  shapeIndexEquiv Y (fun y => storedBonds (σ y)) (shapeLinkBonds Y σ)
    (fun y c => (blockSite y c.1, c.2)) (fun b => parentBlock R.params.side b.1)
    (fun b => (siteOffset b.1, b.2)) (fun _ _ => parentBlock_blockSite _ _)
    (fun _ _ => Prod.ext (siteOffset_blockSite _ _) rfl) (fun _ => Prod.ext (blockSite_parentBlock_siteOffset _) rfl)
    (by intro z; simp only [shapeLinkBonds, Finset.mem_filter, Finset.mem_univ, true_and])
theorem fieldWithStoredLinks_shapeState (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ)
    (W : TorusField (n * R.params.side)) (x : TorusSite (n * R.params.side)) (i : Fin 4) :
    (shapeState Y σ p).fieldWithStoredLinks W x i =
      if h : (x, i) ∈ shapeLinkBonds Y σ then p.2 ((shapeLinkEquiv Y σ).symm ⟨(x, i), h⟩) else W x i := by
  rw [fieldWithStoredLinks_eq]; by_cases hy : parentBlock R.params.side x ∈ Y
  · let y : Y := ⟨_, hy⟩
    have hb : (x, i) ∈ shapeLinkBonds Y σ ↔ (siteOffset x, i) ∈ storedBonds (σ y) := by
      simp only [shapeLinkBonds, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, fun h => ⟨y, rfl, h⟩⟩
      rintro ⟨z, hz, hc⟩; rwa [(Subtype.ext hz : y = z)]
    simp only [coarseLabelAt, shapeState, dif_pos hy, labelsOfShapes, storedLink_of_shape]; dsimp only [y] at hb
    by_cases hc : (siteOffset x, i) ∈ storedBonds (σ ⟨_, hy⟩)
    · have he : (shapeLinkEquiv Y σ).symm ⟨(x, i), hb.mpr hc⟩ = ⟨y, ⟨(siteOffset x, i), hc⟩⟩ := by
        rw [Equiv.symm_apply_eq]
        refine Subtype.ext (show (x, i) = (blockSite (parentBlock R.params.side x) (siteOffset x), i) from ?_)
        rw [blockSite_parentBlock_siteOffset]
      simp only [dif_pos hc, dif_pos (hb.mpr hc), he, getOrDefault, Sum.elim_inr]; rfl
    · simp only [dif_neg hc, dif_neg (mt hb.mp hc), getOrDefault, Sum.elim_inl]
  · have hn : (x, i) ∉ shapeLinkBonds Y σ := fun hb => by
      obtain ⟨y, he, -⟩ := (Finset.mem_filter.mp hb).2; exact hy (he ▸ y.2)
    simp [coarseLabelAt, shapeState, hy, hn, storedLink, getOrDefault]
theorem unlabelled_eq_sdiff (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side))) :
    q.unlabelled Yt = Yt \ q.labelSet := by
  ext z; simp only [CoarseState.unlabelled, Finset.mem_filter, Finset.mem_sdiff, mem_labelSet, not_not]
theorem fillLabels_of_labelled {q : CoarseState R n} {Yt : Finset (TorusSite (n * R.params.side))}
    (ν : q.unlabelled Yt → R.labels.Ω) {z : TorusSite (n * R.params.side)}
    (hz : z ∈ Yt) {a : R.labels.Ω} (h : q.labelAt z = Sum.inr a) : q.fillLabels Yt ν ⟨z, hz⟩ = a := by
  rw [StateMeasurability.fillLabels_apply_or_default q Yt (fun _ => a)]
  simp [h, StateMeasurability.getOrDefault]
theorem fillLabels_of_mem (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side)))
    (ν : q.unlabelled Yt → R.labels.Ω) (z : TorusSite (n * R.params.side)) (hz : z ∈ Yt) (h : z ∈ q.labelSet) :
    q.fillLabels Yt ν ⟨z, hz⟩ = q.labeling ⟨z, h⟩ := fillLabels_of_labelled ν hz (labelAt_eq_inr_labeling q ⟨z, h⟩)
theorem fillLabels_of_mem_unlabelled (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side)))
    (ν : q.unlabelled Yt → R.labels.Ω) (z : TorusSite (n * R.params.side)) (hz : z ∈ Yt) (h : z ∈ q.unlabelled Yt) :
    q.fillLabels Yt ν ⟨z, hz⟩ = ν ⟨z, h⟩ := by
  have h1 : q.labelAt z = Sum.inl () := (Finset.mem_filter.mp h).2
  rw [StateMeasurability.fillLabels_apply_or_default q Yt (fun _ => ν ⟨z, h⟩)]
  simp [h1, h, StateMeasurability.getOrDefault]
theorem lintegral_pi_congr_finset {ι α : Type} [MeasurableSpace α] (μ : Measure α) {S S' : Finset ι} (h : S = S')
    (f : (S → α) → ENNReal) (f' : (S' → α) → ENNReal) (hf : ∀ ν ν', (∀ z hz hz', ν ⟨z, hz⟩ = ν' ⟨z, hz'⟩) →
    f ν = f' ν') : ∫⁻ ν, f ν ∂(Measure.pi fun _ : S => μ) = ∫⁻ ν, f' ν ∂(Measure.pi fun _ : S' => μ) := by
  subst h; exact lintegral_congr fun ν => hf ν ν fun _ _ _ => rfl
end YangMills.Construction.ClusterExpansionOfAStep
end
