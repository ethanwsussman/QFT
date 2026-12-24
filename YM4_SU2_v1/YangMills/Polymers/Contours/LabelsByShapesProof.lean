import YangMills.Polymers.Contours.TwoSystemsOfTheGasProof
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Set
namespace YangMills.Construction.TorusLumps
section Configurations
variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ}
def blockConfigEquivProd : BlockLabels Ω L ≃ᵐ
    Bool × (BlockBond L → Bool) × (BlockOffset L → WithNone Ω) × BlockOffset L ×
      (BlockBond L → WithNone BlockAverages.UnitQuaternion) where
  toFun := BlockLabels.toProd
  invFun := BlockLabels.ofProd
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := comap_measurable _
  measurable_invFun := by rintro s ⟨t, ht, rfl⟩; exact ht
theorem inrEmbedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inr : α → β ⊕ α) := ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩
section Supports
variable {I : Type} {S : I → Type}
theorem range_valuesOn (A : Finset I) : range (valuesOn (S := S) A) = {f | ∀ i, i ∈ A ↔ f i ≠ Sum.inl ()} := by
  ext f; refine ⟨?_, fun hf => ?_⟩
  · rintro ⟨a, rfl⟩ i
    by_cases h : i ∈ A <;> simp [valuesOn, h]
  · have aux (i : A) : ∃ x, Sum.inr x = f i := by
      have hi := (hf i).mp i.2
      rcases h : f i with ⟨⟩ | x
      · exact absurd h hi
      · exact ⟨x, rfl⟩
    choose a ha using aux
    refine ⟨a, funext fun i => ?_⟩; unfold valuesOn
    split
    · exact ha ⟨i, ‹i ∈ A›⟩
    · exact (not_not.mp (mt (hf i).mpr ‹i ∉ A›)).symm
variable [Fintype I] [∀ i, MeasurableSpace (S i)]
theorem valuesOn_embedding (A : Finset I) : MeasurableEmbedding (valuesOn (S := S) A) := by
  let f := valuesOn (S := S) A
  have hx (a : ∀ i : A, S i) (i : A) : f a i = Sum.inr (a i) := by simp [f, valuesOn, i.2]
  have he (l : range f) (i : A) : Sum.inr (rangeSplitting f l i) = l.val i :=
    (hx _ i).symm.trans (congrFun (apply_rangeSplitting f l) i)
  refine MeasurableEmbedding.of_measurable_inverse_on_range (WithNoneProduct.measurable_valuesOn A)
    ?_ (g := rangeSplitting f) (Measurable.of_eval fun i => ?_) ?_
  · rw [range_valuesOn]; simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have hm : MeasurableSet {l : ∀ i, WithNone (S i) | l i = Sum.inl ()} :=
      (show Measurable (fun l : ∀ i, WithNone (S i) => l i) from measurable_pi_apply i) (show MeasurableSet {x : WithNone (S i) | x = Sum.inl ()} from
        measurableSet_range_inl.congr (by ext x; cases x <;> simp))
    by_cases hi : i ∈ A
    · simp only [hi, true_iff]; exact hm.compl
    · simp only [hi, false_iff, ne_eq, not_not]; exact hm
  · refine (inrEmbedding (β := Unit)).measurable_comp_iff.mp ?_
    change Measurable fun l : range f => (Sum.inr (rangeSplitting f l i) : WithNone (S i))
    simp_rw [he]; exact (measurable_pi_apply _).comp measurable_subtypeVal
  · exact fun a => funext fun i => Sum.inr_injective ((he (rangeFactorization f a) i).trans (hx a i))
theorem measurable_of_valuesOn {β : Type*} [MeasurableSpace β] {f : (∀ i, WithNone (S i)) → β}
    (hf : ∀ A : Finset I, Measurable fun s => f (valuesOn A s)) : Measurable f := by
  refine StateMeasurability.measurable_of_charts (valuesOn (S := S)) valuesOn_embedding ?_ hf
  exact fun s => ⟨Finset.univ.filter fun i => s i ≠ Sum.inl (), by simp [range_valuesOn]⟩
omit [Fintype I] [∀ i, MeasurableSpace (S i)] in
theorem valuesOn_eq (A : Finset I) [DecidablePred (· ∈ A)] :
    valuesOn (S := S) A = fun a i => if h : i ∈ A then Sum.inr (a ⟨i, h⟩) else Sum.inl () := by
  funext a i
  by_cases h : i ∈ A <;> simp [valuesOn, h]
end Supports
private theorem labelOfShape_embedding (sh : Option (BlockShape L)) :
    MeasurableEmbedding (labelOfShape (Ω := Ω) sh) := by
  cases sh with
  | none =>
    have : IsEmpty (storedOffsets (none : Option (BlockShape L))) := ⟨fun i => Finset.notMem_empty _ i.2⟩
    have : IsEmpty (storedBonds (none : Option (BlockShape L))) := ⟨fun i => Finset.notMem_empty _ i.2⟩
    let t : (storedOffsets (none : Option (BlockShape L)) → Ω) ×
      (storedBonds (none : Option (BlockShape L)) → BlockAverages.UnitQuaternion) := (isEmptyElim, isEmptyElim)
    refine MeasurableEmbedding.of_measurable_inverse (g := fun _ => t) measurable_const ?_
      measurable_const (fun _ => Subsingleton.elim _ _)
    change MeasurableSet (range fun _ : _ => (Sum.inl () : CoarseLabel Ω L)); rw [Set.range_const]
    exact measurableSet_range_inl.congr (by ext x; cases x <;> simp)
  | some sh =>
    have hv := valuesOn_embedding (S := fun _ => Ω) sh.2.2.1
    have hw := valuesOn_embedding (S := fun _ => BlockAverages.UnitQuaternion) sh.2.2.2.2
    rw [valuesOn_eq] at hv hw
    exact inrEmbedding.comp (blockConfigEquivProd.symm.measurableEmbedding.comp
      ((hv.prodMap (hw.prodMk_left sh.2.2.2.1)).prodMk_left
        sh.2.1 |>.prodMk_left sh.1))
instance sigmaFinite_coarseLabelMeasure (μ : Measure Ω) [SigmaFinite μ] : SigmaFinite (coarseLabelMeasure μ L) := by
  have sf (sh : Option (BlockShape L)) : SigmaFinite ((shapeMeasure μ sh).map (labelOfShape sh)) := by
    unfold shapeMeasure
    exact (labelOfShape_embedding sh).sigmaFinite_map
  unfold coarseLabelMeasure; infer_instance
theorem measurable_labelOfShape (sh : Option (BlockShape L)) : Measurable (labelOfShape (Ω := Ω) sh) :=
  (labelOfShape_embedding sh).measurable
omit [MeasurableSpace Ω] in
theorem labelShape_labelOfShape (sh : Option (BlockShape L)) (p : (storedOffsets sh → Ω) ×
    (storedBonds sh → BlockAverages.UnitQuaternion)) : labelShape (labelOfShape sh p) = sh := by
  rcases sh with ⟨⟩ | ⟨c, β, A, o, B⟩
  · rfl
  · simp only [labelOfShape, labelShape, BlockLabels.shape, markOfShape, Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · ext x
      by_cases h : x ∈ A <;> simp [h]
    · ext x
      by_cases h : x ∈ B <;> simp [h]
theorem coarseLabelMeasure_restrict_shape (μ : Measure Ω) [SigmaFinite μ] (sh : Option (BlockShape L)) :
    (coarseLabelMeasure μ L).restrict (labelShape ⁻¹' {sh}) = (shapeMeasure μ sh).map (labelOfShape sh) := by
  rw [coarseLabelMeasure, Measure.restrict_sum_of_countable]
  have cut (s : Option (BlockShape L)) :
      labelOfShape (Ω := Ω) s ⁻¹' (labelShape ⁻¹' {sh}) = if s = sh then univ else ∅ := by
    ext p
    by_cases h : s = sh <;> simp [labelShape_labelOfShape, h]
  ext U hU; rw [Measure.sum_apply _ hU, tsum_eq_single sh]
  · rw [(labelOfShape_embedding sh).restrict_map, cut, if_pos rfl, Measure.restrict_univ]
  · intro s hs; simp [(labelOfShape_embedding s).restrict_map, cut, hs]
variable {Y : Type} [Fintype Y]
theorem pi_coarseLabelMeasure_restrict_shapes (μ : Measure Ω) [SigmaFinite μ] (σ : Y → Option (BlockShape L)) :
    (Measure.pi fun _ : Y => coarseLabelMeasure μ L).restrict {ω | ∀ y, labelShape (ω y) = σ y} =
      ((Measure.pi fun _ : Σ y, storedOffsets (σ y) => μ).prod
        (Measure.pi fun _ : Σ y, storedBonds (σ y) => TorusFields.haarUnit)).map
        (labelsOfShapes σ) := by
  have hset : {ω : Y → CoarseLabel Ω L | ∀ y, labelShape (ω y) = σ y} =
      Set.pi univ fun y => labelShape ⁻¹' {σ y} := by
    ext ω; simp
  rw [hset, Measure.restrict_pi_pi]; simp_rw [coarseLabelMeasure_restrict_shape, shapeMeasure]
  have hsf (y) : SigmaFinite (((Measure.pi fun _ : storedOffsets (σ y) => μ).prod
      (Measure.pi fun _ : storedBonds (σ y) => TorusFields.haarUnit)).map (labelOfShape (σ y))) := by
    exact (labelOfShape_embedding (σ y)).sigmaFinite_map
  rw [← Measure.pi_map_pi fun y => (measurable_labelOfShape (σ y)).aemeasurable]
  have hc1 := FiniteProductMeasures.measurePreserving_piSigmaUncurry (fun (y : Y) (_ : storedOffsets (σ y)) => μ)
  have hc2 := FiniteProductMeasures.measurePreserving_piSigmaUncurry (fun (y : Y) (_ : storedBonds (σ y)) =>
    (TorusFields.haarUnit : Measure BlockAverages.UnitQuaternion))
  have hsplit := FiniteProductMeasures.measurePreserving_piProdSplit (fun y : Y => Measure.pi fun _ : storedOffsets (σ y) => μ)
    (fun y : Y => Measure.pi fun _ : storedBonds (σ y) =>
      (TorusFields.haarUnit : Measure BlockAverages.UnitQuaternion))
  have hall := hsplit.comp (hc1.symm.prod hc2.symm)
  have hfm : Measurable (fun (x : ∀ y, (storedOffsets (σ y) → Ω) ×
      (storedBonds (σ y) → BlockAverages.UnitQuaternion)) i => labelOfShape (σ i) (x i)) :=
    Measurable.of_eval fun y => (measurable_labelOfShape (σ y)).comp (measurable_pi_apply y)
  rw [← hall.map_eq, Measure.map_map hfm hall.measurable]; rfl
end Configurations
section StandardBorel
theorem standardBorelSpace_of_measurableEquiv {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (e : A ≃ᵐ B)
    [StandardBorelSpace B] : StandardBorelSpace A := by
  let _ := upgradeStandardBorel B
  let τ : TopologicalSpace A := TopologicalSpace.induced e inferInstance
  have hp : PolishSpace A := e.toEquiv.polishSpace_induced
  have hb : BorelSpace A := ⟨by
    rw [(borel_comap : @borel A τ = (borel B).comap e), ← BorelSpace.measurable_eq (α := B)]
    exact e.measurableEmbedding.comap_eq.symm⟩
  exact ⟨⟨τ, hb, hp⟩⟩
theorem standardBorelSpace_sum_unit {α : Type} [MeasurableSpace α] [StandardBorelSpace α] :
    StandardBorelSpace (Unit ⊕ α) := by
  letI := upgradeStandardBorel α
  haveI : BorelSpace (Unit ⊕ α) := by
    refine ⟨le_antisymm (@fun s hs => ?_) (MeasurableSpace.generateFrom_le (@fun s hs => ?_))⟩
    · obtain ⟨hl, hr⟩ := measurableSet_sum_iff.mp hs
      letI : MeasurableSpace (Unit ⊕ α) := borel _; haveI : BorelSpace (Unit ⊕ α) := ⟨rfl⟩
      exact MeasurableSet.of_union_range_cover Topology.IsOpenEmbedding.inl.measurableEmbedding
        Topology.IsOpenEmbedding.inr.measurableEmbedding (univ_subset_iff.mpr range_inl_union_range_inr) hl hr
    · exact measurableSet_sum_iff.mpr ⟨(isOpen_sum_iff.mp hs).1.measurableSet, (isOpen_sum_iff.mp hs).2.measurableSet⟩
  infer_instance
instance standardBorelSpace_unitQuaternion : StandardBorelSpace BlockAverages.UnitQuaternion := inferInstance
theorem standardBorelSpace_coarseLabel {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {L : ℕ} :
    StandardBorelSpace (CoarseLabel Ω L) := by
  have h1 : StandardBorelSpace (WithNone Ω) := standardBorelSpace_sum_unit
  have h2 : StandardBorelSpace (WithNone BlockAverages.UnitQuaternion) := standardBorelSpace_sum_unit
  have h3 : StandardBorelSpace (BlockLabels Ω L) := standardBorelSpace_of_measurableEquiv blockConfigEquivProd
  exact standardBorelSpace_sum_unit
end StandardBorel
section Shapes
variable {Ω : Type} {L : ℕ}
theorem exists_labelOfShape_eq (sh : Option (BlockShape L)) (l : CoarseLabel Ω L) (h : labelShape l = sh) :
    ∃ p, labelOfShape sh p = l := by
  subst h; rcases l with ⟨⟩ | s
  · exact ⟨(fun x => (Finset.notMem_empty _ x.2).elim, fun x => (Finset.notMem_empty _ x.2).elim), rfl⟩
  obtain ⟨a, ha⟩ : s.siteLabel ∈ range (valuesOn (S := fun _ => Ω) s.shape.2.2.1) := by
    simp [range_valuesOn, BlockLabels.shape]
  obtain ⟨g, hg⟩ : s.linkValue ∈ range (valuesOn (S := fun _ => BlockAverages.UnitQuaternion) s.shape.2.2.2.2) := by
    simp [range_valuesOn, BlockLabels.shape]
  rw [valuesOn_eq] at ha hg
  refine ⟨(a, g), show Sum.inr (markOfShape s.shape a g) = Sum.inr s from congrArg Sum.inr ?_⟩
  exact congrArg₂ (fun f l => (⟨s.isCore, s.badBond, f, s.basePoint, l⟩ : BlockLabels Ω L)) ha hg
theorem labelOfShape_injective (sh : Option (BlockShape L)) : Function.Injective (labelOfShape (Ω := Ω) sh) := by
  letI : MeasurableSpace Ω := ⊤
  exact (labelOfShape_embedding sh).injective
theorem measurableSet_configShape [MeasurableSpace Ω] [StandardBorelSpace Ω] (sh : Option (BlockShape L)) :
    MeasurableSet {ℓ : CoarseLabel Ω L | labelShape ℓ = sh} := by
  have hr : {ℓ : CoarseLabel Ω L | labelShape ℓ = sh} = Set.range (labelOfShape sh) := by
    ext ℓ
    exact ⟨exists_labelOfShape_eq sh ℓ, by rintro ⟨p, rfl⟩; exact labelShape_labelOfShape sh p⟩
  rw [hr]; exact (labelOfShape_embedding sh).measurableSet_range
theorem labelsOfShapes_injective {Y : Type} (σ : Y → Option (BlockShape L)) :
    Function.Injective (labelsOfShapes (Ω := Ω) σ) := fun ⦃p⦄ ⦃p'⦄ h => by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · exact congrFun (congrArg Prod.fst (labelOfShape_injective _ (congrFun h x.1))) x.2
  · exact congrFun (congrArg Prod.snd (labelOfShape_injective _ (congrFun h x.1))) x.2
theorem range_labelsOfShapes {Y : Type} (σ : Y → Option (BlockShape L)) :
    range (labelsOfShapes (Ω := Ω) σ) = {ω | ∀ y, labelShape (ω y) = σ y} := by
  ext ω; refine ⟨?_, fun h => ?_⟩
  · rintro ⟨p, rfl⟩ y; exact labelShape_labelOfShape _ _
  · choose p hp using fun y => exists_labelOfShape_eq (σ y) (ω y) (h y)
    exact ⟨(fun x => (p x.1).1 x.2, fun x => (p x.1).2 x.2), funext fun y => hp y⟩
end Shapes
theorem coarseLabelMeasureByShapes_holds : CoarseLabelMeasureByShapes := by
  intro Ω _ μ _ L
  refine ⟨sigmaFinite_coarseLabelMeasure μ, fun h => standardBorelSpace_coarseLabel,
    fun Y _ σ => ⟨?_, labelsOfShapes_injective σ, range_labelsOfShapes σ, pi_coarseLabelMeasure_restrict_shapes μ σ⟩⟩
  exact Measurable.of_eval fun y => (measurable_labelOfShape (σ y)).comp
    (((Measurable.of_eval fun o => (measurable_pi_apply _).comp measurable_fst)).prodMk
      (Measurable.of_eval fun c => (measurable_pi_apply _).comp measurable_snd))
end YangMills.Construction.TorusLumps
end
