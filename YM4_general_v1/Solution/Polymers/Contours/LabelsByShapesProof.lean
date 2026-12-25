import Solution.Polymers.Contours.CostsOfTwoSettings  set_option autoImplicit false
open scoped Classical  set_option linter.unusedSectionVars false  set_option linter.unusedVariables false  noncomputable section  open MeasureTheory Set  namespace YangMills.Construction.TorusLumps  section Configurations  variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ}
def blockConfigEquivProd : BlockLabels Ω L ≃ᵐ Bool × (BlockBond L → Bool) × (BlockOffset L → WithNone Ω) × BlockOffset L × (BlockBond L → WithNone BlockAverages.UnitQuaternion) := ⟨⟨BlockLabels.toProd, BlockLabels.ofProd, fun _ => rfl, fun _ => rfl⟩, comap_measurable _, by rintro s ⟨t, ht, rfl⟩; exact ht⟩
theorem inrEmbedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] : MeasurableEmbedding (Sum.inr : α → β ⊕ α) := ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩
section Supports  variable {I : Type} {S : I → Type}
theorem range_valuesOn (A : Finset I) : range (valuesOn (S := S) A) = {f | ∀ i, i ∈ A ↔ f i ≠ Sum.inl ()} := by
  ext f; refine ⟨?_, fun hf => ?_⟩
  · rintro ⟨a, rfl⟩ i
    by_cases h : i ∈ A <;> simp [valuesOn, h]
  · have aux (i : A) : ∃ x, Sum.inr x = f i := by
      have hi := (hf i).mp i.2; rcases h : f i with ⟨⟩ | x
      · { exact absurd h hi }; · { exact ⟨x, rfl⟩ }
    choose a ha using aux; refine ⟨a, funext fun i => ?_⟩; unfold valuesOn
    split; · { exact ha ⟨i, ‹i ∈ A›⟩ }; · { exact (not_not.mp (mt (hf i).mpr ‹i ∉ A›)).symm }
variable [Fintype I] [∀ i, MeasurableSpace (S i)]
theorem valuesOn_embedding (A : Finset I) : MeasurableEmbedding (valuesOn (S := S) A) := by
  let f := valuesOn (S := S) A; have hx (a : ∀ i : A, S i) (i : A) : f a i = Sum.inr (a i) := (by simp [f, valuesOn, i.2]); have he (l : range f) (i : A) : Sum.inr (rangeSplitting f l i) = l.val i := (hx _ i).symm.trans (congrFun (apply_rangeSplitting f l) i); refine MeasurableEmbedding.of_measurable_inverse_on_range (WithNoneProduct.measurable_valuesOn A) ?_ (g := rangeSplitting f) (Measurable.of_eval fun i => ?_) ?_
  · rw [range_valuesOn]; simp only [Set.ofPred_forall]; refine MeasurableSet.iInter fun i => ?_
    have hm : MeasurableSet {l : ∀ i, WithNone (S i) | l i = Sum.inl ()} := (show Measurable (fun l : ∀ i, WithNone (S i) => l i) from measurable_pi_apply i) (show MeasurableSet {x : WithNone (S i) | x = Sum.inl ()} from
        measurableSet_range_inl.congr (by ext x; cases x <;> simp))
    exact if hi : i ∈ A then (by simp only [hi, true_iff]; exact hm.compl) else (by simp only [hi, false_iff, ne_eq, not_not]; exact hm)
  · { refine (inrEmbedding (β := Unit)).measurable_comp_iff.mp (show Measurable fun l : range f => (Sum.inr (rangeSplitting f l i) : WithNone (S i)) from ?_); simp_rw [he]; exact (measurable_pi_apply _).comp measurable_subtypeVal }; · { exact fun a => funext fun i => Sum.inr_injective ((he (rangeFactorization f a) i).trans (hx a i)) }
theorem measurable_of_valuesOn {β : Type*} [MeasurableSpace β] {f : (∀ i, WithNone (S i)) → β} (hf : ∀ A : Finset I, Measurable fun s => f (valuesOn A s)) : Measurable f := by exact StateMeasurability.measurable_of_charts (valuesOn (S := S)) valuesOn_embedding (fun s => ⟨Finset.univ.filter fun i => s i ≠ Sum.inl (), by simp [range_valuesOn]⟩) hf
omit [Fintype I] [∀ i, MeasurableSpace (S i)] in
theorem valuesOn_eq (A : Finset I) [DecidablePred (· ∈ A)] : valuesOn (S := S) A = fun a i => if h : i ∈ A then Sum.inr (a ⟨i, h⟩) else Sum.inl () := by
  funext a i
  by_cases h : i ∈ A <;> simp [valuesOn, h]
end Supports
private theorem labelOfShape_embedding (sh : Option (BlockShape L)) : MeasurableEmbedding (labelOfShape (Ω := Ω) sh) := by
  cases sh with
  | none =>
    have : IsEmpty (storedOffsets (none : Option (BlockShape L))) := ⟨fun i => Finset.notMem_empty _ i.2⟩; have : IsEmpty (storedBonds (none : Option (BlockShape L))) := ⟨fun i => Finset.notMem_empty _ i.2⟩; let t : (storedOffsets (none : Option (BlockShape L)) → Ω) × (storedBonds (none : Option (BlockShape L)) → BlockAverages.UnitQuaternion) := (isEmptyElim, isEmptyElim); refine MeasurableEmbedding.of_measurable_inverse (g := fun _ => t) measurable_const ?_ measurable_const (fun _ => Subsingleton.elim _ _); change MeasurableSet (range fun _ : _ => (Sum.inl () : CoarseLabel Ω L)); rw [Set.range_const]; exact measurableSet_range_inl.congr (by ext x; cases x <;> simp)
  | some sh =>
    obtain ⟨hv, hw⟩ := valuesOn_embedding (S := fun _ => Ω) sh.2.2.1, valuesOn_embedding (S := fun _ => BlockAverages.UnitQuaternion) sh.2.2.2.2; rw [valuesOn_eq] at hv hw; exact inrEmbedding.comp (blockConfigEquivProd.symm.measurableEmbedding.comp ((hv.prodMap (hw.prodMk_left sh.2.2.2.1)).prodMk_left sh.2.1 |>.prodMk_left sh.1))
instance sigmaFinite_coarseLabelMeasure (μ : Measure Ω) [SigmaFinite μ] : SigmaFinite (coarseLabelMeasure μ L) := by
  have sf (sh : Option (BlockShape L)) : SigmaFinite ((shapeMeasure μ sh).map (labelOfShape sh)) := by unfold shapeMeasure; exact (labelOfShape_embedding sh).sigmaFinite_map
  unfold coarseLabelMeasure; infer_instance
end Configurations
theorem standardBorelSpace_of_measurableEquiv {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (e : A ≃ᵐ B) [StandardBorelSpace B] : StandardBorelSpace A := by
  let _ := upgradeStandardBorel B; let τ : TopologicalSpace A := TopologicalSpace.induced e inferInstance; have hp : PolishSpace A := e.toEquiv.polishSpace_induced
  exact ⟨⟨τ, (show BorelSpace A from ⟨by
    rw [(borel_comap : @borel A τ = (borel B).comap e), ← BorelSpace.measurable_eq (α := B)]
    exact e.measurableEmbedding.comap_eq.symm⟩), hp⟩⟩
theorem standardBorelSpace_sum_unit {α : Type} [MeasurableSpace α] [StandardBorelSpace α] : StandardBorelSpace (Unit ⊕ α) := by
  letI := upgradeStandardBorel α; haveI : BorelSpace (Unit ⊕ α) := by
    refine ⟨le_antisymm (@fun s hs => ?_) (MeasurableSpace.generateFrom_le (@fun s hs => ?_))⟩
    · obtain ⟨hl, hr⟩ := measurableSet_sum_iff.mp hs; letI : MeasurableSpace (Unit ⊕ α) := borel _; haveI : BorelSpace (Unit ⊕ α) := ⟨rfl⟩
      exact MeasurableSet.of_union_range_cover Topology.IsOpenEmbedding.inl.measurableEmbedding
        Topology.IsOpenEmbedding.inr.measurableEmbedding (univ_subset_iff.mpr range_inl_union_range_inr) hl hr
    · exact measurableSet_sum_iff.mpr ⟨(isOpen_sum_iff.mp hs).1.measurableSet, (isOpen_sum_iff.mp hs).2.measurableSet⟩
  infer_instance
instance standardBorelSpace_unitQuaternion : StandardBorelSpace BlockAverages.UnitQuaternion := inferInstance
