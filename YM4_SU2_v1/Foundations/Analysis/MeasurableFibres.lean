import Mathlib
open MeasureTheory
open scoped Classical
namespace YangMills.Construction.MeasurableFibres
theorem measurableSet_sigma_fst {ι : Type} {X : ι → Type} [∀ i, MeasurableSpace (X i)] (P : ι → Prop) :
    MeasurableSet {v : Σ i, X i | P v.1} := by
  refine MeasurableSpace.measurableSet_iInf.2 fun i => ?_; change MeasurableSet {v : X i | P i}
  by_cases h : P i <;> simp [h]
theorem measurableSet_predicate {X D : Type} [MeasurableSpace X] [Countable D] (f : X → D)
    (hf : ∀ d, MeasurableSet {x | f x = d}) (P : D → Prop) : MeasurableSet {x | P (f x)} := by
  let _ : MeasurableSpace D := ⊤
  exact (measurable_to_countable' hf : Measurable f) (show MeasurableSet {d | P d} from trivial)

theorem measurableSet_pair {X A B : Type} [MeasurableSpace X] {f : X → A} {g : X → B}
    (hf : ∀ a, MeasurableSet {x | f x = a}) (hg : ∀ b, MeasurableSet {x | g x = b}) (p : A × B) :
    MeasurableSet {x | (f x, g x) = p} := by
  have e : {x | (f x, g x) = p} = {x | f x = p.1} ∩ {x | g x = p.2} := by ext x; simp [Prod.ext_iff]
  exact e.symm ▸ (hf _).inter (hg _)
theorem measurableSet_filter_eq {X α : Type} [MeasurableSpace X] (s : Finset α) (c : α → X → Prop)
    (hc : ∀ p, MeasurableSet {x | c p x}) (inst : ∀ x, DecidablePred fun p => c p x) (A : Finset α) :
    MeasurableSet {x | s.filter (fun p => c p x) = A} := by
  -- The truth values on s alone determine the filtered set.
  let g : X → (s → Prop) := fun x p => c p x
  have hg : Measurable g := Measurable.of_eval fun p => measurableSet_setOfPred.mp (hc p)
  let E := {x | s.filter (fun p => c p x) = A}
  have eq : E = g ⁻¹' (g '' E) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image g E) ?_; rintro x ⟨y, hy, e⟩
    exact (Finset.filter_congr (fun p hp => (iff_of_eq (congrFun e ⟨p, hp⟩)).symm)).trans hy
  rw [show {x | s.filter (fun p => c p x) = A} = _ from eq]
  exact hg (Set.to_countable _).measurableSet

theorem measurable_of_eqOn_fibres {X D Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable D]
    (f : X → D) (hf : ∀ d, MeasurableSet {x | f x = d}) {F : X → Y}
    (hF : ∀ x₀, ∃ g : X → Y, Measurable g ∧ ∀ x, f x = f x₀ → F x = g x) : Measurable F := by
  -- Choose one representative on each nonempty fibre, then work on
  -- the product of the countable range and the original space.
  let _ : MeasurableSpace (Set.range f) := ⊤
  let _ : MeasurableSingletonClass (Set.range f) := ⟨fun _ => trivial⟩
  let r (x : X) : Set.range f := ⟨f x, x, rfl⟩
  have hr : Measurable r := measurable_to_countable' fun d => by
    change MeasurableSet {x | r x = d}
    simpa only [Subtype.ext_iff] using hf d.val
  choose g hg hagree using hF
  let G (p : Set.range f × X) := g p.1.property.choose p.2
  have hG : Measurable G := measurable_from_prod_countable_right fun d => hg d.property.choose
  have eq : F = G ∘ (fun x => (r x, x)) := funext fun x => hagree _ x (r x).property.choose_spec.symm
  exact eq.symm ▸ hG.comp (hr.prodMk measurable_id)

theorem measurable_sigmaMk {A : Type*} {β : A → Type*} [∀ a, MeasurableSpace (β a)] (a : A) :
    Measurable (Sigma.mk a : β a → Sigma β) := measurable_iff_le_map.2 (iInf_le _ a)

theorem measurable_sigma_of_forall {A : Type*} {β : A → Type*} [∀ a, MeasurableSpace (β a)] {γ : Type*}
    [MeasurableSpace γ] {f : Sigma β → γ} (h : ∀ a, Measurable fun y : β a => f ⟨a, y⟩) : Measurable f :=
  fun _ ht => MeasurableSpace.measurableSet_iInf.2 fun a => h a ht

theorem measurable_of_countable_fibres {X D Z : Type*} [MeasurableSpace X] [Countable D] [MeasurableSpace Z]
    (f : X → D) (hf : ∀ d, MeasurableSet {x | f x = d}) (G : D → X → Z) (hG : ∀ d, Measurable (G d)) :
    Measurable fun x => G (f x) x :=
  measurable_of_eqOn_fibres f hf fun x => ⟨G (f x), hG _, fun y hy => by rw [hy]⟩

theorem measurableEmbedding_sigmaMk {ι : Type*} {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : Z i → Sigma Z) := by
  refine ⟨sigma_mk_injective, measurable_sigmaMk i, ?_⟩
  refine @fun s hs => MeasurableSpace.measurableSet_iInf.2 fun a => ?_
  show MeasurableSet ((Sigma.mk a : Z a → Sigma Z) ⁻¹' (Sigma.mk i '' s))
  rcases (open Classical in Decidable.em (a = i)) with rfl | h
  · rwa [sigma_mk_injective.preimage_image]
  · have : (Sigma.mk a : Z a → Sigma Z) ⁻¹' (Sigma.mk i '' s) = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, -, hw⟩; exact h (congrArg Sigma.fst hw).symm
    exact this.symm ▸ MeasurableSet.empty

theorem measurable_prod_sigma_of_forall {ι : Type*} [Countable ι] {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E] {f : (A × Sigma Z) × B → E}
    (h : ∀ i, Measurable fun p : (A × Z i) × B => f ((p.1.1, ⟨i, p.1.2⟩), p.2)) :
    Measurable f := fun ⦃s⦄ hs => by
  let e : ∀ i, (A × Z i) × B → (A × Sigma Z) × B := fun i p => ((p.1.1, ⟨i, p.1.2⟩), p.2)
  have he (i) : MeasurableEmbedding (e i) :=
    (MeasurableEmbedding.id.prodMap (measurableEmbedding_sigmaMk i)).prodMap MeasurableEmbedding.id
  have : f ⁻¹' s = ⋃ i, e i '' ((fun p => f (e i p)) ⁻¹' s) := by
    ext ⟨⟨a, ⟨i, z⟩⟩, b⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    refine ⟨fun hf => ?_, ?_⟩
    · exact ⟨i, ((a, z), b), hf, rfl⟩
    · exact fun ⟨j, p, hp, hpe⟩ => hpe ▸ hp
  exact this.symm ▸ MeasurableSet.iUnion fun i => (he i).measurableSet_image.2 (h i hs)

theorem measurable_prod_sigma {X : Type} [MeasurableSpace X] {A : Type} [Countable A]
    {β : A → Type} [∀ a, MeasurableSpace (β a)] {γ : Type} [MeasurableSpace γ]
    {f : X × Sigma β → γ} (h : ∀ a, Measurable fun p : X × β a => f (p.1, ⟨a, p.2⟩)) : Measurable f := by
  have hs : Measurable fun p : (X × Sigma β) × Unit => f p.1 :=
    measurable_prod_sigma_of_forall fun a => (h a).comp measurable_fst
  exact hs.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : X × Sigma β => ())))
end YangMills.Construction.MeasurableFibres
