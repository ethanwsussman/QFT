import Mathlib

open MeasureTheory Measure
open scoped Classical
namespace YangMills.Construction.ProductCoordinates

variable {P S X : Type*} [MeasurableSpace X] (μ : P → Measure X) [∀ p, IsProbabilityMeasure (μ p)]

/-- Reindex independent coordinates injectively and push each marginal through its observation. -/
theorem map_infinitePi_readout {Y : Type*} [MeasurableSpace Y] {ι : S → P}
    (hι : Function.Injective ι) {g : S → X → Y} (hg : ∀ s, Measurable (g s)) :
    (infinitePi μ).map (fun f s => g s (f (ι s))) = infinitePi (fun s => (μ (ι s)).map (g s)) := by
  have h₁ : Measurable (fun (f : P → X) (s : S) => f (ι s)) := Measurable.of_eval fun s => measurable_pi_apply (ι s)
  have h₂ : Measurable (fun (f : S → X) (s : S) => g s (f s)) :=
    Measurable.of_eval fun s => (hg s).comp (measurable_pi_apply s)
  change (infinitePi μ).map ((fun (f : S → X) s => g s (f s)) ∘ (fun (f : P → X) s => f (ι s))) = _
  rw [← map_map h₂ h₁, map_infinitePi_infinitePi_of_inj (P := μ) hι, infinitePi_map_pi _ hg]

theorem map_nested_pi_readout {A B I Y : Type*} [Fintype A] [Fintype B] [MeasurableSpace Y]
    (ν : Measure X) [IsProbabilityMeasure ν] {e : I → A × B} (he : Function.Injective e)
    {g : I → X → Y} (hg : ∀ i, Measurable (g i)) : (Measure.pi fun _ : A => Measure.pi fun _ : B => ν).map
    (fun f i => g i (f (e i).1 (e i).2)) = infinitePi (fun i => ν.map (g i)) := by
  let flatten (f : A → B → X) := fun p : A × B => f p.1 p.2
  have hf : Measurable flatten := Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hflat : (Measure.pi fun _ : A => Measure.pi fun _ : B => ν).map flatten = infinitePi (fun _ => ν) := by
    simp_rw [← infinitePi_eq_pi]; exact infinitePi_map_curry_symm (fun (_ : A) (_ : B) => ν)
  change (Measure.pi fun _ : A => Measure.pi fun _ : B => ν).map
    ((fun (f : A × B → X) i => g i (f (e i))) ∘ flatten) = _
  have hr : Measurable (fun (f : A × B → X) i => g i (f (e i))) :=
    Measurable.of_eval fun i => (hg i).comp (measurable_pi_apply (e i))
  rw [← map_map hr hf, hflat]; exact map_infinitePi_readout (fun _ : A × B => ν) he hg

theorem infinitePi_sumElim_preserving {A B Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] : MeasurePreserving (fun p : (A → Z) × (B → Z) => (Sum.elim p.1 p.2 : A ⊕ B → Z))
    ((infinitePi fun _ : A => ν).prod (infinitePi fun _ : B => ν)) (infinitePi fun _ : A ⊕ B => ν) := by
  have hel : Measurable (fun p : (A → Z) × (B → Z) => (Sum.elim p.1 p.2 : A ⊕ B → Z)) := by
    refine Measurable.of_eval ?_; rintro (a | b)
    · exact (measurable_pi_apply a).comp measurable_fst
    · exact (measurable_pi_apply b).comp measurable_snd
  refine ⟨hel, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hel (.pi s.countable_toSet ht)]
  have : (fun p : (A → Z) × (B → Z) => (Sum.elim p.1 p.2 : A ⊕ B → Z)) ⁻¹'
      ((s : Set (A ⊕ B)).pi t) = ((s.toLeft : Set A).pi (t ∘ Sum.inl)) ×ˢ ((s.toRight : Set B).pi (t ∘ Sum.inr)) := by
    ext ⟨f, g⟩; simp [Set.mem_pi, Sum.forall]
  rw [this, Measure.prod_prod, Measure.infinitePi_pi _ (t := t ∘ Sum.inl)
    (fun _ hi => ht _ (Finset.mem_toLeft.mp hi)), Measure.infinitePi_pi _ (t := t ∘ Sum.inr)
    (fun _ hi => ht _ (Finset.mem_toRight.mp hi))]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s)]
  rw [Finset.prod_disjSum]; rfl

/-- Choose either of two independent product samples separately at each coordinate. -/
theorem select_preserves (choose : P → Bool) :
    MeasurePreserving (fun q : (P → X) × (P → X) => fun p => if choose p then q.2 p else q.1 p)
      ((infinitePi μ).prod (infinitePi μ)) (infinitePi μ) := by
  let ν := infinitePi μ
  let ξ := infinitePi (fun _ : Bool => ν)
  let sel := fun q : (P → X) × (P → X) => fun p => if choose p then q.2 p else q.1 p
  have hm : Measurable sel := Measurable.of_eval fun p => by
    by_cases hp : choose p = true <;> simp only [sel, hp, if_true]
    · exact (measurable_pi_apply p).comp measurable_snd
    · exact (measurable_pi_apply p).comp measurable_fst
  refine ⟨hm, ?_⟩
  have hpair : ξ.map (fun q => (q false, q true)) = ν.prod ν :=
    infinitePi_map_eval_prod (P := fun _ : Bool => ν) (by decide : false ≠ true)
  have hflat : ξ.map (fun q (i : Bool × P) => q i.1 i.2) = infinitePi (fun i : Bool × P => μ i.2) :=
    infinitePi_map_curry_symm (fun (_ : Bool) (p : P) => μ p)
  let k := fun p => (choose p, p); have hk : k.Injective := fun _ _ eq => congrArg Prod.snd eq
  have hsel := map_infinitePi_infinitePi_of_inj (P := fun i : Bool × P => μ i.2) hk
  rw [← hflat, map_map (by fun_prop) (by fun_prop)] at hsel; change (ν.prod ν).map sel = ν
  rw [← hpair, map_map hm (by fun_prop)]; refine Eq.trans ?_ hsel
  apply congrArg (fun f => ξ.map f); funext q p
  cases h : choose p <;> simp [sel, k, h]

/-- Refreshing coordinates in the image of an injection preserves independent, possibly unequal
marginals, even for an infinite family. -/
theorem extend_preserves {ι : S → P} (hι : Function.Injective ι) : MeasurePreserving (fun q : (P → X) ×
    (S → X) => Function.extend ι q.2 q.1) ((infinitePi μ).prod (infinitePi fun s => μ (ι s))) (infinitePi μ) := by
  let extend := fun q : (P → X) × (S → X) => Function.extend ι q.2 q.1
  have hm : Measurable extend := Measurable.of_eval fun p => by
    by_cases hp : ∃ s, ι s = p
    · obtain ⟨s, rfl⟩ := hp
      simpa only [extend, hι.extend_apply, Function.comp_def] using! (measurable_pi_apply s).comp measurable_snd
    · simpa only [extend, Function.extend_apply' _ _ _ hp, Function.comp_def] using!
        (measurable_pi_apply p).comp measurable_fst
  refine ⟨hm, ?_⟩
  let ν := infinitePi μ; let project := fun x : P → X => x ∘ ι
  have hpr : Measurable project := Measurable.of_eval fun s => measurable_pi_apply (ι s)
  have hp : (ν.prod ν).map (Prod.map id project) = ν.prod (infinitePi fun s => μ (ι s)) := by
    rw [← map_prod_map ν ν measurable_id hpr, map_id]
    exact congrArg (ν.prod ·) (map_infinitePi_infinitePi_of_inj (P := μ) hι)
  change (ν.prod (infinitePi fun s => μ (ι s))).map extend = ν
  rw [← hp, map_map hm (measurable_id.prodMap hpr)]
  refine Eq.trans ?_ (select_preserves μ (fun p => decide (p ∈ Set.range ι))).map_eq
  apply congrArg (fun f => (ν.prod ν).map f); funext q p
  by_cases hp : ∃ s, ι s = p
  · obtain ⟨s, rfl⟩ := hp; simp [extend, project, hι.extend_apply]
  · simp [extend, project, hp, Set.mem_range]

theorem integral_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : S → P} (hι : Function.Injective ι) {f : (P → X) → E} (hf : Integrable f (infinitePi μ)) :
    ∫ x, (∫ y, f (Function.extend ι y x) ∂infinitePi fun s => μ (ι s)) ∂infinitePi μ = ∫ x, f x ∂infinitePi μ := by
  let g := fun q : (P → X) × (S → X) => Function.extend ι q.2 q.1
  let source := (infinitePi μ).prod (infinitePi fun s => μ (ι s))
  have hg := extend_preserves μ hι
  calc
    _ = ∫ q, f (g q) ∂source := (integral_prod _ (hg.integrable_comp_of_integrable hf)).symm
    _ = ∫ x, f x ∂source.map g := (integral_map hg.aemeasurable (hg.map_eq.symm ▸ hf.aestronglyMeasurable)).symm
    _ = _ := by rw [show source.map g = _ from hg.map_eq]

-- Weighted
variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem factored_integral (ν : Measure Y) (w : Y → ℝ) (c : ℝ) (f : Y → E) (g : E)
    (h : ∫ y, w y • f y ∂ν = (∫ y, w y ∂ν) • g) : ∫ y, (w y * c) • f y ∂ν = ∫ y, (w y * c) • g ∂ν := by
  simp_rw [mul_comm (w _) c, mul_smul]; rw [integral_smul, integral_smul, integral_smul_const, h]

end YangMills.Construction.ProductCoordinates
