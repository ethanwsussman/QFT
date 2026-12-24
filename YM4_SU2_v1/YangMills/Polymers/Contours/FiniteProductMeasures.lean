import Mathlib
open MeasureTheory Set
open scoped ENNReal Classical
namespace YangMills.Construction.FiniteProductMeasures

theorem measurePreserving_piSigmaUncurry {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {X : ∀ i, κ i → Type*} [∀ i j, MeasurableSpace (X i j)]
    (μ : ∀ i j, Measure (X i j)) [∀ i j, SigmaFinite (μ i j)] : MeasurePreserving (MeasurableEquiv.piCurry X).symm
      (Measure.pi fun i => Measure.pi (μ i)) (Measure.pi fun p : Σ i, κ i => μ p.1 p.2) := by
  let e := MeasurableEquiv.piCurry X; refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e.symm ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun j => s ⟨i, j⟩ := by
    ext f; simp [e, Set.mem_pi, Sigma.forall, Sigma.uncurry]
  rw [hpre, Measure.pi_pi, Fintype.prod_sigma]; simp only [Measure.pi_pi]

theorem measurePreserving_uncurry {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : ι → κ → Measure X) [∀ i j, SigmaFinite (μ i j)] : MeasurePreserving (MeasurableEquiv.curry ι κ X).symm
      (Measure.pi fun i => Measure.pi (μ i)) (Measure.pi fun p : ι × κ => μ p.1 p.2) := by
  exact (measurePreserving_piCongrLeft (α := fun _ : (Σ _ : ι, κ) => X)
    (fun p => μ p.1 p.2) (Equiv.sigmaEquivProd ι κ).symm).symm.comp
      (measurePreserving_piSigmaUncurry (κ := fun _ : ι => κ) (X := fun _ _ => X) μ)

variable {ι : Type*} [Fintype ι] {A B : ι → Type*} [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
  (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] in
theorem measurePreserving_piProdSplit : MeasurePreserving (fun p : (∀ i, A i) × (∀ i, B i) => fun i => (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  have hmeas : Measurable (fun p : (∀ i, A i) × (∀ i, B i) => fun i => (p.1 i, p.2 i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).prodMap (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩; symm
  refine Measure.pi_eq_generateFrom
    (C := fun i => Set.image2 (· ×ˢ ·) {s : Set (A i) | MeasurableSet s} {t : Set (B i) | MeasurableSet t})
    (fun i => generateFrom_prod) (fun i => isPiSystem_prod)
    (fun i => (μ i).toFiniteSpanningSetsIn.prod (ν i).toFiniteSpanningSetsIn) ?_
  intro s hs; choose a ha b hb hab using hs
  have hset : MeasurableSet (Set.pi univ s) := MeasurableSet.univ_pi fun i => by
    rw [← hab i]; exact (ha i).prod (hb i)
  rw [Measure.map_apply hmeas hset]
  have hpre : (fun p : (∀ i, A i) × (∀ i, B i) => fun i => (p.1 i, p.2 i)) ⁻¹' Set.pi univ s =
      Set.pi univ a ×ˢ Set.pi univ b := by
    ext ⟨x, y⟩; simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod, ← hab, forall_and]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← hab i, Measure.prod_prod]
section PiIntegrals
variable {I : Type} [Fintype I] {X : I → Type} [∀ i, MeasurableSpace (X i)]
theorem lintegral_pi_prod_apply_eq_prod (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (g : ∀ i, X i → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) : ∫⁻ x, ∏ i, g i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, g i y ∂μ i := by
  by_cases hne : Nonempty (∀ i, X i)
  · obtain ⟨x₀⟩ := hne
    have hm : Measurable fun x : ∀ i, X i => ∏ i, g i (x i) :=
      Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
    have key : ∀ (s : Finset I) (x : ∀ i, X i),
        (∫⋯∫⁻_s, (fun x : ∀ i, X i => ∏ i, g i (x i)) ∂μ) x =
          (∏ i ∈ s, ∫⁻ y, g i y ∂μ i) * ∏ i ∈ Finset.univ \ s, g i (x i) := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        exact fun x => by simp [lmarginal_empty]
      | insert i s hi ih =>
        intro x; rw [lmarginal_insert _ hm hi]; simp only [ih]
        have e (xi : X i) : ∏ j ∈ Finset.univ \ s, g j (Function.update x i xi j) =
            g i xi * ∏ j ∈ Finset.univ \ insert i s, g j (x j) := by
          rw [← Finset.mul_prod_erase _ _ (show i ∈ Finset.univ \ s by simp [hi]), Function.update_self, Finset.sdiff_insert]
          congr 1
          exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [e]
        rw [Finset.prod_insert hi, lintegral_const_mul _ ((hg i).mul_const _), lintegral_mul_const _ (hg i)]
        ring
    rw [lintegral_eq_lmarginal_univ x₀, key]; simp
  · obtain ⟨i, hi⟩ : ∃ i, IsEmpty (X i) := by
      by_contra! h; exact hne (Classical.nonempty_pi.mpr h)
    have : IsEmpty (∀ i, X i) := not_nonempty_iff.mp hne
    rw [Measure.eq_zero_of_isEmpty (Measure.pi μ), lintegral_zero_measure]; symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Measure.eq_zero_of_isEmpty (μ i), lintegral_zero_measure])
theorem pi_withDensity_eq (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (g : ∀ i, X i → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    [∀ i, SigmaFinite ((μ i).withDensity (g i))] : Measure.pi (fun i => (μ i).withDensity (g i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, g i (x i)) := Measure.pi_eq fun s hs => by
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi, lintegral_pi_prod_apply_eq_prod _ _ hg]
  simp_rw [withDensity_apply _ (hs _)]
end PiIntegrals
theorem map_pi_append_dirac {I J : Type*} [Fintype I] [Fintype J]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)] {Y : J → Type*} [∀ j, MeasurableSpace (Y j)]
    (e : J → I) (he : Function.Injective e) (default : ∀ i, X i)
    (v : ∀ j, Y j → X (e j)) (hv : ∀ j, Measurable (v j)) (f : (∀ j, Y j) → ∀ i, X i)
    (hon : ∀ a j, f a (e j) = v j (a j)) (hoff : ∀ a i, i ∉ Set.range e → f a i = default i)
    (μ : ∀ j, Measure (Y j)) [∀ j, SigmaFinite (μ j)] (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)]
    (hμ : ∀ j, (μ j).map (v j) = ν (e j)) (hν : ∀ i, i ∉ Set.range e → ν i = Measure.dirac (default i)) :
    (Measure.pi μ).map f = Measure.pi ν := by
  let C := (Set.range e)ᶜ
  let q : J ⊕ C ≃ I := (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl C)).trans (Equiv.Set.sumCompl (Set.range e))
  let fixed : ∀ i : C, X i := fun i => default i
  have hDirac : (Measure.pi fun i : C => ν i) = Measure.dirac fixed := by
    have h (i : C) : ν i = Measure.dirac (fixed i) := hν i i.2
    simp_rw [h]; simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_dirac fixed
  have hComponents : MeasurePreserving (fun (a : ∀ j, Y j) j => v j (a j))
    (Measure.pi μ) (Measure.pi fun j => ν (e j)) := measurePreserving_pi μ _ fun j => ⟨hv j, hμ j⟩
  let join : ((∀ j, X (e j)) × ∀ i : C, X i) → ∀ i, X i :=
    MeasurableEquiv.piCongrLeft X q ∘ (MeasurableEquiv.sumPiEquivProdPi fun a => X (q a)).symm
  have hJoin : MeasurePreserving join
      ((Measure.pi fun j : J => ν (e j)).prod (Measure.pi fun i : C => ν i)) (Measure.pi ν) :=
    (measurePreserving_piCongrLeft ν q).comp (measurePreserving_sumPiEquivProdPi_symm fun a => ν (q a))
  have hPair : Measurable (fun a : (∀ j, X (e j)) => (a, fixed)) := measurable_id.prodMk measurable_const
  have hMap := hJoin.map_eq
  rw [hDirac, Measure.prod_dirac, Measure.map_map hJoin.measurable hPair, ← hComponents.map_eq,
    Measure.map_map (hJoin.measurable.comp hPair) hComponents.measurable] at hMap
  rw [← hMap]; congr 1; funext a i
  let combined := (MeasurableEquiv.sumPiEquivProdPi fun u => X (q u)).symm ((fun j => v j (a j)), fixed)
  change f a i = MeasurableEquiv.piCongrLeft X q combined i; obtain ⟨u, rfl⟩ := q.surjective i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]; rcases u with j | k
  · exact hon a j
  · exact hoff a k k.2
end YangMills.Construction.FiniteProductMeasures
