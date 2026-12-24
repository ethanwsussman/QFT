import YangMills.Gibbs.Fields.FunctionsOfSomeOfTheBondsAndClassesStableUnderBoundedLimits
import YangMills.Gibbs.Fields.SpaceOfConfigurationsAndSpaceOfMeasures
import YangMills.Gibbs.Fields.WilsonKernelOnObservables
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate NNReal
namespace YangMills.Construction
open InfiniteLattice InfiniteLattice.WilsonOperator
namespace FieldsAtSpacing.LinkFunctions
variable {a : ℝ}
theorem dependsOnlyOnLinks_of_isLinkMeasurable {L : Set (Link a)} {F : GaugeField a → ℂ}
    (h : IsLinkMeasurable L F) : DependsOnlyOnLinks L F := fun U V hUV => by
  rw [IsLinkMeasurable, linkSigma_eq_comap_pi] at h; exact h.factorsThrough (funext fun b => hUV b b.2)

/-- Filling unobserved links with the identity gives a measurable factor on the observed coordinates. -/
theorem factor_of_dependsOnlyOnLinks (ha : 0 < a) {L : Set (Link a)}
    (hL : L ⊆ positiveLinkSet a) {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) (h : DependsOnlyOnLinks L F) :
    ∃ f : LinkVariables L → ℂ, Measurable f ∧ (∃ C : ℝ, ∀ V, ‖f V‖ ≤ C) ∧ ∀ U, F U = f (restrictField U L) := by
  obtain ⟨C, hC⟩ := hF.2
  refine ⟨_, hF.1.comp (continuous_fillLinks ha hL).measurable, ⟨C, fun V => hC _⟩, fun U => ?_⟩
  exact h _ _ fun b hb => (gluedField_apply_of_mem ha hL (restrictField U L) (trivialField a) ⟨b, hb⟩).symm
theorem isLinkMeasurable_of_dependsOnlyOnLinks (ha : 0 < a) {L : Set (Link a)} (hL : L ⊆ positiveLinkSet a)
    {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) (h : DependsOnlyOnLinks L F) : IsLinkMeasurable L F := by
  obtain ⟨f, hf, -, he⟩ := factor_of_dependsOnlyOnLinks ha hL hF h
  rw [IsLinkMeasurable, linkSigma_eq_comap_pi,
    show F = f ∘ (fun U : GaugeField a => restrictField U L) from funext he]
  exact hf.comp (comap_measurable fun U : GaugeField a => restrictField U L)
theorem regionSigma_eq_linkSigma (S : Set AmbientSpace) : (regionSigma S : MeasurableSpace (GaugeField a)) =
    linkSigma (positiveLinksWithin a S) := linkSigma_eq_positive_of_opposite _ fun _ hb => ⟨hb.2, hb.1⟩
theorem linkSigma_le_borel (L : Set (Link a)) : linkSigma L ≤ (inferInstance : MeasurableSpace (GaugeField a)) :=
  iSup₂_le fun b _ => Measurable.comap_le (GaugeField.continuous_link b).measurable
theorem finite_latticePoints_of_ne_zero (ha : a ≠ 0) {S : Set AmbientSpace}
    (hS : Bornology.IsBounded S) : {x : LatticePoint a | (x : AmbientSpace) ∈ S}.Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge (R / |a|)
  have hfin : (Set.pi univ fun _ : Fin 4 => Set.Icc (-(N : ℤ)) N).Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.image (latticePointHom a)).subset fun x hx => ?_
  obtain ⟨n, hn⟩ := x.2; refine ⟨n, fun μ _ => ?_, Subtype.ext (funext fun μ => (hn μ).symm)⟩
  have h1 : ‖(x : AmbientSpace) μ‖ ≤ R :=
    (norm_le_pi_norm (x : AmbientSpace) μ).trans (mem_closedBall_zero_iff.mp (hR hx) : ‖(x : AmbientSpace)‖ ≤ R)
  rw [hn μ, Real.norm_eq_abs, abs_mul] at h1
  exact abs_le.mp (show |n μ| ≤ (N : ℤ) by exact_mod_cast (((le_div_iff₀ (abs_pos.mpr ha)).mpr h1).trans hN))
theorem finite_positiveLinksWithin (ha : 0 < a) {S : Set AmbientSpace}
    (hS : Bornology.IsBounded S) : (positiveLinksWithin a S).Finite := by
  refine (((finite_latticePoints_of_ne_zero ha.ne' hS).prod (finite_univ (α := Fin 4))).image
    fun q => Link.forwardFrom q.1 q.2).subset ?_
  rintro b ⟨⟨x, κ, rfl⟩, hb⟩; exact ⟨(x, κ), ⟨hb.1, mem_univ _⟩, rfl⟩
theorem mem_regionObservables_of_dependsOnlyOnLinks (ha : 0 < a) {S : Set AmbientSpace}
    {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) (h : DependsOnlyOnLinks (positiveLinksWithin a S) F) :
    F ∈ boundedRegionObservables a S := ⟨hF, by
  change Measurable[regionSigma S] F; rw [regionSigma_eq_linkSigma]
  exact isLinkMeasurable_of_dependsOnlyOnLinks ha inter_subset_left hF h⟩
theorem faceEnergy_mem_Icc (U : Link a → Matrices.ComplexMatrix2.specialUnitary)
    (p : ElementaryPlaquette a) : faceEnergy U p ∈ Icc (0 : ℝ) 2 := by
  exact Matrices.ComplexMatrix2.traceEnergy_mem_Icc (faceHolonomy U p).2
theorem mem_positiveLinksWithin_of_mem_edgeList {S : Set AmbientSpace} {p : ElementaryPlaquette a}
    (h : ContainsCorners S p) {b : Link a} (hb : b ∈ p.edges) : b ∈ positiveLinksWithin a S := by
  obtain ⟨hp, hi, ht⟩ := mem_edgesOf_of_mem_edges p hb; exact ⟨hp, h _ hi, h _ ht⟩
theorem finite_plaquettes_center_mem (ha : 0 < a) {Q : Set AmbientSpace}
    (hQ : Bornology.IsBounded Q) : {p : ElementaryPlaquette a | p.center ∈ Q}.Finite := by
  let step (μ : Fin 4) : AmbientSpace := Pi.single μ (a / 2)
  have hs := (Set.finite_range step).isBounded
  have hfin := (finite_latticePoints_of_ne_zero ha.ne' ((hQ.sub hs).sub hs)).prod
    ((finite_univ (α := Fin 4)).prod (finite_univ (α := Fin 4)))
  refine Set.Finite.of_finite_image
    (f := fun p : ElementaryPlaquette a => (p.corner, p.lowAxis, p.highAxis)) (hfin.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨p.center - step p.highAxis, ⟨p.center, hp, _, ⟨p.highAxis, rfl⟩, rfl⟩,
      _, ⟨p.lowAxis, rfl⟩, ?_⟩, mem_univ _, mem_univ _⟩
    simp [ElementaryPlaquette.center, step]
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h; exact ElementaryPlaquette.ext h.1 h.2.1 h.2.2
theorem faceFunctionProperties (ha : 0 < a) : FaceFunctionProperties a := by
  refine ⟨fun p U => faceEnergy_mem_Icc U p, fun Q hQ => finite_plaquettes_center_mem ha hQ, ?_⟩
  intro v hv S hS
  refine mem_regionObservables_of_dependsOnlyOnLinks ha
    (IsBoundedObservable.of_continuous (continuous_smearedEnergy hv)) (@fun U V hUV => ?_)
  rw [smearedEnergy_eq_finsetSum hv, smearedEnergy_eq_finsetSum hv]; refine Finset.sum_congr rfl fun p hp => ?_
  rw [faceEnergy_congr p fun b hb =>
    hUV b (mem_positiveLinksWithin_of_mem_edgeList (hS p (hv.mem_toFinset.mp hp)) hb)]
theorem linkFunctionsStatement_holds : LinkFunctionsStatement := fun _ ha =>
  ⟨borel_eq_linkSigmaAlgebra ha, faceFunctionProperties ha⟩
end FieldsAtSpacing.LinkFunctions
end YangMills.Construction
