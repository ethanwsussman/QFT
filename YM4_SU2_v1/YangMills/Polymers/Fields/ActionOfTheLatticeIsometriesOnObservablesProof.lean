import YangMills.Gibbs.Fields.ReflectionPositivityAndOneTranslationProof
import YangMills.Gibbs.Fields.SpaceOfConfigurationsAndLatticeIsometries
import YangMills.Polymers.States.FromSixteenCopiesToOneBoxProof
import YangMills.Gibbs.Fields.LatticeIsometriesOfFourSpaceAsBijections
import YangMills.Gibbs.Fields.PeriodicGibbsStatesAndDilation
open MeasureTheory Set
namespace YangMills.Construction.InfiniteLattice
namespace SymmetryAction
variable {a : ℝ}
theorem linkMap_linkMap {t r : LatticeSymmetry a} (h : ∀ x, t.toFun (r.toFun x) = x) (b : Link a) :
    t.linkMap (r.linkMap b) = b := Link.ext (Subtype.ext (h b.initial)) (Subtype.ext (h b.terminal))
theorem pullbackField_pullbackField {t r : LatticeSymmetry a} (h : ∀ x, t.toFun (r.toFun x) = x) (U : GaugeField a) :
    r.pullbackField (t.pullbackField U) = U := Subtype.ext (funext fun b => congrArg U.1 (linkMap_linkMap h b))
theorem actOn_actOn {t r : LatticeSymmetry a} (h : ∀ x, r.toFun (t.toFun x) = x) (F : GaugeField a → ℂ) :
    r.actOn (t.actOn F) = F :=
  funext fun U => congrArg F (pullbackField_pullbackField h U)
theorem exists_isInverse (r : LatticeSymmetry a) : ∃ t : LatticeSymmetry a, t.IsInverse r := by
  let e := Equiv.ofBijective r.toFun r.toFun_bijective
  have hr (x) : r.toFun (e.symm x) = x := e.apply_symm_apply x
  have hl (x) : e.symm (r.toFun x) = x := e.symm_apply_apply x
  refine ⟨⟨e.symm, fun x y => ?_, (e.eq_image_iff_symm_image_eq _ _).mp r.image_eq.symm⟩, hl, hr⟩
  rw [← r.preservesDist, hr, hr]
theorem actOn_mem_regionObservables (r : LatticeSymmetry a) (S : Set AmbientSpace) (F : GaugeField a → ℂ)
    (hF : F ∈ boundedRegionObservables a S) : r.actOn F ∈ boundedRegionObservables a (r.setImage S) :=
  ⟨hF.1.actOn r, Measurable.comp hF.2 (r.measurable_pullbackField_image S)⟩
theorem boundedRegionObservables_mono {S S' : Set AmbientSpace} (h : S ⊆ S') : boundedRegionObservables a S ⊆
    boundedRegionObservables a S' := fun _ hF => ⟨hF.1, Measurable.mono hF.2 (regionSigma_mono h) le_rfl⟩
theorem mem_localRegionObservables {S : Set AmbientSpace} {F : GaugeField a → ℂ} : F ∈ localRegionObservables a S ↔
      ∃ Q : Set AmbientSpace, Bornology.IsBounded Q ∧ F ∈ boundedRegionObservables a (S ∩ Q) := by
  simp only [localRegionObservables, mem_iUnion, Set.mem_ofPred_eq, exists_prop]
theorem isBounded_imageSet (r : LatticeSymmetry a) {Q : Set AmbientSpace}
    (hQ : Bornology.IsBounded Q) : Bornology.IsBounded (r.setImage Q) := r.isBounded_image r.continuous_toFun hQ
theorem surjective_pullbackField (r : LatticeSymmetry a) : Function.Surjective r.pullbackField :=
  match exists_isInverse r with | ⟨t, hl, _⟩ => fun V => ⟨t.pullbackField V, pullbackField_pullbackField hl V⟩
theorem isSymmetricUnder_comp {ν : Measure (GaugeField a)} {r r' : LatticeSymmetry a} (h : IsSymmetricUnder ν r)
    (h' : IsSymmetricUnder ν r') : IsSymmetricUnder ν (r.comp r') := fun A hA => (h _ (hA.actOn r')).trans (h' A hA)
theorem symmetryActionOnObservables : SymmetryActionOnObservables := fun a =>
  { bounded := fun r _ hF => hF.actOn r
    norm := fun r F => (surjective_pullbackField r).iSup_comp fun U => ‖F U‖
    mono := by
      intro S T h F hF; obtain ⟨Q, hQ, hF⟩ := mem_localRegionObservables.1 hF
      exact mem_localRegionObservables.2 ⟨Q, hQ, boundedRegionObservables_mono (inter_subset_inter_left Q h) hF⟩
    transport := by
      intro r S F hF; obtain ⟨Q, hQ, hF⟩ := mem_localRegionObservables.1 hF
      exact mem_localRegionObservables.2 ⟨r.setImage Q, isBounded_imageSet r hQ,
        boundedRegionObservables_mono (image_inter_subset _ _ _) (actOn_mem_regionObservables r (S ∩ Q) F hF)⟩
    symmetries := fun ν _ =>
      ⟨fun _ _ h h' => isSymmetricUnder_comp h h',
        fun v hv n => (periodSubgroup ν).zsmul_mem (show v ∈ periodSubgroup ν from hv) n⟩ }
end SymmetryAction

namespace LatticeSymmetryFacts
variable {a : ℝ}
theorem orientedRepresentative_of_pos {b : Link a} (h : b.IsPositivelyOriented) :
    b.orientedRepresentative = b := by rw [Link.orientedRepresentative, if_pos h]
theorem orientedRepresentative_of_not_pos {b : Link a} (h : ¬ b.IsPositivelyOriented) :
    b.orientedRepresentative = b.opposite := by rw [Link.orientedRepresentative, if_neg h]
theorem orientedRepresentative_linkMap_cancel (ha : a ≠ 0)
    {r s : LatticeSymmetry a} (h : ∀ x, r.toFun (s.toFun x) = x) {b : Link a} (hb : b ∈ positiveLinks a) :
    (r.linkMap (s.linkMap b).orientedRepresentative).orientedRepresentative = b := by
  by_cases hp : (s.linkMap b).IsPositivelyOriented
  · rw [orientedRepresentative_of_pos hp, SymmetryAction.linkMap_linkMap h]
    exact orientedRepresentative_of_pos hb
  rw [orientedRepresentative_of_not_pos hp]
  change (r.linkMap (s.linkMap b)).opposite.orientedRepresentative = b; rw [SymmetryAction.linkMap_linkMap h]
  exact orientedRepresentative_of_not_pos (Link.opposite_not_positive_of_ne_zero ha hb)
theorem isLinkSet_linkImage (ha : a ≠ 0) (r : LatticeSymmetry a) (M : Set (Link a)) : IsLinkSet (r.linkImage M) := by
  rintro _ ⟨b, _, rfl⟩; change (r.linkMap b).orientedRepresentative.IsPositivelyOriented
  rcases Link.xor_positive_opposite ha (r.linkMap b) with ⟨h, _⟩ | ⟨h', h⟩
  · rwa [orientedRepresentative_of_pos h]
  · rwa [orientedRepresentative_of_not_pos h]
theorem dependsOnlyOn_linkImage (r : LatticeSymmetry a) {M : Set (Link a)}
    {F : GaugeField a → ℂ} (h : DependsOnlyOn M F) :
    DependsOnlyOn (r.linkImage M) (r.actOn F) := fun U U' hU => by
  refine h _ _ fun b hb => ?_
  have hm : (r.linkMap b).orientedRepresentative ∈ r.linkImage M := ⟨b, hb, rfl⟩; have h1 := hU _ hm
  change U.1 (r.linkMap b) = U'.1 (r.linkMap b)
  if hp : (r.linkMap b).IsPositivelyOriented then rwa [orientedRepresentative_of_pos hp] at h1 else ?neg
  · rw [orientedRepresentative_of_not_pos hp] at h1
    suffices h2 : (U.1 (r.linkMap b))⁻¹ = (U'.1 (r.linkMap b))⁻¹ from inv_injective h2
    · rwa [← U.2, ← U'.2]
end LatticeSymmetryFacts
open LatticeSymmetryFacts in
theorem latticeSymmetryProperties_of {a : ℝ} (ha : 0 < a)
    (localFunctions : LocalFunctionProperties a) : LatticeSymmetryProperties a := by
  obtain ⟨-, -, -, -, -, hsep, -, hsupp⟩ := localFunctions
  have clocImage (t : LatticeSymmetry a) (F : GaugeField a → ℂ) (hF : F ∈ continuousLocalFunctions a) :=
    t.actOn_mem_continuousLocalFunctions t.continuous_toFun hF
  intro r; obtain ⟨s, hsr, hrs⟩ := SymmetryAction.exists_isInverse r
  refine ⟨?_, ?_, @fun F hF hL => ?_, @fun ν hν => ?_⟩
  · exact LeftInvOn.injOn (f₁' := fun b => (s.linkMap b).orientedRepresentative)
      (fun b hb => orientedRepresentative_linkMap_cancel ha.ne' hsr hb)
  · ext F; refine ⟨?_, fun hF => ⟨s.actOn F, clocImage s F hF, SymmetryAction.actOn_actOn hrs F⟩⟩
    rintro ⟨F', hF', rfl⟩; exact clocImage r F' hF'
  · obtain ⟨hd, -, hfin, -⟩ := hsupp F hF hL
    exact (hsupp _ (hF.actOn r) (hL.actOn r r.continuous_toFun)).2.2.2 _
      (isLinkSet_linkImage ha.ne' r _) (hfin.image _) (dependsOnlyOn_linkImage r hd)
  · have hmeas : Measurable r.pullbackField := r.continuous_pullbackField.measurable
    have hint : ∀ F : GaugeField a → ℂ, IsBoundedObservable F → stateEval (ν.map r.pullbackField) F =
      stateEval ν (r.actOn F) := fun F hF => integral_map hmeas.aemeasurable hF.1.aestronglyMeasurable
    refine ⟨inferInstance, hint, fun hI F hF => hI F hF.1, fun hI A hA => ?_⟩
    have heq : ν.map r.pullbackField = ν := hsep (ν.map r.pullbackField) ν inferInstance hν fun F hF => (hint F hF.1).trans (hI F hF)
    change stateEval ν (r.actOn A) = stateEval ν A; rw [← hint A hA, heq]
end YangMills.Construction.InfiniteLattice
