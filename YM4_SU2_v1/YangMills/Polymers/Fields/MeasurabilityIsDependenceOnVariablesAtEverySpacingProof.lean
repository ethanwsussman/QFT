import YangMills.Polymers.Fields.ActionOfTheLatticeIsometriesOnObservablesProof
import YangMills.Gibbs.Fields.StatesFunctionsAndTheWeakTopologyOfOneLattice
open MeasureTheory Set
namespace YangMills.Construction.InfiniteLattice.MeasurableIffDependsOnlyProof
variable {a : ℝ}

theorem linksInside_eq (S : Set AmbientSpace) : linksInside a S = positiveLinksWithin a S := by
  ext b; simp [linksInside, positiveLinksWithin, positiveLinks, mem_positiveLinks_iff, LinksLieIn, linksWithin]
theorem measurableIffDependsOnly_of_pos (ha : 0 < a) : MeasurableIffDependsOnly a := by
  have hlinks (M : Set (Link a)) (F : GaugeField a → ℂ) (hM : IsLinkSet M)
      (hF : IsBoundedObservable F) : Measurable[linkSigma M] F ↔ DependsOnlyOn M F := by
    have hpos : M ⊆ positiveLinkSet a := fun _ hb => mem_positiveLinks_iff.mpr (hM hb)
    exact ⟨FieldsAtSpacing.LinkFunctions.dependsOnlyOnLinks_of_isLinkMeasurable,
      fun h => FieldsAtSpacing.LinkFunctions.isLinkMeasurable_of_dependsOnlyOnLinks ha hpos hF h⟩
  have hsigma (S : Set AmbientSpace) :
      (regionSigma S : MeasurableSpace (GaugeField a)) = linkSigma (linksInside a S) := by
    rw [linksInside_eq, FieldsAtSpacing.LinkFunctions.regionSigma_eq_linkSigma]
  have hins (S : Set AmbientSpace) : IsLinkSet (linksInside a S) := fun _ hb => hb.1
  refine ⟨hlinks, hsigma, fun S => ?_, fun F hF => ?_⟩
  · ext F; simp only [regionObservables, IsRegionMeasurable, Set.mem_ofPred_eq]; rw [hsigma]
    exact and_congr_right fun hF => hlinks _ F (hins S) hF
  · refine ⟨fun ⟨S, hS, hm⟩ => ?_, fun ⟨M, hM, hfin, hd⟩ => ?_⟩
    · refine ⟨linksInside a S, hins S, ?_, (hlinks _ F (hins S) hF).mp (by rwa [← hsigma])⟩
      rw [linksInside_eq]; exact FieldsAtSpacing.LinkFunctions.finite_positiveLinksWithin ha hS
    · refine ⟨(fun b : Link a => (b.initial : AmbientSpace)) '' M ∪
        (fun b : Link a => (b.terminal : AmbientSpace)) '' M, ((hfin.image _).union (hfin.image _)).isBounded, ?_⟩
      exact ((hlinks M F hM hF).mpr hd).mono (biSup_mono fun b hb =>
        ⟨Or.inl ⟨b, hb, rfl⟩, Or.inr ⟨b, hb, rfl⟩⟩) le_rfl
end YangMills.Construction.InfiniteLattice.MeasurableIffDependsOnlyProof
