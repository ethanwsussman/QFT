import YangMills.Gibbs.Fields.PeriodicGibbsStatesAtASpacing
import YangMills.Gibbs.Fields.PeriodGroupsAndCompactness
import YangMills.Gibbs.Fields.ActionOfTheLatticeIsometriesOnObservables
import YangMills.Gibbs.Fields.FunctionsOfSomeOfTheBondsAndClassesStableUnderBoundedLimitsProof
open scoped Matrix
namespace YangMills.Construction
open MeasureTheory Filter GibbsAtFixedSpacing
namespace InfiniteLattice.WeakCompactness
theorem weakCompactnessAndSymmetryOfStates_holds (he : ElementaryLatticeFacts) (hAct : SymmetryActionOnObservables) :
    WeakCompactnessAndSymmetryOfStates := fun a ha => by
  obtain ⟨-, -, -, hLoc, -, -, -, hIso⟩ := he a 1 ha one_pos
  refine ⟨hLoc.2.2.2.2.2.1, inferInstance, ?_, fun ν hν => ((hAct ⟨a, ha⟩).symmetries ν hν).1⟩
  · intro ν r hν; have hInvar := ((hIso r).2.2.2 ν hν).2.2
    exact ⟨fun h F hF => h F (IsBoundedObservable.of_continuous hF), fun h => hInvar.2 fun F hF => h F hF.2.2⟩
end InfiniteLattice.WeakCompactness

open NormalFamilies LatticeConventions
namespace InfiniteLattice.BasicStructure
theorem supportFacts_of {a : ℝ} (ha : 0 < a) (hElem : ElementaryLatticeFacts) : SupportFacts a := by
  obtain ⟨-, -, -, hLoc, -, -, -, hIso⟩ := hElem a 1 ha one_pos
  obtain ⟨-, -, -, -, -, -, hInter, hSupp⟩ := hLoc
  refine ⟨fun F hF hl => ?_, fun F hF v => ?_⟩
  · obtain ⟨hDep, hSet, hFin, hLeast⟩ := hSupp F hF hl; refine ⟨hFin, hDep, fun 𝓜 h𝓜 hM => ?_⟩
    have hI := hInter F _ _ hF hl h𝓜 hSet hM hDep
    exact fun b hb => (hLeast (𝓜 ∩ InfiniteLattice.observableSupport F)
      (fun b hb => h𝓜 hb.1) (hFin.subset Set.inter_subset_right) hI hb).1
  · obtain ⟨-, hCl, hSu, -⟩ := hIso (InfiniteLattice.shift v); exact ⟨hCl.subset ⟨F, hF, rfl⟩, hSu F hF.1 hF.2.1⟩
theorem statement_holds (hS : WeakCompactnessAndSymmetryOfStates)
    (hM : LatticeMirrorNaming.Statement) (hSym : FieldSpace.SymmetryProperties)
    (hElem : ElementaryLatticeFacts) (hGibbs : GibbsClassStructure) (hProp : PeriodLatticeProperties) : Statement := by
  refine ⟨fun a ha β hβ => ?_, hProp⟩
  obtain ⟨-, -, hSpec, hLoc, -, -, -, hIso⟩ := hElem a β ha hβ
  have hEq : gibbsClass ha β = {ν | IsGibbs β ν} := by
    ext ν; refine ⟨fun h => ⟨h.1, ha, fun W F hF => (hGibbs a ha β hβ).1 W F hF ν h⟩, ?_⟩
    rintro ⟨hp, _, h⟩; exact ⟨hp, fun W F hF => h W F hF.1⟩
  have hPer : periodicGibbsClass ha β = {ν | IsPeriodicGibbs β ν} := by
    ext ν
    simp only [periodicGibbsClass, subgroupInvariantGibbsClass, Set.mem_iUnion, Set.mem_ofPred_eq,
      hEq, IsPeriodicGibbs, IsPeriodicMeasure, exists_prop]
    exact ⟨fun ⟨Q, hQ, hg, hi⟩ => ⟨hg, Q, hQ, hi⟩, fun ⟨hg, Q, hQ, hi⟩ => ⟨Q, hQ, hg, hi⟩⟩
  refine ⟨hLoc, fun g => ⟨(hSym a ha).1 g, fun F hF => (hIso g).2.1.subset ⟨F, hF, rfl⟩⟩,
    hS a ha, ?_, supportFacts_of ha hElem, hSpec, hPer, ?_, hM a ha⟩
  · intro S F hF; rw [IsRegionMeasurable, FieldsAtSpacing.LinkFunctions.regionSigma_eq_linkSigma] at hF
    exact ⟨hF, FieldsAtSpacing.LinkFunctions.dependsOnlyOnLinks_of_isLinkMeasurable hF⟩
  · ext ν
    exact ⟨fun ⟨k₁, k₂⟩ => ⟨hEq.subset k₁, fun v => k₂ v (AddSubgroup.mem_top v)⟩,
      fun ⟨k₁, k₂⟩ => ⟨hEq.symm.subset k₁, fun v _ => k₂ v⟩⟩
end InfiniteLattice.BasicStructure
end YangMills.Construction
