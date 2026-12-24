import YangMills.Continuum.ConditionsUsedOfALimitAlongStates
import YangMills.Continuum.Tests.ConnectedFunctionInversion
import YangMills.Continuum.CumulantsMomentsAndCentredMoments
import YangMills.Continuum.Limits.RepresentativeAndTheIdentifications
open Filter MeasureTheory
open scoped Topology
namespace YangMills.Construction.LimitTheorem.CutoffRepresentatives
open InfiniteLattice (smearedEnergy compactTestFunctions)
open InfiniteLattice.CutoffRepresentative (centredProduct)
open TestSpaces (SepTuple SepTupleOfCard centredOfCumulants)
open TupleLists (toList ofList ofList_toList toList_ofList)
theorem mem_compactTestFunctions_of_c1 {f : (Fin 4 → ℝ) → ℝ}
    (hf : f ∈ TestSpaces.c1CompactSupp (Set.univ : Set (Fin 4 → ℝ))) : f ∈ compactTestFunctions := by
  obtain ⟨h₁, h₂, -⟩ := hf; exact ⟨h₁.continuous.measurable, h₂.exists_bound_of_continuous h₁.continuous, h₂⟩
theorem identificationsHold_of (hRel : Cumulants.CumulantMomentRelations)
    (hObs : SystemsWithFiveBounds.SmearedObservablesWellDefined) : IdentificationsHold := by
  rintro L hL K μ hμ S hc ⟨n, X⟩; rw [evalOnMap_centredOf]
  -- Expand the finite-cutoff centered moment before passing to the limit.
  have hid (j) : ((∫ U, centredProduct L (K j) (μ j) ⟨n, X⟩ U ∂μ j : ℝ) : ℂ) =
      ∑ π ∈ SetPartition.nonSingletonPartitions n, ∏ J ∈ π.parts,
        InfiniteLattice.ursellFunction (μ j) J.card (TestSpaces.sepRestrict X J).1 := by
    have expansion := (hRel _ (μ j) n (fun i => smearedEnergy (X.1 i)) (fun i =>
      hObs _ (CutoffLattice.spacingAt_pos hL _) _ (mem_compactTestFunctions_of_c1 (X.2.1 i)))).2.2.2.2.1
    rw [SetPartition.singletonFree_eq_nonSingletonPartitions] at expansion
    simp only [Probability.complexExpectation, integral_complex_ofReal, ← Complex.ofReal_sub,
      ← Complex.ofReal_prod] at expansion
    exact expansion
  have hm : Tendsto (fun j => ((∫ U, centredProduct L (K j) (μ j) ⟨n, X⟩ U ∂μ j : ℝ) : ℂ))
      atTop (𝓝 (centredOfCumulants S ⟨n, X⟩ : ℂ)) := by
    simp only [hid, centredOfCumulants]; push_cast
    refine tendsto_finsetSum _ fun π hπ => tendsto_finsetProd _ fun J hJ => ?_
    have h2 := (Finset.mem_filter.mp hπ).2 J hJ
    simpa only [dite_eq_left h2] using! hc J.card h2 (TestSpaces.sepRestrict X J)
  simpa [Function.comp_def] using ((Complex.continuous_re.tendsto _).comp hm :)
end YangMills.Construction.LimitTheorem.CutoffRepresentatives
