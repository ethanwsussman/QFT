import YangMills.Response.Observables.RunningCouplingSlope
import YangMills.Expansion.Coupling.OrderedSlopeData
import YangMills.Expansion.Bounds.TheFinerExpansionReturnsProof


namespace YangMills.Construction.CouplingFlow
open RenormalizationStepParameters FamilyNorms RunningCouplingSlope WeightedResponses

theorem descent_from_selected_expansion (hP : stepPiecesStatement)
    (hSlope : ∀ a : ℝ, 1 ≤ a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsAdmissibleParametersAt a L → CommonOneLoopSlopeAt a L)
    : FlowDescendsAtSelectedParameters := fun a ha => by
  obtain ⟨L₀, HS⟩ := hSlope a ha
  obtain ⟨r, hr, H⟩ := hP.choose_spec.2; refine ⟨max L₀ 2, r, hr, fun L _ hL => ?_⟩
  by_cases hAT : IsAdmissibleParametersAt a L
  · obtain ⟨cH, _, hAvg⟩ := HS L ((le_max_left _ _).trans hL) hAT
    have h2 : 2 ≤ L := (le_max_right _ _).trans hL
    have hpos : 0 < slopeConst L := by
      unfold slopeConst; positivity [(Real.log_pos (by exact_mod_cast (show 1 < L by omega)) : 0 < Real.log L)]
    refine ⟨3 / 4 * slopeConst L, 2 * cH, by positivity, fun T hTa hTL hT hOn hrt => ?_⟩
    obtain ⟨Y, hF⟩ := H T hT hrt (selectedColdRegime_pieces hOn hP)
    have hav := hAvg T hT hTa hTL; obtain ⟨Z, hZ⟩ := hF (slopeConst L / 4) (by positivity)
    refine ⟨max (max Y Z) T.floorMin, fun y hy hRet hWil β hβ j hstay i hij => ?_⟩
    obtain ⟨⟨hY, hZ'⟩, hmin⟩ := (show (Y ≤ y ∧ Z ≤ y) ∧ T.floorMin ≤ y by simpa only [max_le_iff] using hy)
    have hf : RefinedExpansionHolds T y (slopeConst L / 4) := by
      refine ⟨hT.fits _ hmin, hRet, by positivity, ?_, ?_, hWil⟩
      · simpa only [max_eq_left hZ'] using hZ y hY hRet
      · intro ε hε; obtain ⟨W, hW⟩ := hF ε hε; exact ⟨max y W, hW y hY hRet⟩
    exact drop_of_slope le_rfl hav (followsFlowAbove_couplingAt hf le_rfl hf.small β) le_rfl i j hij hstay
  · exact ⟨1, 0, one_pos, fun T hTa hTL hT _ _ => (hAT ⟨T, hT, hTa, hTL⟩).elim⟩

end YangMills.Construction.CouplingFlow
