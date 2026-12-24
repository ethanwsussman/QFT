import YangMills.Expansion.Bounds.TheSharesAtDrawnParametersProof
namespace YangMills.Construction.PlaneFieldAction
open BlockAverages ColdStepAtMirrorFrames TopLevelSites TorusFields TorusLumps PlaneFields
theorem leastActionAtPlaneField_of (hmin : constantCurvatureMinimalActionStatement)
    (hab : TopOfConstantCurvatureChainIsAbelian) (hpar : AdmissibleParametersExist) :
    LeastActionAtPlaneField := fun T hD => by
  obtain ⟨c, -, -, -, -, -, -, -, hc⟩ := hpar T.coupling T.δ₁ T.side T.lam T.ρA T.σA T.cg T.N hD.a_ge hD.L_odd hD.chain
  obtain ⟨γ₀, hγ₀, hLA⟩ := hmin T.coupling T.side c hD.a_ge hD.L_odd hc
  obtain ⟨γ₁, hγ₁, hAb⟩ := hab T.side hD.L_odd
  refine ⟨min γ₀ γ₁, lt_min hγ₀ hγ₁, fun t n l _ X μ ν hn hX hμν hg => ?_⟩
  refine ⟨restrictToTorus n (constantCurvatureChain (torusFrame T.side t n) X μ ν l (torusFrame T.side t n).top),
    hAb (torusFrame T.side t n) X μ ν n l rfl (fun _ => rfl) hn hX hμν (hg.trans (min_le_right _ _)), ?_⟩
  have h := (hLA (torusFrame T.side t n) X μ ν n l rfl (fun _ => rfl) hn hX hμν (hg.trans (min_le_left _ _))).2
  show minimalAction T.coupling (cellsOfSites (torusFrame T.side t n) (Finset.univ : Finset (TorusSite n))) (t + 1)
    (readAtLevel (torusFrame T.side t n) (torusFrame T.side t n).top _) = _
  rwa [TopLevelSites.cellsOfSites_univ (F := torusFrame T.side t n) (n := n) (fun _ => rfl),
    RunningCouplingSlope.TorusComparison.readAtLevel_restrictToTorus
      (TopFamilyEvaluations.period_torusFrame_top (L := T.side) (t := t) (n := n))]
end YangMills.Construction.PlaneFieldAction

namespace YangMills.Construction.ShareFamilies
open YangMills.Construction.BlockAverages YangMills.Construction.TorusLumps YangMills.Construction.TorusFields YangMills.Construction.PlaneFields YangMills.Construction.RenormalizationStepParameters
theorem levelSharesHaveUnitCurvatureForm_of_parts (h1 : InvariantFamilyCurvatureForm)
    (h2 : SecondOrderAtAbelianFields) (h3 : LevelSharesFormCurvatureFamily) (h4 : LeastActionAtPlaneField) :
    LevelSharesHaveUnitCurvatureForm := fun T hD t => by
  obtain ⟨γ₀, hγ₀, hLA⟩ := h4 T hD
  have hF := hD.fits T.floorMin le_rfl
  obtain ⟨hfam, hcar, hsum⟩ := h3 T hD T.floorMin le_rfl t
  exact AlongParameters.unitCurvatureForm_of_planeAction (L := T.side) h1 h2 hF hfam hcar hD.σ_pos
    (by have := hD.L_ge; omega) hγ₀ hsum fun n _ hn hg =>
      hLA t n 1 quaternionI 0 1 hn FamilyNorms.norm_quaternionI (by decide) hg
end YangMills.Construction.ShareFamilies
