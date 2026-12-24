import YangMills.Polymers.Contours.FloorsOfTheParameters
import YangMills.Response.Frames.DensitiesOfTheStep
import YangMills.Response.Bounds.ThePiecesOfTheStep
namespace YangMills.Construction.FamilyNorms
open TorusLumps
theorem refinedExpansionReturns_holds (hPieces : stepPiecesStatement)
    (hReturn : StepReturn.ExpansionHoldsAtAdmissibleParameters)
    (hStepBounds : ColdStepAtMirrorFrames.stepDensityBoundsStatement)
    (hWilson : WilsonWeightHasExpansion) : RefinedExpansionReturns := by
  obtain ⟨rt₀, hr, HF⟩ := hPieces.choose_spec.2
  obtain ⟨⟨Cw, hWilson⟩, ⟨fL, cR, cS, fN, fC, hR0, hS0, hAll⟩⟩ := hWilson, hReturn
  refine ⟨_, ColdStepAtMirrorFrames.EventuallyInParameters.and hStepBounds hPieces.choose_spec.1, fL, fun c => min (cR c) (rt₀ c),
    cS, fN, fC, Cw, fun c => lt_min (hR0 c) (hr c), hS0, ?_⟩
  rintro T hAdm hLf hrt hσ hn hCs hCd ⟨c, k, hTies, H⟩ δ hδ
  have hCold : T.ColdStepHolds := ⟨c, k, hTies, fun y hy => (H y hy).1⟩
  have hFromQ : T.HoldsFrom hPieces.choose := ⟨c, k, hTies, fun y hy => (H y hy).2⟩
  obtain ⟨yR, HR⟩ := hAll T hAdm hLf (hrt.trans (min_le_left _ _)) hσ hn hCs hCold
  obtain ⟨yF, hf⟩ := HF T hAdm (hrt.trans (min_le_right _ _)) hFromQ
  obtain ⟨X, hX⟩ := hf δ hδ; refine ⟨max (max yR yF) (max T.floorMin X), fun y hy => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨hyR, hyF⟩, hym, hyX⟩ := hy
  refine ⟨hAdm.fits _ hym, HR y hyR, hδ, ?_, @fun ε hε => ?_, hWilson _ (hAdm.fits _ hym) hCd⟩
  · simpa only [max_eq_left hyX] using hX y hyF (HR y hyR)
  · obtain ⟨Z, hZ⟩ := hf ε hε; exact ⟨max y Z, hZ y hyF (HR y hyR)⟩
end YangMills.Construction.FamilyNorms
