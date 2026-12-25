import Solution.Response.Correlations.ResponsesAreCarriedByAnIsometry  import Solution.Polymers.Contours.IsometriesCarryTheKernelProof  import Solution.Response.Observables.ColdImageIsLinearProof  set_option autoImplicit false
set_option linter.unusedSectionVars false  set_option linter.unusedSimpArgs false  noncomputable section  open scoped Quaternion  namespace YangMills.Construction  namespace TorusSymmetry  open TorusFields TorusLumps StepCosts TorusContours BlockAverages
-- Scores
open WeightedResponses  variable {n : ℕ} [NeZero n]
def imageTorusBond (g : TorusIsometry) (c : TorusBond n) : TorusBond n := (if g.axisSign (g.imageAxis c.2) = 1 then g.mapSite c.1
    else g.mapSite c.1 - TorusFields.unitStep n (g.imageAxis c.2), g.imageAxis c.2)
theorem cellMap_torusSiteInFrame (L : ℕ) [NeZero L] (g : TorusIsometry) (x : TorusSite n) : TranslationKernel.coarseMap g (torusSiteInFrame (stepBlockFrame L n) 1 x) = torusSiteInFrame (stepBlockFrame L n) 1 (g.mapSite x) := by show TranslationKernel.siteMap g g.offset (siteOfCoords 1 fun i => ((x i).cast : ℤ) : (stepBlockFrame L n).Site 1) = siteOfCoords 1 fun i => ((g.mapSite x i).cast : ℤ); rw [TranslationKernel.siteMap_siteOfCoords TorusContours.stepBlockFrame_period_one]; exact TranslationKernel.siteOfCoords_congr TorusContours.stepBlockFrame_period_one fun i => by simp [TranslationKernel.linearPart, TorusIsometry.mapSite, ZMod.intCast_zmod_cast]
theorem imageBond_torusSiteInFrame (L : ℕ) [NeZero L] (g : TorusIsometry) (c : TorusBond n) : TranslationKernel.imageBond (F := stepBlockFrame L n) g (torusSiteInFrame (stepBlockFrame L n) 1 c.1, c.2) = (torusSiteInFrame (stepBlockFrame L n) 1 (imageTorusBond g c).1, (imageTorusBond g c).2) := by
  simp only [TranslationKernel.imageBond, imageTorusBond]; refine Prod.ext ?_ rfl; rw [cellMap_torusSiteInFrame]
  open Classical in refine if h : g.axisSign (g.imageAxis c.2) = 1 then (by simp only [if_pos h]; exact if_pos h) else ?_
  · simp only [if_neg h]; refine (if_neg h).trans ?_; have hp : ∀ i, (stepBlockFrame L n).period 1 i = n := TorusContours.stepBlockFrame_period_one
    exact ((FrameTorusAction.siteOfTorusSite_sub hp (g.mapSite c.1) (TorusFields.unitStep n (g.imageAxis c.2))).trans (congrArg (torusSiteInFrame (stepBlockFrame L n) 1 (g.mapSite c.1) - ·) (FrameTorusAction.siteOfTorusSite_unitStep hp _))).symm
end TorusSymmetry  end YangMills.Construction  end  namespace YangMills.Construction.WeightedResponses.BondScore
