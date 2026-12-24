import YangMills.Polymers.Contours.FitsOfASetting
import YangMills.Response.Frames.GaugeOfTheLeastChartProof
import YangMills.Polymers.Frames.SecondOrderOfADensityAtConstantCurvatureProof
import YangMills.Expansion.Coupling.TotalOfAStepReadsNoBoundProof
open Filter
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps QuaternionLogarithm StepCosts GaugeFixing
  SlopeCoefficient
namespace RunningCouplingSlope.MinimizerTotal
-- Top
variable {L t n : ℕ}
private theorem top_period (i : Fin 4) : (torusFrame L t n).period (torusFrame L t n).top i = n := by apply _root_.YangMills.Construction.ColdStepAtMirrorFrames.SecondOrderAtConstantCurvature.torusFrame_period_top
private noncomputable def ambientSymmetry (g : TorusIsometry) : CubicSymmetry := ⟨g.axisPerm, g.axisSign, g.offset⟩
theorem _root_.YangMills.SharedProofs.toTorusSite_actSite [NeZero n] (g : TorusIsometry) (x : (torusFrame L t n).Cell) :
    toTorusSite n (CubicSymmetry.actSite (ambientSymmetry g) (torusFrame L t n).top x) =
      g.mapSite (toTorusSite n x) := by
  rw [CubicSymmetry.actSite, TopLevelSites.toTorusSite_siteOfCoords top_period]; funext i
  simp [siteOfInt, TorusIsometry.mapSite, toTorusSite, ambientSymmetry, TopLevelSites.top_sub_depth]
theorem ambient_transports [NeZero n] (g : TorusIsometry) {W W' : TorusField n} (h : g.Transports W W') :
    CubicSymmetry.TransportsField (F := torusFrame L t n) (ambientSymmetry g)
      (readAtLevel (torusFrame L t n) (torusFrame L t n).top W)
      (readAtLevel (torusFrame L t n) (torusFrame L t n).top W') := fun x k => by
  have hc := h (toTorusSite n x) k
  have hr : ∀ (V : TorusField n) (z : (torusFrame L t n).Cell) (i : Fin 4),
      readAtLevel (torusFrame L t n) (torusFrame L t n).top V z i = V (toTorusSite n z) i := fun _ _ _ => rfl
  unfold linkValue CubicSymmetry.actStep; by_cases hs : g.axisSign (g.axisPerm.symm k) = 1
  · simp only [ambientSymmetry, hs, decide_true, if_true] at hc ⊢; rw [hr, hr]
    have := SharedProofs.toTorusSite_actSite (L := L) (t := t) g x
    simp only [ambientSymmetry] at this; rwa [this]
  · simp only [ambientSymmetry, hs, decide_false, if_false, Bool.false_eq_true] at hc ⊢
    rw [hr, hr, sub_eq_add_neg, TopLevelSites.toTorusSite_add top_period, TopLevelSites.toTorusSite_neg top_period,
      TopLevelSites.toTorusSite_unitStep top_period]
    have := SharedProofs.toTorusSite_actSite (L := L) (t := t) g x
    simp only [ambientSymmetry] at this; rwa [this, ← sub_eq_add_neg]
end RunningCouplingSlope.MinimizerTotal
end YangMills.Construction
