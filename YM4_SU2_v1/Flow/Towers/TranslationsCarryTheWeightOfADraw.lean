import YangMills.Polymers.Contours.BallsAndBlocksOfATorusForm
import YangMills.Polymers.Contours.CountFloorCanBeMet
import YangMills.Polymers.Observables.ChainStatesAndDensities
namespace YangMills.Construction.CellWindows
open TorusFields TorusLumps StepSettings StepMarks BaseTranslations WeightedResponses
noncomputable def translateBonds {m : ℕ} [NeZero m] (a : TorusSite m) (B : Finset (TorusBond m)) :
    Finset (TorusBond m) := open Classical in Finset.univ.filter fun c => (c.1 + a, c.2) ∈ B
noncomputable def translateOutcome {ℓ : TorusLumps.StepParameters} {n : ℕ} [NeZero n] (v : Fin 4 → ℤ)
    (o : StepOutcome ℓ n) : StepOutcome ℓ n := (translateBases v o.1, TorusFields.translate (siteOfInt v) o.2.1,
    translateBonds (siteOfInt fun i => (ℓ.side : ℤ) * v i) o.2.2)
end YangMills.Construction.CellWindows
