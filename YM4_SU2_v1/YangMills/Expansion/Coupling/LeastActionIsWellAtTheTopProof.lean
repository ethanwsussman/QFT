import YangMills.Expansion.Frames.GapTermsOfTheExponentProof
import YangMills.Expansion.Coupling.ClosedFieldOnTheLatticeIsPure
namespace YangMills.Construction.RunningCouplingSlope
open BlockAverages ColdStepAtMirrorFrames LumpContours
variable {F : BlockFrame}
theorem _root_.YangMills.SharedProofs.mem_chordBonds_iff (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (b : F.Site F.depth × Fin 4) :
    b ∈ chordBonds (finiteCells F) ↔ ¬ IsAxialTreeBond b := by
  exact blocksCoverLowerLevel.mem_chordBonds_iff hL (F.extent_ge_of_lower hs (by decide)) b
variable {S : Finset F.Cell}
theorem _root_.YangMills.SharedProofs.stepCoordinates_smul (τ : ℝ) (ξ : StepVariable S) (x : F.Site F.depth) (i : Fin 4) :
    stepCoordinates (τ • ξ) x i = τ • stepCoordinates ξ x i := (stepCoordinateMap S x i).map_smul τ ξ
theorem _root_.YangMills.SharedProofs.stepCoordinates_zero (x : F.Site F.depth) (i : Fin 4) :
    stepCoordinates (0 : StepVariable S) x i = 0 := (stepCoordinateMap S x i).map_zero
theorem chartedField_zero_trivial :
    chartedField (fun _ _ => 0) (trivialBlockField F F.top) = trivialBlockField F F.depth := funext fun x => funext fun i => by
  unfold chartedField trivialBlockField
  split_ifs <;> simp [BlockAverages.expUnit_at_zero]
end YangMills.Construction.RunningCouplingSlope
