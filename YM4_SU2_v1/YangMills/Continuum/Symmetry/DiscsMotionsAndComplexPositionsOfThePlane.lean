import YangMills.Lattice.Analysis.RotationsOfCoordinatePlanesGenerateTheSpecialOrthogonalGroup
import YangMills.Continuum.Schwinger.TuplesIsometriesFreeSpaceAndMirrorOfFourSpace
import YangMills.Continuum.Symmetry.FourthFirstCoordinatePlane
noncomputable section
namespace YangMills.Construction
namespace RealPlane
def openDiscAt (c : RealPlane) (r : ℝ) : Set RealPlane := {p | ‖p - c‖ < r}
def closedDiscAt (c : RealPlane) (r : ℝ) : Set RealPlane := {p | ‖p - c‖ ≤ r}
def liftFour (f : RealPlane → RealPlane) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ofComponents (f (planeComponent v)) (orthogonalComponent v)
end RealPlane
namespace EuclideanFunctionals
open RealPlane
def planeShift (q : RealPlane) : EuclidMotion := EuclidMotion.transl (embedFour q)
open EuclideanAnalysis.GivensGeneration (givensMatrix)
def OrthogonalInvariance.rotateOrth (t : ℝ) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨givensMatrix 0 3 (Real.cos t) (Real.sin t), by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, givensMatrix, Matrix.single_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]⟩
def rotateMotion (θ : ℝ) : EuclidMotion := EuclidMotion.ofOrthogonalMatrix (OrthogonalInvariance.rotateOrth θ)
theorem rotateMotion_apply (θ : ℝ) (v : R4) : rotateMotion θ v = rotateFour θ v := by
  rw [rotateMotion, EuclidMotion.ofOrthogonalMatrix_apply]; funext k
  fin_cases k <;>
    simp [OrthogonalInvariance.rotateOrth, givensMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.one_apply, Matrix.single_apply, rotateFour, ofComponents, RealPlane.rotate, planeComponent,
      orthogonalComponent] <;> ring
theorem liftFour_reflectFirst (v : R4) : liftFour RealPlane.reflectFirst v = timeFlip v := by
  rw [timeFlip_apply]; funext k
  fin_cases k <;>
    simp [liftFour, ofComponents, RealPlane.reflectFirst, planeComponent, orthogonalComponent, PeriodicLattice.coordVec]
  ring
end EuclideanFunctionals
end YangMills.Construction
