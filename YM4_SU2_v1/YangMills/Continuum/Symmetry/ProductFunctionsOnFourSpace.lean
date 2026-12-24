import YangMills.Continuum.Symmetry.FourthFirstCoordinatePlane
noncomputable section
namespace YangMills.Construction.RealPlane
open MeasureTheory
def complexProfiles : Set (RealPlane → ℂ) := {α | ContDiff ℝ 1 α ∧ HasCompactSupport α}
def realLabels : Set (RealPlane → ℝ) := {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ}
def productFunction (α : RealPlane → ℂ) (φ : RealPlane → ℝ) (x : Fin 4 → ℝ) : ℂ :=
  α (planeComponent x) * (φ (orthogonalComponent x) : ℂ)
def translateProfile (u : RealPlane) (α : RealPlane → ℂ) : RealPlane → ℂ := fun y => α (y - u)
def profileL1Norm (α : RealPlane → ℂ) : ℝ := ∫ y, ‖α y‖
end YangMills.Construction.RealPlane
end
