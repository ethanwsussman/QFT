import YangMills.Lattice.Coordinates.PeriodicLattices
import YangMills.Foundations.LinearAlgebra.HalfPlaneKernelDefs
noncomputable section
namespace YangMills.Construction.RealPlane
def planeComponent (x : Fin 4 → ℝ) : RealPlane := !₂[x 3, x 0]
def orthogonalComponent (x : Fin 4 → ℝ) : RealPlane := !₂[x 1, x 2]
def ofComponents (y z : RealPlane) : Fin 4 → ℝ := ![y 1, z 0, z 1, y 0]
def embedFour (y : RealPlane) : Fin 4 → ℝ := y 0 • PeriodicLattice.coordVec 3 + y 1 • PeriodicLattice.coordVec 0
def rotate (t : ℝ) (y : RealPlane) : RealPlane :=
  !₂[y 0 * Real.cos t - y 1 * Real.sin t, y 0 * Real.sin t + y 1 * Real.cos t]
private def complexRotation (t : ℝ) : RealPlane ≃ₗᵢ[ℝ] RealPlane :=
  let e := Complex.orthonormalBasisOneI.repr
  e.symm.trans ((_root_.rotation (Circle.exp t)).trans e)
private theorem rotate_eq (t : ℝ) (x : RealPlane) : rotate t x = complexRotation t x := by
  ext i
  fin_cases i <;> simp [rotate, complexRotation, Complex.orthonormalBasisOneI_repr_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply, Circle.coe_exp, Complex.exp_mul_I,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
private theorem rotate_symm (t : ℝ) : (complexRotation t).symm = complexRotation (-t) := by
  simp [complexRotation, Circle.exp_neg]; rfl

/-- Plane rotations as linear isometries, for use on functions and their supports. -/
def rotateIsometry (t : ℝ) : RealPlane ≃ₗᵢ[ℝ] RealPlane where
  toFun := RealPlane.rotate t
  invFun := RealPlane.rotate (-t)
  left_inv x := by simp only [rotate_eq, ← rotate_symm, LinearIsometryEquiv.symm_apply_apply]
  right_inv x := by simp only [rotate_eq, ← rotate_symm, LinearIsometryEquiv.apply_symm_apply]
  map_add' x y := by simp only [rotate_eq, map_add]
  map_smul' c x := by simp [rotate_eq]
  norm_map' x := by simp [rotate_eq]

def rotateFour (t : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ := ofComponents (rotate t (planeComponent x)) (orthogonalComponent x)
theorem ofComponents_planeComponent_orthogonalComponent (x : Fin 4 → ℝ) :
    ofComponents (planeComponent x) (orthogonalComponent x) = x := funext fun i => by
  fin_cases i <;> simp [ofComponents, planeComponent, orthogonalComponent]
theorem planeComponent_ofComponents (y z : RealPlane) : planeComponent (ofComponents y z) = y := by
  ext i
  fin_cases i <;> simp [ofComponents, planeComponent]
theorem orthogonalComponent_ofComponents (y z : RealPlane) : orthogonalComponent (ofComponents y z) = z := by
  ext i
  fin_cases i <;> simp [ofComponents, orthogonalComponent]
theorem embedFour_eq_ofComponents (y : RealPlane) : embedFour y = ofComponents y 0 := funext fun i => by
  fin_cases i <;> simp [embedFour, ofComponents, PeriodicLattice.coordVec]
end YangMills.Construction.RealPlane
end
