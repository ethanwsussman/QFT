import YangMills.Continuum.Symmetry.PencilsOfThePlane
namespace YangMills.Construction
namespace ForwardTube
noncomputable def rightAngle : rightAngleMultiples := ⟨Real.pi / 2, 1, by simp⟩
theorem rotatedDirection_eq_rotate_unitX (θ : rightAngleMultiples) :
    rotatedDirection θ = RealPlane.rotate θ RealPlane.unitX := by
  ext i
  fin_cases i <;>
    simp [rotatedDirection, rotatedUnitVector_eq_cos_sin, RealPlane.rotate,
      RealPlane.unitX, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
theorem rotatedDirection_rightAngle : rotatedDirection rightAngle = RealPlane.unitY := by
  rw [rotatedDirection_eq_rotate_unitX]; ext i
  fin_cases i <;>
    simp [RealPlane.rotate, RealPlane.unitX, RealPlane.unitY, rightAngle]
theorem inner_eq_coord_sum (u y : RealPlane) : inner ℝ u y = u 0 * y 0 + u 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
def FunsDirectionSeparated (θ : rightAngleMultiples) {q : ℕ} (f : Fin (q + 1) → RealPlane → ℂ) : Prop :=
  (∀ i, f i ≠ 0) ∧ ∀ y : Fin (q + 1) → RealPlane, (∀ j, y j ∈ tsupport (f j)) →
    ∀ i : Fin q, inner ℝ (rotatedDirection θ) (y i.castSucc) < inner ℝ (rotatedDirection θ) (y i.succ)
end ForwardTube
namespace RealPlane
noncomputable def openingAngleCos (a : openingAngles) : ℝ := Real.cos ((a : ℝ) + Real.pi / 4)
end RealPlane
end YangMills.Construction
