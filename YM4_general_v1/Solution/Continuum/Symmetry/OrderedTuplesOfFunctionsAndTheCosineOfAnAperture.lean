import Solution.Lattice.LogMomentGeneratingFunction  import Solution.Continuum.Spectrum.TubeDomains  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.RealPlane  variable {n : ℕ}
def injectivePointTuples (n : ℕ) : Set (Fin n → RealPlane) := TestFunctions.injectiveTuples RealPlane n
def mapPoints (a : RealPlane → RealPlane) (y : Fin n → RealPlane) : Fin n → RealPlane := fun i => a (y i)
def permuteTuple {α : Type*} (σ : Equiv.Perm (Fin n)) (t : Fin n → α) : Fin n → α := fun i => t (σ i)
def successiveDifferences (y : Fin n → RealPlane) : Fin (n - 1) → RealPlane := fun i => y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩
@[ext]
structure LabelledPoints (n : ℕ) where
  points : Fin n → RealPlane
  labels : Fin n → RealPlane → ℝ
  labels_mem : ∀ i, labels i ∈ realLabels
def openingAngles : Set ℝ := Set.Ioo 0 (Real.pi / 4)
def coneSector (α : openingAngles) : Set RealPlane := {v | v ≠ 0 ∧ |Complex.arg (ForwardTube.lightConePlus (ForwardTube.embedPlane v))| < α}
def pencilSet (α : openingAngles) (n : ℕ) : Set (Fin n → RealPlane) := {x | ∀ i, successiveDifferences x i ∈ coneSector α}
def minGapLength (hn : 2 ≤ n) (x : Fin n → RealPlane) : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i => ‖successiveDifferences x i‖
end YangMills.Construction.RealPlane  end  namespace YangMills.Construction  namespace ForwardTube
noncomputable def rightAngle : rightAngleMultiples := ⟨Real.pi / 2, 1, by simp⟩
theorem rotatedDirection_eq_rotate_unitX (θ : rightAngleMultiples) : rotatedDirection θ = RealPlane.rotate θ RealPlane.unitX := by
  ext i
  fin_cases i <;>
    simp [rotatedDirection, rotatedUnitVector_eq_cos_sin, RealPlane.rotate, RealPlane.unitX, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
theorem rotatedDirection_rightAngle : rotatedDirection rightAngle = RealPlane.unitY := by
  rw [rotatedDirection_eq_rotate_unitX]; ext i
  fin_cases i <;>
    simp [RealPlane.rotate, RealPlane.unitX, RealPlane.unitY, rightAngle]
theorem inner_eq_coord_sum (u y : RealPlane) : inner ℝ u y = u 0 * y 0 + u 1 * y 1 := by simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
def FunsDirectionSeparated (θ : rightAngleMultiples) {q : ℕ} (f : Fin (q + 1) → RealPlane → ℂ) : Prop := (∀ i, f i ≠ 0) ∧ ∀ y : Fin (q + 1) → RealPlane, (∀ j, y j ∈ tsupport (f j)) → ∀ i : Fin q, inner ℝ (rotatedDirection θ) (y i.castSucc) < inner ℝ (rotatedDirection θ) (y i.succ)
end ForwardTube  namespace RealPlane
noncomputable def openingAngleCos (a : openingAngles) : ℝ := Real.cos ((a : ℝ) + Real.pi / 4)
