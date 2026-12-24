import YangMills.Continuum.Tests.SeparationAndOpenHalfSpaces
open scoped ComplexConjugate
noncomputable section
namespace YangMills.Construction.Motions
structure RigidMotion where
  mat : Matrix (Fin 4) (Fin 4) ℝ
  mat_mem : mat ∈ Matrix.orthogonalGroup (Fin 4) ℝ
  shift : Fin 4 → ℝ
namespace RigidMotion
def toFun (r : RigidMotion) (u : Fin 4 → ℝ) : Fin 4 → ℝ := r.mat.mulVec u + r.shift
def invFun (r : RigidMotion) (u : Fin 4 → ℝ) : Fin 4 → ℝ := r.mat⁻¹.mulVec (u - r.shift)
theorem mat_mul_transpose (r : RigidMotion) : r.mat * r.mat.transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 r.mat_mem
theorem mat_inv_eq_transpose (r : RigidMotion) : r.mat⁻¹ = r.mat.transpose :=
  Matrix.inv_eq_right_inv r.mat_mul_transpose
theorem invFun_toFun (r : RigidMotion) (u : Fin 4 → ℝ) : r.invFun (r.toFun u) = u := by
  simp [invFun, toFun, Matrix.mulVec_mulVec, r.mat_inv_eq_transpose, mul_eq_one_comm.1 r.mat_mul_transpose]
theorem toFun_invFun (r : RigidMotion) (u : Fin 4 → ℝ) : r.toFun (r.invFun u) = u := by
  simp [invFun, toFun, Matrix.mulVec_mulVec, r.mat_inv_eq_transpose, r.mat_mul_transpose]
def timeReflection : RigidMotion where
  mat := Matrix.diagonal ![1, 1, 1, -1]
  mat_mem := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    fin_cases i <;> simp
  shift := 0
theorem timeReflection_toFun : timeReflection.toFun = TestSpaces.timeReflect := funext fun u => funext fun i => by
  fin_cases i <;> simp [toFun, timeReflection, TestSpaces.timeReflect, Matrix.mulVec_diagonal]
theorem timeReflection_invFun : timeReflection.invFun = TestSpaces.timeReflect := by
  rw [← timeReflection_toFun]; funext u; rw [invFun, toFun, mat_inv_eq_transpose]
  simp only [timeReflection, Matrix.diagonal_transpose, sub_zero, add_zero]
end RigidMotion
open RigidMotion
section Functions
variable {n : ℕ} {F : Type*}
def actOnFun (r : RigidMotion) (φ : TestSpaces.PointTuple n → F) : TestSpaces.PointTuple n → F :=
  fun x => φ fun i => r.invFun (x i)
def permuteArgs (σ : Equiv.Perm (Fin n)) (φ : TestSpaces.PointTuple n → F) : TestSpaces.PointTuple n → F :=
  fun x => φ fun i => x (σ i)
def reflectConj (φ : TestSpaces.PointTuple n → ℂ) : TestSpaces.PointTuple n → ℂ :=
  fun x => conj (φ (TestSpaces.timeReflectTuple x))
end Functions
section Tuples
variable {F : Type*} {q q' : ℕ}
def actOnPointFun (r : RigidMotion) (f : (Fin 4 → ℝ) → F) : (Fin 4 → ℝ) → F := f ∘ r.invFun
def reflectFun (f : (Fin 4 → ℝ) → F) : (Fin 4 → ℝ) → F := actOnPointFun timeReflection f
theorem reflectFun_eq (f : (Fin 4 → ℝ) → F) : reflectFun f = f ∘ TestSpaces.timeReflect := by
  rw [reflectFun, actOnPointFun, timeReflection_invFun]
def actOnTuple (r : RigidMotion) (X : Fin q → (Fin 4 → ℝ) → F) : Fin q → (Fin 4 → ℝ) → F :=
  fun i => actOnPointFun r (X i)
def reflectTuple (X : Fin q → (Fin 4 → ℝ) → F) : Fin q → (Fin 4 → ℝ) → F := fun i => reflectFun (X i)
def concatTuple (X : Fin q → (Fin 4 → ℝ) → F) (Y : Fin q' → (Fin 4 → ℝ) → F) : Fin (q + q') → (Fin 4 → ℝ) → F :=
  Fin.append X Y
theorem concatTuple_castAdd (X : Fin q → (Fin 4 → ℝ) → F) (Y : Fin q' → (Fin 4 → ℝ) → F)
    (i : Fin q) : concatTuple X Y (Fin.castAdd q' i) = X i := Fin.append_left X Y i
theorem concatTuple_natAdd (X : Fin q → (Fin 4 → ℝ) → F) (Y : Fin q' → (Fin 4 → ℝ) → F)
    (i : Fin q') : concatTuple X Y (Fin.natAdd q i) = Y i := Fin.append_right X Y i
end Tuples
end YangMills.Construction.Motions

namespace YangMills.Construction.UpperHalfTensors
def translateMotion (a : Fin 4 → ℝ) : Motions.RigidMotion := ⟨1, one_mem _, a⟩
end YangMills.Construction.UpperHalfTensors
