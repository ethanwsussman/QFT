import Mathlib
namespace YangMills.Construction.SymmetricOperator
def SymmetricEqOfDiagonalEq : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A A' : E →ₗ[ℝ] E),
    A.IsSymmetric → A'.IsSymmetric → (∀ v : E, inner ℝ v (A v) = inner ℝ v (A' v)) → A = A'
theorem symmetric_eq_of_diagonal_eq : SymmetricEqOfDiagonalEq := by
  intro X _ _ T T' hT hT' hd; apply sub_eq_zero.mp
  refine (hT.sub hT').inner_map_self_eq_zero.mp fun v => ?_
  rw [real_inner_comm, LinearMap.sub_apply, inner_sub_right, hd v, sub_self]
theorem exists_isSymmetric_inner_eq_quadratic (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (q : QuadraticForm ℝ X) :
    ∃ T : X →ₗ[ℝ] X, T.IsSymmetric ∧ ∀ v : X, inner ℝ v (T v) = q v := by
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  let b := QuadraticMap.associatedHom ℝ q
  let T : X →L[ℝ] X := InnerProductSpace.continuousLinearMapOfBilin b.toContinuousBilinearMap
  have hT (v w : X) : inner ℝ (T v) w = b v w := InnerProductSpace.continuousLinearMapOfBilin_apply _ v w
  refine ⟨T.toLinearMap, @fun v w => ?_, fun v => ?_⟩
  · change inner ℝ (T v) w = inner ℝ v (T w)
    calc inner ℝ (T v) w = b v w := hT v w
      _ = b w v := QuadraticMap.associated_isSymm ℝ q v w
      _ = inner ℝ (T w) v := (hT w v).symm
      _ = inner ℝ v (T w) := real_inner_comm _ _
  · change inner ℝ v (T v) = q v
    calc inner ℝ v (T v) = inner ℝ (T v) v := real_inner_comm _ _
      _ = b v v := hT v v
      _ = q v := QuadraticMap.associated_eq_self_apply ℝ q v
end YangMills.Construction.SymmetricOperator
