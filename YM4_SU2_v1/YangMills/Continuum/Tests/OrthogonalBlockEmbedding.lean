import Mathlib
open Matrix
noncomputable section
namespace YangMills.Construction.Orthogonal
abbrev orthogonalGroupFour := Matrix.orthogonalGroup (Fin 4) ℝ
def orthogonalAct {E : Type*} (Q : orthogonalGroupFour) (f : (Fin 4 → ℝ) → E) : (Fin 4 → ℝ) → E :=
  fun x => f ((Q⁻¹ : orthogonalGroupFour).1 *ᵥ x)
end YangMills.Construction.Orthogonal
