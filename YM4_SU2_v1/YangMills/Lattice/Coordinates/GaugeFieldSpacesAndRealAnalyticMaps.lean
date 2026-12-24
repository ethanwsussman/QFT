import YangMills.Lattice.Coordinates.HolomorphyInCoordinates
open Set
noncomputable section
namespace YangMills.Construction
namespace Matrices.GroupLieProduct
variable {σ ι' κ' T : Type}
def Subspaces.AnalyticCalculus.scalarEquiv : ℂ ≃ Coordinates.ComplexCoordinates 1 := (Equiv.funUnique (Fin 1) ℂ).symm
def hermitianTracelessFunctions (σ : Type) : Submodule ℝ (σ → ComplexMatrix2) :=
  Submodule.pi univ fun _ => ComplexMatrix2.hermitianTraceless
end Matrices.GroupLieProduct
namespace OrientedField
/-- Read a field from the chosen orientation of a bond, inverting the reversed value when needed. -/
theorem recoverFromPositive {ι M : Type*} [Inv M] [One M] (opp : ι → ι) (positive : ι → Prop) (W : ι → M) {b : ι}
    {forward : Decidable (positive b)} {backward : Decidable (positive (opp b))} (hor : ¬ positive b →
    positive (opp b)) (hinv : (W (opp b))⁻¹ = W b) : dite (h := forward) (positive b) (fun _ => W b)
    (fun _ => dite (h := backward) (positive (opp b)) (fun _ => (W (opp b))⁻¹) (fun _ => 1)) = W b := by
  by_cases hp : positive b
  · rw [dif_pos hp]
  · rwa [dif_neg hp, dif_pos (hor hp)]
end OrientedField
end YangMills.Construction
