import Solution.Gibbs.Fields.ReconstructionAtALatticeMirrorProof  set_option autoImplicit false
noncomputable section  open MeasureTheory YangMills.Construction.ComplexHilbert  open scoped ComplexOrder  open YangMills.Construction.OneLoopNotation  open scoped InnerProductSpace  open Set  namespace YangMills.Construction.LatticeConventions  variable [YangMills.GaugeGroups.GaugeGroup]  open MirrorExpansions
def DiagonalPictureExpansion.Statement : Prop := ∀ (a : Spacing) (μ ν : Direction) (hne : μ ≠ ν) (c : ℝ) (hc : ∃ q : ℤ, c = (q : ℝ) * (a : ℝ)), ReconstructionHyps a (diagonalPicture a μ ν hne c hc)
open YangMills.Construction.InfiniteLattice (GaugeField)  namespace SiteFrame  variable (a : Spacing) (μ : Direction)
def ConeInequalityAtMultiple (lam : {l : Direction // l ≠ μ}) (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν] (k : ℕ) : Prop := transferOperator a μ ν ^ k * (2 - (transverseShift a μ ν lam ^ k + star (transverseShift a μ ν lam ^ k))) ≤ (1 - transferOperator a μ ν ^ k) ^ 2
end SiteFrame
open SiteFrame in
def CoarseStepCone : Prop := ∀ (a : Spacing) (μ lam : Direction) (hne : μ ≠ lam) (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν], PairConditions hne ν → ∀ k : ℕ, 1 ≤ k → ConeInequalityAtMultiple a μ ⟨lam, hne.symm⟩ ν k
end YangMills.Construction.LatticeConventions  namespace YangMills.Construction.LatticeConventions  variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem le_of_opLE {S S' : BddOp H} (hS : OpLE S S') : S ≤ S' := by rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']; refine ⟨((isSymmetricOp_iff _).mp hS.right).sub ((isSymmetricOp_iff _).mp hS.left), fun x => ?_⟩; rw [sub_apply, inner_sub_left, sub_nonneg, ← hS.left x x, ← hS.right x x]; exact hS.le x
theorem mem_unitary_of_isUnitaryMap {V : BddOp H} (hV : IsUnitaryMap (V : H →ₗ[ℂ] H)) : V ∈ unitary (H →L[ℂ] H) := by exact (Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.ofSurjective (show H →ₗᵢ[ℂ] H from ⟨V.toLinearMap, hV.isometric⟩) hV.onto)).property
