import YangMills.Foundations.OneLoopLawDefs
noncomputable section

namespace YangMills.Construction.ComplexHilbert
open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open YangMills.Construction.OneLoopNotation
section Spaces
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (H) in
abbrev idOp : BddOp H := ContinuousLinearMap.id ℂ H
def IsSymmetricOp (B : BddOp H) : Prop := ∀ u v, ⟪u, B v⟫_ℂ = ⟪B u, v⟫_ℂ
theorem isSymmetricOp_iff (B : BddOp H) : IsSymmetricOp B ↔ IsSelfAdjoint B := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact ⟨fun hB u v => (hB u v).symm, fun hB u v => (hB u v).symm⟩
structure OpLE (A B : BddOp H) : Prop where
  left : IsSymmetricOp A
  right : IsSymmetricOp B
  le : ∀ v, ⟪v, A v⟫_ℂ ≤ ⟪v, B v⟫_ℂ
abbrev OpGE (B A : BddOp H) : Prop := OpLE A B
def IsIsometry (V : H →ₗ[ℂ] K) : Prop := ∀ v, ‖V v‖ = ‖v‖
structure IsUnitaryMap (V : H →ₗ[ℂ] K) : Prop where
  isometric : IsIsometry V
  onto : Function.Surjective V
theorem IsUnitaryMap.bijective {V : H →ₗ[ℂ] K} (hV : IsUnitaryMap V) :
    Function.Bijective V := ⟨(AddMonoidHomClass.isometry_of_norm V hV.isometric).injective, hV.onto⟩
end Spaces
end YangMills.Construction.ComplexHilbert

namespace YangMills.Construction.ContractionUnitary
open YangMills.Construction.OneLoopNotation YangMills.Construction.ComplexHilbert
def circleSet : Set ℂ := {w | ‖w‖ = 1}
def intervalCircle : Set (ℝ × ℂ) := Set.Icc 0 1 ×ˢ circleSet
theorem isCompact_intervalCircle : IsCompact intervalCircle := isCompact_Icc.prod (by
  have hc : circleSet = Metric.sphere (0 : ℂ) 1 := by ext w; simp [circleSet]
  exact hc.symm ▸ isCompact_sphere 0 1)
instance instCompactSpaceElemProdRealComplexIntervalCircle : CompactSpace intervalCircle :=
  isCompact_iff_compactSpace.mp isCompact_intervalCircle
section Pairs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def opInv (U : BddOp E) : BddOp E := Ring.inverse U
theorem isTwoSidedInverse_opInv {U : BddOp E} (hU : IsUnitaryMap (U : E →ₗ[ℂ] E)) : IsTwoSidedInverse U (opInv U) := by
  have hunit : IsUnit U := ContinuousLinearMap.isUnit_iff_bijective.mpr hU.bijective
  exact ⟨Ring.mul_inverse_cancel U hunit, Ring.inverse_mul_cancel U hunit⟩
def zpowOp (U : BddOp E) (k : ℤ) : BddOp E :=
  if 0 ≤ k then U ^ k.toNat else opInv U ^ (-k).toNat
theorem zpowOp_zero (U : BddOp E) : zpowOp U 0 = 1 := by simp [zpowOp]
theorem zpowOp_natCast (U : BddOp E) (m : ℕ) : zpowOp U (m : ℤ) = U ^ m := by simp [zpowOp]
theorem zpowOp_of_neg (U : BddOp E) {k : ℤ} (hk : k < 0) :
    zpowOp U k = opInv U ^ (-k).toNat := by simp [zpowOp, not_le.mpr hk]
end Pairs
end YangMills.Construction.ContractionUnitary
