import Solution.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof  set_option autoImplicit false
open Set  open scoped Matrix  noncomputable section  namespace YangMills.Construction  namespace Mirrors  open YangMills.Construction.InfiniteLattice (AmbientSpace)  open YangMills.Construction.PeriodicLattice (coordVec)
def axialNormals : Set AmbientSpace := {v | ∃ μ : Fin 4, v = coordVec μ}
def diagonalNormals : Set AmbientSpace := {v | ∃ μ ν : Fin 4, μ < ν ∧ (v = coordVec μ + coordVec ν ∨ v = coordVec μ - coordVec ν)}
def sixteenNormals : Set AmbientSpace := axialNormals ∪ diagonalNormals
end Mirrors  namespace NormalFamilies  open InfiniteLattice
def normalSet : Set AmbientSpace := Mirrors.sixteenNormals
open ReflectionPositivity.MirrorHyperplanes in
theorem exists_reflectionClass {n : AmbientSpace} (h : n ∈ normalSet) : ∃ F : ReflectionClass, F.realNormal = n := by rcases h with ⟨μ, rfl⟩ | ⟨μ, ν, hlt, rfl | rfl⟩; · { exact ⟨.axial μ, realNormal_axial μ⟩ }; · { exact ⟨.diagonal μ ν hlt 1, realNormal_diagonal_one μ ν hlt⟩ }; · { exact ⟨.diagonal μ ν hlt (-1), realNormal_diagonal_neg_one μ ν hlt⟩ }
end NormalFamilies  namespace Mirrors  open InfiniteLattice (AmbientSpace)  open PeriodicLattice (coordVec)
theorem dotProduct_self_ne_zero_of_mem {v : AmbientSpace} (hv : v ∈ sixteenNormals) : v ⬝ᵥ v ≠ 0 := by obtain ⟨F, rfl⟩ := NormalFamilies.exists_reflectionClass hv; exact F.realNormal_dot_ne_zero
@[ext]
structure ReflectingHyperplane where
  normalVec : AmbientSpace
  normalVec_mem : normalVec ∈ sixteenNormals
  offset : ℝ
namespace ReflectingHyperplane  variable (H : ReflectingHyperplane)
def reflect (x : AmbientSpace) : AmbientSpace := x - (2 * (H.normalVec ⬝ᵥ x - H.offset) / (H.normalVec ⬝ᵥ H.normalVec)) • H.normalVec
def positiveSide : Set AmbientSpace := {x | H.normalVec ⬝ᵥ x > H.offset}
end ReflectingHyperplane
def axialHyperplane (μ : Fin 4) (c : ℝ) : ReflectingHyperplane := ⟨coordVec μ, Or.inl ⟨μ, rfl⟩, c⟩
def axialReflection (μ : Fin 4) : AmbientSpace → AmbientSpace := (axialHyperplane μ 0).reflect
theorem timeReflection_eq_axialReflection : TimeAxis.timeReflection = axialReflection TimeAxis.timeIdx := funext fun x => funext fun κ => by
  fin_cases κ <;>
    simp [TimeAxis.timeReflection, TimeAxis.timeIdx, axialReflection, ReflectingHyperplane.reflect, axialHyperplane, coordVec, single_dotProduct]
  ring
theorem upperHalfSpace_eq_positiveSide : TimeAxis.upperHalfSpace = (axialHyperplane TimeAxis.timeIdx 0).positiveSide := by ext x; simp [TimeAxis.upperHalfSpace, TimeAxis.timeComponent, ReflectingHyperplane.positiveSide, axialHyperplane, coordVec, single_dotProduct]
