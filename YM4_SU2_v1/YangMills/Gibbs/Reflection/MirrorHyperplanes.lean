import YangMills.Gibbs.Fields.GaugeFieldsAndStates
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate ComplexOrder Matrix

namespace YangMills.Construction.ReflectionPositivity.MirrorHyperplanes
open InfiniteLattice (AmbientSpace GaugeField IsBoundedObservable IsLocalObservable
  IsRegionMeasurable LatticeSymmetry LatticeMirror ReflectionClass hyperplaneReflect)
abbrev basisVec (μ : Fin 4) : AmbientSpace := Pi.single μ 1
def IsIntMultiple (a c : ℝ) : Prop := ∃ q : ℤ, c = (q : ℝ) * a
def IsHalfIntMultiple (a c : ℝ) : Prop := ∃ q : ℤ, c = (q : ℝ) * (a / 2)
def IsDiagonalDirection (n : AmbientSpace) : Prop :=
  ∃ μ κ : Fin 4, μ ≠ κ ∧ (n = basisVec μ + basisVec κ ∨ n = basisVec μ - basisVec κ)
structure MirrorPair (a : ℝ) where
  normal : AmbientSpace
  height : ℝ
  admissible : ((∃ μ, normal = basisVec μ) ∧ IsHalfIntMultiple a height) ∨
    (IsDiagonalDirection normal ∧ IsIntMultiple a height)
abbrev UnitMirrorPair : Type := MirrorPair 1
namespace MirrorPair
variable {a : ℝ} (P : MirrorPair a)
def hyperplane : Set AmbientSpace := {x | P.normal ⬝ᵥ x = P.height}
def halfSpaces : Set (Set AmbientSpace) := {{x | P.height ≤ P.normal ⬝ᵥ x}, {x | P.normal ⬝ᵥ x ≤ P.height}}
end MirrorPair
theorem hyperplaneReflect_neg (n : AmbientSpace) (c : ℝ) :
    hyperplaneReflect (-n) (-c) = hyperplaneReflect n c := funext fun x => by
  simp only [hyperplaneReflect, neg_dotProduct, dotProduct_neg, neg_neg, neg_sub_neg,
    ← neg_sub (n ⬝ᵥ x) c, mul_neg, neg_div, neg_smul, smul_neg]
theorem realNormal_axial (μ : Fin 4) : (ReflectionClass.axial μ).realNormal = basisVec μ :=
  ReflectionClass.realNormal_of_axial μ
theorem realNormal_diagonal_one (μ ν : Fin 4) (lt : μ < ν) :
    (ReflectionClass.diagonal μ ν lt 1).realNormal = basisVec μ + basisVec ν := by
  simp [ReflectionClass.realNormal_of_diagonal, basisVec]
theorem realNormal_diagonal_neg_one (μ ν : Fin 4) (lt : μ < ν) :
    (ReflectionClass.diagonal μ ν lt (-1)).realNormal = basisVec μ - basisVec ν := by
  simp [ReflectionClass.realNormal_of_diagonal, basisVec, sub_eq_add_neg]
namespace MirrorPair
variable {a : ℝ} (P : MirrorPair a)
theorem exists_latticeMirror_pair : ∃ Q : LatticeMirror a, (Q.cls.realNormal = P.normal ∧ Q.level = P.height) ∨
      (Q.cls.realNormal = -P.normal ∧ Q.level = -P.height) := by
  obtain ⟨n, c, (⟨⟨μ, rfl⟩, hc⟩ | ⟨⟨μ, κ, hne, hn⟩, q, hq⟩)⟩ := P
  · exact ⟨⟨.axial μ, c, hc⟩, Or.inl ⟨realNormal_axial μ, rfl⟩⟩
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases hn with rfl | rfl
      · exact ⟨⟨.diagonal μ κ hlt 1, c, q, hq⟩, Or.inl ⟨realNormal_diagonal_one μ κ hlt, rfl⟩⟩
      · exact ⟨⟨.diagonal μ κ hlt (-1), c, q, hq⟩, Or.inl ⟨realNormal_diagonal_neg_one μ κ hlt, rfl⟩⟩
    · rcases hn with rfl | rfl
      · exact ⟨⟨.diagonal κ μ hlt 1, c, q, hq⟩, Or.inl ⟨(realNormal_diagonal_one κ μ hlt).trans (add_comm _ _), rfl⟩⟩
      · refine ⟨⟨.diagonal κ μ hlt (-1), -c, -q, by rw [hq]; push_cast; ring⟩, Or.inr ⟨?_, rfl⟩⟩
        exact (realNormal_diagonal_neg_one κ μ hlt).trans (neg_sub _ _).symm
theorem normal_dotProduct_self_ne_zero : P.normal ⬝ᵥ P.normal ≠ 0 := by
  obtain ⟨Q, ⟨h, -⟩ | ⟨h, -⟩⟩ := P.exists_latticeMirror_pair <;>
    simpa only [h, neg_dotProduct, dotProduct_neg, neg_neg] using Q.cls.realNormal_dot_ne_zero
def reflect : LatticeSymmetry a where
  toFun := hyperplaneReflect P.normal P.height
  preservesDist := InfiniteLattice.euclidNormVec_hyperplaneReflect_sub P.normal_dotProduct_self_ne_zero P.height
  image_eq := by
    obtain ⟨Q, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := P.exists_latticeMirror_pair <;>
      simpa only [LatticeMirror.symmetry, h, h', hyperplaneReflect_neg] using Q.symmetry.image_eq
end MirrorPair
def IsReflectionPositiveAcross {a : ℝ} (ν : Measure (GaugeField a)) (P : MirrorPair a) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ H ∈ P.halfSpaces, ∀ F : GaugeField a → ℂ,
    IsBoundedObservable F → IsLocalObservable F → IsRegionMeasurable H F → 0 ≤ ∫ U, conj (P.reflect.actOn F U) * F U ∂ν
theorem latticeSymmetry_ext {a : ℝ} {s t : LatticeSymmetry a} (h : s.toFun = t.toFun) : s = t := by
  cases s
  cases t
  cases h
  rfl
end YangMills.Construction.ReflectionPositivity.MirrorHyperplanes
