import YangMills.Lattice.LatticeAndStateDefs
import YangMills.Gibbs.Reflection.MirrorHyperplanes
noncomputable section
open scoped Matrix

namespace YangMills.Construction.LatticeConventions
def IsAxialNormal (n : Point) : Prop := ∃ μ : Direction, n = basisVector μ
def IsFaceDiagonalNormal (n : Point) : Prop := ∃ μ ν : Direction, μ ≠ ν ∧
    (n = basisVector μ + basisVector ν ∨ n = basisVector μ - basisVector ν)
structure NormalHyperplane where
  normal : Point
  level : ℝ
  normal_valid : IsAxialNormal normal ∨ IsFaceDiagonalNormal normal
namespace NormalHyperplane
def axial (μ : Direction) (c : ℝ) : NormalHyperplane := ⟨basisVector μ, c, Or.inl ⟨μ, rfl⟩⟩
variable (H : NormalHyperplane)
def reflect (x : Point) : Point := x - (2 * (euclidDot H.normal x - H.level) / euclidNorm H.normal ^ 2) • H.normal
def upperHalfSpace : Set Point := {x | H.level ≤ euclidDot H.normal x}
def lowerHalfSpace : Set Point := {x | euclidDot H.normal x ≤ H.level}
def reflectionLinear : Point →ₗ[ℝ] Point :=
  Module.preReflection H.normal ((2 * (euclidNorm H.normal ^ 2)⁻¹) • dotProductBilin ℝ ℝ H.normal)
def IsLatticeMirror (a : ℝ) : Prop := (IsAxialNormal H.normal → ∃ q : ℤ, H.level = (q : ℝ) * (a / 2)) ∧
    (IsFaceDiagonalNormal H.normal → ∃ q : ℤ, H.level = (q : ℝ) * a)
end NormalHyperplane

structure ReflectionPictureData (ι : Type) where
  plane : NormalHyperplane
  normalStep : Point
  midPlane : NormalHyperplane
  tangentStep : ι → Point
def NormalHyperplane.diagonal (μ κ : Direction) (hne : μ ≠ κ) (c : ℝ) : NormalHyperplane :=
  ⟨basisVector μ + basisVector κ, c, Or.inr ⟨μ, κ, hne, Or.inl rfl⟩⟩
def sitePicture (a : Spacing) (μ : Direction) : ReflectionPictureData {l : Direction // l ≠ μ} where
  plane := NormalHyperplane.axial μ 0
  normalStep := (a : ℝ) • basisVector μ
  midPlane := NormalHyperplane.axial μ ((a : ℝ) / 2)
  tangentStep l := (a : ℝ) • basisVector l.1
def diagonalPicture (a : Spacing) (μ κ : Direction) (hne : μ ≠ κ) (c : ℝ)
    (_hc : ∃ q : ℤ, c = (q : ℝ) * (a : ℝ)) : ReflectionPictureData Unit where
  plane := NormalHyperplane.diagonal μ κ hne c
  normalStep := (a : ℝ) • (basisVector μ + basisVector κ)
  midPlane := NormalHyperplane.diagonal μ κ hne (c + (a : ℝ))
  tangentStep _ := (a : ℝ) • (basisVector μ - basisVector κ)
theorem timeAxis_ne_toDirection (j : SpatialDirection) : timeAxis ≠ j.toDirection := by
  fin_cases j <;> decide
end YangMills.Construction.LatticeConventions

namespace YangMills.Construction.LatticeConventions.DiagonalMirror
open NormalHyperplane
open InfiniteLattice (LatticePoint)
variable (a : Spacing) {μ κ : Direction} (hne : μ ≠ κ) {c : ℝ}
theorem diagonal_isLatticeMirror (hc : ∃ q : ℤ, c = (q : ℝ) * (a : ℝ)) :
    (diagonal μ κ hne c).IsLatticeMirror (a : ℝ) := by
  refine ⟨fun _ => ?_, fun _ => hc⟩; obtain ⟨q, hq⟩ := hc
  exact ⟨2 * q, by change c = _; rw [hq]; push_cast; ring⟩
theorem shifted_isLatticeMirror (hc : ∃ q : ℤ, c = (q : ℝ) * (a : ℝ)) :
    (diagonal μ κ hne (c + (a : ℝ))).IsLatticeMirror (a : ℝ) := by
  obtain ⟨q, hq⟩ := hc
  exact diagonal_isLatticeMirror a hne ⟨q + 1, by rw [hq]; push_cast; ring⟩
theorem upperHalfSpace_diagonal : (diagonal μ κ hne c).upperHalfSpace = {x : Point | c ≤ x μ + x κ} := by
  change {x : Point | c ≤ (basisVector μ + basisVector κ) ⬝ᵥ x} = _
  simp [basisVector, add_dotProduct, single_one_dotProduct]
variable (μ κ)
def normalStep : LatticePoint (a : ℝ) :=
  ⟨(a : ℝ) • (basisVector μ + basisVector κ), by
    simp only [basisVector, smul_add, ← Pi.single_smul', smul_eq_mul, mul_one]
    exact (InfiniteLattice.axisStep (a : ℝ) μ + InfiniteLattice.axisStep (a : ℝ) κ).2⟩
def tangentStep : LatticePoint (a : ℝ) :=
  ⟨(a : ℝ) • (basisVector μ - basisVector κ), by
    simp only [basisVector, smul_sub, ← Pi.single_smul', smul_eq_mul, mul_one]
    exact (InfiniteLattice.axisStep (a : ℝ) μ - InfiniteLattice.axisStep (a : ℝ) κ).2⟩
end YangMills.Construction.LatticeConventions.DiagonalMirror

namespace YangMills.Construction.LatticeConventions
theorem euclidNorm_sq_eq_dotProduct (x : Point) : euclidNorm x ^ 2 = x ⬝ᵥ x := by
  have hx : 0 ≤ euclidDot x x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  rw [euclidNorm, ← Real.sqrt_eq_rpow, Real.sq_sqrt hx]; rfl
namespace NormalHyperplane
open YangMills.Construction.InfiniteLattice (LatticeSymmetry hyperplaneReflect)
variable {a : ℝ} (H : NormalHyperplane)
theorem reflect_eq_hyperplaneReflect : H.reflect = hyperplaneReflect H.normal H.level := funext fun x => by
  simp only [reflect, hyperplaneReflect, euclidNorm_sq_eq_dotProduct]; rfl
def toMirrorPair {H : NormalHyperplane} (hH : H.IsLatticeMirror a) :
    ReflectionPositivity.MirrorHyperplanes.MirrorPair a where
  normal := H.normal
  height := H.level
  admissible := by
    rcases H.normal_valid with h | h
    · exact Or.inl ⟨h, hH.1 h⟩
    · exact Or.inr ⟨h, hH.2 h⟩
def reflectSymmetry {H : NormalHyperplane} (hH : H.IsLatticeMirror a) :
    LatticeSymmetry a where
  toFun := H.reflect
  preservesDist := by simpa only [reflect_eq_hyperplaneReflect] using! (toMirrorPair hH).reflect.preservesDist
  image_eq := by simpa only [reflect_eq_hyperplaneReflect] using! (toMirrorPair hH).reflect.image_eq
end NormalHyperplane
theorem ObservableRules.euclidDot_normal_self_ne_zero (Q : NormalHyperplane) : euclidDot Q.normal Q.normal ≠ 0 := by
  have hQ : Q.IsLatticeMirror Q.level := ⟨fun _ => ⟨2, by push_cast; ring⟩, fun _ => ⟨1, by simp⟩⟩
  exact (NormalHyperplane.toMirrorPair hQ).normal_dotProduct_self_ne_zero
end YangMills.Construction.LatticeConventions

namespace YangMills.Construction.LatticeConventions.MirrorReflections
structure ReflectionLaws (P : NormalHyperplane) : Prop where
  neg_normal : P.reflectionLinear P.normal = -P.normal
  fix_tangent : ∀ w : Point, euclidDot P.normal w = 0 → P.reflectionLinear w = w
  involutive : Function.Involutive P.reflect
  reflect_add : ∀ x v : Point, P.reflect (x + v) = P.reflect x + P.reflectionLinear v
  normal_of_neg : ∀ v : Point, P.reflectionLinear v = -v →
    v = ((euclidNorm P.normal ^ 2)⁻¹ * euclidDot P.normal v) • P.normal

def MirrorReflectionsStatement : Prop := ∀ P : NormalHyperplane, ReflectionLaws P
end YangMills.Construction.LatticeConventions.MirrorReflections

namespace YangMills.Construction.LatticeConventions
theorem MirrorReconstructionProof.euclidDot_add (n x y : Point) : euclidDot n (x + y) = euclidDot n x + euclidDot n y :=
  dotProduct_add n x y
namespace MirrorReflections
theorem mirrorReflections : MirrorReflectionsStatement := by
  intro Q; have hN := ObservableRules.euclidDot_normal_self_ne_zero Q
  have hlin (v : Point) : Q.reflectionLinear v =
      v - (2 * (euclidNorm Q.normal ^ 2)⁻¹ * euclidDot Q.normal v) • Q.normal := rfl
  constructor
  · rw [hlin, show euclidNorm Q.normal ^ 2 = euclidDot Q.normal Q.normal from euclidNorm_sq_eq_dotProduct _]
    rw [mul_assoc, inv_mul_cancel₀ hN, mul_one, two_smul]; abel
  · intro w hw; rw [hlin, hw]; simp
  · rw [Q.reflect_eq_hyperplaneReflect]; exact InfiniteLattice.hyperplaneReflect_hyperplaneReflect hN _
  · intro x v
    rw [NormalHyperplane.reflect, NormalHyperplane.reflect, hlin, MirrorReconstructionProof.euclidDot_add]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring
  · intro v h; rw [hlin, mul_assoc] at h
    funext κ; have h₁ := congrFun h κ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h₁ ⊢; linarith
end MirrorReflections
end YangMills.Construction.LatticeConventions
