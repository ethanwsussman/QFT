import YangMills.Gibbs.Fields.LatticeMirrorGeometry
noncomputable section
open MeasureTheory

namespace YangMills.Construction.LatticeConventions.NormalHyperplane
def midPlane (Q : NormalHyperplane) (h : Point) : NormalHyperplane :=
  ⟨Q.normal, Q.level + 1 / 2 * euclidDot Q.normal h, Q.normal_valid⟩
def IsOutwardNormalStep (Q : NormalHyperplane) (a : ℝ) (h : Point) : Prop :=
  h ∈ InfiniteLattice.latticeSubgroup a ∧ Q.reflectionLinear h = -h ∧ 0 < euclidDot Q.normal h
def IsMidPlaneOf (Q' : NormalHyperplane) (a : ℝ) (Q : NormalHyperplane) (h : Point) : Prop :=
  Q.IsLatticeMirror a ∧ Q.IsOutwardNormalStep a h ∧ Q' = Q.midPlane h
end YangMills.Construction.LatticeConventions.NormalHyperplane
namespace YangMills.Construction.LatticeConventions
structure MirrorReconstructionHyps (a : ℝ) {ι : Type}
    (S : NormalHyperplane) (h : Point) (S' : NormalHyperplane) (w : ι → Point) : Prop where
  isMidPlane : S'.IsMidPlaneOf a S h
  midPlane_isLatticeMirror : S'.IsLatticeMirror a
  euclidDot_step : ∀ i, euclidDot S.normal (w i) = 0
end YangMills.Construction.LatticeConventions

namespace YangMills.Construction.LatticeConventions.MirrorExpansions
abbrev ReconstructionHyps (a : Spacing) {ι : Type} (row : ReflectionPictureData ι) : Prop :=
  MirrorReconstructionHyps (a : ℝ) row.plane row.normalStep row.midPlane row.tangentStep
def Statement : Prop := ∀ (a : Spacing) (μ : Direction), ReconstructionHyps a (sitePicture a μ)
end YangMills.Construction.LatticeConventions.MirrorExpansions

namespace YangMills.Construction.LatticeConventions.NormalHyperplane
open YangMills.Construction.InfiniteLattice (GaugeField localRegionObservables)
variable {a : ℝ}
def reflectionForm {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror a)
    (μ : Measure (GaugeField a)) [IsProbabilityMeasure μ] (F G : localRegionObservables a Q.upperHalfSpace) : ℂ :=
  ∫ U, conjFun ((reflectSymmetry hQ).actOn F.1) U * G.1 U ∂μ

open YangMills.Construction.InfiniteLattice (GaugeField localRegionObservables)
variable {a : ℝ}
def IsReflectionPositiveAcrossMirror {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror a)
    (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν] : Prop :=
  ∀ F : localRegionObservables a Q.upperHalfSpace, (reflectionForm hQ ν F F).im = 0 ∧ 0 ≤ (reflectionForm hQ ν F F).re
end YangMills.Construction.LatticeConventions.NormalHyperplane

namespace YangMills.Construction.LatticeConventions
open YangMills.Construction.InfiniteLattice (GaugeField IsShiftInvariant)
theorem sum_basisVector (μ : Direction) : ∑ κ, basisVector μ κ = 1 := by simp [basisVector]
theorem basisVector_not_isFaceDiagonalNormal (μ : Direction) : ¬ IsFaceDiagonalNormal (basisVector μ) := by
  rintro ⟨κ, ρ, -, h | h⟩
  all_goals
    have := congrArg (fun x : Point => ∑ ι, x ι) h
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_basisVector] at this
    norm_num at this
namespace NormalHyperplane
variable {a : ℝ}
theorem axial_isLatticeMirror (μ : Direction) (q : ℤ) : (axial μ ((q : ℝ) * (a / 2))).IsLatticeMirror a :=
  ⟨fun _ => ⟨q, rfl⟩, fun h => absurd h (basisVector_not_isFaceDiagonalNormal μ)⟩
theorem diagonal_isLatticeMirror {μ ρ : Direction} (hne : μ ≠ ρ) (q : ℤ) :
    (diagonal μ ρ hne ((q : ℝ) * a)).IsLatticeMirror a :=
  ⟨fun ⟨κ, h⟩ => False.elim (basisVector_not_isFaceDiagonalNormal κ ⟨μ, ρ, hne, Or.inl h.symm⟩), fun _ => ⟨q, rfl⟩⟩
end NormalHyperplane
open NormalHyperplane
variable {a : ℝ}
def PairConditions {μ ρ : Direction} (hne : μ ≠ ρ) (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν] : Prop :=
  IsShiftInvariant ν ∧ (∀ q : ℤ, IsReflectionPositiveAcrossMirror (axial_isLatticeMirror (a := a) μ q) ν) ∧
      ∀ q : ℤ, IsReflectionPositiveAcrossMirror (diagonal_isLatticeMirror (a := a) hne q) ν
end YangMills.Construction.LatticeConventions
