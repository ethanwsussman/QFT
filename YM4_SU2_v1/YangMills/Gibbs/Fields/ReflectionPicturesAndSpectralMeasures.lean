import YangMills.Gibbs.Fields.LinkAndSiteReconstruction
noncomputable section
open MeasureTheory
open YangMills.Construction.ComplexHilbert YangMills.Construction.ContractionUnitary
open scoped ComplexOrder
open YangMills.Construction.OneLoopNotation
open scoped InnerProductSpace
open Set

namespace YangMills.Construction.LatticeConventions
open MirrorExpansions
def DiagonalPictureExpansion.Statement : Prop := ∀ (a : Spacing) (μ ν : Direction) (hne : μ ≠ ν) (c : ℝ)
    (hc : ∃ q : ℤ, c = (q : ℝ) * (a : ℝ)), ReconstructionHyps a (diagonalPicture a μ ν hne c hc)

open YangMills.Construction.InfiniteLattice (GaugeField LatticePoint axisStep shift)
namespace SiteFrame
variable (a : Spacing) (μ : Direction)
def reflectedCorrelationFun (F : GaugeField (a : ℝ) → ℂ) (v : LatticePoint (a : ℝ)) : GaugeField (a : ℝ) → ℂ :=
  fun U => conjFun ((siteReflection a μ).actOn F) U * (shift v).actOn F U
def reflectedCorrelation (ν : Measure (GaugeField (a : ℝ))) (F : GaugeField (a : ℝ) → ℂ)
    (v : LatticePoint (a : ℝ)) : ℂ := ∫ U, reflectedCorrelationFun a μ F v U ∂ν
def ConeInequalityAtMultiple (lam : {l : Direction // l ≠ μ}) (ν : Measure (GaugeField (a : ℝ)))
    [IsProbabilityMeasure ν] (k : ℕ) : Prop := transferOperator a μ ν ^ k * (2 -
    (transverseShift a μ ν lam ^ k + star (transverseShift a μ ν lam ^ k))) ≤ (1 - transferOperator a μ ν ^ k) ^ 2
def FivePointBound (lam : Direction) (ν : Measure (GaugeField (a : ℝ))) (F : GaugeField (a : ℝ) → ℂ) (k : ℕ) : Prop :=
  0 ≤ reflectedCorrelation a μ ν F 0 - 4 * reflectedCorrelation a μ ν F (k • axisStep (a : ℝ) μ) +
    reflectedCorrelation a μ ν F ((2 * k) • axisStep (a : ℝ) μ) +
    reflectedCorrelation a μ ν F (k • axisStep (a : ℝ) μ + k • axisStep (a : ℝ) lam) +
    reflectedCorrelation a μ ν F (k • axisStep (a : ℝ) μ - k • axisStep (a : ℝ) lam)
end SiteFrame
open SiteFrame in
def CoarseStepFivePointBound : Prop := ∀ (a : Spacing) (μ lam : Direction)
    (hne : μ ≠ lam) (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν],
    PairConditions hne ν → (∀ k : ℕ, 1 ≤ k → ConeInequalityAtMultiple a μ ⟨lam, hne.symm⟩ ν k) ∧
    (∀ F : upperSpace a μ, ∀ k : ℕ, 1 ≤ k → FivePointBound a μ lam ν F.1 k)
end YangMills.Construction.LatticeConventions

namespace YangMills.Construction.LatticeConventions.ReflectionPositiveStates
open YangMills.Construction.InfiniteLattice (GaugeField IsSymmetricUnder IsShiftInvariant LatticeSymmetry
  ElementaryPlaquette faceEnergy axisStep shift)
open SiteFrame
variable (a : Spacing) (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν]
def SymmetricWithEqualFaceMeans : Prop := (∀ r : LatticeSymmetry (a : ℝ), IsSymmetricUnder ν r) ∧
    ∀ p q : ElementaryPlaquette (a : ℝ),
      ∫ U : GaugeField (a : ℝ), faceEnergy U p ∂ν = ∫ U : GaugeField (a : ℝ), faceEnergy U q ∂ν
def EvenCorrelationBounds : Prop := ∀ (F : upperSpace a timeAxis) (m : ℕ), (reflectedCorrelation a timeAxis ν F.1
    ((2 * m) • axisStep (a : ℝ) timeAxis)).im = 0 ∧ (siteForm a timeAxis ν F F).im = 0 ∧
    0 ≤ (reflectedCorrelation a timeAxis ν F.1 ((2 * m) • axisStep (a : ℝ) timeAxis)).re ∧
    (reflectedCorrelation a timeAxis ν F.1 ((2 * m) • axisStep (a : ℝ) timeAxis)).re ≤ (siteForm a timeAxis ν F F).re
def FivePointBoundAllSpatial : Prop := ∀ (i : SpatialDirection) (F : upperSpace a timeAxis) (k : ℕ), 1 ≤ k →
    FivePointBound a timeAxis i.toDirection ν F.1 k
def Statement : Prop := ∀ (a : Spacing) (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν],
    IsShiftInvariant ν → (∀ (Q : NormalHyperplane) (hQ : Q.IsLatticeMirror (a : ℝ)),
      NormalHyperplane.IsReflectionPositiveAcrossMirror hQ ν) → SymmetricWithEqualFaceMeans a ν ∧
      EvenCorrelationBounds a ν ∧ FivePointBoundAllSpatial a ν
end YangMills.Construction.LatticeConventions.ReflectionPositiveStates

namespace YangMills.Construction.LatticeConventions
section Families
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem le_of_opLE {S S' : BddOp H} (hS : OpLE S S') : S ≤ S' := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨((isSymmetricOp_iff _).mp hS.right).sub ((isSymmetricOp_iff _).mp hS.left), fun x => ?_⟩
  rw [sub_apply, inner_sub_left, sub_nonneg, ← hS.left x x, ← hS.right x x]; exact hS.le x
theorem mem_unitary_of_isUnitaryMap {V : BddOp H} (hV : IsUnitaryMap (V : H →ₗ[ℂ] H)) : V ∈ unitary (H →L[ℂ] H) := by
  let e : H →ₗᵢ[ℂ] H := ⟨V.toLinearMap, hV.isometric⟩
  exact (Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.ofSurjective e hV.onto)).property
end Families
end YangMills.Construction.LatticeConventions
