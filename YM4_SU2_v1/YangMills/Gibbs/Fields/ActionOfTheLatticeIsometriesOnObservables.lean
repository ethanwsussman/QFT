import YangMills.Lattice.LatticeAndStateDefs
import YangMills.Gibbs.Fields.GaugeFieldsAndStates
open MeasureTheory
namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
def LatticeSymmetry.IsInverse (t r : LatticeSymmetry a) : Prop :=
  Function.LeftInverse t.toFun r.toFun ∧ Function.RightInverse t.toFun r.toFun
def SymmetricUnderCompAndMultiples (a : ℝ) : Prop := ∀ μ : Measure (GaugeField a), IsProbabilityMeasure μ →
    (∀ g h : LatticeSymmetry a, IsSymmetricUnder μ g → IsSymmetricUnder μ h → IsSymmetricUnder μ (g.comp h)) ∧
    ∀ v : LatticePoint a, IsSymmetricUnder μ (shift v) → ∀ k : ℤ, IsSymmetricUnder μ (shift (k • v))
structure SymmetryActionAt (a : ℝ) : Prop where
  bounded : ∀ (g : LatticeSymmetry a) (F : GaugeField a → ℂ), IsBoundedObservable F → IsBoundedObservable (g.actOn F)
  norm : ∀ (g : LatticeSymmetry a) (F : GaugeField a → ℂ), observableSupNorm (g.actOn F) = observableSupNorm F
  mono : ∀ {S T : Set AmbientSpace}, S ⊆ T → localRegionObservables a S ⊆ localRegionObservables a T
  transport : ∀ (g : LatticeSymmetry a) {S : Set AmbientSpace} {F : GaugeField a → ℂ},
    F ∈ localRegionObservables a S → g.actOn F ∈ localRegionObservables a (g.setImage S)
  symmetries : SymmetricUnderCompAndMultiples a
def SymmetryActionOnObservables : Prop := ∀ a : LatticeConventions.Spacing, SymmetryActionAt (a : ℝ)
end YangMills.Construction.InfiniteLattice
