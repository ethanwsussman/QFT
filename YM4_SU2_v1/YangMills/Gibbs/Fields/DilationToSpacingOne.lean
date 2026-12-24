import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Fields.PeriodicGibbsStatesAndDilation
import YangMills.Gibbs.Fields.SixteenFamiliesHeightsPositionsAndSides
open MeasureTheory Set YangMills.Construction.InfiniteLattice YangMills.Construction.NormalFamilies
open scoped Matrix
noncomputable section
namespace YangMills.Construction.UnitSpacing
variable {a : ℝ}
def conjugateByScaling (a : ℝ) (f : AmbientSpace → AmbientSpace) : AmbientSpace → AmbientSpace :=
  fun x => scaleByInv a (f (a • x))
def precompRescale (ha : 0 < a) (F : GaugeField 1 → ℂ) : GaugeField a → ℂ := F ∘ fieldRescale ha
def ObservablesTransfer (ha : 0 < a) : Prop :=
  SurjOn (precompRescale ha) {F | IsBoundedObservable F} {F | IsBoundedObservable F} ∧
    (∀ S : Set AmbientSpace,
      SurjOn (precompRescale ha) (regionObservables 1 (scaleByInvImage a S)) (regionObservables a S))
def SymmetryConjugates (ha : 0 < a) : Prop := (∀ v : LatticePoint a,
    conjugateByScaling a (shift v).toFun = (shift (pointRescale ha v)).toFun) ∧
    ∀ n ∈ normalSet, ∀ c : ℝ, conjugateByScaling a (reflectAcross n c) = reflectAcross n (c / a)
end YangMills.Construction.UnitSpacing
