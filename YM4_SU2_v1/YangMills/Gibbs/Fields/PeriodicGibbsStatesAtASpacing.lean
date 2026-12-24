import YangMills.Gibbs.Fields.PeriodicGibbsStatesAndDilation
import YangMills.Gibbs.Coordinates.BondsOfTheTorusLatticeAndThePeriodicExtension
import YangMills.Gibbs.Fields.MirrorReconstructionConditions
import YangMills.Gibbs.Fields.StatesFunctionsAndTheWeakTopologyOfOneLattice
open MeasureTheory Filter
open scoped NNReal ComplexOrder
namespace YangMills.Construction.InfiniteLattice.PeriodicGibbsAtSpacing
open YangMills.Construction.LatticeConventions YangMills.Construction.LatticeConventions.NormalHyperplane
variable {a : ℝ}
noncomputable def mirrorPairing {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror a)
    (F : GaugeField a → ℂ) : GaugeField a → ℂ := fun U => conjFun ((reflectSymmetry hQ).actOn F) U * F U
def MirrorFacts (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν] : Prop := ∀ (Q : NormalHyperplane)
    (hQ : Q.IsLatticeMirror a), IsSymmetricUnder ν (reflectSymmetry hQ) ∧ (∀ F ∈ regionObservables a Q.upperHalfSpace,
    0 ≤ stateEval ν (mirrorPairing hQ F)) ∧ (∀ F ∈ regionObservables a Q.lowerHalfSpace,
    0 ≤ stateEval ν (mirrorPairing hQ F)) ∧ IsReflectionPositiveAcrossMirror hQ ν
def HasSymmetriesAndReflectionPositivity (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν] : Prop :=
  IsShiftInvariant ν ∧ (∀ g : LatticeSymmetry a, IsSymmetricUnder ν g) ∧ MirrorFacts ν
def PeriodicGibbsSymmetric (a β : ℝ) : Prop :=
  ∀ (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν], IsPeriodicGibbs β ν → HasSymmetriesAndReflectionPositivity ν
def Statement : Prop := ∀ a : ℝ, 0 < a → ∀ β : ℝ, 0 < β → PeriodicGibbsSymmetric a β
end YangMills.Construction.InfiniteLattice.PeriodicGibbsAtSpacing
