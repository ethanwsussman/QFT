import YangMills.Minimizers.UnitQuaternionIsomorphism
import YangMills.Lattice.Coordinates.BlockCoordinatesAndPaths
import YangMills.Polymers.Contours.FlowOfTheExpansion
import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
noncomputable section
open MeasureTheory
namespace YangMills.Construction.ClusterExpansionOfAStep
variable {n : ℕ}
def periodicLatticeSite (L m : ℕ) (j : ℤ) (x : TorusFields.TorusSite n) : PeriodicLattice.Site L m j :=
  PeriodicLattice.offsetSite 0 fun μ => ((x μ).cast : ℤ)
def torusSiteOfLatticeSite (n : ℕ) {L m : ℕ} {j : ℤ} (s : PeriodicLattice.Site L m j) : TorusFields.TorusSite n :=
  fun μ => ((s.2.choose μ : ℤ) : ZMod n)
def fieldOnPositiveBond {L m : ℕ} {j : ℤ} (W : TorusFields.TorusField n)
    (b : PeriodicLattice.PositivelyOrientedBond L m j) : Matrices.ComplexMatrix2.specialUnitary :=
  unitQuaternionEquivSpecialUnitary (W (torusSiteOfLatticeSite n b.1.source) b.1.axis)
def gaugeFieldOfTorusField (L m : ℕ) (j : ℤ) (W : TorusFields.TorusField n) : PeriodicLattice.Bond L m j →
    Matrices.ComplexMatrix2 := PeriodicLattice.gaugeFieldOfPositive (fieldOnPositiveBond W)
open SoftAverages
structure TorusFieldsAreGaugeFields (L m K n : ℕ) [NeZero n] : Prop where
  siteBijective : Function.Bijective (periodicLatticeSite (n := n) L m (K : ℤ))
  gaugeField_injective : Function.Injective (gaugeFieldOfTorusField (n := n) L m (K : ℤ))
  range_gaugeField : Set.range (gaugeFieldOfTorusField (n := n) L m (K : ℤ)) =
    PeriodicLattice.compactGaugeFields L m (K : ℤ)
  gaugeField_forwardFrom : ∀ (U : TorusFields.TorusField n) (x : TorusFields.TorusSite n) (μ : Fin 4),
    gaugeFieldOfTorusField L m (K : ℤ) U (PeriodicLattice.Bond.forwardFrom (periodicLatticeSite L m (K : ℤ) x) μ) =
      quaternionToMatrix (U x μ : Quaternion ℝ)
  plaquetteHolonomy_eq : ∀ (U : TorusFields.TorusField n) (x : TorusFields.TorusSite n) (μ ν : Fin 4) (hμν : μ < ν),
    PeriodicLattice.plaquetteHolonomy (gaugeFieldOfTorusField L m (K : ℤ) U)
        ⟨periodicLatticeSite L m (K : ℤ) x, μ, ν, hμν⟩ =
      quaternionToMatrix (TorusFields.holonomy U x μ ν : Quaternion ℝ)
  measurable_gaugeField : Measurable (gaugeFieldOfTorusField (n := n) L m (K : ℤ))
  partitionFunction_eq : ∀ β : ℝ, PeriodicLattice.partitionFunction L m K β =
    ∫ U, TorusLumps.wilsonWeight β n U ∂(TorusFields.fieldHaar n)
  wilsonGibbsMeasure_eq : ∀ β : ℝ, PeriodicLattice.wilsonGibbsMeasure L m K β =
    (ENNReal.ofReal (∫ U, TorusLumps.wilsonWeight β n U ∂(TorusFields.fieldHaar n)))⁻¹ •
      ((TorusFields.fieldHaar n).withDensity fun U => ENNReal.ofReal (TorusLumps.wilsonWeight β n U)).map
        (gaugeFieldOfTorusField L m (K : ℤ))
def WilsonMeasureOnTorusFields : Prop :=
  ∀ (L m K n : ℕ) [NeZero n], n = 2 * L ^ (m + K) → 2 < n → TorusFieldsAreGaugeFields L m K n
end YangMills.Construction.ClusterExpansionOfAStep
end
