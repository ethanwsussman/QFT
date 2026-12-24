import YangMills.Response.Coordinates.WilsonWeightGaugeInvarianceProof
import YangMills.Response.Bounds.SizeOfAnObservableOnABallProof
namespace YangMills.Construction.WilsonLaw
open MeasureTheory
def LiftedWilsonMeasureIsProbability : Prop :=
  ∀ (L e K : ℕ) (β : ℝ), 1 < L → IsProbabilityMeasure (InfiniteLattice.liftedWilsonMeasure L e K β)
end YangMills.Construction.WilsonLaw
open MeasureTheory Set
namespace YangMills.Construction.WilsonLaw
open PeriodicLattice PeriodicLattice.WilsonWeightGaugeInvariance
theorem liftedWilsonMeasure_isProbability : LiftedWilsonMeasureIsProbability := fun L e K β hL => by
  have : Finite (Site L e (K : ℤ)) := site_finite (by omega) K
  have : Finite (Plaquette L e (K : ℤ)) := GradLaplacianCommutation.plaquette_finite
  have := wilson_probability L e K β (integrable_boltzmannWeight β)
  unfold InfiniteLattice.liftedWilsonMeasure; infer_instance
end YangMills.Construction.WilsonLaw
