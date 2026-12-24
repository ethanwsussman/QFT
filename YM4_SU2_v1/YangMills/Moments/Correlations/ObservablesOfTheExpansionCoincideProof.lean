import YangMills.Gibbs.Coordinates.ObservableGeneratingFunctionAndConnectedFunctionsProof
import YangMills.Flow.QuaternionWilsonMeasure
import YangMills.Response.Observables.TheChainIsALawProof
import YangMills.Moments.Correlations.ObservablesOfTheExpansionCoincide
open MeasureTheory
namespace YangMills.Construction.FourPointCondition
namespace UrsellComparison
theorem smearedObservable_gaugeField {L m K : ℕ} [NeZero L] [NeZero (WeightedResponses.fineSide L K (2 * L ^ m))]
    (hF : QuaternionModel.CubicTorusEmbedsInLattice L m K (WeightedResponses.fineSide L K (2 * L ^ m)))
    (f : PeriodicLattice.FourTorus L m → ℝ) (W : TorusFields.TorusField (WeightedResponses.fineSide L K (2 * L ^ m))) :
    PeriodicLattice.smearedObservable f (ClusterExpansionOfAStep.gaugeFieldOfTorusField L m (K : ℤ) W) =
      WeightedResponses.curvatureObservable (WeightedResponses.testWeight L K m f) W := by
  rw [hF.smearedObservable_eq, WeightedResponses.curvatureObservable]
  rw [Finset.sum_subtype (TorusFields.plaquettesIn Finset.univ) (p := fun P => P.2.1 < P.2.2)
    (by intro P; simp [TorusFields.plaquettesIn])]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hpos : (QuaternionModel.plaquetteOfOriented L m K q).barycenter =
      WeightedResponses.plaquetteBarycenterAt L K m q.1 := funext fun i => by
    rw [hF.barycenter_eq]
    simp only [WeightedResponses.plaquetteBarycenterAt, TorusMetric.torusProj, PeriodicLattice.meshSize,
      zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [hpos, mul_comm]; rfl
private theorem momentGeneratingFunction_eq {L m K : ℕ} [NeZero L] [NeZero (WeightedResponses.fineSide L K (2 * L ^ m))]
    (hF : QuaternionModel.CubicTorusEmbedsInLattice L m K (WeightedResponses.fineSide L K (2 * L ^ m)))
    (β : ℝ) {p : ℕ} (f : Fin p → PeriodicLattice.FourTorus L m → ℝ) (t : Fin p → ℂ) :
    Cumulants.momentGeneratingFunction (PeriodicLattice.wilsonGibbsMeasure L m K β)
        (fun j U => PeriodicLattice.smearedObservable (f j) U) t =
      Cumulants.momentGeneratingFunction (WeightedResponses.wilsonLaw β (WeightedResponses.fineSide L K (2 * L ^ m)))
        (fun i => WeightedResponses.curvatureObservable (WeightedResponses.testWeight L K m (f i))) t := by
  unfold Cumulants.momentGeneratingFunction
  rw [hF.wilsonGibbs_eq_map, integral_map hF.fields.measurable_gaugeField.aemeasurable]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun W => by simp only [smearedObservable_gaugeField hF])
  · let : Fintype (PeriodicLattice.Plaquette L m (K : ℤ)) :=
      Fintype.ofEquiv _ (Equiv.ofBijective _ hF.plaquette_bijective)
    refine Measurable.aestronglyMeasurable ?_
    refine Complex.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_)
    exact (Complex.measurable_ofReal.comp (TorusBound.ObservableCumulants.continuous_smearedObservable (f i)).measurable).const_mul _
private theorem fineSide_eq_two_mul_pow (L m K : ℕ) : WeightedResponses.fineSide L K (2 * L ^ m) = 2 * L ^ (m + K) := by
  rw [WeightedResponses.fineSide_eq, pow_add]; ring
private theorem two_lt_fineSide {L m K : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m) :
    2 < WeightedResponses.fineSide L K (2 * L ^ m) := by
  rw [fineSide_eq_two_mul_pow]
  have hPow : L ≤ L ^ (m + K) := Nat.le_self_pow (by omega) L; omega
end UrsellComparison
open UrsellComparison in
theorem torusUrsellEqWeightedCurvature (hW : ClusterExpansionOfAStep.WilsonMeasureOnTorusFields) :
    torusUrsellEqWeightedCurvatureStatement := by
  intro L _ m K p β hL hm f
  have hF : QuaternionModel.CubicTorusEmbedsInLattice L m K (WeightedResponses.fineSide L K (2 * L ^ m)) :=
    QuaternionModel.cubicTorusEmbedsInLattice hW L m K _ (fineSide_eq_two_mul_pow L m K) (two_lt_fineSide hL hm)
  unfold PeriodicLattice.torusUrsellFunction PeriodicLattice.gibbsCumulant
    WeightedResponses.connectedCurvature Cumulants.mixedCumulant
  simp only [momentGeneratingFunction_eq hF]
end YangMills.Construction.FourPointCondition
