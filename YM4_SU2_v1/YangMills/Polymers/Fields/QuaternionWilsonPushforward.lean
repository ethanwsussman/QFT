import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
import YangMills.Polymers.Contours.WilsonsMeasureOnTheFieldsOfATorus
import YangMills.Gibbs.Coordinates.BondsOfTheTorusLatticeAndThePeriodicExtension
import YangMills.Foundations.Analysis.IntegralsOfScaledDensities
import YangMills.Polymers.Observables.CurvatureOnTheBareTorus
open MeasureTheory
noncomputable section
namespace YangMills.Construction.QuaternionWilson
theorem projectPoint_latticePointOfInt {L m K N : ℕ} [NeZero N]
    (hN : (N : ℝ) * PeriodicLattice.meshSize L (K : ℤ) = PeriodicLattice.torusSide L m) (h : Fin 4 → ℤ) :
    InfiniteLattice.projectPoint L m (K : ℤ) (⟨fun μ => (h μ : ℝ) * PeriodicLattice.meshSize L (K : ℤ), h, fun _ => rfl⟩ :
        InfiniteLattice.LatticePoint (PeriodicLattice.meshSize L (K : ℤ))) =
      ClusterExpansionOfAStep.periodicLatticeSite (n := N) L m (K : ℤ) (TorusFields.siteOfInt h) := by
  refine Subtype.ext (funext fun ν => ?_)
  let z := fun μ => (((TorusFields.siteOfInt h : TorusFields.TorusSite N) μ).cast : ℤ)
  change (((h ν : ℝ) * PeriodicLattice.meshSize L (K : ℤ) : ℝ) : AddCircle (PeriodicLattice.torusSide L m)) =
    ((PeriodicLattice.offsetSite (0 : PeriodicLattice.Site L m (K : ℤ)) z : PeriodicLattice.Site L m _) :
      PeriodicLattice.FourTorus L m) ν
  rw [PeriodicLattice.offsetSite_coordinate]; simp only [ZeroMemClass.coe_zero, Pi.zero_apply, zero_add]
  by_cases ha : PeriodicLattice.meshSize L (K : ℤ) = 0
  · simp [ha]
  · exact (TorusMetric.gridCast_eq_iff_zmod ha hN.symm _ _).2 (ZMod.intCast_zmod_cast _).symm
def latticePlaquetteOf (L m K : ℕ) {n : ℕ} (q : WeightedResponses.OrientedPlaquette n) : PeriodicLattice.Plaquette L m
    (K : ℤ) := ⟨ClusterExpansionOfAStep.periodicLatticeSite L m (K : ℤ) q.1.1, q.1.2.1, q.1.2.2, q.2⟩
theorem latticePlaquetteOf_bijective {L m K n : ℕ} [NeZero n]
    (hF : ClusterExpansionOfAStep.TorusFieldsAreGaugeFields L m K n) :
    Function.Bijective (latticePlaquetteOf L m K (n := n)) := by
  refine ⟨@fun q q' hqq => ?_, fun P => ?_⟩
  · have hOrigin : ClusterExpansionOfAStep.periodicLatticeSite L m (K : ℤ) q.1.1 =
      ClusterExpansionOfAStep.periodicLatticeSite L m (K : ℤ) q'.1.1 := congrArg PeriodicLattice.Plaquette.origin hqq
    have hFirst : q.1.2.1 = q'.1.2.1 := congrArg PeriodicLattice.Plaquette.firstAxis hqq
    have hSecond : q.1.2.2 = q'.1.2.2 := congrArg PeriodicLattice.Plaquette.secondAxis hqq
    exact Subtype.ext (Prod.ext (hF.siteBijective.1 hOrigin) (Prod.ext hFirst hSecond))
  · obtain ⟨x, hx⟩ := hF.siteBijective.2 P.origin
    exact ⟨⟨(x, P.firstAxis, P.secondAxis), P.firstAxis_lt_secondAxis⟩, PeriodicLattice.Plaquette.ext hx rfl rfl⟩
theorem plaquetteCost_gaugeField {L m K n : ℕ} [NeZero n]
    (hF : ClusterExpansionOfAStep.TorusFieldsAreGaugeFields L m K n) (W : TorusFields.TorusField n)
    (q : WeightedResponses.OrientedPlaquette n) :
    PeriodicLattice.plaquetteCost (ClusterExpansionOfAStep.gaugeFieldOfTorusField L m (K : ℤ) W)
        (latticePlaquetteOf L m K q) = WeightedResponses.plaquetteEnergyOf W q.1 := by
  unfold PeriodicLattice.plaquetteCost WeightedResponses.plaquetteEnergyOf TorusFields.plaquetteEnergy
    latticePlaquetteOf
  rw [hF.plaquetteHolonomy_eq W q.1.1 q.1.2.1 q.1.2.2 q.2]
  simp [Matrices.ComplexMatrix2.fullTrace, Matrix.trace_fin_two, SoftAverages.quaternionToMatrix]; ring
private theorem wilsonWeight_eq_exp (β : ℝ) {n : ℕ} [NeZero n] :
    TorusLumps.wilsonWeight β n = fun W => Real.exp (-β * TorusFields.wilsonAction Finset.univ W) := by
  funext W; simp [TorusLumps.wilsonWeight, NeZero.ne n]
section Normalization
variable {n : ℕ} [NeZero n]
open TorusFields
theorem continuous_wilsonWeight (β : ℝ) : Continuous (TorusLumps.wilsonWeight β n) := by
  rw [wilsonWeight_eq_exp]
  exact Real.continuous_exp.comp (continuous_const.mul (TorusFields.continuous_wilsonAction _))
private theorem integrable_wilsonWeight (β : ℝ) : Integrable (TorusLumps.wilsonWeight β n) (fieldHaar n) :=
  (continuous_wilsonWeight β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem integral_wilsonWeight_pos (β : ℝ) : 0 < ∫ W, TorusLumps.wilsonWeight β n W ∂(fieldHaar n) := by
  have hi := integrable_wilsonWeight (n := n) β
  rw [wilsonWeight_eq_exp] at hi ⊢; exact integral_exp_pos hi
theorem wilsonLaw_eq_withDensity (β : ℝ) : WeightedResponses.wilsonLaw β n = (fieldHaar n).withDensity fun W =>
    ENNReal.ofReal (TorusLumps.wilsonWeight β n W / ∫ W', TorusLumps.wilsonWeight β n W' ∂(fieldHaar n)) := by
  simp only [wilsonWeight_eq_exp]; rfl
private theorem wilsonLaw_eq_normalized (β : ℝ) : WeightedResponses.wilsonLaw β n =
      (ENNReal.ofReal (∫ W, TorusLumps.wilsonWeight β n W ∂(fieldHaar n)))⁻¹ •
        (fieldHaar n).withDensity fun W => ENNReal.ofReal (TorusLumps.wilsonWeight β n W) := by
  have hMeas : Measurable (fun W : TorusField n => ENNReal.ofReal (TorusLumps.wilsonWeight β n W)) :=
    ENNReal.measurable_ofReal.comp (continuous_wilsonWeight (n := n) β).measurable
  rw [wilsonLaw_eq_withDensity, ← withDensity_smul _ hMeas]; congr 1; funext W
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos (integral_wilsonWeight_pos (n := n) β),
    div_eq_mul_inv, mul_comm]
theorem wilsonLaw_isProbabilityMeasure (β : ℝ) : IsProbabilityMeasure (WeightedResponses.wilsonLaw β n) := by
  rw [wilsonLaw_eq_normalized]
  exact DensityIntegration.isProbabilityMeasure_normalized (integrable_wilsonWeight β)
    (ae_of_all _ fun W => by rw [wilsonWeight_eq_exp]; exact (Real.exp_pos _).le)
    (integral_wilsonWeight_pos β)
end Normalization
theorem wilsonGibbsMeasure_eq_map {L m K n : ℕ} [NeZero n]
    (hF : ClusterExpansionOfAStep.TorusFieldsAreGaugeFields L m K n) (β : ℝ) :
    PeriodicLattice.wilsonGibbsMeasure L m K β =
      (WeightedResponses.wilsonLaw β n).map (ClusterExpansionOfAStep.gaugeFieldOfTorusField L m (K : ℤ)) := by
  rw [hF.wilsonGibbsMeasure_eq β, wilsonLaw_eq_normalized, Measure.map_smul _ hF.measurable_gaugeField.aemeasurable]
end YangMills.Construction.QuaternionWilson
end
