import YangMills.Response.EverySmallRadiusServesProof
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.PeriodicLattice.WilsonWeightGaugeInvariance
open Matrices
variable {L m : ℕ} {j : ℤ}
theorem site_finite (hL : 0 < L) (K : ℕ) : Finite (Site L m (K : ℤ)) :=
  _root_.YangMills.Construction.SeparatedSequences.BaseParameters.site_finite hL m (K : ℤ)
theorem opposite_not_positivelyOriented (hL : 1 < L) {K : ℕ} (hK : 0 < K) (b : Bond L m (K : ℤ))
    (hb : b.IsPositivelyOriented) : ¬ b.opposite.IsPositivelyOriented := PeriodicLattice.Bond.opposite_not_isPositivelyOriented hL (by omega) hb
alias gaugeFieldOfPositive_apply_of_pos := _root_.YangMills.Construction.PeriodicLattice.Counting.gaugeFieldOfPositive_of_pos
alias gaugeFieldOfPositive_mem := _root_.YangMills.Construction.PeriodicLattice.HaarWilsonInvarianceProof.gaugeFieldOfPositive_mem
local instance : IsProbabilityMeasure (gaugeFieldHaar L m j) := by
  unfold gaugeFieldHaar ComplexMatrix2.haarPi; infer_instance
local instance : IsProbabilityMeasure (productHaarMeasure L m j) := by unfold productHaarMeasure; infer_instance
theorem plaquetteEnergy_mem_Icc {U : Bond L m j → ComplexMatrix2}
    (hU : U ∈ compactGaugeFields L m j) (p : Plaquette L m j) : plaquetteCost U p ∈ Icc (0 : ℝ) 2 := by
  exact ComplexMatrix2.traceEnergy_mem_Icc (BlockAverageContinuity.pathHolonomy_mem_compactGaugeGroup hU p.boundaryBonds)
theorem continuous_boltzmannWeight [Finite (Plaquette L m j)] (β : ℝ) :
    Continuous (boltzmannWeight β : (Bond L m j → ComplexMatrix2) → ℝ) := by
  exact Real.continuous_exp.comp (continuous_const.mul HaarWilsonInvarianceProof.continuous_wilsonAction)
theorem integrable_boltzmannWeight [Finite (Plaquette L m j)] (β : ℝ) :
    Integrable (boltzmannWeight β : (Bond L m j → ComplexMatrix2) → ℝ) (productHaarMeasure L m j) := by
  have h := continuous_boltzmannWeight (L := L) (m := m) (j := j) β
  rw [productHaarMeasure, HaarWilsonInvarianceProof.measurableEmbedding_gaugeFieldOfPositive.integrable_map_iff]
  exact (h.comp HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem wilson_probability (L m K : ℕ) (β : ℝ) (hint : Integrable (boltzmannWeight β)
    (productHaarMeasure L m (K : ℤ))) : IsProbabilityMeasure (wilsonGibbsMeasure L m K β) := by
  exact DensityIntegration.isProbabilityMeasure_normalized hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (integral_exp_pos hint)
theorem statement_holds : statement := fun L m K β hL _ hK => by
  have : Finite (Site L m (K : ℤ)) := site_finite (by omega) K
  have : Finite (Plaquette L m (K : ℤ)) := GradLaplacianCommutation.plaquette_finite
  have hint := integrable_boltzmannWeight (L := L) (m := m) (j := (K : ℤ)) β
  refine ⟨hint, integral_exp_pos hint, inferInstance, wilson_probability L m K β hint, ?_⟩
  have hs : compactGaugeFields L m (K : ℤ) ∈ ae (productHaarMeasure L m (K : ℤ)) := by
    rw [productHaarMeasure, mem_ae_map_iff IsometryInvariance.measurable_gaugeFieldOfPositive.aemeasurable
      (PeriodicLattice.isClosed_compactGaugeFields _ _ _).measurableSet]
    exact Filter.univ_mem' fun v => gaugeFieldOfPositive_mem (opposite_not_positivelyOriented hL hK) v
  unfold wilsonGibbsMeasure
  rw [Measure.smul_apply, withDensity_absolutelyContinuous _ _ (mem_ae_iff.mp hs), smul_zero]
end YangMills.Construction.PeriodicLattice.WilsonWeightGaugeInvariance
