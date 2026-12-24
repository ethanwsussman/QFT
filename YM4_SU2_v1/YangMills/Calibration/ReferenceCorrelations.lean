import YangMills.Moments.Correlations.MomentGeneratingFunctionRegularityProof
import YangMills.Assembly.LatticeSymmetries

/-! The original periodic SU(2) model at one cutoff. Its connected two-point function is the Wilson covariance. -/

open MeasureTheory
namespace YangMills
open Construction Construction.PeriodicLattice

open LatticeProbability.ProbabilitySpaceProof in
theorem connectedSchwinger_two_eq_covariance (s : Conventions.StandingParameters)
    (β : ℝ) (hβ : 0 < β) (f : Fin 2 → s.Torus → ℝ) : (SchwingerFunctions.connectedSchwinger s.L s.m s.K β f).re =
    (∫ U, smearedObservable (f 0) U * smearedObservable (f 1) U ∂wilsonGibbsMeasure s.L s.m s.K β) -
      (∫ U, smearedObservable (f 0) U ∂wilsonGibbsMeasure s.L s.m s.K β) *
      ∫ U, smearedObservable (f 1) U ∂wilsonGibbsMeasure s.L s.m s.K β := by
  let μ := LatticeProbability.gibbsMeasureOn s β
  let O := LatticeProbability.observableVector s f
  have hA := TheStatementsProvedTogether.cutoff_reflection_configuration_plaquette_energy
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbs hβ hA
  have hO (i : Fin 2) : Probability.IsBoundedRealRV (O i) := observableOn_isBoundedRealRV hβ hA (f i)
  have hco := cumulantOfObservables_eq hβ hA f
  change SchwingerFunctions.connectedSchwinger s.L s.m s.K β f = Cumulants.mixedCumulant μ O at hco
  rw [hco, Cumulants.mixedCumulant_fin_two_eq_covariance hO, Complex.ofReal_re]
  have equal (F : (Bond s.L s.m (s.K : ℤ) → Matrices.ComplexMatrix2) → ℝ) : (∫ U : LatticeProbability.GaugeConfig s,
    F U.1 ∂μ) = ∫ U, F U ∂wilsonGibbsMeasure s.L s.m s.K β := (integral_eq_integral_comap_subtype
    (measurableSet_compactGaugeFields hβ hA) _ (wilsonGibbsMeasure_compl_eq_zero hβ hA) F).symm
  exact congrArg₂ (· - ·) (equal fun U => smearedObservable (f 0) U * smearedObservable (f 1) U)
    (congrArg₂ (· * ·) (equal fun U => smearedObservable (f 0) U) (equal fun U => smearedObservable (f 1) U))

end YangMills
