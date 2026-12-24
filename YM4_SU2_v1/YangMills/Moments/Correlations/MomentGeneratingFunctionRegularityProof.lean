import YangMills.Polymers.LowOrderPartitionSums
import YangMills.Response.Correlations.MultilinearityShiftsAndMomentsOfJointCumulantsProof
open MeasureTheory
namespace YangMills.Construction.Cumulants
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
theorem mixedCumulant_fin_two_eq_covariance {Y : Fin 2 → Ω → ℝ} (hY : ∀ i, Probability.IsBoundedRealRV (Y i)) :
    mixedCumulant ν Y = (((∫ ω, Y 0 ω * Y 1 ω ∂ν) - (∫ ω, Y 0 ω ∂ν) * ∫ ω, Y 1 ω ∂ν : ℝ) : ℂ) := by
  rw [MomentCumulantFormulas.mixedCumulant_eq_joint ν (by decide) Y hY]
  let m (S : Finset (Fin 2)) := ∫ ω, ∏ i ∈ S, Y i ω ∂ν
  have h : MomentLaw.jointCumulant ν Y = m {0, 1} - m {0} * m {1} := mobiusMomentPolynomialTwo m; rw [h]
  simp [m, Finset.prod_pair (show (0 : Fin 2) ≠ 1 by decide)]
end YangMills.Construction.Cumulants
