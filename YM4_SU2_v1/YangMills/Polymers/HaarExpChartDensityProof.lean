import YangMills.Lattice.Coordinates.HaarAndGaugeInvarianceProof
import YangMills.Lattice.GaugeGroup.HaarCoordinatesAndInversion
import YangMills.Gibbs.LinearMapsCompositesAndCoordinatesOfRealAnalyticMapsProof
import YangMills.Polymers.ChartAtOneOnTheConfigurationsProof
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace YangMills.Construction.Matrices.ComplexMatrix2.HaarExpChart
def sincSeriesCoeff (n : ℕ) : ℝ := (-1) ^ n / ((2 * n + 1).factorial : ℝ)
def sincSeries : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ sincSeriesCoeff
theorem sincSeries_radius : sincSeries.radius = ⊤ := by
  refine sincSeries.radius_eq_top_of_summable_norm fun r =>
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (Real.summable_pow_div_factorial r)
  rw [sincSeries, FormalMultilinearSeries.ofScalars_norm, sincSeriesCoeff, norm_div, norm_pow,
    norm_neg, norm_one, one_pow, Real.norm_natCast, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (show n ≤ 2 * n + 1 by omega))

open FormalMultilinearSeries
private def sincOfSquare : ℝ → ℝ := ofScalarsSum sincSeriesCoeff
private theorem sinc_eq_sincOfSquare (r : ℝ) : Real.sinc r = sincOfSquare (r ^ 2) := by
  open Classical in rcases Decidable.em (r = 0) with rfl | hr
  · simp [sincOfSquare, ofScalarsSum_zero, sincSeriesCoeff]
  · have hsum := (Real.hasSum_sin r).div_const r
    have hterm : (fun q : ℕ => (-1 : ℝ) ^ q * r ^ (2 * q + 1) / ((2 * q + 1).factorial : ℝ) / r) =
        fun q => sincSeriesCoeff q • (r ^ 2) ^ q := funext fun q => by
      unfold sincSeriesCoeff; rw [smul_eq_mul, pow_succ, ← pow_mul]; field_simp
    rw [hterm] at hsum; rw [Real.sinc_of_ne_zero hr, ← hsum.tsum_eq]
    simp only [sincOfSquare, ofScalarsSum_eq_tsum]
theorem contDiff_sinc_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun v : E => Real.sinc ‖v‖) := by
  have hs := (sincSeries.hasFPowerSeriesOnBall (by rw [sincSeries_radius]; simp)).analyticOnNhd
  rw [sincSeries_radius] at hs; have h : AnalyticOnNhd ℝ sincOfSquare Set.univ := fun x _ => hs x (by simp)
  simp_rw [sinc_eq_sincOfSquare]; exact h.contDiff.comp (contDiff_norm_sq ℝ)

instance instIsAddHaarVolumeProdLie : (volume : Measure (ℝ × LieElement)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

end YangMills.Construction.Matrices.ComplexMatrix2.HaarExpChart

namespace YangMills.Construction.Matrices.ComplexMatrix2

theorem haar_invariance_properties : HaarInvarianceProperties := by
  letI := PeriodicLattice.HaarWilsonInvarianceProof.haarProb_isMulRightInvariant
  refine ⟨@fun T T' => ?_, PeriodicLattice.HaarWilsonInvarianceProof.haarProb_inv⟩
  change Measure.map ((fun U : specialUnitary => U * T') ∘ fun U => T * U) haarProb = haarProb
  rw [← Measure.map_map (measurable_mul_const T') (measurable_const_mul T), map_mul_left_eq_self, map_mul_right_eq_self]

end YangMills.Construction.Matrices.ComplexMatrix2
