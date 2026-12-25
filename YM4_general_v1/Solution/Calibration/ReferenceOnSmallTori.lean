import Solution.Moments.Model.FiniteReferenceCalibrationAtFlowProof  import Solution.Flow.Towers.TranslationsCarryTheWeightOfADraw  import Solution.Moments.Correlations.CopiesAtTheLevelOfTheirRadiusProof  import Solution.Moments.FreeEnergy.IndependentNoiseRegions  import Solution.Flow.WilsonsMeasureOnTheFieldsOfATorusProof  import Solution.Gibbs.Chessboard.InducedSlabIsometries  import Solution.Moments.Model.TheTotalDensitiesGiveASystemProof  import Solution.Expansion.Bounds.TheBirthsBetweenProof  import Solution.Assembly.ThermodynamicLimit
import Solution.Polymers.Fields.MovesOfTheColumnOverACellProof  import Solution.Moments.Observables.LevelsBelowATupleProof  import Solution.Calibration.ReferenceCoupling  set_option autoImplicit false
open MeasureTheory Set Filter  open scoped Topology  namespace YangMills.ReferenceCalibration.SmallBox  open Construction  variable {n : ℕ} [NeZero n]
local instance (s : Conventions.StandingParameters) : NeZero s.L := ⟨s.isAdmissible.pos.ne'⟩
/-- The partition lower bound controls every observable dominated by the action. -/ theorem gibbs_moment_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → ℝ} {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hi : Integrable (fun W => Real.exp (-β * A W)) μ) (hz : Real.exp (-T/2) ≤ ∫ W, Real.exp (-β * A W) ∂μ) (q : ℕ) (F : Ω → ℝ) (hdom : ∀ W, |F W| ≤ A W) : (∫ W, |F W| ^ q * Real.exp (-β * A W) ∂μ) / (∫ W, Real.exp (-β * A W) ∂μ) ≤ (T/β)^q + q.factorial * (2/β)^q := by
  let w (W : Ω) := Real.exp (-β * A W); let Z := ∫ W, w W ∂μ; let c := (q.factorial : ℝ) * (2/β)^q; have hc : 0 ≤ c := (by unfold c; positivity); have hpos : 0 < Z := (Real.exp_pos _).trans_le hz; rw [div_le_iff₀ hpos]; refine (integral_mono_of_nonneg (ae_of_all _ fun W => mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) ((hi.const_mul ((T/β)^q)).fun_add (integrable_const (c * Real.exp (-T/2)))) ?_).trans ?_
  · filter_upwards with v; have ha := (abs_nonneg _).trans (hdom v); refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hdom v) q) (Real.exp_pos _).le).trans ?_; by_cases small : β * A v ≤ T
    · have hs : A v ≤ T/β := (le_div_iff₀ hβ).mpr (by linarith); exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hs q) (Real.exp_pos _).le).trans (le_add_of_nonneg_right (by positivity))
    · refine le_trans ((ExponentialPowerBounds.pow_mul_exp_le q (half_pos hβ) ha _).trans ?_) (le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.exp_pos _).le))
      rw [show (q.factorial : ℝ) / (β/2)^q = c by
        unfold c
        rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc
  · rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]; exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hc)).trans_eq (add_mul _ _ _).symm
open Construction.TopAux.NonemptyTestClasses
theorem periodic_bump_bound {P : ℝ} (ht : 2 ≤ P) (y) : |TestFunctions.periodicSum P fixedReferenceBump y| ≤ 1 := by
  have hp : 0 < P := by linarith
  rw [← TestFunctions.periodize_torusProj, LevelTestFunctions.periodize_proj_eq_circleRep hp _ (fun y (hy : fixedReferenceBump y ≠ 0) (j : Fin 4) => show |y j| < P / 2 by
    have hd : TorusMetric.euclidNormVec (y - 0) ≤ (6/5)/16 := tsupport_scaledBump_subset (by norm_num) 0 (subset_tsupport fixedReferenceBump hy)
    rw [sub_zero] at hd; exact (abs_le_euclidNormVec y j).trans_lt (by linarith)), fixedReferenceBump, abs_of_nonneg (scaledBump_nonneg ..)]
  exact scaledBump_le_one ..
theorem counting_cold {ι : Type*} {l : Filter ι} (n β : ι → ℝ) (hn : ∀ j, 0 ≤ n j) (hβ : Tendsto β l atTop) {A : ℝ} (hA : ∀ᶠ j in l, n j ≤ A * β j ^ (1/92:ℝ)) :
    Tendsto (fun j => (n j)^4 * (1+Real.log (β j)) / β j) l (𝓝 0) := by
  have ho := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 22/23); have hlog := ((Real.isLittleO_const_log_atTop (c := 1)).trans ho).add ho; have hlim := (hlog.tendsto_div_nhds_zero.comp hβ).const_mul (A^4); apply squeeze_zero' _ _ (by simpa using hlim)
  · filter_upwards [hβ.eventually_ge_atTop 1] with j hj; have := Real.log_nonneg hj; positivity
  · filter_upwards [hβ.eventually_ge_atTop 1,hA] with j hj hsize; obtain ⟨hb, hpos⟩ := (show 0 < β j from zero_lt_one.trans_le hj), (add_nonneg zero_le_one (Real.log_nonneg hj) : 0 ≤ 1 + Real.log (β j))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn j) hsize 4) hpos) hb.le).trans_eq (by rw [mul_pow, ← Real.rpow_mul_natCast hb.le, show (22/23 : ℝ) = 1 - (1/92:ℝ) * ↑(4:ℕ) by norm_num, Real.rpow_sub hb, Real.rpow_one, div_div_eq_mul_div]; ring)
