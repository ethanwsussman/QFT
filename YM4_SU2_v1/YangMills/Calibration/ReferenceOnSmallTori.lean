import YangMills.Moments.Model.FiniteReferenceCalibrationAtFlowProof
import YangMills.Assembly.ChainSampling
import YangMills.Calibration.ReferenceCoupling
open MeasureTheory Set Filter
open scoped Topology
namespace YangMills.ReferenceCalibration.SmallBox
open Construction TorusFields TorusLumps WeightedResponses ClusterExpansionOfAStep
open TheStatementsProvedTogether
variable {n : ℕ} [NeZero n]

/-- Use the torus realization throughout, so the partition bound applies to the
same law as the two curvature observables. -/
private noncomputable def covariance (h : Fin 2 → PlaquetteWeight n) (β : ℝ) :=
  let E (i : Fin 2) := curvatureObservable (h i)
  (∫ W, E 0 W * E 1 W ∂wilsonLaw β n) - (∫ W, E 0 W ∂wilsonLaw β n) * ∫ W, E 1 W ∂wilsonLaw β n

local instance (s : Conventions.StandingParameters) : NeZero s.L := ⟨s.isAdmissible.pos.ne'⟩

private theorem reference_eq (s : Conventions.StandingParameters) (K : ℕ+) (β : ℝ) : referenceResponse s.L s.m K β =
      covariance (fun i => testWeight s.L K s.m (fixedReferenceTests s.L s.m i)) β := by
  change (PeriodicLattice.torusUrsellFunction s.L s.m K β (fixedReferenceTests s.L s.m)).re = _
  rw [torus_ursell_eq_weighted_curvature _ _ _ _ _ (by have := s.isAdmissible.2; omega) s.m.pos]
  let := QuaternionWilson.wilsonLaw_isProbabilityMeasure (n := fineSide s.L K (2 * s.L ^ (s.m : ℕ))) β
  rw [connectedCurvature, Cumulants.mixedCumulant_fin_two_eq_covariance
    (fun _ => YangMills.SharedProofs.isBoundedRealRV_curvatureObservable _), Complex.ofReal_re]
  rfl

private theorem expectation_formula (β : ℝ) (F : TorusField n → ℝ) : (∫ W, F W ∂wilsonLaw β n) =
    (∫ W, F W * Real.exp (-β * wilsonAction Finset.univ W) ∂fieldHaar n) /
      ∫ W, Real.exp (-β * wilsonAction Finset.univ W) ∂fieldHaar n := by
  have hw : Continuous (fun W : TorusField n => Real.exp (-β * wilsonAction Finset.univ W)) :=
    (continuous_const.mul (continuous_wilsonAction _)).rexp
  have hz : 0 ≤ ∫ W, Real.exp (-β * wilsonAction Finset.univ W) ∂fieldHaar n :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  rw [wilsonLaw, integral_withDensity_eq_integral_toReal_smul (hw.measurable.div_const _).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (.of_forall fun W => ?_); show _ • _ = _
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hz), smul_eq_mul]; ring

private theorem expectation_continuous {F : TorusField n → ℝ} (hF : Continuous F) :
    Continuous (fun β : ℝ => ∫ W, F W ∂wilsonLaw β n) := by
  simp_rw [expectation_formula]
  have ha : Continuous (wilsonAction (n := n) Finset.univ) := continuous_wilsonAction _
  have hw : Continuous (fun z : ℝ × TorusField n => Real.exp (-z.1 * wilsonAction Finset.univ z.2)) :=
    (continuous_fst.neg.mul (ha.comp continuous_snd)).rexp
  have param {u : ℝ → TorusField n → ℝ} (hu : Continuous u.uncurry) :
      Continuous (fun b => ∫ W, u b W ∂fieldHaar n) := by
    simpa using continuous_parametric_integral_of_continuous (μ := fieldHaar n) hu isCompact_univ
  refine Continuous.div (param ((hF.comp continuous_snd).mul hw)) (param hw) fun β => ?_
  · have hz := QuaternionWilson.integral_wilsonWeight_pos (n := n) β
    simp only [wilsonWeight, dite_eq_right (NeZero.ne n)] at hz; exact hz.ne'

theorem reference_continuous (s : Conventions.StandingParameters) (K : ℕ+) :
    Continuous (referenceResponse s.L s.m K) := by
  rw [funext (reference_eq s K)]
  have h (i : Fin 2) := StateLaws.continuous_curvatureObservable (testWeight s.L K s.m (fixedReferenceTests s.L s.m i))
  exact (expectation_continuous ((h 0).mul (h 1))).sub
    ((expectation_continuous (h 0)).mul (expectation_continuous (h 1)))

private theorem energy_dom (h : PlaquetteWeight n) (hf : ∀ p, |h p| ≤ 1)
    (W : TorusField n) : |curvatureObservable h W| ≤ wilsonAction Finset.univ W := by
  rw [curvatureObservable, wilsonAction]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hp : 0 ≤ plaquetteEnergyOf W p := plaquetteEnergy_nonneg _ _ _ _
  rw [abs_mul, abs_of_nonneg hp]; exact mul_le_of_le_one_left hp (hf _)

private theorem moment_le (β T : ℝ) (hβ : 0 < β) (hT : 0 ≤ T) (hz : Real.exp (-T/2) ≤ wilsonPartition β n)
    (q : ℕ) (F : TorusField n → ℝ) (hdom : ∀ W, |F W| ≤ wilsonAction Finset.univ W) :
    (∫ W, |F W| ^ q ∂wilsonLaw β n) ≤ (T/β)^q + q.factorial * (2/β)^q := by
  let w (W : TorusField n) := Real.exp (-β * wilsonAction Finset.univ W)
  let Z := ∫ W, w W ∂fieldHaar n
  let c := (q.factorial : ℝ) * (2/β)^q
  have hc : 0 ≤ c := by unfold c; positivity
  have hw : Continuous w := (continuous_const.mul (continuous_wilsonAction _)).rexp
  have hi := hw.integrable_of_hasCompactSupport (μ := fieldHaar n) (HasCompactSupport.of_compactSpace _)
  simp only [wilsonPartition, wilsonWeight, dite_eq_right (NeZero.ne n)] at hz
  have hpos : 0 < Z := (Real.exp_pos _).trans_le hz; rw [expectation_formula, div_le_iff₀ hpos]
  refine (integral_mono_of_nonneg ?_ ((hi.const_mul ((T/β)^q)).fun_add
    (integrable_const (c * Real.exp (-T/2)))) ?_).trans ?_
  · exact ae_of_all _ fun W => mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  · filter_upwards with v
    have ha := (abs_nonneg _).trans (hdom v)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hdom v) q) (Real.exp_pos _).le).trans ?_
    by_cases small : β * wilsonAction Finset.univ v ≤ T
    · have hs : wilsonAction Finset.univ v ≤ T/β := (le_div_iff₀ hβ).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hs q)
        (Real.exp_pos _).le).trans (le_add_of_nonneg_right (by positivity))
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.exp_pos _).le))
      refine (ExponentialPowerBounds.pow_mul_exp_le q (half_pos hβ) ha _).trans ?_
      rw [show (q.factorial : ℝ) / (β/2)^q = c by
        unfold c
        rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc
  · rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hc)).trans_eq (add_mul _ _ _).symm

open ResponseInTheExpansion ProbabilityTheory in
private theorem covariance_le (f : Fin 2 → PlaquetteWeight n) {β T : ℝ} (hf : ∀ i x, |f i x| ≤ 1)
    (hβ : 0 < β) (hT : 0 ≤ T) (hz : Real.exp (-T/2) ≤ wilsonPartition β n) :
    |covariance f β| ≤ (T/β)^2 + 2 * (2/β)^2 := by
  let μ := wilsonLaw β n
  let : IsProbabilityMeasure μ := QuaternionWilson.wilsonLaw_isProbabilityMeasure β
  have h₂ (i) : MemLp (curvatureObservable (f i)) 2 μ := memLp_curvature _
  have hraw := abs_cov_le_mean_sq h₂; rw [covariance_eq_sub (h₂ 0) (h₂ 1)] at hraw
  refine hraw.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_); rw [mul_two]
  have h (i) := moment_le β T hβ hT hz 2 (curvatureObservable (f i)) (energy_dom _ (hf i))
  simpa [sq_abs, Nat.factorial] using add_le_add (h 0) (h 1)

open Construction.PeriodicLattice Construction.TopAux.NonemptyTestClasses

/-- A translated reference bump meets at most one lift of each point. -/
private theorem reference_tests_bounded (s : Conventions.StandingParameters) (i : Fin 2)
    (x : FourTorus s.L s.m) : |fixedReferenceTests s.L s.m i x| ≤ 1 := by
  have ht : 1 ≤ (s.L : ℝ) ^ (s.m : ℕ) := one_le_pow₀ (by exact_mod_cast s.isAdmissible.pos)
  let P := torusSide s.L s.m
  have hp : 0 < P := by unfold P torusSide; linarith
  have h (y) (hy : fixedReferenceBump y ≠ 0) (j : Fin 4) : |y j| < P / 2 := by
    have hd : TorusMetric.euclidNormVec (y - 0) ≤ (6/5)/16 :=
      tsupport_scaledBump_subset (by norm_num) 0 (subset_tsupport fixedReferenceBump hy)
    rw [sub_zero] at hd
    exact (abs_le_euclidNormVec y j).trans_lt (by unfold P torusSide; linarith)
  have hb (y) : |TestFunctions.periodicSum P fixedReferenceBump y| ≤ 1 := by
    rw [← TestFunctions.periodize_torusProj, LevelTestFunctions.periodize_proj_eq_circleRep hp _ h,
      fixedReferenceBump, abs_of_nonneg (scaledBump_nonneg ..)]
    exact scaledBump_le_one ..
  fin_cases i
  · exact hb _
  · simpa [fixedReferenceTests, TestFunctions.periodize, TestFunctions.periodicSum, P, add_sub_right_comm]
      using hb (TestFunctions.liftPoint x - Pi.single 0 3)

/-- On a fixed physical torus, the unweighted reference covariance vanishes whenever
the number of lattice sites times the Wilson free-energy bound is sublinear in β. -/
theorem referenceResponse_cold_of_sites {ι : Type*} {l : Filter ι}
    (s : Conventions.StandingParameters) (K : ι → ℕ+) (β : ι → ℝ) (hβ : Tendsto β l atTop)
    (hn : Tendsto (fun j => (2 * (s.L:ℝ)^(s.m + K j : ℕ))^4 * (1+Real.log (β j)) / β j) l (𝓝 0)) :
    Tendsto (fun j => referenceResponse s.L s.m (K j) (β j)) l (𝓝 0) := by
  obtain ⟨C,hZ⟩ := wilsonPartition_bounds
  let n (j : ι) := (fineSide s.L (K j) (2 * s.L ^ (s.m : ℕ)) : ℝ)
  let T (j : ι) := (2*(|C|+6)) * ((n j)^4 * (1+Real.log (β j)))
  have hn' : Tendsto (fun j => (n j)^4 * (1+Real.log (β j)) / β j) l (𝓝 0) := by
    simpa [n, fineSide_eq, pow_add, mul_assoc] using hn
  have he := hβ.eventually_ge_atTop 1
  have hT : Tendsto (fun j => T j / β j) l (𝓝 0) := by
    simpa only [T, ← mul_div_assoc, mul_zero] using hn'.const_mul (2*(|C|+6))
  have hinv := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hβ
  have htop := (hT.pow 2).add ((hinv.pow 2).const_mul 2)
  refine squeeze_zero_norm' ?_ (show Tendsto (fun j => (T j/β j)^2 + 2 * (2/β j)^2) l (𝓝 0) by simpa using htop)
  filter_upwards [he] with j hj
  have hb := zero_lt_one.trans_le hj; have hlog := Real.log_nonneg hj
  obtain ⟨hp, -, hlow⟩ := hZ _ hj (fineSide s.L (K j) (2 * s.L ^ (s.m : ℕ)))
  rw [Real.norm_eq_abs, reference_eq]
  refine covariance_le _ (fun i p => reference_tests_bounded s i _) hb (T := T j) (by unfold T; positivity) ?_
  apply (Real.le_log_iff_exp_le hp).1
  have hc : C+6*Real.log (β j) ≤ (|C|+6)*(1+Real.log (β j)) := by
    nlinarith [le_abs_self C, mul_nonneg (abs_nonneg C) hlog]
  refine le_trans ?_ hlow; dsimp [T, n]
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg (α := ℝ)
    (fineSide s.L (K j) (2 * s.L ^ (s.m : ℕ)))) 4)]

private theorem counting_cold {ι : Type*} {l : Filter ι} (n β : ι → ℝ)
    (hn : ∀ j, 0 ≤ n j) (hβ : Tendsto β l atTop) {A : ℝ} (hA : ∀ᶠ j in l, n j ≤ A * β j ^ (1/92:ℝ)) :
    Tendsto (fun j => (n j)^4 * (1+Real.log (β j)) / β j) l (𝓝 0) := by
  have ho := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 22/23)
  have hlog := ((Real.isLittleO_const_log_atTop (c := 1)).trans ho).add ho
  have hlim := (hlog.tendsto_div_nhds_zero.comp hβ).const_mul (A^4)
  apply squeeze_zero' _ _ (by simpa using hlim)
  · filter_upwards [hβ.eventually_ge_atTop 1] with j hj
    have := Real.log_nonneg hj; positivity
  · filter_upwards [hβ.eventually_ge_atTop 1,hA] with j hj hsize
    have hb : 0 < β j := zero_lt_one.trans_le hj
    have hpos : 0 ≤ 1 + Real.log (β j) := add_nonneg zero_le_one (Real.log_nonneg hj)
    calc
      _ ≤ (A * β j ^ (1/92:ℝ))^4 * (1 + Real.log (β j)) / β j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn j) hsize 4) hpos) hb.le
      _ = A^4 * ((1 + Real.log (β j)) / β j ^ (22/23:ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hb.le]
        rw [show (22/23 : ℝ) = 1 - (1/92:ℝ) * ↑(4:ℕ) by norm_num, Real.rpow_sub hb, Real.rpow_one, div_div_eq_mul_div]
        ring

theorem referenceResponse_cold_of_small_side {ι : Type*} {l : Filter ι}
    (s : Conventions.StandingParameters) (K : ι → ℕ+) (β : ι → ℝ) (hβ : Tendsto β l atTop) {A : ℝ}
    (hs : ∀ᶠ j in l, 2 * (s.L:ℝ)^(s.m + K j : ℕ) ≤ A * β j ^ (1/92:ℝ)) :
    Tendsto (fun j => referenceResponse s.L s.m (K j) (β j)) l (𝓝 0) :=
  referenceResponse_cold_of_sites s K β hβ (counting_cold _ β (fun _ => by positivity) hβ hs)

end YangMills.ReferenceCalibration.SmallBox
