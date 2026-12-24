import YangMills.Moments.Correlations.MeansOfFormsAtAWeight
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Quaternion
namespace YangMills.Construction.MomentLaw
open MeasureTheory WeightedResponses ResponseInTheExpansion in
/-- The Wilson product on the marked law is close to the Gaussian half-form. -/
def finiteBottomMomentComparisonStatement : Prop := ForAllHullPoints fun Λ C _ X S => Λ.k ≤ 8 → X ≤ S.scaleCoupling →
    ∀ d : ℕ, S.lastSeparated + d = S.data.windowLevel →
      ∀ G : Measure (LevelChain Λ.stepParams.side (S.lastSeparated + d) (S.data.period Λ.stepParams.side)),
      IsCanonicalGaussian (levelEnergy Λ.stepParams.coupling (S.lastSeparated + d)
        (S.data.period Λ.stepParams.side)) G →
      CompletedForms.AdjacentLevelFactorization Λ.stepParams.coupling Λ.table.ρA
        (n := S.data.period Λ.stepParams.side) G → ∀ B : Finset (Fin Λ.k),
      let P := S.stageLaw S.lastSeparated
      |S.scaleCoupling ^ B.card * (∫ w, bottomProduct S.kappaAtLast B S w ∂P) -
        ∫ X', ∏ i ∈ B, S.halfForm d (S.data.period Λ.stepParams.side) i X' ∂G| ≤
        C 0 * ((S.range : ℝ) ^ (4 * B.card) * S.scaleCoupling ^ (-(34 / 100 : ℝ))) ∧
      |∫ X', ∏ i ∈ B, S.halfForm d (S.data.period Λ.stepParams.side) i X' ∂G| ≤ C 1 * (S.range : ℝ) ^ (4 * B.card)

open MomentMethod TorusFields TorusLumps StepSettings RenormalizationStepParameters WeightedResponses ResponseInTheExpansion BlockAverages LumpContours
namespace MomentPoint
variable {Λ : MomentParameters} (S : MomentPoint Λ)
def goodStageSamples (u n : ℕ) [NeZero n] : Set (MarkedSample Λ.stepParams u n) :=
  {w | S.IsGoodConfig u n (S.state u n w).1 (S.state u n w).2.1}
private theorem measurableSet_goodStageStates (u n : ℕ) [NeZero n] :
    MeasurableSet {z : StageState S.tower u n | S.IsGoodConfig u n z.1 z.2.1} :=
  S.measurableSet_goodConfig_of_disjoint (Ω := StageState S.tower u n) u n Prod.fst (fun z => z.2.1) measurable_fst
    (measurable_snd (MeasurableFibres.measurableSet_sigma_fst (fun a => Disjoint a (supBall (S.originSite u n) (8 * S.rangeSq)))))
def cutoffFormMeanAtSample (u d n : ℕ) [NeZero n] (B : Finset (Fin Λ.k)) (w : MarkedSample Λ.stepParams u n) : ℝ :=
  S.formProductMean d n B (S.cutoffColourForm u n (S.state u n w).1)
theorem measurable_cutoffColourFormOnStage
    (hlog : MeasurableQuaternion (fun g : UnitQuaternion => ((minimalLog g : imaginaryQuaternions) : ℍ[ℝ])))
    (u n : ℕ) [NeZero n] : Measurable (S.cutoffColourForm u n) := by
  refine Measurable.of_eval fun e => Measurable.of_eval fun b => ?_
  have hm := measurable_toColourForm_axialCoords hlog Λ.stepParams (S.originSite u n)
  simp only [cutoffColourForm, cutoffLie, toColourForm, cutoffCoords, imaginaryComponent_smul]
  exact measurable_const.mul (measurable_pi_iff.mp (measurable_pi_iff.mp hm e) b)
end MomentPoint
-- Numbers
private theorem pow_le_rpow_four {x v : ℝ} (hx : 1 ≤ x) (hv0 : 0 ≤ v) (hv : v ≤ x ^ (-(1 / 4) : ℝ))
    {j : ℕ} (hj : j ≤ 16) : (1 + 120 * x ^ ((1 : ℝ) / 2) * v) ^ j ≤ 121 ^ 16 * x ^ 4 := by
  have hq : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hv (show 0 ≤ x ^ ((1 : ℝ) / 2) by positivity)
  rw [← Real.rpow_add (zero_lt_one.trans_le hx), show (1 : ℝ) / 2 + -(1 / 4) = 1 / 4 by norm_num] at hh
  have h1 : (1 : ℝ) ≤ 121 * x ^ ((1 : ℝ) / 4) := one_le_mul_of_one_le_of_one_le (by norm_num) hq
  have h2 : 1 + 120 * x ^ ((1 : ℝ) / 2) * v ≤ 121 * x ^ ((1 : ℝ) / 4) := by nlinarith only [hq, hh]
  refine (pow_le_pow_left₀ (by positivity) h2 j).trans ((pow_le_pow_right₀ h1 hj).trans_eq ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hx)]; norm_num
-- Numbers
private theorem scaled_factor_bounds {x s r v N f Q C E : ℝ} (hs : 1 ≤ s) (hx : x = s ^ 2) (hr : 1 ≤ r) (hv : 0 ≤ v)
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hε : r ^ 3 * s⁻¹ ≤ 1) (hE : s ^ 3 * E ≤ 1)
    (h1 : |f - 1 / 2 * Q| ≤ C * (r ^ 7 * v ^ 3 + r ^ 6 * s⁻¹ * v ^ 2 + r ^ 4 * E * N))
    (h2 : |x / 2 * Q| ≤ C * r ^ 4 * (1 + s * v) ^ 3) : |x * f| ≤ (3 * C + 1) * r ^ 4 * (1 + s * v) ^ 3 * N ∧
      |x / 2 * Q| ≤ (3 * C + 1) * r ^ 4 * (1 + s * v) ^ 3 * N ∧
      |x * f - x / 2 * Q| ≤ r ^ 3 * s⁻¹ * ((3 * C + 1) * r ^ 4 * (1 + s * v) ^ 3 * N) := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  set a := s * v with ha
  have ha0 : 0 ≤ a := by positivity
  have r47 : r ^ 4 ≤ r ^ 7 := pow_le_pow_right₀ hr (by norm_num)
  have hp : a ^ 3 + a ^ 2 + 1 ≤ (1 + a) ^ 3 := by nlinarith [sq_nonneg a]
  have hgap : |x * f - x / 2 * Q| ≤ r ^ 3 * s⁻¹ * (C * r ^ 4 * (1 + a) ^ 3 * N) := by
    rw [show x * f - x / 2 * Q = x * (f - 1 / 2 * Q) by ring, abs_mul, abs_of_nonneg hx0]
    refine (mul_le_mul_of_nonneg_left h1 hx0).trans ?_
    calc x * (C * (r ^ 7 * v ^ 3 + r ^ 6 * s⁻¹ * v ^ 2 + r ^ 4 * E * N)) =
        C * s⁻¹ * (r ^ 7 * a ^ 3 + r ^ 6 * a ^ 2 + (s ^ 3 * E) * (r ^ 4 * N)) := by rw [hx, ha]; field_simp
      _ ≤ C * s⁻¹ * (r ^ 7 * a ^ 3 * N + r ^ 7 * a ^ 2 * N + 1 * (r ^ 7 * N)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
            (le_mul_of_one_le_right (by positivity) hN) ?_) ?_) (by positivity)
          · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide : 6 ≤ 7)) (sq_nonneg a)).trans
              (le_mul_of_one_le_right (by positivity) hN)
          · exact mul_le_mul hE (mul_le_mul_of_nonneg_right r47 (by positivity)) (by positivity) zero_le_one
      _ = r ^ 3 * s⁻¹ * (C * r ^ 4 * (a ^ 3 + a ^ 2 + 1) * N) := by ring
      _ ≤ _ := by gcongr
  have hQ : |x / 2 * Q| ≤ C * r ^ 4 * (1 + a) ^ 3 * N := h2.trans (le_mul_of_one_le_right (by positivity) hN)
  have hT : C * r ^ 4 * (1 + a) ^ 3 * N ≤ (3 * C + 1) * r ^ 4 * (1 + a) ^ 3 * N := by
    have : C ≤ 3 * C + 1 := by linarith
    gcongr
  refine ⟨?_, hQ.trans hT, hgap.trans (mul_le_mul_of_nonneg_left hT (by positivity))⟩
  have h := hgap.trans (mul_le_of_le_one_left (by positivity) hε)
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans ((add_le_add le_rfl hQ).trans ?_)
  rw [← two_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have : 2 * C ≤ 3 * C + 1 := by linarith
  gcongr
-- Floors
private theorem exists_large_coupling_floor {c : ℝ} (hc : 0 < c) : ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
    (clusterRange x : ℝ) ^ 3 * (x ^ ((1 : ℝ) / 2))⁻¹ ≤ 1 ∧
      (x ^ ((1 : ℝ) / 2)) ^ 3 * Real.exp (-(c * (clusterRange x : ℝ) ^ 2)) ≤ 1 := by
  have hpow : ∀ᶠ x : ℝ in atTop, (clusterRange x : ℝ) ^ 3 ≤ x ^ ((1 : ℝ) / 2) := by
    filter_upwards [StepFloors.eventually_clusterRange_pow_mul_log_le 1 one_pos 3 (1 / 2) (by norm_num),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
    exact (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _) hl).trans (by simpa only [one_mul] using hx)
  have hdecay := StepFloors.eventually_exp_clusterRange_le 1 (3 / 2) c 1 zero_le_one hc one_pos
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hpow.and hdecay); refine ⟨max X 1, le_max_right _ _, fun x hx => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  obtain ⟨h₁, h₂⟩ := hX x ((le_max_left _ _).trans hx)
  constructor
  · exact mul_inv_le_one_of_le₀ h₁ (Real.rpow_nonneg hx0.le _)
  · rw [← Real.rpow_mul_natCast hx0.le,
      show ((1 : ℝ) / 2) * (3 : ℕ) = 3 / 2 by norm_num]
    rw [one_mul] at h₂
    have hr : (1 : ℝ) ≤ clusterRange x := Nat.one_le_cast.mpr (TorusLumps.clusterRange_pos_of_pos hx0)
    refine le_trans ?_ h₂
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0)) hc.le))) (by positivity)
-- Numbers Of The Bound
private theorem natCeil_four_log_le {x : ℝ} (hx : 1 ≤ x) :
    ((⌈4 * Real.log x⌉₊ : ℕ) : ℝ) ≤ 6000 * x ^ ((1 : ℝ) / 1000) := by
  have hx0 : 0 ≤ x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.log x by positivity)
  have h2 := Real.log_le_rpow_div hx0 (show (0 : ℝ) < 1 / 1000 by norm_num)
  linarith [(Real.one_le_rpow hx (by norm_num) : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 1000))]
private theorem integral_gap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g u v : Ω → ℝ} {a b U V : ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (hu : Integrable u P ∧ (∫ w, u w ∂P) ≤ U) (hv : Integrable v P ∧ (∫ w, v w ∂P) ≤ V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ᵐ w ∂P, |f w - g w| ≤ a * u w + b * v w) :
    |(∫ w, f w ∂P) - ∫ w, g w ∂P| ≤ a * U + b * V := by
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hf.sub hg).abs
    ((hu.1.const_mul a).add (hv.1.const_mul b)) h).trans ?_)
  rw [integral_add' (hu.1.const_mul a) (hv.1.const_mul b), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
section
open scoped Classical
variable {Λ : MomentParameters}

-- Window
private def formMeanObs (d : ℕ) (B : Finset (Fin Λ.k)) (S : MomentPoint Λ) :=
  let u := S.lastSeparated + d
  (S.goodStageSamples u (S.levelSide u)).indicator (S.cutoffFormMeanAtSample u d (S.levelSide u) B)
private def caseMeanObs (d : ℕ) (B : Finset (Fin Λ.k)) (S : MomentPoint Λ) :=
  let u := S.lastSeparated + d; let n := S.levelSide (u + 1)
  FreeEnergies.caseMeanAtSample S.tower u n (fun _ => S.goodCaseForms u d n B)
structure StageFormBounds (S : MomentPoint Λ) (CM CO : ℝ) : Prop where
  rt_nonneg : 0 ≤ Λ.stepParams.rt
  k_le : Λ.k ≤ 8
  one_le_coupling : 1 ≤ S.scaleCoupling
  window : S.lastSeparated + 2 * S.logIndex + 3 ≤ S.data.windowLevel
  log_measurable : MeasurableQuaternion (fun g : UnitQuaternion => ((minimalLog g : imaginaryQuaternions) : ℍ[ℝ]))
  stage_measurable : ∀ (u n : ℕ) [NeZero n], Measurable (stageState S.tower u n)
  isProbability : ∀ (u n : ℕ) [NeZero n], IsProbabilityMeasure (S.law u n)
  means : S.FormMeanBoundsAt CM
  one_step : S.FormProductMeanStepAt CO
  cutoff : ∀ u, S.lastSeparated ≤ u → u ≤ S.lastSeparated + 2 * S.logIndex + 3 → ∀ (n : ℕ) [NeZero n],
      n = S.levelSide u → ∀ (W : TorusField n) (Y : Finset (TorusSite n)),
      S.IsGoodConfig u n W Y → ∀ p : OrientedPlaquette n,
        curlNorm (S.cutoffColourForm u n W) p.1 ≤ 60 * S.localCurvature u n W
  condMean_eq : ∀ u, u + 2 ≤ S.data.windowLevel → FreeEnergies.BoundedCaseMeansAt S.tower S.β u (S.levelSide (u + 1))
private structure PointBounds (S : MomentPoint Λ) (CM CM1 CO C₀ cE : ℝ) : Prop
    extends StageFormBounds S CM CO where
  decay_le : (Λ.stepParams.side : ℝ) ^ (-(S.logIndex : ℝ) / 4) ≤ S.scaleCoupling⁻¹
  sampleBelow_map : ∀ (s d n : ℕ) [NeZero n], Measurable (sampleBelow Λ.stepParams s d n) ∧
    Measure.map (sampleBelow Λ.stepParams s d n) (markedSampleLaw S.tower S.β (s + d) n) =
      markedSampleLaw S.tower S.β s (fineSide Λ.stepParams.side d n)
  chain : S.FormMeanChainAt CM1
  zero : ∀ (n : ℕ) [NeZero n] (B : Finset (Fin Λ.k)) (A : ColourForm n),
    S.formProductMean 0 n B A = S.formProduct S.lastSeparated n B A
  near : S.SupportNearQuadraticAt C₀ cE
  singleton_bound : |CM| * 120 ^ 2 ≤ C₀
  live : ∀ u ≤ S.data.windowLevel, ∀ (n : ℕ) [NeZero n], IsBlockTorusSide Λ.stepParams n → ∀ᵐ w ∂(S.law u n),
    IsLiveState Λ.stepParams (S.tower.stage u).coupling (S.tower.stage u).labelWeight
      (S.state u n w).1 (S.state u n w).2.1 (S.state u n w).2.2
-- Bounds
theorem formBound_of_diracCurvature {n : ℕ} [NeZero n] {ω : TorusPlaquette n → ℝ} (hω : ∀ p, ω p ≤ 1) {q : ENNReal}
    (hq : q ≠ 0) {Φ c sx v : ℝ} {k : ℕ}
    (X : ColourForm n) (hv : 0 ≤ v) (hX : ∀ p : OrientedPlaquette n, curlNorm X p.1 ≤ 60 * v) (hs : 0 ≤ sx)
    (h : ENNReal.ofReal Φ ≤ ENNReal.ofReal c * (1 + ENNReal.ofReal sx *
      (weightedCurvatureNorm (Measure.dirac ()) ω q (fun _ : Unit => X) +
        weightedCurvatureNorm (Measure.dirac ()) ω q (fun _ : Unit => X))) ^ k) :
    Φ ≤ |c| * (1 + 120 * sx * v) ^ k := by
  have hc : weightedCurvatureNorm (Measure.dirac ()) ω q (fun _ : Unit => X) ≤ ENNReal.ofReal (60 * v) := by
    refine iSup_le fun p => (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (hω p.1))).trans ?_
    rw [eLpNorm_const _ hq (by simp)]
    simpa [Real.enorm_of_nonneg (CurvatureMoments.curlNorm_nonneg X p.1)] using ENNReal.ofReal_le_ofReal (hX p)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h.trans ?_)
  rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) (pow_le_pow_left' ?_ _)
  rw [show 1 + 120 * sx * v = 1 + sx * (60 * v + 60 * v) by ring,
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul hs,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hc hc))
namespace MomentPoint
variable (S : MomentPoint Λ) {CM CM1 CO C₀ cE : ℝ}
private theorem rpow_half_nonneg (h : StageFormBounds S CM CO) : 0 ≤ S.scaleCoupling ^ ((1 : ℝ) / 2) :=
  Real.rpow_nonneg (by linarith [h.one_le_coupling]) _
private theorem card_le_eight (h : StageFormBounds S CM CO) (B : Finset (Fin Λ.k)) : B.card ≤ 8 := by
  have := Finset.card_le_univ B; simp only [Fintype.card_fin] at this
  have := h.k_le; omega
theorem formProductMean_of_curl (h : S.FormMeanBoundsAt CM) (hrt : 0 ≤ Λ.stepParams.rt)
    (hx : 0 ≤ S.scaleCoupling) {d n : ℕ} [NeZero n]
    (hd : d ≤ S.logIndex + 1) (hn : n = S.levelSide (S.lastSeparated + d))
    (B : Finset (Fin Λ.k)) (X : ColourForm n) {v : ℝ} (hv : 0 ≤ v)
    (hX : ∀ p : OrientedPlaquette n, curlNorm X p.1 ≤ 60 * v) : |S.formProductMean d n B X| ≤
      |CM * (S.range : ℝ) ^ (4 * B.card)| * (1 + 120 * S.scaleCoupling ^ ((1 : ℝ) / 2) * v) ^ (2 * B.card) ∧
    |S.formProductMean d n B X - S.formProductMean d n B 0| ≤
      |CM * (S.range : ℝ) ^ (4 * B.card) * (Λ.stepParams.side : ℝ) ^ (-(d : ℝ) / 4)| *
        (1 + 120 * S.scaleCoupling ^ ((1 : ℝ) / 2) * v) ^ (2 * B.card) := by
  have hk : (8 * (Λ.k : ENNReal)) ≠ 0 := by simpa using (show (Λ.k : ENNReal) ≠ 0 by exact_mod_cast NeZero.ne Λ.k)
  obtain ⟨h1, h2, _⟩ := h d n hd hn B Unit (Measure.dirac ()) (fun _ => X) (fun _ => X)
    measurable_const measurable_const
  rw [lintegral_dirac] at h1 h2
  exact ⟨formBound_of_diracCurvature (S.distanceWeight_le_one hrt _ n) hk X hv hX (Real.rpow_nonneg hx _) h1,
    formBound_of_diracCurvature (S.distanceWeight_le_one hrt _ n) hk X hv hX (Real.rpow_nonneg hx _) h2⟩
def goodBound (CM : ℝ) (B : Finset (Fin Λ.k)) : ℝ :=
  |CM * (S.range : ℝ) ^ (4 * B.card)| * (121 ^ 16 * S.scaleCoupling ^ 4)
theorem goodBound_nonneg (h : StageFormBounds S CM CO) (B : Finset (Fin Λ.k)) : 0 ≤ S.goodBound CM B := by
  have := h.one_le_coupling
  unfold goodBound; positivity [(show 0 ≤ S.scaleCoupling by linarith)]
theorem abs_formProductMean_cutoff_le (h : StageFormBounds S CM CO) {d n : ℕ} [NeZero n]
    (hd : d ≤ S.logIndex + 1) (hn : n = S.levelSide (S.lastSeparated + d))
    (B : Finset (Fin Λ.k)) (W : TorusField n) (Y : Finset (TorusSite n))
    (hg : S.IsGoodConfig (S.lastSeparated + d) n W Y) :
    |S.formProductMean d n B (S.cutoffColourForm (S.lastSeparated + d) n W)| ≤ S.goodBound CM B := by
  have hv := S.localCurvature_nonneg (S.lastSeparated + d) n W
  have h1 := S.formProductMean_of_curl h.means h.rt_nonneg (zero_le_one.trans h.one_le_coupling) hd hn B _ hv
    (h.cutoff (S.lastSeparated + d) (by omega) (by omega) n hn W Y hg)
  refine h1.1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact pow_le_rpow_four h.one_le_coupling hv hg.curvature_le (by have := S.card_le_eight h B; omega)
theorem abs_cutoffFormMeanAtSample_le (h : StageFormBounds S CM CO) {d n : ℕ} [NeZero n]
    (hd : d ≤ S.logIndex + 1) (hn : n = S.levelSide (S.lastSeparated + d))
    (B : Finset (Fin Λ.k)) (w : MarkedSample Λ.stepParams (S.lastSeparated + d) n) :
    |(S.goodStageSamples (S.lastSeparated + d) n).indicator
        (S.cutoffFormMeanAtSample (S.lastSeparated + d) d n B) w| ≤ S.goodBound CM B := by
  by_cases hg : w ∈ S.goodStageSamples (S.lastSeparated + d) n
  · rw [Set.indicator_of_mem hg]; exact S.abs_formProductMean_cutoff_le h hd hn B _ _ hg
  · simpa only [Set.indicator_of_notMem hg, abs_zero] using S.goodBound_nonneg h B
private theorem measurable_formIndicator (h : StageFormBounds S CM CO) (u d n : ℕ) [NeZero n] (B : Finset (Fin Λ.k)) :
    Measurable ((S.goodStageSamples u n).indicator (S.cutoffFormMeanAtSample u d n B)) := by
  have hq := h.stage_measurable u n; refine Measurable.indicator ?_ (hq (S.measurableSet_goodStageStates u n))
  exact (FormPolynomials.formProductMean_contDiff S d n B).continuous.measurable.comp
    ((S.measurable_cutoffColourFormOnStage h.log_measurable u n).comp (measurable_fst.comp hq))
end MomentPoint
-- Relations
theorem scaledResponseProduct_bounds {ι : Type} [DecidableEq ι] (B : Finset ι) {Fi Ni Qi : ι → ℝ}
    {v x s r C E : ℝ} (hs : 1 ≤ s) (hx : x = s ^ 2)
    (hr : 1 ≤ r) (hε : r ^ 3 * s⁻¹ ≤ 1) (hC : 0 ≤ C) (hE : s ^ 3 * E ≤ 1) (hv : 0 ≤ v) (hN1 : ∀ i, 1 ≤ Ni i)
    (hpt : ∀ i, |Fi i - 1 / 2 * Qi i| ≤ C * (r ^ 7 * v ^ 3 + r ^ 6 * s⁻¹ * v ^ 2 + r ^ 4 * E * Ni i) ∧
      |x / 2 * Qi i| ≤ C * r ^ 4 * (1 + s * v) ^ 3) :
    |x ^ B.card * ∏ i ∈ B, Fi i - ∏ i ∈ B, x / 2 * Qi i| ≤
      r ^ 3 * s⁻¹ * (2 * (3 * C + 1) * r ^ 4) ^ B.card * ((1 + s * v) ^ (6 * B.card) + (∏ i ∈ B, Ni i) ^ 2) := by
  let K := (3 * C + 1) * r ^ 4
  let y := 1 + s * v; let ε := r ^ 3 * s⁻¹
  have hone := fun i => scaled_factor_bounds hs hx hr hv (hN1 i) hC hε hE (hpt i).1 (hpt i).2
  have hprod := FiniteProductEstimates.norm_prod_sub_le_relative B (fun i => x * Fi i) (fun i => x / 2 * Qi i)
    (fun i => K * y ^ 3 * Ni i) ε (fun i _ => (hone i).1) (fun i _ => (hone i).2.1) (fun i _ => (hone i).2.2)
  rw [Real.norm_eq_abs, Finset.prod_mul_distrib, Finset.prod_const] at hprod; refine hprod.trans ?_
  have hN := Finset.prod_nonneg (s := B) (f := Ni) (fun i _ => zero_le_one.trans (hN1 i))
  have hb : (B.card : ℝ) ≤ 2 ^ B.card := by exact_mod_cast (show B.card ≤ 2 ^ B.card from Nat.lt_two_pow_self.le)
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  calc
    _ ≤ 2 ^ B.card * ε * ((K * y ^ 3) ^ B.card * ∏ i ∈ B, Ni i) := by gcongr
    _ = ε * (2 * (3 * C + 1) * r ^ 4) ^ B.card * (y ^ (3 * B.card) * ∏ i ∈ B, Ni i) := by
      simp only [K, mul_pow, pow_mul]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      change y ^ (3 * B.card) * _ ≤ y ^ (6 * B.card) + _
      rw [show y ^ (6 * B.card) = (y ^ (3 * B.card)) ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
        (by positivity : 0 ≤ y ^ (3 * B.card)) one_le_two) hN).trans
        (two_mul_le_add_sq _ _)
namespace MomentPoint
variable (S : MomentPoint Λ) {CM CM1 CO C₀ cE : ℝ}
/-- One adjacent marginal and one conditional expectation suffice for each comparison. -/
private theorem caseMeanObs_step (h : PointBounds S CM CM1 CO C₀ cE) {d : ℕ}
    (hd : d < S.logIndex) (B : Finset (Fin Λ.k)) :
    let u := S.lastSeparated + d; let Q := S.stageLaw (u + 1)
    (∫ w, formMeanObs d B S w ∂(S.stageLaw u)) = (∫ w, caseMeanObs d B S w ∂Q) ∧ Integrable (caseMeanObs d B S) Q ∧
    ∀ᵐ w ∂Q, |caseMeanObs d B S w - formMeanObs (d + 1) B S w| ≤
      |CO * (S.range : ℝ) ^ (4 * B.card + 4) * S.scaleCoupling ^ (-(1 / 2) : ℝ)| *
        goodCurvaturePower (u + 1) (2 * B.card + 1) S w +
      S.goodBound CM B * notGoodIndicator (u + 1) S w := by
  intro u Q; let n := S.levelSide (u + 1)
  let F : TorusField n → CaseFunction (S.tower.stage u).toStepSetup n := fun _ => S.goodCaseForms u d n B
  let L := FreeEnergies.caseLift S.tower u n F
  let f (m : ℕ) [NeZero m] := (S.goodStageSamples u m).indicator (S.cutoffFormMeanAtSample u d m B)
  have hu : u + 2 ≤ S.data.windowLevel := by
    have hw := h.window
    dsimp [u]; omega
  have hs : S.levelSide u = n * Λ.stepParams.side := (S.data.sideAt_succ_mul_side Λ.stepParams.side u (by omega)).symm
  have hfst : MeasurePreserving (fun z : S.Draw (u + 1) => z.1) Q (S.law u (n * Λ.stepParams.side)) :=
    ⟨(h.sampleBelow_map u 1 n).1, (h.sampleBelow_map u 1 n).2⟩
  have he : L = fun z => f (n * Λ.stepParams.side) z.1 := funext fun z => by
    unfold L F f FreeEnergies.caseLift goodCaseForms goodStageSamples cutoffFormMeanAtSample
    simp only [Set.indicator_apply, Set.mem_setOf_eq, state]
    rw [_root_.YangMills.Construction.FreeEnergies.stageState_fst]
  have hf : Measurable (f (n * Λ.stepParams.side)) := S.measurable_formIndicator h.toStageFormBounds u d _ B
  have hlb (z) : |L z| ≤ S.goodBound CM B := by
    rw [he]; exact S.abs_cutoffFormMeanAtSample_le h.toStageFormBounds (by omega) hs.symm B _
  have hmF : Measurable (FreeEnergies.caseOnState S.tower u n F) := by
    have hm : Measurable fun q : StageState S.tower u (n * Λ.stepParams.side) =>
        S.formProductMean d _ B (S.cutoffColourForm u _ q.1) :=
      (FormPolynomials.formProductMean_contDiff S d _ B).continuous.measurable.comp
        ((S.measurable_cutoffColourFormOnStage h.log_measurable u (n * Λ.stepParams.side)).comp measurable_fst)
    exact (hm.indicator (S.measurableSet_goodStageStates u _)).comp measurable_fst
  have hbF (z) : |FreeEnergies.caseOnState S.tower u n F z| ≤ S.goodBound CM B := by
    unfold FreeEnergies.caseOnState F goodCaseForms; split
    · exact S.abs_formProductMean_cutoff_le h.toStageFormBounds (d := d) (by omega) hs.symm B _ _ ‹_›
    · rw [abs_zero]; exact S.goodBound_nonneg h.toStageFormBounds B
  have hc := (h.condMean_eq u hu F hmF ⟨_, hbF⟩).2
  have hm : stageSigma S.tower (u + 1) n ≤ markedSampleMeasurableSpace Λ.stepParams (u + 1) n :=
    (h.stage_measurable (u + 1) n).comap_le
  letI : IsProbabilityMeasure Q := h.isProbability (u + 1) n
  refine ⟨?_, integrable_condExp.congr hc, ?_⟩
  · have hchange (m : ℕ) [NeZero m] (e : S.levelSide u = m) :
        (∫ w, formMeanObs d B S w ∂(S.stageLaw u)) = ∫ w, f m w ∂(S.law u m) := by
      subst m; rfl
    refine (hchange _ hs).trans (Eq.trans ?_
      ((integral_condExp (μ := Q) (f := L) hm).symm.trans (integral_congr_ae hc)))
    have hmap := integral_map (μ := Q) hfst.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hfst.map_eq] at hmap; simpa only [he] using hmap
  have h1 := (h.condMean_eq u hu (fun _ _ _ _ _ _ => 1) measurable_const ⟨1, fun _ => (abs_one (α := ℝ)).le⟩).2
  haveI : IsProbabilityMeasure (markedSampleLaw S.tower S.β (u + 1) n) := h.isProbability _ _
  have hpos := stageState_weight_pos_of_condMean_one S.tower S.β u n hm h1
  have h0 : ∀ᵐ w ∂Q, |L w| ≤ ((S.goodBound CM B).toNNReal : ℝ) :=
    ae_of_all _ fun w => (hlb w).trans (Real.le_coe_toNNReal _)
  have hb := ae_bdd_abs_condExp_of_ae_bdd_abs (m := stageSigma S.tower (u + 1) n) h0
  filter_upwards [hb, hc, hpos] with z hz hcz hp
  have hcase : |caseMeanObs d B S z| ≤ S.goodBound CM B := by
    rw [Real.coe_toNNReal _ (S.goodBound_nonneg h.toStageFormBounds B)] at hz
    exact (congrArg abs hcz.symm).le.trans hz
  have hv := S.localCurvature_nonneg (u + 1) n (S.atStage (u + 1) z).1
  have ht := S.rpow_half_nonneg h.toStageFormBounds
  simp only [formMeanObs, Set.indicator_apply, goodStageSamples, Set.mem_setOf_eq,
    goodCurvaturePower, notGoodIndicator, atStage]
  refine ConditionalMomentBounds.abs_sub_ite_le
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg ht hv)) _) hcase fun hg => ?_
  exact h.one_step d n hd rfl z.2.2.1 (S.atStage (u + 1) z).2.1 (S.atStage (u + 1) z).2.2 hg
    ⟨hp, z.2.2.2, (stageState S.tower u (n * Λ.stepParams.side) z.1).2.1, rfl⟩ B

private theorem formMeanObs_top (h : PointBounds S CM CM1 CO C₀ cE) (B : Finset (Fin Λ.k)) :
    ∃ p₀ : ℝ, |p₀| ≤ |CM * (S.range : ℝ) ^ (4 * B.card)| ∧ (∀ (d : ℕ), S.lastSeparated + d = S.data.windowLevel →
        ∀ μ : Measure (LevelChain Λ.stepParams.side (S.lastSeparated + d) (S.data.period Λ.stepParams.side)),
        IsCanonicalGaussian (levelEnergy Λ.stepParams.coupling (S.lastSeparated + d)
          (S.data.period Λ.stepParams.side)) μ →
        CompletedForms.AdjacentLevelFactorization Λ.stepParams.coupling Λ.table.ρA (n := S.data.period Λ.stepParams.side) μ →
        |p₀ - ∫ X, ∏ i ∈ B, S.halfForm d (S.data.period Λ.stepParams.side) i X ∂μ| ≤
          CM1 * (S.range : ℝ) ^ (4 * B.card) * (Λ.stepParams.side : ℝ) ^ (-(S.logIndex : ℝ) / 4)) ∧
      ∀ w, |formMeanObs S.logIndex B S w - p₀| ≤
        |CM * (S.range : ℝ) ^ (4 * B.card) * (Λ.stepParams.side : ℝ) ^ (-(S.logIndex : ℝ) / 4)| * 120 ^ 16 *
            goodCurvaturePower (S.lastSeparated + S.logIndex) (2 * B.card) S w +
          |CM * (S.range : ℝ) ^ (4 * B.card)| * notGoodIndicator (S.lastSeparated + S.logIndex) S w := by
  have hwin := h.window
  have hu : S.lastSeparated + S.logIndex ≤ S.data.windowLevel := by omega
  have hp0 : |S.formProductMean S.logIndex (S.levelSide (S.lastSeparated + S.logIndex)) B 0| ≤
      |CM * (S.range : ℝ) ^ (4 * B.card)| := by
    have h1 := S.formProductMean_of_curl h.means h.rt_nonneg
      (zero_le_one.trans h.one_le_coupling) (d := S.logIndex) (by omega) rfl B 0
      (le_refl (0 : ℝ)) (fun p => by rw [curlNorm_zero]; simp)
    simpa using h1.1
  refine ⟨S.formProductMean S.logIndex (S.levelSide (S.lastSeparated + S.logIndex)) B 0, hp0, ?_, fun w => ?_⟩
  · exact fun d hd μ hμ hdown => h.chain S.logIndex d _ hd (by omega) rfl μ hμ hdown B
  · let u := S.lastSeparated + S.logIndex; let n := S.levelSide u
    have hv := S.localCurvature_nonneg u n (S.atStage u w).1
    have hs := S.rpow_half_nonneg h.toStageFormBounds
    simp only [formMeanObs, Set.indicator_apply, goodStageSamples, Set.mem_setOf_eq,
      goodCurvaturePower, notGoodIndicator, atStage]
    split_ifs with hg
    · rw [mul_zero, add_zero, mul_assoc _ ((120 : ℝ) ^ 16)]
      have hc := h.cutoff u (by dsimp [u]; omega) (by dsimp [u]; omega) n rfl _ _ hg
      refine (S.formProductMean_of_curl h.means h.rt_nonneg
      (zero_le_one.trans h.one_le_coupling) (d := S.logIndex)
        (by omega) rfl B _ hv hc).2.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      have he := pow_le_pow_right₀ (by norm_num : 1 ≤ (120 : ℝ))
        (show 2 * B.card ≤ 16 by have := S.card_le_eight h.toStageFormBounds B; omega)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right he (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hs hv)) _))
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    · simpa only [zero_sub, abs_neg, mul_zero, zero_add, mul_one] using hp0
private theorem lead_at_good (h : PointBounds S CM CM1 CO C₀ cE) (hC₀ : 0 ≤ C₀)
    (hf₁ : (S.range : ℝ) ^ 3 * (S.scaleCoupling ^ ((1 : ℝ) / 2))⁻¹ ≤ 1)
    (hf₂ : (S.scaleCoupling ^ ((1 : ℝ) / 2)) ^ 3 * Real.exp (-(cE * (S.range : ℝ) ^ 2)) ≤ 1) (B : Finset (Fin Λ.k)) :
    ∀ (n : ℕ) [NeZero n], n = S.levelSide S.lastSeparated → ∀ᵐ z ∂(S.law S.lastSeparated n),
      z ∈ S.goodStageSamples S.lastSeparated n →
      |S.scaleCoupling ^ B.card * ∏ i ∈ B, S.supportTotal S.lastSeparated n i (S.state S.lastSeparated n z) -
          S.formProductMean 0 n B (S.cutoffColourForm S.lastSeparated n (S.state S.lastSeparated n z).1)| ≤
        (S.range : ℝ) ^ 3 * (S.scaleCoupling ^ ((1 : ℝ) / 2))⁻¹ * (2 * (3 * C₀ + 1) * (S.range : ℝ) ^ 4) ^ B.card *
          ((1 + S.scaleCoupling ^ ((1 : ℝ) / 2) *
              S.localCurvature S.lastSeparated n (S.state S.lastSeparated n z).1) ^ (6 * B.card) +
            (∏ i ∈ B, S.meanScore S.lastSeparated n i (S.state S.lastSeparated n z)) ^ 2) := by
  intro n _ hn; subst hn
  have hwin := h.window; have htK : S.lastSeparated ≤ S.data.windowLevel := by omega
  have hrow := MomentLaw.MomentPoint.resp_admissible S htK
  have hs0 : ∀ w, 0 ≤ (S.resp S.lastSeparated).score w := hrow.price.nonneg
  have hxpos : 0 < S.scaleCoupling := zero_lt_one.trans_le h.one_le_coupling
  have hs : 1 ≤ S.scaleCoupling ^ ((1 : ℝ) / 2) := Real.one_le_rpow h.one_le_coupling (by norm_num)
  have hxs : S.scaleCoupling = (S.scaleCoupling ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hxpos.le]
  have hr : (1 : ℝ) ≤ S.range := by exact_mod_cast (show 1 ≤ S.range from TorusLumps.clusterRange_pos_of_pos hxpos)
  filter_upwards [h.live S.lastSeparated htK _ (S.blockSide_of_lt (by omega))] with z hz hg
  rw [h.zero]; let q := S.state S.lastSeparated (S.levelSide S.lastSeparated) z
  let Y := S.cutoffColourForm S.lastSeparated (S.levelSide S.lastSeparated) q.1
  refine scaledResponseProduct_bounds B (Fi := fun i => S.supportTotal S.lastSeparated
    (S.levelSide S.lastSeparated) i q) (Ni := fun i => S.meanScore S.lastSeparated (S.levelSide S.lastSeparated) i q)
    (Qi := fun i => colourEval (S.supportForm S.lastSeparated (S.levelSide S.lastSeparated) i) Y Y)
    (E := Real.exp (-(cE * (S.range : ℝ) ^ 2))) hs hxs hr hf₁ hC₀ hf₂ (S.localCurvature_nonneg _ _ _)
    (fun i => MomentPoint.one_le_meanScore S S.lastSeparated (S.levelSide S.lastSeparated) hs0 i _) (fun i => ?_)
  constructor
  · simpa only [Real.rpow_neg hxpos.le] using h.near i q hz hg
  -- At depth zero the singleton mean is exactly the scaled classical form.
  let v := S.localCurvature S.lastSeparated (S.levelSide S.lastSeparated) q.1
  let s := S.scaleCoupling ^ ((1 : ℝ) / 2); have hv : 0 ≤ v := S.localCurvature_nonneg _ _ _
  have hs_nonneg : 0 ≤ s := zero_le_one.trans hs
  have hsingle := (S.formProductMean_of_curl h.means h.rt_nonneg
      (zero_le_one.trans h.one_le_coupling) (d := 0)
    (n := S.levelSide S.lastSeparated) (Nat.zero_le _) rfl {i}
    (S.cutoffColourForm S.lastSeparated (S.levelSide S.lastSeparated) q.1) hv
    (h.cutoff S.lastSeparated le_rfl (by omega) _ rfl q.1 q.2.1 hg)).1
  simp only [h.zero, formProduct, Finset.prod_singleton, Finset.card_singleton, Nat.mul_one] at hsingle
  refine hsingle.trans ?_
  change |CM * (S.range : ℝ) ^ 4| * (1 + 120 * s * v) ^ 2 ≤ C₀ * (S.range : ℝ) ^ 4 * (1 + s * v) ^ 3
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.range : ℝ) ^ 4)]
  calc _ ≤ |CM| * (S.range : ℝ) ^ 4 * (120 * (1 + s * v)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = |CM| * 120 ^ 2 * (S.range : ℝ) ^ 4 * (1 + s * v) ^ 2 := by ring
    _ ≤ C₀ * (S.range : ℝ) ^ 4 * (1 + s * v) ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h.singleton_bound (by positivity))
        (pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg hs_nonneg hv)) (by decide : 2 ≤ 3))
        (by positivity) (by positivity)
private theorem lead_relation (h : PointBounds S CM CM1 CO C₀ cE) (hC₀ : 0 ≤ C₀)
    (hf₁ : (S.range : ℝ) ^ 3 * (S.scaleCoupling ^ ((1 : ℝ) / 2))⁻¹ ≤ 1)
    (hf₂ : (S.scaleCoupling ^ ((1 : ℝ) / 2)) ^ 3 * Real.exp (-(cE * (S.range : ℝ) ^ 2)) ≤ 1) (B : Finset (Fin Λ.k)) :
    ∀ᵐ w ∂(S.stageLaw S.lastSeparated),
      |S.scaleCoupling ^ B.card * responseProduct B S w - formMeanObs 0 B S w| ≤
        (S.range : ℝ) ^ 3 * (S.scaleCoupling ^ ((1 : ℝ) / 2))⁻¹ * (2 * (3 * C₀ + 1) * (S.range : ℝ) ^ 4) ^ B.card *
          (goodCurvaturePower S.lastSeparated (6 * B.card) S w + scoreSquare B S w) +
        S.scaleCoupling ^ B.card * badResponseProduct B S w := by
  have hxone := h.one_le_coupling
  have hxb : 0 ≤ S.scaleCoupling ^ B.card := by positivity
  have hA : 0 ≤ (S.range : ℝ) ^ 3 * (S.scaleCoupling ^ ((1 : ℝ) / 2))⁻¹ *
      (2 * (3 * C₀ + 1) * (S.range : ℝ) ^ 4) ^ B.card := by positivity
  filter_upwards [S.lead_at_good h hC₀ hf₁ hf₂ B _ rfl] with w hw
  simp only [formMeanObs, Set.indicator_apply, goodStageSamples, Set.mem_setOf_eq,
    goodCurvaturePower, badResponseProduct, atStage, Nat.add_zero]
  split_ifs with hg
  · simpa only [mul_zero, add_zero] using! hw hg
  · rw [sub_zero, abs_mul, abs_of_nonneg hxb, responseProduct, Finset.abs_prod, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg hA (sq_nonneg _))
/-- Compare the successive marked laws using the finite moment bounds, keeping the block size through order eight. -/
private theorem finite_response_window_rate (h : PointBounds S CM CM1 CO C₀ cE) (hk : Λ.k ≤ 8) (hC₀ : 0 ≤ C₀)
    (hf₁ : (S.range : ℝ) ^ 3 * (S.scaleCoupling ^ ((1 : ℝ) / 2))⁻¹ ≤ 1)
    (hf₂ : (S.scaleCoupling ^ ((1 : ℝ) / 2)) ^ 3 * Real.exp (-(cE * (S.range : ℝ) ^ 2)) ≤ 1)
    (C : ℝ) (hEnv : FiniteGoodEnvelopesAt S C) (B : Finset (Fin Λ.k))
    (F : S.Draw S.lastSeparated → ℝ) (hF : Integrable F (S.stageLaw S.lastSeparated))
    (happrox : ∀ᵐ w ∂(S.stageLaw S.lastSeparated), |F w - responseProduct B S w| ≤
      S.scaleCoupling ^ (-(12 : ℝ)) * scoreSquare B S w)
    {d : ℕ} (hd : S.lastSeparated + d = S.data.windowLevel)
    (G : Measure (LevelChain Λ.stepParams.side (S.lastSeparated + d) (S.data.period Λ.stepParams.side)))
    (hG : IsCanonicalGaussian (levelEnergy Λ.stepParams.coupling (S.lastSeparated + d)
      (S.data.period Λ.stepParams.side)) G)
    (hdown : CompletedForms.AdjacentLevelFactorization Λ.stepParams.coupling Λ.table.ρA
      (n := S.data.period Λ.stepParams.side) G) :
    let P := S.stageLaw S.lastSeparated; let x := S.scaleCoupling
    |x ^ B.card * (∫ w, F w ∂P) - ∫ X, ∏ i ∈ B, S.halfForm d (S.data.period Λ.stepParams.side) i X ∂G| ≤
      finiteWindowConstant C C₀ CO CM CM1 * ((S.range : ℝ) ^ (4 * B.card) * x ^ (-(34 / 100 : ℝ))) ∧
    |∫ X, ∏ i ∈ B, S.halfForm d (S.data.period Λ.stepParams.side) i X ∂G| ≤
      (|CM| + |CM1|) * (S.range : ℝ) ^ (4 * B.card) := by
  intro P x; let t := S.lastSeparated
  obtain ⟨hC, hstage, hblock⟩ := hEnv; obtain ⟨hScore, M, hM, hdom⟩ := hblock B
  have hx : 1 ≤ x := h.one_le_coupling
  have hB : B.card ≤ 8 := (Finset.card_le_univ B).trans (by simpa using hk)
  have hrx := TorusLumps.clusterRange_le_two_mul_rpow_hundredth hx
  have hNx := natCeil_four_log_le hx
  let p := C * x ^ ((1 : ℝ) / 9); let b := C * x ^ (-(8 : ℝ))
  let r : ℝ := S.range; let N := S.logIndex
  let D := (Λ.stepParams.side : ℝ) ^ (-(N : ℝ) / 4)
  have hlead := (hstage t le_rfl (Nat.le_add_right ..)).1 (6 * B.card) (by omega)
  have hstage' (a : ℕ) (ha : a ≤ N) := hstage (t + a) (by omega) (by omega)
  letI : ∀ u, IsProbabilityMeasure (S.stageLaw u) := fun u => h.isProbability _ _
  have hH (a : ℕ) (ha : a ≤ N) : Integrable (formMeanObs a B S) (S.stageLaw (t + a)) :=
    Integrable.of_bound (S.measurable_formIndicator h.toStageFormBounds (t + a) a _ B).aestronglyMeasurable _
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]
        exact S.abs_cutoffFormMeanAtSample_le h.toStageFormBounds (ha.trans (Nat.le_succ _)) rfl B w)
  have hE (a : ℕ) (ha : a < N) := S.caseMeanObs_step h ha B
  let e := ∫ X, ∏ i ∈ B, S.halfForm d (S.data.period Λ.stepParams.side) i X ∂G
  -- Compare the endpoints and telescope the actual marked means in between.
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  let J (a : ℕ) := ∫ w, formMeanObs a B S w ∂(S.stageLaw (t + a))
  -- The same top estimate controls the Gaussian moment itself.
  obtain ⟨z, hz₀, hz, htop⟩ := S.formMeanObs_top h B
  have hzG : |z - e| ≤ |CM1| * r ^ (4 * B.card) * D := (hz d hd G hG hdown).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CM1) (by positivity)) (by positivity))
  constructor
  case right =>
    have htri : |e| ≤ |z| + |z - e| := by simpa only [zero_sub, abs_neg] using abs_sub_le 0 z e
    rw [abs_mul, abs_pow, Nat.abs_cast] at hz₀
    have hD : D ≤ 1 := h.decay_le.trans (inv_le_one_of_one_le₀ hx)
    rw [add_mul]; exact htri.trans (add_le_add hz₀ (hzG.trans (mul_le_of_le_one_right (by positivity) hD)))
  have hr : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (TorusLumps.clusterRange_pos_of_pos (zero_lt_one.trans_le hx))
  refine le_trans ?_ (finiteWindow_numeric (r := r) (D := D) (C := C) (C₀ := C₀)
    (CO := CO) (CM := CM) (CM1 := CM1) hB hx hr hrx hNx (Real.rpow_nonneg (Nat.cast_nonneg _) _) h.decay_le hC hC₀)
  refine (abs_sub_le _ (J N) _).trans (add_le_add ((abs_sub_le _ (J 0) _).trans (add_le_add ?_ ?_)) ?_)
  · rw [← integral_const_mul]
    refine integral_gap (hF.const_mul (x ^ B.card)) (hH 0 (Nat.zero_le _))
      (u := goodCurvaturePower t (6 * B.card) S + scoreSquare B S)
      ⟨hlead.1.add hScore.1, ?_⟩ hM (by unfold r; positivity) (pow_nonneg hx₀ _) ?_
    · rw [integral_add' hlead.1 hScore.1]; exact add_le_add hlead.2 hScore.2
    · filter_upwards [happrox, hdom, S.lead_relation h hC₀ hf₁ hf₂ B] with w hw hm hl
      refine (abs_sub_le _ (x ^ B.card * responseProduct B S w) _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hx₀ _)]
      refine (add_le_add (mul_le_mul_of_nonneg_left hw (pow_nonneg hx₀ _)) hl).trans ?_
      rw [add_left_comm, ← mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (pow_nonneg hx₀ _))
  · let c := |CO * r ^ (4 * B.card + 4) * x ^ (-(1 / 2) : ℝ)|
    suffices hs : |J 0 - J N| ≤ ∑ _ ∈ Finset.range N, (c * p + S.goodBound CM B * b) by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, goodBound, c, p, b] using! hs
    refine ConditionalMomentBounds.abs_sub_le_step_sum J (fun _ => c * p + S.goodBound CM B * b) N fun i hi => ?_
    dsimp [J]; rw [(hE i hi).1]
    obtain ⟨hs, hbad⟩ := hstage' (i + 1) hi
    exact integral_gap (hE i hi).2.1 (hH (i + 1) hi) (hs (2 * B.card + 1) (by omega))
      hbad (abs_nonneg _) (S.goodBound_nonneg h.toStageFormBounds B) (hE i hi).2.2
  · obtain ⟨hs, hbad⟩ := hstage' N le_rfl
    refine (abs_sub_le _ z e).trans (add_le_add ?_ hzG)
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_gap (hH N le_rfl) (integrable_const z) (hs (2 * B.card) (by omega)) hbad
        (a := |CM * r ^ (4 * B.card) * D| * 120 ^ 16) (b := |CM * r ^ (4 * B.card)|)
        (by positivity) (abs_nonneg _) (Filter.Eventually.of_forall htop)

end MomentPoint
end
/-- The two comparisons use the same law and the same score-square envelope. -/
theorem finiteBottomMomentComparison_holds (hEnv : finiteGoodEnvelopesStatement)
    (hApprox : productApproxAtLastSeparatedStatement)
    (hNear : supportTotalNearQuadraticStatement) (hMF : formMeansAtWeightStatement)
    (hWR : formMeansStatement) (hOS : formProductMeanStepStatement) (hWS : scaleWindowStatement)
    (hCG : goodConfigCutoffStatement) (hLive : liveStatesStatement)
    (hBC : ResponseInTheExpansion.chainMeasurabilityStatement) (hLD : ResponseInTheExpansion.sampleBelowLawStatement)
    (hMC : ResponseInTheExpansion.conditionalMeanIsCaseMeanStatement) : finiteBottomMomentComparisonStatement := by
  classical
  unfold finiteBottomMomentComparisonStatement ForAllHullPoints
  refine forAllHullParameters_iff.mpr ?_
  filter_upwards [eventually_hullMomentConditions, ForAllHullPoints.eventually hEnv,
    ForAllPoints.onHull hApprox, ForAllPoints.onHull hNear,
    ForAllPoints.onHull hMF, ForAllPoints.onHull hWR, ForAllPoints.onHull hOS,
    ForAllPoints.onHull hWS, ForAllPoints.onHull hCG, ForAllPoints.onHull hLive,
    (forAllParameters_iff.mp (ForAllParameters.of_admissible hMC)).filter_mono hullMomentFilter_le]
    with Λ hD ⟨CE, c, XE, hc, hXE, HE⟩ ⟨_, _, XP, _, _, HNear⟩
      ⟨C₁, cE, X₁, hcE, _, hN₁⟩ ⟨CM, _, XM, _, _, hM⟩ ⟨_, _, _, _, _, hW⟩
      ⟨CO, _, XO, _, _, hO⟩ ⟨_, _, XN, _, _, hN⟩ ⟨_, _, XC, _, _, hC⟩ ⟨_, _, _, _, _, hLv⟩ hMC'
  have hfit := hD.table.fits Λ.floor hD.floor
  have hlam := hD.table.L_gt; have hk := hD.max_order
  obtain ⟨X₆, hX₆1, hX₆⟩ := exists_large_coupling_floor hcE
  let X := max XE (max XP (max X₁ (max XM (max XO (max XN (max XC X₆))))))
  let C₀ := max (C₁ 0) (|CM 0| * 120 ^ 2); have hC₀ : 0 ≤ C₀ := le_max_of_le_right (by positivity)
  let A := finiteWindowConstant (CE 0) C₀ (CO 0) (CM 0) (CM 1)
  refine ⟨fun i => if i = 0 then A else |CM 0| + |CM 1|,
    c, X, hc, hXE.trans (le_max_left ..), ?_⟩
  intro S htwo hx; simp only [X, max_le_iff] at hx
  obtain ⟨hxE, hxP, hx₁, hxM, hxO, hxN, hxC, hx₆⟩ := hx
  have hx1 := hX₆1.trans hx₆; have env := HE S htwo hxE
  obtain ⟨hLq, -, -, hK, -⟩ := hN S hxN
  have hPF : PointBounds S (CM 0) (CM 1) (CO 0) C₀ cE := by
    exact
      { rt_nonneg := hfit.rt_pos.le, k_le := hk, one_le_coupling := hx1, window := hK, decay_le := hLq,
        log_measurable := hBC.2.1
        stage_measurable := ResponseInTheExpansion.stageStates_measurable Λ.stepParams hfit S.tower
        isProbability := fun u n _ => (hBC.2.2 Λ.stepParams hfit hlam S.tower S.isCutoff S.marksMeasurable S.β u n).1
        sampleBelow_map := fun s d n _ => (hLD Λ.stepParams hfit hlam S.tower S.isCutoff S.marksMeasurable S.β) s d n
        means := (hM S hxM).1
        chain := (hM S hxM).2
        zero := (hW S).2.1
        one_step := hO S hxO
        cutoff := fun u h1 h2 n _ hn W Y hg => (hC S hxC u h1 h2 n hn W Y hg).2.1
        near := fun i q hl hg => by
          have hN1 := MomentPoint.one_le_meanScore S S.lastSeparated (S.levelSide S.lastSeparated)
            (MomentLaw.MomentPoint.resp_admissible S S.lastSeparated_le).price.nonneg i q
          have hv := S.localCurvature_nonneg S.lastSeparated (S.levelSide S.lastSeparated) q.1
          have hC : C₁ 0 ≤ C₀ := le_max_left _ _
          exact (hN₁ S hx₁ i q hl hg).trans (mul_le_mul_of_nonneg_right hC (by positivity))
        singleton_bound := le_max_right _ _
        live := hLv S
        condMean_eq := fun u hu =>
          have hb := S.blockSide_of_lt (u := u + 1) hu
          hMC' S.tower S.β u (S.levelSide (u + 1)) (S.towerAtCutoffOfPoint (by omega)) S.isCutoff
            S.marksMeasurable (S.wellPosed u (by omega)) hb.mul_side hb.1 }
  intro d hd G hG hdown B; let x := S.scaleCoupling
  let t := S.lastSeparated; let m := S.levelSide t
  let F := conditionalCenteredProduct S.tower S.β S.coeff t m (fun i => S.weight i _) B S.kappaAtLast
  obtain ⟨_, hblock, herr⟩ := HNear S B; obtain ⟨hf₁, hf₂⟩ := hX₆ x hx₆
  dsimp only; rw [hblock.1]
  refine S.finite_response_window_rate hPF htwo hC₀ hf₁ hf₂ (CE 0) env B F integrable_condExp ?_ hd G hG hdown
  filter_upwards [hblock.2] with w hw
  have hs := (S.resp_admissible S.lastSeparated_le).price.nonneg
  have hg : 1 ≤ ∏ i ∈ B, S.meanScore t m i (S.atStage t w) :=
    Finset.one_le_prod₀ fun i _ => S.one_le_meanScore t m hs i _
  exact hw.trans (mul_le_mul (herr hxP)
    (le_self_pow₀ hg (by decide : (2 : ℕ) ≠ 0)) (zero_le_one.trans hg) (Real.rpow_nonneg (zero_le_one.trans hx1) _))
end YangMills.Construction.MomentLaw
end
