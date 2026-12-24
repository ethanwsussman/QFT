import YangMills.Expansion.Observables.MeanOverAStepOfTheStatesProof
import YangMills.Response.Observables.MarkedStepDisintegration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology

namespace YangMills.Construction.FreeEnergies
open TorusLumps WeightedResponses StepSettings TorusFields StepCosts ColdStepAtMirrorFrames BlockAverages
theorem abs_clip_le (k a : ℝ) (hk : 0 ≤ k) : |max (-k) (min k a)| ≤ k :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
theorem clip_eq_self {k a : ℝ} (h : |a| ≤ k) : max (-k) (min k a) = a := by
  have hab := abs_le.1 h; rw [min_eq_right hab.2, max_eq_right hab.1]
private theorem abs_clamp_le (r x : ℝ) (hr : 0 ≤ r) : |max (-r) (min r x)| ≤ |x| := by
  rcases le_total r |x| with h | h
  · exact (abs_clip_le r x hr).trans h
  · rw [clip_eq_self h]
theorem _root_.YangMills.SharedProofs.stage_isCutoff {ℓ : TorusLumps.StepParameters}
    (T : WeightedResponses.StageTower ℓ) (h : IsCutoff (ℓ.threshold / 64) T.base.barrierFn) (t : ℕ) :
    IsCutoff (T.stage t).toStepSetup.ballRadius (T.stage t).toStepSetup.barrierFn := by
  show IsCutoff (ℓ.threshold / 64) (T.stage t).barrierFn; rwa [T.stage_barrierFn_eq_base]

private theorem truncated_caseMean_limit (hU : boundedCaseFunctionIntegrableStatement)
    (R : StepSetup) (hform : R.IsWellPosed) {n : ℕ} [NeZero n] (hn : R.params.n₀ ≤ n)
    (F : TorusField n → CaseFunction R n)
    (hm : ∀ k : ℕ, Measurable fun p : StepCaseState R (n * R.params.side) × StepOutcome R.params n =>
      truncateCases k (F p.2.2.1) p.1.1 p.1.2.1 p.1.2.2 p.2.2.2 p.2.1)
    {C : Finset (TorusSite n)} {V : TorusField n} {q : CoarseState R n}
    (hpos : 0 < coarseStateWeight R C V q) (hi : CaseIntegrable R C V q (F V)) :
    Tendsto (fun k : ℕ => caseMean R C V q (truncateCases k (F V))) atTop (𝓝 (caseMean R C V q (F V))) := by
  -- Restrict the measurable case function to one coarse field before applying
  -- the bounded integrability criterion. This step is independent of the tower law.
  have hint (k : ℕ) : CaseIntegrable R C V q (truncateCases k (F V)) := by
    refine hU R hform n hn C V q (ENNReal.toReal_pos_iff.mp hpos).2.ne _ k ?_
      (fun _ _ _ _ _ => abs_clip_le _ _ (Nat.cast_nonneg k))
    exact fun Yt bad b => ((hm k).comp (FreeEnergiesOfTheFlow.measurable_caseInput R
      (n := n) bad Yt b)).comp ((measurable_const (a := V)).prodMk measurable_id)
  refine WeightedResponses.tendsto_caseMean_of_dominated hi hint
    (fun k W Y ω bad b => abs_clamp_le _ _ (Nat.cast_nonneg k)) fun W Y ω bad b => ?_
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨M, hM⟩ := exists_nat_ge |F V W Y ω bad b|
  filter_upwards [eventually_ge_atTop M] with k hk
  exact (clip_eq_self (hM.trans (Nat.cast_le.2 hk))).symm

private theorem readsCases_of_bounded (hU : boundedCaseFunctionIntegrableStatement)
    {ℓ : TorusLumps.StepParameters} (T : StageTower ℓ) (β : ℝ) (s n : ℕ) [NeZero n]
    [IsProbabilityMeasure (markedSampleLaw T β (s + 1) n)] (hform : (T.stage s).toStepSetup.IsWellPosed)
    (hn : ℓ.n₀ ≤ n) (hMG : BoundedCaseMeansAt T β s n)
    (hwpos : ∀ᵐ x ∂markedSampleLaw T β (s + 1) n, 0 < coarseStateWeight (T.stage s).toStepSetup
      (hotCoreSites (T.stage s).toStepSetup x.2.2.1) x.2.2.1 (stageState T (s + 1) n x).2) :
    ReadsCasesAt T β s n := by
  let μ := markedSampleLaw T β (s + 1) n; let σ := stageSigma T (s + 1) n
  dsimp only [ReadsCasesAt]; intro F₀ φ hm₀ hmφ hi₀ hiφ D K hD hK hle
  -- Only the sampled variable D needs a uniform bound. Compare its two signs
  -- with bounded truncations of the corresponding case envelopes.
  have side (a : ℝ) (ha : |a| = 1) :
      ∀ᵐ x ∂μ, a * (μ[D | σ] x - caseMeanAtSample T s n F₀ x) ≤ caseMeanAtSample T s n φ x := by
    let F (V : TorusField n) : CaseFunction (T.stage s).toStepSetup n :=
      fun W Y ω bad b => a * F₀ V W Y ω bad b + φ V W Y ω bad b
    let G (k : ℕ) (V : TorusField n) := truncateCases k (F V)
    have hmG (k) : Measurable (caseOnState T s n (G k)) :=
      measurable_const.max (measurable_const.min ((hm₀.const_mul a).add hmφ))
    have hb (k) : ∀ x, |caseLift T s n (G k) x| ≤ k := fun _ => abs_clip_le _ _ (Nat.cast_nonneg k)
    obtain ⟨N, hN⟩ := exists_nat_ge K
    have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, N ≤ k → a * μ[D | σ] x ≤ caseMeanAtSample T s n (G k) x := by
      rw [ae_all_iff]; intro k
      by_cases hk : N ≤ k
      · obtain ⟨hmk, he⟩ := hMG _ (hmG k) ⟨k, fun _ => abs_clip_le _ _ (Nat.cast_nonneg k)⟩
        have hi : Integrable (caseLift T s n (G k)) μ := Integrable.of_bound hmk.aestronglyMeasurable k
            (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb k x)
        have hcmp : a • D ≤ᵐ[μ] caseLift T s n (G k) := by
          filter_upwards [hK, hle] with x hxd hxf
          refine le_max_of_le_right (le_min ?_ ?_)
          · refine (le_abs_self _).trans ?_
            rw [Pi.smul_apply, smul_eq_mul, abs_mul, ha, one_mul]; exact hxd.trans (hN.trans (Nat.cast_le.2 hk))
          · rw [Pi.smul_apply, smul_eq_mul, ← sub_le_iff_le_add', ← mul_sub]
            exact (le_abs_self _).trans (by rw [abs_mul, ha, one_mul]; exact hxf)
        filter_upwards [condExp_mono (m := σ) (hD.smul a) hi hcmp,
          condExp_smul (μ := μ) a D σ, he] with x hx hxD hxe _
        rwa [hxD, hxe] at hx
      · exact Filter.Eventually.of_forall fun x h => absurd h hk
    filter_upwards [hall, hi₀, hiφ, hwpos] with x hx hx₀ hxφ hpos
    have hxI : CaseIntegrableAtSample T s n F x := caseIntegrable_add (caseIntegrable_const_mul a hx₀) hxφ
    have hlim : Tendsto (fun k => caseMeanAtSample T s n (G k) x) atTop
        (𝓝 (caseMeanAtSample T s n F x)) :=
      truncated_caseMean_limit hU (T.stage s).toStepSetup hform hn F hmG hpos hxI
    have h := ge_of_tendsto hlim ((eventually_ge_atTop N).mono fun k hk => hx k hk)
    have hmean : caseMeanAtSample T s n F x = a * caseMeanAtSample T s n F₀ x + caseMeanAtSample T s n φ x := by
      unfold caseMeanAtSample F
      rw [caseMean_add_fn (caseIntegrable_const_mul a hx₀) hxφ, caseMean_const_mul_fn a hx₀]
    rw [hmean] at h; rwa [mul_sub, sub_le_iff_le_add']
  filter_upwards [side 1 abs_one, side (-1) (by norm_num)] with x hu hl
  rw [one_mul] at hu; rw [neg_one_mul] at hl; exact abs_le.mpr ⟨neg_le.mp hl, hu⟩

theorem conditionalMeanReadsCases_proof (hG : ResponseInTheExpansion.conditionalMeanIsCaseMeanStatement)
    (hS : ResponseInTheExpansion.StageStatesMeasurableStatement) (hU : boundedCaseFunctionIntegrableStatement)
    (hT : ResponseInTheExpansion.MarkedChainFacts) : conditionalMeanReadsCasesStatement := fun a ha => by
  obtain ⟨L₀, rt₀, hrt₀, H⟩ := hG a ha; refine ⟨L₀, rt₀, hrt₀, fun L hodd hL Tb hTa hTL hD hr => ?_⟩
  obtain ⟨y₀, Y⟩ := H L hodd hL Tb hTa hTL hD hr
  refine ⟨y₀, fun y hy hret hwil T β s n _ hst hcut hcoin hform hbs hdvd => ?_⟩
  have hf : (Tb.stepParameters y).Admissible := hform.admissible
  have hP : IsProbabilityMeasure (markedSampleLaw T β (s + 1) n) :=
    (hT _ hf hf.depth_lt T hcut hcoin β (fun _ => 0) (s + 1) n).1
  have hn : (Tb.stepParameters y).n₀ ≤ n := by
    have h := hbs.2; rw [mul_comm] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.pos_of_ne_zero (NeZero.ne _))
  have hMG : BoundedCaseMeansAt T β s n := Y y hy hret hwil T β s n hst hcut hcoin hform hbs hdvd
  have hwpos := ResponseInTheExpansion.stageState_weight_pos_of_condMean_one T β s n (hS _ hf T (s + 1) n).comap_le
    (hMG (fun _ _ _ _ _ _ => 1) measurable_const ⟨1, fun _ => (abs_one (α := ℝ)).le⟩).2
  exact readsCases_of_bounded hU T β s n hform hn hMG hwpos
end YangMills.Construction.FreeEnergies

namespace YangMills.Construction.FreeEnergiesOfTheFlow
open StepSettings TorusLumps TorusFields WeightedResponses StepCosts BlockAverages ColdStepAtMirrorFrames
section Marks
variable (R : StepSetup) {n : ℕ} [NeZero n]
theorem markLaw_nonneg (hc : IsCutoff R.ballRadius R.barrierFn) (W : TorusField (n * R.params.side))
    (V : TorusField n) (bad : Finset (TorusBond (n * R.params.side))) : 0 ≤ markLaw R W V bad := by
  unfold markLaw; split_ifs
  · exact R.markProduct_nonneg_of_cutoff hc _ _ _ _
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl
theorem sum_markLaw (W : TorusField (n * R.params.side)) (V : TorusField n) :
    ∑ bad : Finset (TorusBond (n * R.params.side)), markLaw R W V bad = 1 := by
  classical
  by_cases hg : R.params.side ∣ n ∧ 64 ≤ n
  · simp only [markLaw, if_pos hg, ← Finset.mem_powerset]
    rw [Finset.sum_ite_mem Finset.univ, Finset.univ_inter]
    exact ClusterExpansionOfAStep.sum_markProduct_real R _ _ _
  · simp [markLaw, hg]
end Marks
section Outcomes
variable {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters}
private instance (L n : ℕ) : DiscreteMeasurableSpace (BaseChoice L n) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
theorem integral_stepReferenceMeasure_eq_sum_integrals {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {n : ℕ} [NeZero n] {g : StepOutcome ℓ n → E} (hg : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ d, ‖g d‖ ≤ C) : ∫ d, g d ∂(stepReferenceMeasure ℓ n) =
      ∑ b : BaseChoice ℓ.side n, ∫ V : TorusField n, ∑ bad : BondSet (n * ℓ.side), g (b, V, bad) ∂(fieldHaar n) := by
  have hI : Integrable g (stepReferenceMeasure ℓ n) :=
    Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  unfold stepReferenceMeasure at hI ⊢; rw [integral_prod _ hI, integral_count]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [integral_prod _ (Measure.ae_count_iff.mp hI.prod_right_ae b)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V => integral_count _)
end Outcomes
section OneStep
variable (R : StepSetup) {n : ℕ} [NeZero n]
theorem _root_.YangMills.SharedProofs.stepOutcomeDensity_nonneg (hS : StepTransitionDensityBounds)
    (hc : IsCutoff R.ballRadius R.barrierFn)
    (W : TorusField (n * R.params.side)) (d : StepOutcome R.params n) : 0 ≤ stepOutcomeDensity R W d :=
  match (hS R.params R.coupling n).2 with | ⟨_, hC⟩ => mul_nonneg (hC _ _ _).1 (markLaw_nonneg R hc _ _ _)
theorem _root_.YangMills.SharedProofs.integral_stepOutcomeDensity_mul (hS : StepTransitionDensityBounds)
    (hc : IsCutoff R.ballRadius R.barrierFn) (hB : R.HasMeasurableMarkLaw n)
    (W : TorusField (n * R.params.side)) {g : BaseChoice R.params.side n → TorusField n → ℝ}
    (hG : Measurable fun d : StepOutcome R.params n => g d.1 d.2.1) {C : ℝ} (hC : ∀ b V, |g b V| ≤ C) :
    ∫ d, stepOutcomeDensity R W d * g d.1 d.2.1 ∂(stepReferenceMeasure R.params n) =
      ∑ b : BaseChoice R.params.side n, ∫ V : TorusField n, g b V *
        stepTransitionDensity R.params R.coupling W b V ∂(fieldHaar n) := by
  obtain ⟨C₀, hC₀⟩ := (hS R.params R.coupling n).2
  have hm : Measurable fun d : StepOutcome R.params n => stepOutcomeDensity R W d * g d.1 d.2.1 :=
    ((WeightedResponses.measurable_stepOutcomeDensity R hS hB).comp (measurable_prodMk_left (x := W))).mul hG
  have hbd (d : StepOutcome R.params n) : |stepOutcomeDensity R W d * g d.1 d.2.1| ≤ C₀ * C := by
    have h1 : 0 ≤ stepOutcomeDensity R W d := SharedProofs.stepOutcomeDensity_nonneg R hS hc W d
    have h2 : stepOutcomeDensity R W d ≤ C₀ := by
      have hs := hC₀ W d.1 d.2.1
      suffices hb : markLaw R W d.2.1 d.2.2 ≤ 1 from (mul_le_of_le_one_right hs.1 hb).trans hs.2
      rw [← sum_markLaw R W d.2.1]
      exact Finset.single_le_sum (f := markLaw R W d.2.1)
        (fun b _ => markLaw_nonneg R hc W d.2.1 b) (Finset.mem_univ d.2.2)
    rw [abs_mul, abs_of_nonneg h1]; exact mul_le_mul h2 (hC _ _) (abs_nonneg _) (h1.trans h2)
  rw [integral_stepReferenceMeasure_eq_sum_integrals hm.stronglyMeasurable
    (fun d => (Real.norm_eq_abs _).trans_le (hbd d))]
  refine Finset.sum_congr rfl fun b _ => integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  have hs : ∑ bad : BondSet (n * R.params.side), markLaw R W V bad = 1 := sum_markLaw R W V
  change ∑ bad : BondSet (n * R.params.side),
    stepTransitionDensity R.params R.coupling W b V * markLaw R W V bad * g b V = _
  erw [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_one, mul_comm]
theorem stepOutcomeDensity_lintegral (hS : StepTransitionDensityBounds) (hM : ScoreProductStepMean)
    (hf : R.params.Admissible) (hfl : 11 * 2 ^ 12 * R.params.baseDepth < R.params.side)
    (hc : IsCutoff R.ballRadius R.barrierFn) (hB : R.HasMeasurableMarkLaw n) (W : TorusField (n * R.params.side)) :
    ∫⁻ d, ENNReal.ofReal (stepOutcomeDensity R W d) ∂(stepReferenceMeasure R.params n) = 1 := by
  have hm : ∫ d, stepOutcomeDensity R W d ∂(stepReferenceMeasure R.params n) = 1 := by
    have h := SharedProofs.integral_stepOutcomeDensity_mul R hS hc hB W (g := fun _ _ => 1) measurable_const (C := 1)
      (fun _ _ => (abs_one (α := ℝ)).le)
    simpa only [mul_one, Fintype.prod_empty] using h.trans
      (hM R.params hf hfl R.coupling n W 0 Fin.elim0 (fun i => i.elim0) (fun _ i => i.elim0))
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero))
    (.of_forall fun d => SharedProofs.stepOutcomeDensity_nonneg R hS hc W d), hm, ENNReal.ofReal_one]
private theorem measurable_density_on_case {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {w : A × C → ℝ} (hw : Measurable w) :
    Measurable fun p : (A × B) × C => w (p.1.1, p.2) :=
  hw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
end OneStep
theorem markovPropertyOfStageStates_holds (hS : StepTransitionDensityBounds) (hM : ScoreProductStepMean)
    (hSt : ResponseInTheExpansion.StageStatesMeasurableStatement)
    (hT : ResponseInTheExpansion.MarkedChainFacts) : MarkovPropertyOfStageStates := by
  intro ℓ hf hfl T hcut hcoin β s n _
  have hprob : IsProbabilityMeasure (markedSampleLaw T β s (n * ℓ.side)) :=
    (hT ℓ hf hfl T hcut hcoin β (fun _ => 0) s (n * ℓ.side)).1
  have hτ : Measurable (stageState T s (n * ℓ.side)) := hSt ℓ hf T s (n * ℓ.side)
  have hΞ := measurableNextStageState_holds ℓ hf T s n
  have hw : Measurable fun p : StageState T s (n * ℓ.side) × StepOutcome ℓ n =>
      stepOutcomeDensity (T.stage s).toStepSetup p.1.1 p.2 :=
    measurable_density_on_case (WeightedResponses.measurable_stepOutcomeDensity (T.stage s).toStepSetup hS (hcoin s n))
  have h0 (p : StageState T s (n * ℓ.side) × StepOutcome ℓ n) :
      0 ≤ stepOutcomeDensity (T.stage s).toStepSetup p.1.1 p.2 :=
    SharedProofs.stepOutcomeDensity_nonneg (T.stage s).toStepSetup hS (SharedProofs.stage_isCutoff T hcut s) _ _
  have h1 (q : StageState T s (n * ℓ.side)) : ∫⁻ d, ENNReal.ofReal (stepOutcomeDensity
    (T.stage s).toStepSetup q.1 d) ∂(stepReferenceMeasure ℓ n) = 1 := stepOutcomeDensity_lintegral
    (T.stage s).toStepSetup hS hM hf hfl (SharedProofs.stage_isCutoff T hcut s) (fun bad => hcoin s n bad) q.1
  constructor
  · have hpair : Measurable fun p : MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n =>
        (stageState T s (n * ℓ.side) p.1, p.2) :=
      (hτ.comp measurable_fst).prodMk measurable_snd
    have hπ := ConditionalLawAfterADraw.measurePreserving_fst (μ := markedSampleLaw T β s (n * ℓ.side))
      (ρ := stepReferenceMeasure ℓ n) (hw.comp hpair) (fun a => h1 (stageState T s _ a))
    simp only [Function.comp_def, WeightedResponses.MarkedSample.stageState_fst] at hπ; exact hπ
  · intro f g C hfm hgm hfC hgC
    have hfi : Integrable f (markedSampleLaw T β s (n * ℓ.side)) :=
      Integrable.of_bound hfm.aestronglyMeasurable C (.of_forall hfC)
    have key := ConditionalLawAfterADraw.condExp_mul_observation (stageState T s (n * ℓ.side)) hτ
      (μ := markedSampleLaw T β s (n * ℓ.side)) (ρ := stepReferenceMeasure ℓ n) hw h0 h1 hΞ hfi hgm hgC
    rw [← stepJointLaw_stage T β s n]; exact key
end YangMills.Construction.FreeEnergiesOfTheFlow
