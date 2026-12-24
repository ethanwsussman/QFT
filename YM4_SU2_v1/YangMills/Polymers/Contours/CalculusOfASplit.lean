import YangMills.Polymers.Bounds.MeanAlongASegmentOfLawsProof
import YangMills.Polymers.Contours.ChartMarkMeasurability
import YangMills.Polymers.Contours.FactorOfAClassIsOneRuleProof
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages LumpContours ColdStepAtMirrorFrames StepSettings TorusFields TorusLumps
section Cutoff
theorem coordNorm_eq_norm (v : EuclideanSpace ℝ (Fin 3)) : coordNorm v = ‖v‖ := by apply BlockTrees.norm_toImaginary
theorem extendByZero_inBalls {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n)
    (N : Finset (TorusSite n)) (ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3))
    (hρ : 0 ≤ R.ballRadius) (hζ : ∀ b, coordNorm (ζ b) ≤ R.ballRadius) :
    s.InBalls (s.extendByZero N ζ) := fun b => by
  unfold ChartSetting.extendByZero; split_ifs
  · exact hζ _
  · rwa [coordNorm_eq_norm, norm_zero]
variable {ρ : ℝ} {p : ℝ → ℝ}
theorem cutoffFactor_nonneg (u : ℝ) : 0 ≤ cutoffFactor ρ p u := by apply CoarseFactorLocality.cutoffFactor_nonneg
theorem measurable_cutoffFactor_coordNorm (hp : IsCutoff ρ p) :
    Measurable fun v : EuclideanSpace ℝ (Fin 3) => cutoffFactor ρ p (coordNorm v) := by
  simpa only [coordNorm_eq_norm] using (ChartMarkMeasurability.measurable_cutoff_of_nonnegative hp.smooth.continuousOn
      (measurable_norm : Measurable fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖) fun v => norm_nonneg v)
end Cutoff
section Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : E → ℝ} {U : Set E}
private theorem continuousOn_intervalIntegral_of_compact {K : Set E} (hK : IsCompact K)
    {G : ℝ → E → ℝ} (hG : ContinuousOn (fun p : ℝ × E => G p.1 p.2) (Icc 0 1 ×ˢ K)) :
    ContinuousOn (fun η => ∫ v in (0 : ℝ)..1, G v η) K := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hG
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  refine continuousOn_of_dominated (bound := fun _ => M) (@fun η hη => ?_) (@fun η hη => ?_) ?_ ?_
  · have hc : ContinuousOn (fun v : ℝ => G v η) (Ioc 0 1) := hG.comp'
      (continuous_id.prodMk (continuous_const (y := η))).continuousOn (fun _ hv => ⟨Ioc_subset_Icc_self hv, hη⟩)
    exact hc.aestronglyMeasurable measurableSet_Ioc
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => hM (v, η) ⟨Ioc_subset_Icc_self hv, hη⟩
  · exact integrable_const _
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun v hv =>
      hG.comp' ((continuous_const (y := v)).prodMk continuous_id).continuousOn
        (fun _ hη => ⟨Ioc_subset_Icc_self hv, hη⟩)
end Calculus
section Balls
variable {R : StepSetup} {n : ℕ} {free : Finset (TorusBond (n * R.params.side))}
def closedBallsIn (R : StepSetup) {n : ℕ} (free : Finset (TorusBond (n * R.params.side))) : Set (FreeCoords free) :=
  {η | ∀ b, coordNorm (η b) ≤ R.ballRadius}
theorem isOpen_openBallsIn : IsOpen (openBallsIn R free) := by
  simpa only [openBallsIn, coordNorm_eq_norm] using
    (YangMills.isOpen_coordinateNorm_lt (ι := ↥free) (E := EuclideanSpace ℝ (Fin 3)) R.ballRadius)
theorem isCompact_closedBallsIn : IsCompact (closedBallsIn R free) := by
  simpa [closedBallsIn, coordNorm_eq_norm] using
    (isCompact_pi_infinite (X := fun _ : ↥free => EuclideanSpace ℝ (Fin 3))
      (s := fun _ => Metric.closedBall 0 R.ballRadius) fun _ => isCompact_closedBall _ _)
theorem measurableSet_openBallsIn : MeasurableSet (openBallsIn R free) := isOpen_openBallsIn.measurableSet
namespace BlockActivityMeasurability
-- Evaluate all factors on the open balls. The cutoff vanishes elsewhere.
def inside (R : StepSetup) {n : ℕ} {free : Finset (TorusBond (n * R.params.side))} :
    FreeCoords free → FreeCoords free := (openBallsIn R free).indicator id
theorem measurable_inside : Measurable (inside R (free := free)) := measurable_id.indicator measurableSet_openBallsIn
theorem inside_mem (hρ : 0 < R.ballRadius) (η : FreeCoords free) : inside R η ∈ openBallsIn R free := by
  by_cases h : η ∈ openBallsIn R free
  · simpa [inside, h] using h
  · rw [inside, Set.indicator_of_notMem h]; exact fun b => by simpa [coordNorm_eq_norm] using hρ
end BlockActivityMeasurability
theorem openBallsIn_subset_closedBallsIn : openBallsIn R free ⊆ closedBallsIn R free := fun _ h b => (h b).le
theorem smul_mem_closedBallsIn {η : FreeCoords free} (hη : η ∈ closedBallsIn R free) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : v • η ∈ closedBallsIn R free := fun b => by
  have h := hη b; rw [coordNorm_eq_norm] at h ⊢
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv.2).trans h
theorem cutoffProd_pos {η : FreeCoords free} (h : η ∈ openBallsIn R free) : 0 < cutoffProd (R := R) η := by
  refine Finset.prod_pos fun b _ => ?_; unfold cutoffFactor
  rw [if_pos (h b)]; exact Real.exp_pos _
theorem cutoffProd_eq_zero {η : FreeCoords free} (h : η ∉ openBallsIn R free) : cutoffProd (R := R) η = 0 := by
  simp only [openBallsIn, mem_setOf_eq, not_forall, not_lt] at h
  obtain ⟨b, hb⟩ := h; refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
  unfold cutoffFactor; rw [if_neg (not_lt.mpr hb)]
theorem cutoffProd_nonneg (η : FreeCoords free) : 0 ≤ cutoffProd (R := R) η :=
  Finset.prod_nonneg fun _ _ => cutoffFactor_nonneg _
theorem measurable_cutoffProd (hp : IsCutoff R.ballRadius R.barrierFn) :
    Measurable (cutoffProd (R := R) (free := free)) :=
  Finset.measurable_prod _ fun b _ => (measurable_cutoffFactor_coordNorm hp).comp (measurable_pi_apply b)
end Balls
variable {R : StepSetup} {n : ℕ} [NeZero n] {free : Finset (TorusBond (n * R.params.side))}
section Split
open scoped Classical
theorem sum_singleBond (η : FreeCoords free) : ∑ b : free, singleBond b η = η := funext fun b' => by
  simp [Finset.sum_apply, singleBond]
theorem continuous_singleBond (b : free) : Continuous (singleBond b : FreeCoords free → FreeCoords free) := by
  refine continuous_pi fun b' => ?_; unfold singleBond; split_ifs
  · exact continuous_apply b
  · exact continuous_const
theorem sum_freeBondsAt {M : Type} [AddCommMonoid M] (g : free → M) :
    ∑ Y : TorusSite n, ∑ b ∈ freeBondsAt free Y, g b = ∑ b : free, g b := by
  exact Finset.sum_fiberwise Finset.univ (fun b : free => bondBlock (R := R) b.1) g
theorem sum_card_freeBondsAt : ∑ Y : TorusSite n, ((freeBondsAt free Y).card : ℝ) = (Fintype.card free : ℝ) := by
  have := sum_freeBondsAt (R := R) (n := n) (free := free) (fun _ => (1 : ℝ)); simpa using this
end Split
section Regular
def gaussianCutoffFactor (R : StepSetup) (lam : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  cutoffFactor R.ballRadius R.barrierFn (coordNorm z) * Real.exp (-(R.coupling * lam / 2 * ‖z‖ ^ 2))
theorem aeBounded_of_continuousOn_closedBallsIn {h : FreeCoords free → ℝ}
    (hc : ContinuousOn h (closedBallsIn R free)) : AEBounded (volume.restrict (openBallsIn R free)) h := by
  have hBm : MeasurableSet (openBallsIn R free) := isOpen_openBallsIn.measurableSet
  obtain ⟨K, hK⟩ := (isCompact_closedBallsIn (R := R) (free := free)).exists_bound_of_continuousOn hc
  refine ⟨(hc.mono openBallsIn_subset_closedBallsIn).aestronglyMeasurable hBm, K, ?_⟩
  exact ae_restrict_of_forall_mem hBm fun η hη => by simpa using hK η (openBallsIn_subset_closedBallsIn hη)
def BlockDensitySplit.segmentIntegral (D : BlockDensitySplit R n free) (b : free) (η : FreeCoords free) : ℝ :=
  ∫ v in (0 : ℝ)..1, fderiv ℝ D.totalCost (v • η) (singleBond b η)
variable {D : BlockDensitySplit R n free}
theorem interaction_eq (hreg : D.IsRegular) {η : FreeCoords free} (hη : η ∈ closedBallsIn R free) (Y : TorusSite n) :
    D.interaction Y η = R.coupling * ∑ b ∈ freeBondsAt free Y, D.segmentIntegral b η
      - D.logJacobian Y η + D.logJacobian Y 0 := by
  obtain ⟨U, hUo, hUb, hC⟩ := hreg.cost_smooth
  have hs : ∑ b ∈ freeBondsAt free Y, ∫ v in (0 : ℝ)..1,
      deriv (fun τ : ℝ => D.totalCost (v • η + τ • singleBond b η)) 0 =
        ∑ b ∈ freeBondsAt free Y, D.segmentIntegral b η := Finset.sum_congr rfl fun b _ => by
    refine intervalIntegral.integral_congr fun v hv => ?_; rw [uIcc_of_le zero_le_one] at hv
    exact ((hC.differentiableOn one_ne_zero).differentiableAt
      (hUo.mem_nhds (hUb _ (smul_mem_closedBallsIn hη hv)))).lineDeriv_eq_fderiv
  exact congrArg (fun z => R.coupling * z - D.logJacobian Y η + D.logJacobian Y 0) hs
theorem continuousOn_segmentIntegral (hreg : D.IsRegular) (b : free) :
    ContinuousOn (D.segmentIntegral b) (closedBallsIn R free) := by
  obtain ⟨U, hUo, hUb, hC⟩ := hreg.cost_smooth
  have hfd := hC.continuousOn_fderiv_of_isOpen hUo le_rfl
  refine continuousOn_intervalIntegral_of_compact (G := fun v η => fderiv ℝ D.totalCost (v • η) (singleBond b η))
    isCompact_closedBallsIn ?_
  exact (hfd.comp' (s := Icc (0 : ℝ) 1 ×ˢ closedBallsIn R free) (continuous_fst.smul continuous_snd).continuousOn
    (fun p hp => hUb _ (smul_mem_closedBallsIn hp.2 hp.1))).clm_apply ((continuous_singleBond b).comp continuous_snd).continuousOn
theorem sum_segmentIntegral (hreg : D.IsRegular) {η : FreeCoords free} (hη : η ∈ closedBallsIn R free) :
    ∑ b : free, D.segmentIntegral b η = D.totalCost η - D.totalCost 0 := by
  obtain ⟨U, hUo, hUb, hC⟩ := hreg.cost_smooth
  have hstar : ∀ v ∈ Icc (0 : ℝ) 1, v • η ∈ U := fun v hv => hUb _ (smul_mem_closedBallsIn hη hv)
  unfold BlockDensitySplit.segmentIntegral
  rw [← intervalIntegral.integral_finsetSum fun b _ =>
    intervalIntegrable_fderiv_smul_segment hUo hC hstar (singleBond b η), ← integral_fderiv_smul_segment hUo hC hstar]
  refine intervalIntegral.integral_congr fun v _ => ?_
  show ∑ b : free, fderiv ℝ D.totalCost (v • η) (singleBond b η) = fderiv ℝ D.totalCost (v • η) η
  rw [← map_sum, sum_singleBond]
theorem totalInteraction_eq (hreg : D.IsRegular) {η : FreeCoords free} (hη : η ∈ closedBallsIn R free) :
    D.totalInteraction η = R.coupling * (D.totalCost η - D.totalCost 0)
      - ∑ Y : TorusSite n, D.logJacobian Y η + ∑ Y : TorusSite n, D.logJacobian Y 0 := by
  unfold BlockDensitySplit.totalInteraction
  simp only [interaction_eq hreg hη, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_freeBondsAt (fun b => D.segmentIntegral b η), sum_segmentIntegral hreg hη]
theorem aeBounded_logJacobian (hreg : D.IsRegular) (Y : TorusSite n) :
    AEBounded (volume.restrict (openBallsIn R free)) (D.logJacobian Y) := by
  have hBm : MeasurableSet (openBallsIn R free) := isOpen_openBallsIn.measurableSet
  obtain ⟨M, hM⟩ := hreg.bounded
  exact ⟨(aestronglyMeasurable_indicator_iff hBm).mp (hreg.measurable_logJacobian Y).aestronglyMeasurable, M,
    ae_restrict_of_forall_mem hBm fun η h => (hM η h Y).1⟩
theorem aeBounded_density (hreg : D.IsRegular) (Y : TorusSite n) :
    AEBounded (volume.restrict (openBallsIn R free)) (D.density Y) := by
  have hBm : MeasurableSet (openBallsIn R free) := isOpen_openBallsIn.measurableSet
  obtain ⟨M, hM⟩ := hreg.bounded
  exact ⟨(aestronglyMeasurable_indicator_iff hBm).mp (hreg.measurable_density Y).aestronglyMeasurable, M,
    ae_restrict_of_forall_mem hBm fun η h => (hM η h Y).2⟩
theorem continuous_gaussianPart (lam : ℝ) (Y : TorusSite n) :
    Continuous (gaussianPart (R := R) (free := free) lam Y) := by
  unfold gaussianPart; fun_prop
theorem aeBounded_gaussianPart (lam : ℝ) (Y : TorusSite n) :
    AEBounded (volume.restrict (openBallsIn R free)) (gaussianPart (R := R) (free := free) lam Y) :=
  aeBounded_of_continuousOn_closedBallsIn (continuous_gaussianPart lam Y).continuousOn
theorem aeBounded_interaction (hreg : D.IsRegular) (Y : TorusSite n) :
    AEBounded (volume.restrict (openBallsIn R free)) (D.interaction Y) := by
  have hBm : MeasurableSet (openBallsIn R free) := isOpen_openBallsIn.measurableSet
  have h1 : AEBounded (volume.restrict (openBallsIn R free)) fun η => R.coupling *
    ∑ b ∈ freeBondsAt free Y, D.segmentIntegral b η := aeBounded_of_continuousOn_closedBallsIn
    (continuousOn_const.mul (continuousOn_finsetSum _ fun b _ => continuousOn_segmentIntegral hreg b))
  refine ((h1.sub (aeBounded_logJacobian hreg Y)).add (AEBounded.const (D.logJacobian Y 0))).congr ?_
  exact ae_restrict_of_forall_mem hBm fun η h => (interaction_eq hreg (openBallsIn_subset_closedBallsIn h) Y).symm
end Regular

theorem integrableOn_cutoffProd (hρ : 0 < R.ballRadius) (hp : IsCutoff R.ballRadius R.barrierFn) :
    IntegrableOn (cutoffProd (R := R)) (openBallsIn R free) := by
  unfold IntegrableOn
  have hfin : volume (openBallsIn R free) < ⊤ :=
    (measure_mono openBallsIn_subset_closedBallsIn).trans_lt (isCompact_closedBallsIn.measure_lt_top)
  have hfm : IsFiniteMeasure (volume.restrict (openBallsIn R free)) := ⟨by simpa using hfin⟩
  refine Integrable.of_bound (measurable_cutoffProd hp).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun η => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cutoffProd_nonneg η)]
  exact Finset.prod_le_one₀ (fun _ _ => cutoffFactor_nonneg _) fun b _ =>
    CoarseFactorLocality.cutoffFactor_le_one hρ hp (by rw [coordNorm_eq_norm]; positivity)

/-- Along either interpolation path the exponent is affine in time, with slope g.
The cutoff lets us work with the original weighted means on the entire coordinate space. -/
structure CutoffSegment (R : StepSetup) {n : ℕ} {free : Finset (TorusBond (n * R.params.side))}
    (d : ℝ → FreeCoords free → ℝ) (g : FreeCoords free → ℝ) : Prop where
  radius : 0 < R.ballRadius
  cutoff : IsCutoff R.ballRadius R.barrierFn
  slope : AEBounded (volume.restrict (openBallsIn R free)) g
  exponent : ∃ f, AEBounded (volume.restrict (openBallsIn R free)) f ∧
    ∀ t η, d t η = cutoffProd (R := R) η * Real.exp (f η + t * g η)

namespace CutoffSegment
variable {d : ℝ → FreeCoords free → ℝ} {g G H : FreeCoords free → ℝ} (h : CutoffSegment R d g)
include h

theorem integral_mul (hG : AEBounded (volume.restrict (openBallsIn R free)) G) (t : ℝ) :
    Integrable (fun η => G η * d t η) ∧ HasDerivAt (fun u => ∫ η, G η * d u η) (∫ η, g η * (G η * d t η)) t := by
  obtain ⟨f, hf, hd⟩ := h.exponent
  obtain ⟨M, a, b⟩ := hf.exists_common_bound h.slope
  obtain ⟨K, hK⟩ := hG.2
  have hi : Integrable (cutoffProd (R := R)) (volume.restrict (openBallsIn R free)) :=
    integrableOn_cutoffProd h.radius h.cutoff
  have hw := hi.bdd_mul (c := K) hG.1 (hK.mono fun η hη => by simpa only [Real.norm_eq_abs] using hη)
  have hoff (u η) (hη : η ∉ openBallsIn R free) : d u η = 0 := by rw [hd, cutoffProd_eq_zero hη, zero_mul]
  constructor
  · refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := openBallsIn R free) ?_
      (fun η hη => by rw [hoff _ _ hη, mul_zero])
    simpa only [hd, mul_assoc, IntegrableOn] using
      DensityMeans.Segment.integrable_mul_exp_affine hw hf.1 h.slope.1 a b t
  · have restrict (F : FreeCoords free → ℝ) (u) : ∫ η, F η * d u η = ∫ η in openBallsIn R free, F η * d u η :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := openBallsIn R free) (f := fun η => F η * d u η)
        fun η hη => by rw [hoff _ _ hη, mul_zero]).symm
    have he := restrict (fun η => g η * G η) t; simp only [mul_assoc] at he
    rw [funext (restrict G), he]; simp only [hd]
    simpa only [mul_assoc] using DensityMeans.Segment.hasDerivAt_integral_mul_exp_affine hw hf.1 h.slope.1 a b t

theorem mass (t : ℝ) : Integrable (d t) ∧ HasDerivAt (fun u => ∫ η, d u η) (∫ η, g η * d t η) t := by
  simpa only [one_mul] using h.integral_mul (AEBounded.const 1) t
theorem pos (t : ℝ) : 0 < ∫ η, d t η := by
  obtain ⟨f, _, hd⟩ := h.exponent
  have hi := (h.mass t).1; rw [funext (hd t)] at hi ⊢
  rw [integral_pos_iff_support_of_nonneg (fun η => mul_nonneg (cutoffProd_nonneg η) (Real.exp_pos _).le) hi]
  refine ((isOpen_openBallsIn (R := R) (free := free)).measure_pos _ ⟨0, fun b => ?_⟩).trans_le
    (measure_mono fun η hη => (mul_pos (cutoffProd_pos hη) (Real.exp_pos _)).ne')
  simpa [coordNorm_eq_norm] using h.radius
theorem continuous_mean (hG : AEBounded (volume.restrict (openBallsIn R free)) G) :
    Continuous fun t => weightedMean (d t) G := continuous_iff_continuousAt.mpr fun t =>
    (h.integral_mul hG t).2.continuousAt.div (h.mass t).2.continuousAt (h.pos t).ne'
theorem log_mass_eq : Real.log (∫ η, d 1 η) - Real.log (∫ η, d 0 η) = ∫ t in (0 : ℝ)..1, weightedMean (d t) g := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (∫ η, d t η))
    (f' := fun t => weightedMean (d t) g) (fun t _ => (h.mass t).2.log (h.pos t).ne')
    ((h.continuous_mean h.slope).intervalIntegrable 0 1)
theorem sum_integral (S : Finset (TorusSite n)) {F : TorusSite n → FreeCoords free → ℝ}
    (hF : ∀ Y, AEBounded (volume.restrict (openBallsIn R free)) (F Y)) : ∑ Y ∈ S,
    ∫ t in (0 : ℝ)..1, weightedMean (d t) (F Y) = ∫ t in (0 : ℝ)..1, weightedMean (d t) fun η => ∑ Y ∈ S, F Y η := by
  rw [← intervalIntegral.integral_finsetSum fun Y _ => (h.continuous_mean (hF Y)).intervalIntegrable 0 1]
  exact intervalIntegral.integral_congr fun t _ =>
    (WeightedMean.sum S (d := d t) (g := F) fun Y _ => (h.integral_mul (hF Y) t).1).symm
theorem abs_mean_le {t C : ℝ} (hc : ∀ η ∈ openBallsIn R free, |G η| ≤ C) : |weightedMean (d t) G| ≤ C := by
  obtain ⟨f, _, hd⟩ := h.exponent
  refine WeightedMean.abs_le_of_pos_mass (h.pos t)
    (fun η => by rw [hd]; exact mul_nonneg (cutoffProd_nonneg _) (Real.exp_pos _).le) fun η hη => hc η ?_
  exact Classical.byContradiction fun h => hη (by rw [hd, cutoffProd_eq_zero h, zero_mul])
theorem abs_mean_sub_le {t ε : ℝ} (hG : AEBounded (volume.restrict (openBallsIn R free)) G)
    (hH : AEBounded (volume.restrict (openBallsIn R free)) H) (hc : ∀ η ∈ openBallsIn R free, |G η - H η| ≤ ε) :
    |weightedMean (d t) G - weightedMean (d t) H| ≤ ε := by
  rw [← WeightedMean.sub (h.integral_mul hG t).1 (h.integral_mul hH t).1]; exact h.abs_mean_le hc
end CutoffSegment

theorem perturbed_endpoint {D : BlockDensitySplit R n free} (hreg : D.IsRegular) :
    (fun η => cutoffProd (R := R) η * Real.exp (-D.potential η)) =
      fun η => Real.exp (-(R.coupling * D.totalCost 0 - ∑ Y, D.logJacobian Y 0)) * D.perturbedDensity 1 η := by
  funext η; by_cases h : η ∈ openBallsIn R free
  · have e : -D.potential η = -(R.coupling * D.totalCost 0 - ∑ Y, D.logJacobian Y 0) +
        (-D.totalInteraction η + ∑ Y, D.density Y η) := by
      rw [totalInteraction_eq hreg (openBallsIn_subset_closedBallsIn h)]
      simp only [BlockDensitySplit.potential, Finset.sum_sub_distrib, ← Finset.mul_sum, BlockDensitySplit.totalCost]
      ring
    simp only [e, Real.exp_add, BlockDensitySplit.perturbedDensity, one_mul]; ring
  · simp [BlockDensitySplit.perturbedDensity, cutoffProd_eq_zero h]
section Paths
variable {D : BlockDensitySplit R n free} (hρ : 0 < R.ballRadius) (hp : IsCutoff R.ballRadius R.barrierFn)
  (hreg : D.IsRegular)
include hρ hp hreg
theorem interpolated_segment (lam : ℝ) : CutoffSegment R (D.interpolatedDensity lam)
      (fun η => -∑ Y : TorusSite n, (D.interaction Y η - gaussianPart lam Y η)) := by
  refine ⟨hρ, hp, (AEBounded.sum Finset.univ fun Y _ =>
    (aeBounded_interaction hreg Y).sub (aeBounded_gaussianPart lam Y)).neg,
    _, (AEBounded.sum Finset.univ fun Y _ => aeBounded_gaussianPart (R := R) (free := free) lam Y).neg, ?_⟩
  intro t η
  simp only [BlockDensitySplit.interpolatedDensity, BlockDensitySplit.totalInteraction, Finset.sum_sub_distrib]
  congr 2; ring
theorem perturbed_segment : CutoffSegment R D.perturbedDensity (fun η => ∑ Y : TorusSite n, D.density Y η) :=
  ⟨hρ, hp, AEBounded.sum Finset.univ fun Y _ => aeBounded_density hreg Y,
    _, (AEBounded.sum Finset.univ fun Y _ => aeBounded_interaction hreg Y).neg, fun _ _ => rfl⟩
end Paths
theorem abs_unit_integral_le {f : ℝ → ℝ} {C : ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C) :
    |∫ t in (0 : ℝ)..1, f t| ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := f) (C := C)
    (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hf _ (Ioc_subset_Icc_self ht))
  simpa using h
theorem abs_unit_integral_sub_le {f g : ℝ → ℝ} {C : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |f t - g t| ≤ C) : |(∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t| ≤ C := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact abs_unit_integral_le h
theorem CutoffSegment.abs_sum_integral_sub_le {d : ℝ → FreeCoords free → ℝ} {g : FreeCoords free → ℝ}
    (h : CutoffSegment R d g) (S : Finset (TorusSite n)) {F : TorusSite n → FreeCoords free → ℝ}
    (hF : ∀ Y, AEBounded (volume.restrict (openBallsIn R free)) (F Y)) (c : TorusSite n → ℝ) {C : ℝ}
    (hb : ∀ η ∈ openBallsIn R free, |∑ Y ∈ S, (F Y η - c Y)| ≤ C) :
    |∑ Y ∈ S, ((∫ t in (0 : ℝ)..1, weightedMean (d t) (F Y)) - c Y)| ≤ C := by
  have hs := AEBounded.sum S (h := F) fun Y _ => hF Y
  have bound (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : |weightedMean (d t) (fun η => ∑ Y ∈ S, F Y η) - ∑ Y ∈ S, c Y| ≤ C := by
    rw [← WeightedMean.sub_const _ (h.mass t).1 (h.pos t).ne' (h.integral_mul hs t).1]
    exact h.abs_mean_le fun η hη => by simpa only [Finset.sum_sub_distrib] using hb η hη
  rw [Finset.sum_sub_distrib, h.sum_integral S hF]
  simpa using abs_unit_integral_sub_le (h.continuous_mean hs) continuous_const bound

theorem cutoffDensity_eq_ballDensity {R : StepSetup} {n : ℕ} (s : ChartSetting R n)
    {u Ψ : FreeCoords s.free → ℝ} (h : ∀ η, (∀ b, ‖η b‖ < R.ballRadius) → Ψ η = u η) :
    (fun η => s.cutoffProduct η * Real.exp (-u η)) = ballDensity (cutoffFactor R.ballRadius R.barrierFn) Ψ := by
  funext η; simp only [ChartSetting.cutoffProduct, ballDensity, radialWeightProd, coordNorm_eq_norm]
  by_cases hη : ∀ b, ‖η b‖ < R.ballRadius
  · rw [h η hη]
  · push Not at hη; obtain ⟨b, hb⟩ := hη
    have hz : ∏ b ∈ s.free.attach, cutoffFactor R.ballRadius R.barrierFn ‖η b‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_attach s.free b) (by simp [cutoffFactor, not_lt.mpr hb])
    simp [hz]

theorem cutoffDensity_eq_ballDensity_of_germ {R : StepSetup} {n : ℕ} (s : ChartSetting R n)
    {u Ψ : FreeCoords s.free → ℝ} (h : ∀ η, s.InBalls η → Ψ =ᶠ[nhds η] u) :
    (fun η => s.cutoffProduct η * Real.exp (-u η)) = ballDensity (cutoffFactor R.ballRadius R.barrierFn) Ψ :=
  cutoffDensity_eq_ballDensity s fun η hη => (h η fun b => (coordNorm_eq_norm _).trans_le (hη b).le).eq_of_nhds

end YangMills.Construction.ClusterExpansionOfAStep
end
