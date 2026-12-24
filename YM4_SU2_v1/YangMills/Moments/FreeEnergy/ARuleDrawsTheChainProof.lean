import YangMills.Moments.FreeEnergy.ReachOfAUnit
import YangMills.Moments.FreeEnergy.MeansOfTheLocalHull
import YangMills.Moments.Correlations.MeanScoresInALimitFieldProof
open scoped unitInterval ENNReal Quaternion Classical
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.ChainNoise
open TorusFields TorusLumps StepSettings StepCosts WeightedResponses BlockAverages LumpContours
section Marks
variable (R : StepSetup) {n : ℕ} [NeZero n]
def markedBadBonds (W : TorusField (n * R.params.side)) (V : TorusField n) (w : TorusBond (n * R.params.side) → I) :
    Finset (TorusBond (n * R.params.side)) :=
  (markedBonds R (hotCoreSites R V)).filter fun b => ¬ (((w b : I) : ℝ) < bondMark R V W b)
def markedBadBondSet (W : TorusField (n * R.params.side)) (V : TorusField n)
    (w : TorusBond (n * R.params.side) → I) : BondSet (n * R.params.side) := markedBadBonds R W V w
theorem measurable_markedBadBondSet
    (hH : ∀ a : Finset (TorusSite n), MeasurableSet {V : TorusField n | hotCoreSites R V = a})
    (hg : R.params.side ∣ n ∧ 64 ≤ n) (hB : R.HasMeasurableMarkLaw n) :
    Measurable fun p : TorusField (n * R.params.side) × TorusField n × (TorusBond (n * R.params.side) → I) =>
      markedBadBondSet R p.1 p.2.1 p.2.2 := by
  have hp : Measurable fun p : TorusField (n * R.params.side) × TorusField n × (TorusBond (n * R.params.side) → I) =>
      ((p.1, p.2.1) : TorusField (n * R.params.side) × TorusField n) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hv : Measurable fun p : TorusField (n * R.params.side) × TorusField n × (TorusBond (n * R.params.side) → I) =>
      p.2.1 := measurable_fst.comp measurable_snd
  have hu : Measurable fun p : TorusField (n * R.params.side) × TorusField n × (TorusBond (n * R.params.side) → I) =>
      p.2.2 := measurable_snd.comp measurable_snd
  refine CellWindows.SampleChainMeasurability.measurable_of_markLaw_compare (R := R) (n := n) hg.1 hg.2 hB
    hp (fun C => hv (hH C)) hu (fun m u => ¬ u < m) (fun hm hu' => (measurableSet_lt hu' hm).compl) ?_
  exact fun p b => Finset.mem_filter
end Marks
section Offsets
variable (ℓ : StepParameters) {n : ℕ} [NeZero n]
open StepGas TopLevelSites
theorem baseChoiceOfOffsets_apply (o : TorusSite n → BlockOffset ℓ.side) (x : TorusSite n) :
    baseChoiceOfOffsets o (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 x) = frameBlockSite ℓ.side n x (o x) := by
  unfold baseChoiceOfOffsets frameBlockSite
  erw [toTorusSite_torusSiteInFrame TorusContours.stepBlockFrame_period_one]
theorem frameBlockSite_siteOffset (y : TorusSite n) {z : (stepBlockFrame ℓ.side n).Site 0}
    (hz : z ∈ sitesBelow 0 (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y)) :
    frameBlockSite ℓ.side n y (siteOffset (toTorusSite (n * ℓ.side) z)) = z := by
  have h : parentBlock ℓ.side (toTorusSite (n * ℓ.side) z) = y := by
    obtain ⟨w, hw, rfl⟩ := (TorusContours.mem_sitesBelow_iff _ _).mp hz
    erw [TorusContours.parentBlock_siteAtOffset (L := ℓ.side) (n := n) _ hw,
      toTorusSite_torusSiteInFrame TorusContours.stepBlockFrame_period_one]
  unfold frameBlockSite
  rw [← h, BlockPlaces.blockSite_parentBlock_siteOffset,
    torusSiteInFrame_toTorusSite TorusContours.stepBlockFrame_period_zero]
end Offsets
section Step
open CellWindows.SampleChainLaw
variable {ℓ : StepParameters} {T : StageTower ℓ} {rule : NoiseRule ℓ} (s n : ℕ) [NeZero n]
def drawnOffsets (rule : NoiseRule ℓ) (W : TorusField (n * ℓ.side)) (u : TorusSite n → I) :
    TorusSite n → BlockOffset ℓ.side := fun y => rule.base s n W y (u y)
def drawnField (rule : NoiseRule ℓ) (W : TorusField (n * ℓ.side)) (o : BaseChoice ℓ.side n)
    (v : TorusBond n → I) : TorusField n := fun x i => rule.value s n W o (x, i) (v (x, i))
theorem measurable_drawnOffsets (h : rule.IsAdmissible T) : Measurable fun p : TorusField
    (n * ℓ.side) × (TorusSite n → I) => drawnOffsets s n rule p.1 p.2 := Measurable.of_eval fun y =>
    (h.base_measurable s n y).comp (measurable_fst.prodMk ((measurable_pi_apply y).comp measurable_snd))
theorem measurable_drawnField (h : rule.IsAdmissible T) :
    Measurable fun p : TorusField (n * ℓ.side) × BaseChoice ℓ.side n × (TorusBond n → I) =>
      drawnField s n rule p.1 p.2.1 p.2.2 := Measurable.of_eval fun x => Measurable.of_eval fun i => by
  have h1 : Measurable fun z : BaseChoice ℓ.side n × (TorusField (n * ℓ.side) × I) =>
      rule.value s n z.2.1 z.1 (x, i) z.2.2 :=
    measurable_from_prod_countable_right fun o => h.value_measurable s n o (x, i)
  exact h1.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk
    ((measurable_pi_apply (x, i)).comp (measurable_snd.comp measurable_snd))))
theorem measurable_baseChoiceOfOffsets : Measurable
    (baseChoiceOfOffsets : (TorusSite n → BlockOffset ℓ.side) → BaseChoice ℓ.side n) := Measurable.of_discrete
theorem measurable_drawnOutcome (h : rule.IsAdmissible T)
    (hH : ∀ a : Finset (TorusSite n), MeasurableSet {V : TorusField n | hotCoreSites (T.stage s).toStepSetup V = a})
    (hg : ℓ.side ∣ n ∧ 64 ≤ n) (hB : (T.stage s).toStepSetup.HasMeasurableMarkLaw n) :
    Measurable fun p : TorusField (n * ℓ.side) × StepNoise ℓ n => rule.stepOutcome T s n p.1 p.2 := by
  have h1 : Measurable fun p : TorusField (n * ℓ.side) × StepNoise ℓ n => drawnOffsets s n rule p.1 p.2.1 :=
    (measurable_drawnOffsets s n h).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hb := (measurable_baseChoiceOfOffsets (ℓ := ℓ) n).comp h1
  have h2 : Measurable fun p : TorusField (n * ℓ.side) × StepNoise ℓ n =>
      drawnField s n rule p.1 (baseChoiceOfOffsets (drawnOffsets s n rule p.1 p.2.1)) p.2.2.1 :=
    (measurable_drawnField s n h).comp (measurable_fst.prodMk (hb.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have h3 := (measurable_markedBadBondSet (T.stage s).toStepSetup hH hg hB).comp (measurable_fst.prodMk (h2.prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact hb.prodMk (h2.prodMk h3)
theorem lintegral_drawnOutcome (h : rule.IsAdmissible T)
    (hH : ∀ a : Finset (TorusSite n), MeasurableSet {V : TorusField n | hotCoreSites (T.stage s).toStepSetup V = a})
    (hc : ColdStepAtMirrorFrames.IsCutoff (T.stage s).toStepSetup.ballRadius (T.stage s).toStepSetup.barrierFn)
    (hg : ℓ.side ∣ n ∧ 64 ≤ n) (hB : (T.stage s).toStepSetup.HasMeasurableMarkLaw n)
    (W : TorusField (n * ℓ.side)) (F : StepOutcome ℓ n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ξ, F (rule.stepOutcome T s n W ξ) ∂(stepNoiseLaw ℓ n) =
      ∫⁻ e, F e * ENNReal.ofReal (stepOutcomeDensity (T.stage s).toStepSetup W e) ∂(stepReferenceMeasure ℓ n) := by
  let B := fun u => baseChoiceOfOffsets (drawnOffsets s n rule W u)
  let R := (T.stage s).toStepSetup
  have hm := (measurable_drawnOutcome s n h hH hg hB).comp (measurable_prodMk_left (x := W))
  have hb : Measurable B :=
    (measurable_baseChoiceOfOffsets (ℓ := ℓ) n).comp ((measurable_drawnOffsets s n h).comp measurable_prodMk_left)
  have H := lintegral_three_stages (Measure.pi fun _ : TorusSite n => (volume : Measure I))
    (Measure.pi fun _ : TorusBond n => (volume : Measure I))
    (Measure.pi fun _ : TorusBond (n * ℓ.side) => (volume : Measure I)) (fieldHaar n)
    B (drawnField s n rule W) (markedBadBondSet R W)
    (fun b => ENNReal.ofReal (baseLaw (R := R) W b))
    (fun b V => ∏ c : TorusBond n, ENNReal.ofReal (linkKernel R W b c (V c.1 c.2)))
    (fun V bad => ENNReal.ofReal (markLaw R W V bad)) hm
    (fun b => Finset.measurable_prod _ fun c _ => (measurable_linkKernel (R := R) W b c).ennreal_ofReal.comp
      ((measurable_pi_apply c.2).comp (measurable_pi_apply c.1)))
    (fun bad => ((hB bad).comp measurable_prodMk_left).ennreal_ofReal)
    (lintegral_comp_of_fintype _ _ hb _ (h.base_law s n W))
    (fun o => lintegral_independent_links (rule.value s n W o) (fun c g => ENNReal.ofReal (linkKernel R W o c g))
      (fun c => (h.value_measurable s n o c).comp measurable_prodMk_left)
      (fun c => (measurable_linkKernel (R := R) W o c).ennreal_ofReal)
      (fun c => h.value_law s n W o c))
    (fun V => lintegral_comp_of_fintype (α := BondSet (n * ℓ.side)) _ _ ((measurable_markedBadBondSet R hH hg hB).comp
        ((measurable_const (a := W)).prodMk ((measurable_const (a := V)).prodMk measurable_id)))
      _ (CellWindows.SampleChainLaw.markedLinks_closed_mass R hc hg W V
        (markedBadBonds R W V) (fun _ _ => by rw [markedBadBonds, Finset.mem_filter, not_lt]))) F hF
  simp_rw [stepOutcomeDensity_eq_prod]; exact H
end Step
attribute [local instance] chainNoiseLaw_isProbability in
theorem ruleDrawsChainStatement_holds (hS : StepTransitionDensityBounds)
    (hW : ResponseInTheExpansion.chainMeasurabilityStatement) : ruleDrawsChainStatement := by
  intro ℓ hfit T rule β hcut hcoin hr s
  induction s with
  | zero =>
    intro n _ _ _
    exact ⟨measurable_fst, (measurePreserving_fst (μ := wilsonLaw β n) (ν := chainNoiseLaw ℓ 0 n)).map_eq⟩
  | succ s ih =>
    intro n _ hL h64
    obtain ⟨hm, hi⟩ := ih (n * ℓ.side) (dvd_mul_left _ _) (h64.trans (Nat.le_mul_of_pos_right _ hfit.L_odd.pos))
    haveI : SFinite (wilsonLaw β (fineSide ℓ.side s (n * ℓ.side))) := by unfold wilsonLaw; infer_instance
    have hh := fun a => hW.1 (T.stage s).toStepSetup n a
    have hb : (T.stage s).toStepSetup.HasMeasurableMarkLaw n := hcoin s n
    have hd := measurable_drawnOutcome s n hr hh ⟨hL, h64⟩ hb
    refine ⟨CellWindows.SampleChainLaw.measurable_append_draw (ℓ := ℓ) (s := s) (n := n)
      _ (rule.stepOutcome T s n) hm hd, ?_⟩
    exact CellWindows.SampleChainLaw.map_append_draw T β (s := s) (n := n) (wilsonLaw β (fineSide ℓ.side s (n * ℓ.side)))
      (chainNoiseLaw ℓ s (n * ℓ.side)) (stepNoiseLaw ℓ n) _ (rule.stepOutcome T s n) hm hd hi hS hb
      (lintegral_drawnOutcome s n hr hh (SharedProofs.stage_isCutoff T hcut s) ⟨hL, h64⟩ hb)
end YangMills.Construction.ChainNoise
end
