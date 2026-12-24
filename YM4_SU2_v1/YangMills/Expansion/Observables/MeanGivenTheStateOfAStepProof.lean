import YangMills.Expansion.DensityOfTheStateAlongTheFlow
import YangMills.Response.Observables.MarkedStepDisintegration
import YangMills.Expansion.Observables.MarkedResponseIntegrals
import YangMills.Response.Correlations.ResponsesAreCarriedByAnIsometry
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open StepSettings TorusLumps TorusFields StepCosts StepGas ResponseInTheExpansion ClusterExpansionOfAStep BlockPlaces
  BlockAverages ColdStepAtMirrorFrames
namespace ConditionalMean
open scoped Classical
section Mass
variable {R : StepSetup} {n : ℕ} [NeZero n]
/-- The joint state space already carries exactly the labels and marks being integrated.
Use it for every observable, including the factors pulled back from the coarse state. -/
private abbrev CaseInput (R : StepSetup) (n : ℕ) [NeZero n] :=
  StepCaseState R (n * R.params.side) × StepOutcome R.params n
private abbrev CaseIntegrand (R : StepSetup) (n : ℕ) [NeZero n] := CaseInput R n → ENNReal
private def weighted (H : CaseIntegrand R n) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
    (p : TorusField n × TorusField (n * R.params.side) × (Yt → R.labels.Ω)) : ENNReal :=
  ENNReal.ofReal (if IsHullState R.params R.range p.2.1 Yt then
    R.labelWeight (n * R.params.side) p.2.1 Yt p.2.2 else 0) *
    ENNReal.ofReal (stepOutcomeDensity R p.2.1 (b, p.1, bad)) * H ((p.2.1, ⟨Yt, p.2.2⟩), b, p.1, bad)
private def stateMass (H : CaseIntegrand R n) (x : TorusField n × CoarseState R n) : ENNReal := ∑ bad : Finset
    (TorusBond (n * R.params.side)), ∑ Yt : Finset (TorusSite (n * R.params.side)), ∑ b : BaseChoice R.params.side n,
    ShapeMass.stateMass (R := R) (hotCoreSites R x.1) bad Yt b (fun W ωt => weighted H bad Yt b (x.1, W, ωt)) x.2
private theorem weighted_of_not_hull (H : CaseIntegrand R n) {bad : Finset (TorusBond (n * R.params.side))}
    {Yt : Finset (TorusSite (n * R.params.side))} {b : BaseChoice R.params.side n}
    {W : TorusField (n * R.params.side)} (hh : ¬ IsHullState R.params R.range W Yt) (V : TorusField n)
    (ωt : Yt → R.labels.Ω) : weighted H bad Yt b (V, W, ωt) = 0 := by
  simp only [weighted, if_neg hh, ENNReal.ofReal_zero, zero_mul]
private structure Hyps (R : StepSetup) (n : ℕ) [NeZero n] : Prop where
  density : StepTransitionDensityBounds
  weightMeasurable : ConfigurationWeightMeasurable
  wellPosed : R.IsWellPosed
  n₀_le : R.params.n₀ ≤ n
  markLaw_measurable : ∀ bad : Finset (TorusBond (n * R.params.side)),
    Measurable fun p : TorusField (n * R.params.side) × TorusField n => markLaw R p.1 p.2 bad
  labelShapes : CoarseLabelMeasureByShapes
  side_dvd : R.params.side ∣ n
variable {H : CaseIntegrand R n}
private def density (R : StepSetup) (n : ℕ) [NeZero n] (u : CaseInput R n) : ENNReal :=
  ENNReal.ofReal (stepOutcomeDensity R u.1.1 u.2)
private theorem density_measurable (f : Hyps R n) : Measurable (density R n) :=
  ((measurable_stepOutcomeDensity R f.density f.markLaw_measurable).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
private theorem weighted_measurable (f : Hyps R n) (hH : Measurable H)
    (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) : Measurable (weighted H bad Yt b) := by
  have hi := FreeEnergiesOfTheFlow.measurable_caseInput R (n := n) bad Yt b
  have hw := (f.wellPosed.hasExpansions.2.borel _ (IsBlockTorusSide.of_coarse_floor f.n₀_le) Yt).1
  exact ((hw.ennreal_ofReal.comp measurable_snd).mul ((density_measurable f).comp hi)).mul (hH.comp hi)
private theorem configurationMassOf_measurable (f : Hyps R n) (hH : Measurable H)
    (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) (Y : Finset (TorusSite n)) :
    Measurable fun p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) =>
      ShapeMass.stateMass (R := R) C bad Yt b (fun W ωt => weighted H bad Yt b (p.1, W, ωt)) ⟨Y, p.2⟩ := by
  rcases (Decidable.em (Y = coarseHull R.params.side R.range R.nextRange bad Yt C)) with rfl | hY
  · exact ShapeMass.measurable_configurationMass (R := R) C bad Yt b f.labelShapes
      (G := fun (V : TorusField n) W ωt => weighted H bad Yt b (V, W, ωt))
      (weighted_measurable f hH bad Yt b) fun V W ωt hh => weighted_of_not_hull H hh V ωt
  · have off (V ω) := ShapeMass.stateMass_eq_zero_of_not_reached (R := R) C bad Yt b
      (fun W ωt => weighted H bad Yt b (V, W, ωt)) ⟨Y, ω⟩ (fun _ _ h => hY (congrArg Sigma.fst h.2.symm))
    exact measurable_const' fun p p' => (off p.1 p.2).trans (off p'.1 p'.2).symm
private theorem stateMass_measurable (f : Hyps R n) (hH : Measurable H) : Measurable (stateMass H) := by
  refine MeasurableFibres.measurable_prod_sigma fun Y => ?_; unfold stateMass
  refine Finset.measurable_sum _ fun bad _ => Finset.measurable_sum _ fun Yt _ => Finset.measurable_sum _ fun b _ => ?_
  refine MeasurableFibres.measurable_of_countable_fibres (X := TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side))
    (fun p => hotCoreSites R p.1) (fun a => measurable_fst (FreeEnergiesOfTheFlow.measurableSet_hotCore R a))
    (fun C p => ShapeMass.stateMass (R := R) C bad Yt b (fun W ωt => weighted H bad Yt b (p.1, W, ωt)) ⟨Y, p.2⟩)
    fun C => configurationMassOf_measurable f hH C bad Yt b Y
private def outcomeMean (H : CaseIntegrand R n) (q : StepCaseState R (n * R.params.side)) : ENNReal :=
  ∫⁻ d, density R n (q, d) * H (q, d) ∂(stepReferenceMeasure R.params n)
private theorem lintegral_three_sums {X I J K : Type} [MeasurableSpace X]
    [Fintype I] [Fintype J] [Fintype K] {μ : Measure X} {g : I → J → K → X → ENNReal}
    (hg : ∀ i j k, Measurable (g i j k)) : ∫⁻ x, ∑ i, ∑ j, ∑ k, g i j k x ∂μ = ∑ i, ∑ j, ∑ k, ∫⁻ x, g i j k x ∂μ := by
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => hg i j k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun k _ => hg i j k]
  exact Finset.sum_congr rfl fun j _ => lintegral_finsetSum _ fun k _ => hg i j k
private theorem sum_stateMass_eq (f : Hyps R n) (hH : Measurable H) (V : TorusField n) :
    ∑ Y : Finset (TorusSite n), ∫⁻ ω, stateMass H (V, ⟨Y, ω⟩)
        ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) =
      ∑ bad : Finset (TorusBond (n * R.params.side)), ∑ Yt : Finset (TorusSite (n * R.params.side)),
        ∑ b : BaseChoice R.params.side n, ∫⁻ W, ∫⁻ ωt : Yt → R.labels.Ω, weighted H bad Yt b (V, W, ωt)
        ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side)) := by
  have hm (Y : Finset (TorusSite n)) (bad Yt b) : Measurable fun ω : Y → CoarseLabel R.labels.Ω R.params.side =>
      ShapeMass.stateMass (R := R) (hotCoreSites R V) bad Yt b (fun W ωt => weighted H bad Yt b (V, W, ωt)) ⟨Y, ω⟩ :=
    by
      have hx := configurationMassOf_measurable f hH (hotCoreSites R V) bad Yt b Y
      simpa only [Function.comp_def, id_eq] using hx.comp
        ((measurable_const : Measurable (fun _ : Y → CoarseLabel R.labels.Ω R.params.side => V)).prodMk measurable_id)
  have exchange (Y : Finset (TorusSite n)) := lintegral_three_sums
    (μ := Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) (hm Y)
  unfold stateMass
  simp_rw [exchange]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bad _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Yt _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨hoff, -, hsum⟩ := ShapeMass.stateMass_properties (R := R) (hotCoreSites R V) bad Yt b
    f.labelShapes (G := fun W ωt => weighted H bad Yt b (V, W, ωt))
    ((weighted_measurable f hH bad Yt b).comp (measurable_const.prodMk measurable_id))
    (fun W ωt hh => weighted_of_not_hull H hh V ωt)
  rw [Finset.sum_eq_single_of_mem (coarseHull R.params.side R.range R.nextRange bad Yt (hotCoreSites R V))
    (Finset.mem_univ _) fun Y _ hY => by
      rw [lintegral_congr fun ω => hoff ⟨Y, ω⟩ hY]
      simp]
  exact hsum
end Mass
section
variable {R : StepSetup} {n : ℕ} [NeZero n] {H : CaseIntegrand R n}
-- Law
private theorem lintegral_hull_eq (f : Hyps R n) (hH : Measurable H) : ∫⁻ W,
    (open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState R.params R.range W), ∫⁻ ω, outcomeMean H (W, ⟨Y, ω⟩) *
    ENNReal.ofReal (R.labelWeight (n * R.params.side) W Y ω) ∂(Measure.pi fun _ : Y => R.labels.μ)) ∂(fieldHaar
    (n * R.params.side)) = ∫⁻ V, ∑ Y : Finset (TorusSite n), ∫⁻ ω, stateMass H
    (V, ⟨Y, ω⟩) ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) ∂(fieldHaar n) := by
  let K (Y : Finset (TorusSite (n * R.params.side))) (W : TorusField (n * R.params.side))
      (ω : Y → R.labels.Ω) (d : StepOutcome R.params n) := weighted H d.2.2 Y d.1 (d.2.1, W, ω)
  have hK (Y : Finset (TorusSite (n * R.params.side))) :
    Measurable fun p : (TorusField (n * R.params.side) × (Y → R.labels.Ω)) × StepOutcome R.params n =>
    K Y p.1.1 p.1.2 p.2 := WeightedResponses.measurable_stepOutcome_of_sections fun b bad =>
    (weighted_measurable f hH bad Y b).comp (measurable_snd.prodMk measurable_fst)
  refine Eq.trans ?_ ((lintegral_marked_step hK).trans ?_)
  · refine lintegral_congr fun W => ?_; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_; by_cases hh : IsHullState R.params R.range W Y
    · rw [if_pos hh]; refine lintegral_congr fun ω => ?_
      unfold outcomeMean; rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun d => by
        simp only [K, density, weighted, if_pos hh]
        ac_rfl
    · simp [hh, K, weighted]
  exact lintegral_congr fun V => (sum_stateMass_eq f hH V).symm
variable (R n) in
private def imageMeasure : Measure (TorusField n × CoarseState R n) := (fieldHaar n).prod (Measure.sum fun Y : Finset
    (TorusSite n) => (Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side).map (Sigma.mk Y))
private theorem lintegral_imageMeasure (f : Hyps R n) {g : TorusField n × CoarseState R n → ENNReal}
    (hg : Measurable g) : ∫⁻ x, g x ∂(imageMeasure R n) = ∫⁻ V, ∑ Y : Finset (TorusSite n), ∫⁻ ω, g (V, ⟨Y, ω⟩)
        ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) ∂(fieldHaar n) := by
  have : SigmaFinite (coarseLabelMeasure R.labels.μ R.params.side) :=
    (f.labelShapes R.labels.Ω R.labels.μ R.params.side).1
  unfold imageMeasure; rw [lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun V => ?_; rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun Y _ => ?_
  exact lintegral_map (hg.comp (measurable_prodMk_left (x := V))) (MeasurableFibres.measurable_sigmaMk Y)
private def withImage (ψ : TorusField n × CoarseState R n → ENNReal) (H : CaseIntegrand R n) : CaseIntegrand R n :=
  fun z => ψ (stepImage R z.1 z.2) * H z

private theorem fillWeight_pair (q : CoarseState R n) (C : Finset (TorusSite n)) (V : TorusField n)
    (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) (W : TorusField (n * R.params.side)) (ν : q.unlabelled Yt → R.labels.Ω) :
    HullLocality.fillWeight q C V bad Yt b (W, ν) =
      if IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt ∧
          coarseStateOf R C (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = q then
        ENNReal.ofReal (stepWeight R C V (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b)
      else 0 := rfl

private theorem stateMass_eq_sum_marked (f : Hyps R n) (H : CaseIntegrand R n) (x : TorusField n × CoarseState R n) :
    stateMass H x = ∑ bad ∈ (markedBonds R (hotCoreSites R x.1)).powerset,
      ∑ Yt : Finset (TorusSite (n * R.params.side)), ∑ b : BaseChoice R.params.side n,
        configurationMassWith R (hotCoreSites R x.1) x.1 bad Yt b (fun W ωt => H ((W, ⟨Yt, ωt⟩), b, x.1, bad)) x.2 := by
  have hok : R.params.side ∣ n ∧ 64 ≤ n :=
    ⟨f.side_dvd, le_trans (le_trans (by norm_num) f.wellPosed.admissible.n₀_ge) f.n₀_le⟩
  unfold stateMass
  rw [← Finset.sum_subset (Finset.subset_univ (markedBonds R (hotCoreSites R x.1)).powerset)
    fun bad _ hbad => Finset.sum_eq_zero fun Yt _ => Finset.sum_eq_zero fun b _ => by
      have he : ¬ bad ⊆ markedBonds R (hotCoreSites R x.1) := fun h => hbad (Finset.mem_powerset.mpr h)
      simp only [ShapeMass.stateMass, weighted, stepOutcomeDensity, markLaw, if_pos hok, if_neg he,
        mul_zero, ENNReal.ofReal_zero, zero_mul, ite_self, lintegral_zero]]
  refine Finset.sum_congr rfl fun bad hbad => Finset.sum_congr rfl fun Yt _ => Finset.sum_congr rfl fun b _ => ?_
  unfold ShapeMass.stateMass configurationMassWith
  simp only [fillWeight_pair, ite_mul, zero_mul]
  refine lintegral_congr fun W => lintegral_congr fun ν => ?_
  split_ifs with hh
  · have hlabel := f.wellPosed.hasExpansions.2.nonneg _ (IsBlockTorusSide.of_coarse_floor f.n₀_le)
      _ _ (x.2.fillLabels Yt ν) hh.1
    simp only [weighted, if_pos hh.1, stepOutcomeDensity, markLaw, if_pos hok, if_pos (Finset.mem_powerset.mp hbad),
      _root_.YangMills.SharedProofs.stepWeight_eq, ← ENNReal.ofReal_mul hlabel, mul_assoc]
  · rfl
/-- On a fibre the image factor is constant.  Measurability of the filled
weight permits arbitrary nonnegative multipliers, including infinity. -/
private theorem stateMass_withImage (f : Hyps R n) (hH : Measurable H) {ψ : TorusField n × CoarseState R n → ENNReal}
    (x : TorusField n × CoarseState R n) : stateMass (withImage ψ H) x = ψ x * stateMass H x := by
  simp only [stateMass_eq_sum_marked f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bad _ => Finset.sum_congr rfl fun Yt _ => Finset.sum_congr rfl fun b _ => ?_
  have hw := HullLocality.measurable_fillWeight f.weightMeasurable f.wellPosed f.n₀_le
    x.2 (hotCoreSites R x.1) x.1 bad Yt b
  have hp : Measurable (fun p : TorusField (n * R.params.side) × (x.2.unlabelled Yt → R.labels.Ω) =>
      HullLocality.fillWeight x.2 (hotCoreSites R x.1) x.1 bad Yt b p *
        H (((HullLocality.fill x.2 Yt p).1, ⟨Yt, (HullLocality.fill x.2 Yt p).2⟩), b, x.1, bad)) :=
    hw.mul ((hH.comp (FreeEnergiesOfTheFlow.measurable_caseInput R (n := n) bad Yt b)).comp
      (measurable_const.prodMk (HullLocality.measurable_fill x.2 Yt)))
  unfold configurationMassWith
  erw [← lintegral_const_mul (ψ x) (hp.lintegral_prod_right'
    (ν := Measure.pi fun _ : x.2.unlabelled Yt => R.labels.μ))]
  refine lintegral_congr fun W => ?_
  erw [← lintegral_const_mul (ψ x) (hp.comp (measurable_prodMk_left (x := W)))]
  refine lintegral_congr fun ν => ?_
  simp only [Function.comp_apply, withImage, stepImage, fillWeight_pair, HullLocality.fill]
  split_ifs with h
  · rw [h.2, (rfl : ((x.1, x.2) : TorusField n × CoarseState R n) = x)]; ring
  · rw [zero_mul, zero_mul, mul_zero]
private theorem mul_lintegral_image_eq (f : Hyps R n) (hH : Measurable H) {A : Type} [MeasurableSpace A]
    (μ : Measure A) {st : A → StepCaseState R (n * R.params.side)} (hst : Measurable st) {Z : ENNReal}
    (hD : HasStateDensity R n Z μ st) {ψ : TorusField n × CoarseState R n → ENNReal} (hψ : Measurable ψ) :
    Z * ∫⁻ u, ψ (stepImage R (st u.1) u.2) * H (st u.1, u.2) ∂(stepJointLaw R n μ st) =
    ∫⁻ x, ψ x * stateMass H x ∂(imageMeasure R n) := by
  have hW : Measurable (withImage ψ H) := (hψ.comp (FreeEnergiesOfTheFlow.measurable_stepImage R (n := n))).mul hH
  have hp : Measurable fun u : A × StepOutcome R.params n => ((st u.1, u.2) : CaseInput R n) :=
    (hst.comp measurable_fst).prodMk measurable_snd
  have hd := density_measurable f
  have hs : ∫⁻ u, withImage ψ H (st u.1, u.2) ∂(stepJointLaw R n μ st) =
      ∫⁻ a, outcomeMean (withImage ψ H) (st a) ∂μ := by
    unfold stepJointLaw; erw [lintegral_withDensity_eq_lintegral_mul _ (hd.comp hp) (hW.comp hp)]
    exact lintegral_prod _ (((hd.mul hW).comp hp).aemeasurable)
  change Z * ∫⁻ u, withImage ψ H (st u.1, u.2) ∂(stepJointLaw R n μ st) = _
  have hm' : Measurable (outcomeMean (withImage ψ H)) :=
    (hd.mul hW).lintegral_prod_right' (ν := stepReferenceMeasure R.params n)
  rw [hs, hD _ hm', lintegral_hull_eq f hW]; simp_rw [stateMass_withImage f hH]
  exact (lintegral_imageMeasure f (hψ.mul (stateMass_measurable f hH))).symm
-- Means
private def unitIntegrand : CaseIntegrand R n := fun _ => 1
private theorem unitIntegrand_measurable : Measurable (unitIntegrand (R := R) (n := n)) := measurable_const
private theorem stateMass_unit_eq (f : Hyps R n) (x : TorusField n × CoarseState R n) :
    stateMass unitIntegrand x = coarseStateMass R (hotCoreSites R x.1) x.1 x.2 := by
  rw [stateMass_eq_sum_marked f]
  simp only [coarseStateMass, configurationMassWith, unitIntegrand, mul_one, configurationMass,
    fillWeight_pair]
private theorem stateMass_le {c : ENNReal} (f : Hyps R n) (h : ∀ z, H z ≤ c) (x : TorusField n × CoarseState R n) :
    stateMass H x ≤ c * stateMass unitIntegrand x := by
  rw [stateMass_eq_sum_marked f, stateMass_unit_eq f, mul_comm c]; simp only [coarseStateMass, Finset.sum_mul]
  exact Finset.sum_le_sum fun bad _ => Finset.sum_le_sum fun Yt _ => Finset.sum_le_sum fun b _ =>
    configurationMassWith_le_mul_configurationMass f.weightMeasurable f.wellPosed f.n₀_le x.2 _
      (fun W ω => h ((W, ⟨Yt, ω⟩), b, x.1, bad))
private def massRatio (H : CaseIntegrand R n) (x : TorusField n × CoarseState R n) : ENNReal :=
  stateMass H x / stateMass unitIntegrand x
private theorem stateMass_eq_massRatio_mul (f : Hyps R n) {x : TorusField n × CoarseState R n}
    (hx : stateMass unitIntegrand x ≠ ⊤) : stateMass H x = massRatio H x * stateMass unitIntegrand x := by
  if h0 : stateMass unitIntegrand x = 0 then ?pos else exact (ENNReal.div_mul_cancel h0 hx).symm
  · rw [h0, mul_zero]
    exact le_antisymm ((stateMass_le (H := H) (c := ⊤) f (fun _ => le_top) x).trans_eq (by rw [h0, mul_zero])) zero_le
private theorem setLIntegral_preimage_eq {α : Type} [MeasurableSpace α] {ν : Measure α}
    {t : α → TorusField n × CoarseState R n} (ht : Measurable t) {S : Set (TorusField n × CoarseState R n)}
    (hS : MeasurableSet S) (g : α → ENNReal) :
    ∫⁻ u in t ⁻¹' S, g u ∂ν = ∫⁻ u, S.indicator (fun _ => 1) (t u) * g u ∂ν := by
  rw [← lintegral_indicator (ht hS)]
  exact lintegral_congr fun u => by simp [Set.indicator, Set.mem_preimage, ite_mul]
end
-- Final
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem stageMassStep (hs : StepTransitionDensityBounds)
    (hw : ConfigurationWeightMeasurable) (hl : CoarseLabelMeasureByShapes) : StageMassStep := by
  intro ℓ T β s n _ hR hn hd hcoin hst c ih G hG
  have f : Hyps (T.stage s).toStepSetup n := ⟨hs, hw, hR, hn, hcoin s n, hl, hd⟩
  have key := mul_lintegral_image_eq f unitIntegrand_measurable
    (markedSampleLaw T β s (n * ℓ.side)) hst (Z := c) ih hG
  have hm : Measurable (fun x => G x * stateMass unitIntegrand x) :=
    hG.mul (stateMass_measurable f unitIntegrand_measurable)
  rw [stepJointLaw_stage, lintegral_imageMeasure f hm] at key
  simp only [stateMass_unit_eq f] at key; simpa only [unitIntegrand, mul_one] using! key
private def asReal (F : TorusField n → CaseFunction R n) (x : CaseInput R n) : ℝ :=
  F x.2.2.1 x.1.1 x.1.2.1 x.1.2.2 x.2.2.2 x.2.1
private theorem massRatio_sub_eq_caseMean (f : Hyps R n) {F : TorusField n → CaseFunction R n} {B : ℝ}
    (hF : Measurable (asReal F)) (hB : ∀ u, |asReal F u| ≤ B) (x : TorusField n × CoarseState R n) :
    (massRatio (fun u => ENNReal.ofReal (asReal F u)) x).toReal -
        (massRatio (fun u => ENNReal.ofReal (-asReal F u)) x).toReal =
      caseMean R (hotCoreSites R x.1) x.1 x.2 (F x.1) := by
  by_cases hx : stateMass unitIntegrand x = ⊤
  · have hx' := (stateMass_unit_eq f x).symm.trans hx
    simp only [massRatio, hx, ENNReal.div_top, caseMean, coarseStateWeight, hx',
      ENNReal.toReal_top, ENNReal.toReal_zero, sub_zero, div_zero]
  let G : GasGround R n := ⟨∅, hotCoreSites R x.1, x.1, x.2⟩
  have mass (H : CaseIntegrand R n) : stateMass H x =
      G.caseMass ∅ (fun W Yt ω bad b => H ((W, ⟨Yt, ω⟩), b, x.1, bad)) := by
    rw [stateMass_eq_sum_marked f, GasGround.caseMass_empty_eq]
    refine Finset.sum_congr rfl fun bad _ => Finset.sum_congr rfl fun Yt _ => Finset.sum_congr rfl fun b _ => ?_
    unfold configurationMassWith GasGround.caseIntegral GasGround.caseIntegrand
    refine lintegral_congr fun W => lintegral_congr fun ν => ?_; dsimp only [G]
    simp only [fillWeight_pair, ite_mul, zero_mul]
    split_ifs <;> first | exact mul_comm _ _ | rfl
  have hfin : coarseStateMass R G.cut G.coarse G.state ≠ ⊤ := by rwa [stateMass_unit_eq f] at hx
  have hint := boundedCaseFunctionIntegrable f.weightMeasurable R f.wellPosed n f.n₀_le
    G.cut G.coarse G.state hfin (F x.1) B
    (fun Yt bad b => (hF.comp (FreeEnergiesOfTheFlow.measurable_caseInput R (n := n) bad Yt b)).comp (measurable_const.prodMk measurable_id))
    (fun W Yt ω bad b => hB ((W, ⟨Yt, ω⟩), b, x.1, bad))
  unfold caseMean coarseStateWeight massRatio
  rw [stateMass_unit_eq f, ENNReal.toReal_div, ENNReal.toReal_div, ← sub_div]
  congr 1; rw [mass, mass]
  exact (CaseMeanProof.caseIntegral_eq_parts G (F x.1) f.wellPosed.hasExpansions
    (IsBlockTorusSide.of_coarse_floor f.n₀_le) f.wellPosed.isCutoff hint).2.2.symm
end ConditionalMean
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.ResponseInTheExpansion
open StepSettings TorusLumps TorusFields StepCosts WeightedResponses WeightedResponses.ConditionalMean
open ClusterExpansionOfAStep (ConfigurationWeightMeasurable)
private theorem condExp_eq_caseMean_step {ℓ : TorusLumps.StepParameters} (hs' : StepTransitionDensityBounds)
    (hw : ConfigurationWeightMeasurable) (hl : CoarseLabelMeasureByShapes) (hBo : StageStatesMeasurableStatement)
    (T : StageTower ℓ) (β : ℝ) (s n : ℕ) [NeZero n] (hmark : T.MarksMeasurable)
    (hR : (T.stage s).toStepSetup.IsWellPosed) (hn : ℓ.n₀ ≤ n) (hd : ℓ.side ∣ n)
    (hp1 : IsProbabilityMeasure (markedSampleLaw T β (s + 1) n)) {Z : ENNReal} (hZ0 : Z ≠ 0) (hZt : Z ≠ ⊤)
    (hD : HasStateDensity (T.stage s).toStepSetup n Z (markedSampleLaw T β s (n * ℓ.side))
      (stageState T s (n * ℓ.side)))
    : FreeEnergies.BoundedCaseMeansAt T β s n := by
  intro F hm hb
  classical
  obtain ⟨B, hC⟩ := hb
  let R := (T.stage s).toStepSetup; let A := MarkedSample ℓ s (n * ℓ.side)
  let st := stageState T s (n * ℓ.side); let μ := markedSampleLaw T β s (n * ℓ.side)
  have hst : Measurable (stageState T s (n * ℓ.side)) := hBo ℓ hR.admissible T s (n * ℓ.side)
  have heval : FreeEnergies.caseLift T s n F = fun u =>
      FreeEnergies.caseOnState T s n F (stageState T s (n * ℓ.side) u.1, u.2) := funext fun u => by
    unfold FreeEnergies.caseLift FreeEnergies.caseOnState
    rw [_root_.YangMills.Construction.FreeEnergies.stageState_fst]
  refine ⟨heval.symm ▸ hm.comp ((hst.comp measurable_fst).prodMk measurable_snd), ?_⟩
  have hlaw := stepJointLaw_stage T β s n
  have hfin : IsFiniteMeasure (stepJointLaw (T.stage s).toStepSetup n (markedSampleLaw T β s (n * ℓ.side))
      (stageState T s (n * ℓ.side))) := by
    rw [hlaw]; exact ⟨lt_of_eq_of_lt hp1.measure_univ ENNReal.one_lt_top⟩
  have f : Hyps R n := ⟨hs', hw, hR, hn, hmark s n, hl, hd⟩; let m := stepJointLaw R n μ st
  let img (u : A × StepOutcome R.params n) := stepImage R (st u.1) u.2
  have h0 : Measurable fun u : A × StepOutcome R.params n => (st u.1, u.2) :=
    (hst.comp measurable_fst).prodMk measurable_snd
  have ht : Measurable img := (FreeEnergiesOfTheFlow.measurable_stepImage R (n := n)).comp h0
  have hmass := mul_lintegral_image_eq f unitIntegrand_measurable μ hst hD (ψ := fun _ => 1) measurable_const
  simp only [one_mul, unitIntegrand, lintegral_one] at hmass
  have hfin' := ae_lt_top (stateMass_measurable f unitIntegrand_measurable)
    (hmass.symm.trans_ne (ENNReal.mul_ne_top hZt (measure_ne_top _ _)))
  let obs (H : CaseIntegrand R n) (u : A × StepOutcome R.params n) := H (st u.1, u.2)
  -- Disintegrate a nonnegative observable once, then subtract its two signed parts.
  have positive (H : CaseIntegrand R n) (hm : Measurable H)
      (hb : ∀ z, H z ≤ ENNReal.ofReal B) : Integrable (fun u => (obs H u).toReal) m ∧
      m[fun u => (obs H u).toReal | MeasurableSpace.comap img inferInstance] =ᵐ[m] fun u => (massRatio H (img u)).toReal := by
    have hobs : Measurable (obs H) := hm.comp h0
    have hr : Measurable (massRatio H) := (stateMass_measurable f hm).div (stateMass_measurable f unitIntegrand_measurable)
    have bounded {g : A × StepOutcome R.params n → ENNReal} (hg : Measurable g)
        (h : ∀ u, g u ≤ ENNReal.ofReal B) : Integrable (fun u => (g u).toReal) m ∧ ∀ u, g u < ⊤ := by
      refine ⟨Integrable.of_bound hg.ennreal_toReal.aestronglyMeasurable (ENNReal.ofReal B).toReal
        (ae_of_all _ fun u => ?_), fun u => (h u).trans_lt ENNReal.ofReal_lt_top⟩
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h u)
    obtain ⟨hi, ht₁⟩ := bounded hobs fun _ => hb _
    obtain ⟨hj, ht₂⟩ := bounded (hr.comp ht) fun u => ENNReal.div_le_of_le_mul (stateMass_le f hb (img u))
    refine ⟨hi, (ae_eq_condExp_of_forall_setIntegral_eq ht.comap_le hi (fun s _ _ => hj.integrableOn) ?_ ?_).symm⟩
    · rintro _ ⟨S, hS, rfl⟩ -
      rw [integral_toReal (hr.comp ht).aemeasurable (ae_of_all _ ht₂),
        integral_toReal hobs.aemeasurable (ae_of_all _ ht₁)]
      apply congrArg ENNReal.toReal; rw [setLIntegral_preimage_eq ht hS, setLIntegral_preimage_eq ht hS]
      refine (ENNReal.mul_right_inj hZ0 hZt).1 ?_
      have hψ : Measurable (S.indicator fun _ => (1 : ENNReal)) := measurable_const.indicator hS
      have h1 := mul_lintegral_image_eq f hm μ hst hD hψ
      have h2 := mul_lintegral_image_eq f unitIntegrand_measurable μ hst hD (hψ.mul hr)
      simp only [unitIntegrand, Pi.mul_apply, mul_one] at h2
      refine h2.trans (Eq.trans (lintegral_congr_ae ?_) h1.symm)
      filter_upwards [hfin'] with x hx
      rw [stateMass_eq_massRatio_mul (H := H) f hx.ne, mul_assoc]
    · exact ((hr.comp (comap_measurable img)).ennreal_toReal.stronglyMeasurable).aestronglyMeasurable
  let ff := FreeEnergies.caseOnState T s n F
  obtain ⟨ip, ep⟩ := positive (fun z => ENNReal.ofReal (ff z)) hm.ennreal_ofReal
    (fun z => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC z)))
  obtain ⟨im, em⟩ := positive (fun z => ENNReal.ofReal (-ff z)) hm.neg.ennreal_ofReal
    (fun z => ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hC z)))
  have eq : (fun u : A × StepOutcome R.params n => ff (st u.1, u.2)) =
      (fun u => (obs (fun z => ENNReal.ofReal (ff z)) u).toReal) -
      (fun u => (obs (fun z => ENNReal.ofReal (-ff z)) u).toReal) := funext fun u => by
    simp only [Pi.sub_apply, obs, ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]
  rw [heval, ← hlaw]; change m[(fun u => ff (st u.1, u.2)) | MeasurableSpace.comap img inferInstance] =ᵐ[m] _
  rw [eq]; refine (condExp_sub ip im (MeasurableSpace.comap img inferInstance)).trans ((ep.sub em).trans ?_)
  exact Filter.Eventually.of_forall fun u => massRatio_sub_eq_caseMean f (F := F) hm hC (img u)
theorem conditionalMeanIsCaseMean (hs' : StepTransitionDensityBounds)
    (hw : ConfigurationWeightMeasurable) (hl : CoarseLabelMeasureByShapes)
    (hDn : StageDensity.stageStateDensityStatement) (hBo : StageStatesMeasurableStatement)
    (hTw : MarkedChainFacts) (hCh : ChainIsProbabilityLaw) :
    conditionalMeanIsCaseMeanStatement := fun a ha => by
  obtain ⟨L₀, rt₀, hrt, h⟩ := hDn a ha; refine ⟨L₀, rt₀, hrt, fun L hL hL₀ Tb hTa hTL hTd hTr => ?_⟩
  obtain ⟨y₀, h2⟩ := h L hL hL₀ Tb hTa hTL hTd hTr
  refine ⟨y₀, fun y hy hret hrow T β s n _ hstand hcut hmark hR hside hd F hm hb => ?_⟩
  have hadm : (Tb.stepParameters y).Admissible := hR.admissible
  have hden := h2 y hy hret hrow T β s (n * (Tb.stepParameters y).side) hstand hmark hside
  have hp1 := (hTw (Tb.stepParameters y) hadm hadm.depth_lt T hcut hmark β (fun _ => 0) (s + 1) n).1
  have hpos := (hCh (Tb.stepParameters y) hadm hadm.depth_lt β (fun _ => 0) s (n * (Tb.stepParameters y).side)).1
  have hLpos : 0 < (Tb.stepParameters y).side := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn : (Tb.stepParameters y).n₀ ≤ n := by
    have := hside.2; rw [mul_comm] at this; exact Nat.le_of_mul_le_mul_right this hLpos
  exact condExp_eq_caseMean_step hs' hw hl hBo T β s n hmark hR hn hd hp1
    (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top hden F hm hb
end YangMills.Construction.ResponseInTheExpansion
end
