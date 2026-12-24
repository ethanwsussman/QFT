import YangMills.Flow.FreeEnergy.ConditionalMeans
section
open MeasureTheory
namespace YangMills.Construction.CellWindows
open TorusLumps TorusFields StepSettings WeightedResponses BlockAverages LumpContours RenormalizationStepParameters StepCosts
theorem _root_.YangMills.SharedProofs.measurableSet_hotCoreSites_eq (R : StepSetup) (n : ℕ) [NeZero n] (a : Finset (TorusSite n)) :
    MeasurableSet {V : TorusField n | hotCoreSites R V = a} :=
  MeasurableFibres.measurableSet_predicate (torusHotSites R.params) (FreeEnergiesOfTheFlow.measurableSet_torusHotSites_eq R.params n)
    (fun H => thickening (2 * R.nextRange) H = a)
end YangMills.Construction.CellWindows
open scoped unitInterval
namespace YangMills.Construction.CellWindows.SampleChainMeasurability
open TorusFields StepSettings TorusLumps StepCosts RenormalizationStepParameters WeightedResponses BlockAverages LumpContours
open scoped Classical
variable {R : StepSetup} {n : ℕ} [NeZero n]
private theorem bondMark_eq_sum_markLaw (hdvd : R.params.side ∣ n) (hn : 64 ≤ n) {C : Finset (TorusSite n)}
    {b : TorusBond (n * R.params.side)} (hb : b ∈ markedBonds R C) {V : TorusField n} (hV : hotCoreSites R V = C)
    (W : TorusField (n * R.params.side)) :
    bondMark R V W b = ∑ t ∈ ((markedBonds R C).erase b).powerset, markLaw R W V t := by
  have hterm (t) (ht : t ∈ ((markedBonds R C).erase b).powerset) : markLaw R W V t =
      bondMark R V W b * ∏ b' ∈ (markedBonds R C).erase b,
        (if b' ∈ t then 1 - bondMark R V W b' else bondMark R V W b') := by
    have hts : t ⊆ (markedBonds R C).erase b := Finset.mem_powerset.mp ht
    have hbt : b ∉ t := fun h => (Finset.mem_erase.mp (hts h)).1 rfl
    have hsub : t ⊆ markedBonds R C := hts.trans (Finset.erase_subset _ _)
    unfold markLaw; rw [if_pos ⟨hdvd, hn⟩, hV, if_pos hsub]; unfold markProduct
    rw [← Finset.mul_prod_erase _ _ hb]; simp only [if_neg hbt]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ClusterExpansionOfAStep.ColdGasIdentity.sum_powerset_prod_complement_eq_one _ (bondMark R V W), mul_one]
theorem measurable_of_markLaw_compare {X : Type} [MeasurableSpace X]
    (hdvd : R.params.side ∣ n) (hn : 64 ≤ n) (hlaw : R.HasMeasurableMarkLaw n)
    {W : X → TorusField (n * R.params.side)} {V : X → TorusField n} (hp : Measurable fun x => (W x, V x))
    (hhot : ∀ C, MeasurableSet {x | hotCoreSites R (V x) = C})
    {noise : X → TorusBond (n * R.params.side) → I} (hnoise : Measurable noise) (compare : ℝ → ℝ → Prop)
    (hcompare : ∀ {m u : X → ℝ}, Measurable m → Measurable u → MeasurableSet {x | compare (m x) (u x)})
    {bad : X → BondSet (n * R.params.side)} (hbad : ∀ x (b : TorusBond (n * R.params.side)),
      b ∈ (show Finset (TorusBond (n * R.params.side)) from bad x) ↔
        b ∈ markedBonds R (hotCoreSites R (V x)) ∧ compare (bondMark R (V x) (W x) b) (noise x b : ℝ)) :
    Measurable bad := by
  have : Countable (BondSet (n * R.params.side)) := inferInstanceAs (Countable (Finset (TorusBond (n * R.params.side))))
  have hs (t : Finset (TorusBond (n * R.params.side))) : Measurable fun x => markLaw R (W x) (V x) t := Measurable.comp
      (g := fun p : TorusField (n * R.params.side) × TorusField n => markLaw R p.1 p.2 t)
      (f := fun x => (W x, V x)) (hlaw t) hp
  let marginal (C : Finset (TorusSite n)) (b : TorusBond (n * R.params.side)) (x : X) :=
    ∑ t ∈ ((markedBonds R C).erase b).powerset, markLaw R (W x) (V x) t
  let keep C b x := compare (marginal C b x) (noise x b : ℝ)
  let G : Finset (TorusSite n) → X → BondSet (n * R.params.side) :=
    fun C x => (markedBonds R C).filter (fun b => keep C b x)
  have hsum (C : Finset (TorusSite n)) (b : TorusBond (n * R.params.side)) : Measurable (marginal C b) :=
    Finset.measurable_sum _ fun t _ => hs t
  have hcoord (b : TorusBond (n * R.params.side)) : Measurable fun x => (noise x b : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply b).comp hnoise)
  have hG (C) : Measurable (G C) := measurable_to_countable' fun a =>
    MeasurableFibres.measurableSet_filter_eq (markedBonds R C) (keep C)
      (fun b => hcompare (m := marginal C b) (u := fun x => (noise x b : ℝ)) (hsum C b) (hcoord b)) _ a
  have hfun (x : X) : bad x = G (hotCoreSites R (V x)) x := Finset.ext fun b => by
    dsimp only [G, keep]; rw [hbad x b, Finset.mem_filter]
    exact and_congr_right fun hb => Eq.to_iff (congrArg (fun v : ℝ => compare v (noise x b : ℝ))
      (bondMark_eq_sum_markLaw (R := R) (n := n) hdvd hn hb rfl (W x)))
  exact (funext hfun).symm ▸
    MeasurableFibres.measurable_of_countable_fibres (fun x => hotCoreSites R (V x)) hhot G hG
end YangMills.Construction.CellWindows.SampleChainMeasurability
end
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal Quaternion
namespace YangMills.Construction.CellWindows
open StepSettings StepCosts RenormalizationStepParameters TorusFields TorusLumps TorusContours TopLevelSites WeightedResponses
  BlockAverages LumpContours ColdStepAtMirrorFrames
namespace SampleChainLaw
-- Abstract
private theorem lintegral_count_eq_sum {α : Type} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    (f : α → ℝ≥0∞) : ∫⁻ a, f a ∂(Measure.count : Measure α) = ∑ a, f a := by rw [lintegral_count, tsum_fintype]
theorem lintegral_three_stages {U V₀ W₀ Bc Fl Bd : Type} [MeasurableSpace U] [MeasurableSpace V₀]
    [MeasurableSpace W₀] [MeasurableSpace Bc] [MeasurableSpace Fl] [MeasurableSpace Bd] [Fintype Bc] [Fintype Bd]
    [MeasurableSingletonClass Bc] [MeasurableSingletonClass Bd]
    (P₁ : Measure U) (P₂ : Measure V₀) (P₃ : Measure W₀) (H : Measure Fl) [SFinite P₂] [SFinite P₃] [SFinite H]
    (B : U → Bc) (Fd : Bc → V₀ → Fl) (C : Fl → W₀ → Bd) (pb : Bc → ℝ≥0∞) (k : Bc → Fl → ℝ≥0∞) (c : Fl → Bd → ℝ≥0∞)
    (hdraw : Measurable fun ξ : U × V₀ × W₀ => ((B ξ.1, Fd (B ξ.1) ξ.2.1, C (Fd (B ξ.1) ξ.2.1) ξ.2.2) : Bc × Fl × Bd))
    (hk : ∀ b, Measurable (k b)) (hc : ∀ bad, Measurable fun x => c x bad)
    (hB : ∀ G : Bc → ℝ≥0∞, ∫⁻ u, G (B u) ∂P₁ = ∑ b, G b * pb b)
    (hFd : ∀ b (G : Fl → ℝ≥0∞), Measurable G → ∫⁻ v, G (Fd b v) ∂P₂ = ∫⁻ x, G x * k b x ∂H)
    (hC : ∀ x (G : Bd → ℝ≥0∞), ∫⁻ w, G (C x w) ∂P₃ = ∑ bad, G bad * c x bad)
    (F : Bc × Fl × Bd → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ξ, F (B ξ.1, Fd (B ξ.1) ξ.2.1, C (Fd (B ξ.1) ξ.2.1) ξ.2.2) ∂(P₁.prod (P₂.prod P₃)) =
      ∫⁻ d, F d * (pb d.1 * k d.1 d.2.1 * c d.2.1 d.2.2)
        ∂((Measure.count : Measure Bc).prod (H.prod (Measure.count : Measure Bd))) := by
  have hm : Measurable fun ξ : U × V₀ × W₀ => F (B ξ.1, Fd (B ξ.1) ξ.2.1, C (Fd (B ξ.1) ξ.2.1) ξ.2.2) := hF.comp hdraw
  have hsl (b : Bc) (bad : Bd) : Measurable fun x : Fl => F (b, x, bad) :=
    hF.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  let Gv : Bc → Fl → ℝ≥0∞ := fun b x => ∑ bad, F (b, x, bad) * c x bad
  have hGv (b) : Measurable (Gv b) := Finset.measurable_sum _ fun bad _ => (hsl b bad).mul (hc bad)
  let Gb : Bc → ℝ≥0∞ := fun b => ∫⁻ x, Gv b x * k b x ∂H
  have inner (u) : ∫⁻ q : V₀ × W₀, F (B u, Fd (B u) q.1, C (Fd (B u) q.1) q.2) ∂(P₂.prod P₃) = Gb (B u) := by
    rw [lintegral_prod _ (show Measurable fun q : V₀ × W₀ => F (B u, Fd (B u) q.1, C (Fd (B u) q.1) q.2) from
      hm.comp measurable_prodMk_left).aemeasurable]
    have e (v) : ∫⁻ w, F (B u, Fd (B u) v, C (Fd (B u) v) w) ∂P₃ = Gv (B u) (Fd (B u) v) :=
      hC (Fd (B u) v) fun bad => F (B u, Fd (B u) v, bad)
    exact (lintegral_congr e).trans (hFd (B u) (Gv (B u)) (hGv _))
  have hden : Measurable fun d : Bc × Fl × Bd => pb d.1 * k d.1 d.2.1 * c d.2.1 d.2.2 := by
    refine measurable_from_prod_countable_right fun b => ?_
    exact measurable_from_prod_countable_left fun bad => ((hk b).const_mul (pb b)).mul (hc bad)
  have hall : Measurable fun d : Bc × Fl × Bd => F d * (pb d.1 * k d.1 d.2.1 * c d.2.1 d.2.2) := hF.mul hden
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hall.aemeasurable, lintegral_count_eq_sum]
  refine (lintegral_congr fun u => inner u).trans ?_
  rw [hB Gb]; refine Finset.sum_congr rfl fun b _ => ?_
  have hmb : Measurable fun y : Fl × Bd => F (b, y) * (pb b * k b y.1 * c y.1 y.2) := hall.comp measurable_prodMk_left
  rw [lintegral_prod _ hmb.aemeasurable]
  have e (x) : ∫⁻ bad, F (b, x, bad) * (pb b * k b x * c x bad) ∂(Measure.count : Measure Bd) =
      Gv b x * k b x * pb b := by
    rw [lintegral_count_eq_sum]; simp only [Gv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun bad _ => by ring
  refine Eq.trans ?_ (lintegral_congr e).symm
  exact (lintegral_mul_const (μ := H) (pb b) (f := fun x => Gv b x * k b x) ((hGv b).mul (hk b))).symm
theorem lintegral_comp_of_fintype {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (P : Measure Ω) (f : Ω → α) (hf : Measurable f) (p : α → ℝ≥0∞)
    (hp : ∀ a, P (f ⁻¹' {a}) = p a) (G : α → ℝ≥0∞) : ∫⁻ ω, G (f ω) ∂P = ∑ a, G a * p a := by
  rw [← lintegral_map (measurable_of_countable G : Measurable G) hf, lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [Measure.map_apply hf (measurableSet_singleton a), hp]
theorem markedLinks_closed_mass (R : StepSetup) {n : ℕ} [NeZero n]
    (hc : IsCutoff R.ballRadius R.barrierFn) (hg : R.params.side ∣ n ∧ 64 ≤ n)
    (W : TorusField (n * R.params.side)) (V : TorusField n)
    (draw : (TorusBond (n * R.params.side) → I) → Finset (TorusBond (n * R.params.side)))
    (hdraw : ∀ w b, b ∈ draw w ↔ b ∈ markedBonds R (hotCoreSites R V) ∧ bondMark R V W b ≤ (w b : ℝ))
    (bad : Finset (TorusBond (n * R.params.side))) :
    (Measure.pi fun _ : TorusBond (n * R.params.side) => (volume : Measure I)) (draw ⁻¹' {bad}) =
      ENNReal.ofReal (markLaw R W V bad) := by
  classical
  set Mk := markedBonds R (hotCoreSites R V) with hMk
  have hbd (b : TorusBond (n * R.params.side)) : 0 ≤ bondMark R V W b ∧ bondMark R V W b ≤ 1 :=
    hc.cutoffFactor_nonneg_le_one (norm_nonneg _)
  let mI : TorusBond (n * R.params.side) → I := fun b => ⟨bondMark R V W b, (hbd b).1, (hbd b).2⟩
  rw [markLaw, if_pos hg]; by_cases hsub : bad ⊆ Mk
  · let A : TorusBond (n * R.params.side) → Set I := fun b =>
      if b ∈ Mk then (if b ∈ bad then Set.Ici (mI b) else Set.Iio (mI b))
      else Set.univ
    have e : draw ⁻¹' {bad} = Set.univ.pi A := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Set.mem_pi, Set.mem_univ, true_imp_iff]
      refine forall_congr' fun b => ?_; rw [hdraw]
      by_cases hb : b ∈ Mk
      · by_cases hbb : b ∈ bad <;> simp [A, hb, hbb, mI, not_le] <;> rfl
      · have hbb : b ∉ bad := fun h => hb (hsub h); simp [A, hb, hbb]
    rw [e, Measure.pi_pi, if_pos hsub, markProduct, ENNReal.ofReal_prod_of_nonneg]
    · have h1 (b : TorusBond (n * R.params.side)) : (volume : Measure I) (A b) =
          if b ∈ Mk then ENNReal.ofReal
            (if b ∈ bad then 1 - bondMark R V W b else bondMark R V W b) else 1 := by
        by_cases hb : b ∈ Mk
        · by_cases hbb : b ∈ bad <;> simp [A, hb, hbb, unitInterval.volume_Ici, unitInterval.volume_Iio, mI]
        · simp [A, hb]
      simp only [h1]; rw [Finset.prod_ite_mem Finset.univ, Finset.univ_inter]
    · intro b _; have := hbd b
      split_ifs <;> linarith [this.1, this.2]
  · suffices hempty : draw ⁻¹' {bad} = ∅ by rw [hempty, measure_empty, if_neg hsub, ENNReal.ofReal_zero]
    ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro rfl; exact hsub fun b hb => ((hdraw w b).mp hb).1
section Step
variable {R : StepSetup} {n : ℕ} [NeZero n]
noncomputable def linkKernel (R : StepSetup) (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n)
    (c : TorusBond n) (g : UnitQuaternion) : ℝ :=
  kernelOfElement R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W) b c g
theorem measurable_linkKernel (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n)
    (c : TorusBond n) : Measurable (linkKernel R W b c) :=
  (continuous_kernelOfElement R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W) b c).measurable
theorem lintegral_independent_links {n : ℕ} [NeZero n] (draw : TorusBond n → I → UnitQuaternion)
    (k : TorusBond n → UnitQuaternion → ℝ≥0∞) (hb : ∀ c, Measurable (draw c)) (hk : ∀ c, Measurable (k c))
    (hmap : ∀ c, (volume : Measure I).map (draw c) = haarUnit.withDensity (k c)) (G : TorusField n → ℝ≥0∞)
    (hG : Measurable G) : ∫⁻ v, G (fun x i => draw (x, i) (v (x, i))) ∂(Measure.pi fun _ : TorusBond n =>
    (volume : Measure I)) = ∫⁻ V, G V * ∏ c : TorusBond n, k c (V c.1 c.2) ∂(fieldHaar n) := by
  haveI : ∀ c, IsProbabilityMeasure (haarUnit.withDensity (k c)) := fun c => by rw [← hmap c]; infer_instance
  have hdraw := measurePreserving_pi (α := fun _ : TorusBond n => I) (β := fun _ => UnitQuaternion)
    (fun _ => volume) (fun c => haarUnit.withDensity (k c)) (f := draw) fun c => ⟨hb c, hmap c⟩
  have hPi : Measurable fun f : TorusBond n → UnitQuaternion => ∏ c, k c (f c) :=
    Finset.measurable_prod _ fun c _ => (hk c).comp (measurable_pi_apply c)
  have hGc := hG.comp (MeasurableEquiv.curry (TorusSite n) (Fin 4) UnitQuaternion).measurable
  refine (hdraw.lintegral_comp hGc).trans ?_
  rw [FiniteProductMeasures.pi_withDensity_eq (X := fun _ : TorusBond n => UnitQuaternion)
    (fun _ => haarUnit) k hk, lintegral_withDensity_eq_lintegral_mul _ hPi hGc]
  have hcur' := (FiniteProductMeasures.measurePreserving_uncurry (fun (_ : TorusSite n) (_ : Fin 4) => haarUnit)).symm
  change _ = ∫⁻ V, G V * ∏ c : TorusBond n, k c (V c.1 c.2) ∂Measure.pi (fun _ : TorusSite n => Measure.pi fun _ : Fin 4 => haarUnit)
  rw [← hcur'.map_eq, lintegral_map_equiv]; refine lintegral_congr fun f => ?_
  rw [Pi.mul_apply, mul_comm]; rfl

theorem stepOutcomeDensity_eq_prod (W : TorusField (n * R.params.side)) (e : StepOutcome R.params n) :
    ENNReal.ofReal (stepOutcomeDensity R W e) = ENNReal.ofReal (baseLaw (R := R) W e.1) * (∏ c : TorusBond n,
    ENNReal.ofReal (linkKernel R W e.1 c (e.2.1 c.1 c.2))) * ENNReal.ofReal (markLaw R W e.2.1 e.2.2) := by
  have hB := ClusterExpansionOfAStep.SmoothOffHull.baseLaw_nonneg_of_field (R := R) W e.1
  have hk (c : TorusBond n) : 0 ≤ linkKernel R W e.1 c (e.2.1 c.1 c.2) :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  unfold linkKernel at hk ⊢
  rw [stepOutcomeDensity, ResponseInTheExpansion.StepMeanOfStates.stepTransitionDensity_eq (R := R), prod_bondKernel_eq,
    ENNReal.ofReal_mul (mul_nonneg hB (Finset.prod_nonneg fun c _ => hk c)),
    ENNReal.ofReal_mul hB, ENNReal.ofReal_prod_of_nonneg fun c _ => hk c]
end Step
-- Chain
variable {ℓ : TorusLumps.StepParameters}
theorem measurable_append_draw {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {s n : ℕ} (g : A × B → MarkedSample ℓ s (n * ℓ.side)) (draw : TorusField (n * ℓ.side) → C → StepOutcome ℓ n)
    (hg : Measurable g) (hd : Measurable fun p : TorusField (n * ℓ.side) × C => draw p.1 p.2) :
    Measurable fun p : A × B × C => (g (p.1, p.2.1), draw (topField ℓ s (n * ℓ.side) (g (p.1, p.2.1))) p.2.2) :=
  by
    have h : Measurable fun p : A × B × C => g (p.1, p.2.1) :=
      hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have ht := (MarkedSample.measurable_topField ℓ s (n * ℓ.side)).comp h
    exact h.prodMk (hd.comp (ht.prodMk (measurable_snd.comp measurable_snd)))

theorem map_append_draw {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (T : StageTower ℓ) (β : ℝ) {s n : ℕ} [NeZero n] (μ : Measure A) (N : Measure B) (St : Measure C)
    [SFinite μ] [SFinite N] [SFinite St] (g : A × B → MarkedSample ℓ s (n * ℓ.side))
    (draw : TorusField (n * ℓ.side) → C → StepOutcome ℓ n)
    (hg : Measurable g) (hd : Measurable fun p : TorusField (n * ℓ.side) × C => draw p.1 p.2)
    (hprev : (μ.prod N).map g = markedSampleLaw T β s (n * ℓ.side))
    (hS : StepTransitionDensityBounds) (hB : (T.stage s).toStepSetup.HasMeasurableMarkLaw n)
    (hstep : ∀ W (F : StepOutcome ℓ n → ℝ≥0∞), Measurable F →
      ∫⁻ ξ, F (draw W ξ) ∂St = ∫⁻ e, F e * ENNReal.ofReal (stepOutcomeDensity (T.stage s).toStepSetup W e)
        ∂(stepReferenceMeasure ℓ n)) :
    (μ.prod (N.prod St)).map (fun p : A × B × C =>
      (g (p.1, p.2.1), draw (topField ℓ s (n * ℓ.side) (g (p.1, p.2.1))) p.2.2)) = markedSampleLaw T β (s + 1) n := by
  let w (u : MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n) :=
    ENNReal.ofReal (stepOutcomeDensity (T.stage s).toStepSetup (topField ℓ s (n * ℓ.side) u.1) u.2)
  have hw : Measurable w := ((WeightedResponses.measurable_stepOutcomeDensity _ hS hB).comp
    (((MarkedSample.measurable_topField ℓ s (n * ℓ.side)).comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have hf := measurable_append_draw g draw hg hd
  change _ = ((markedSampleLaw T β s (n * ℓ.side)).prod (stepReferenceMeasure ℓ n)).withDensity w
  rw [← hprev]; refine Measure.ext_of_lintegral _ fun F hF => ?_
  erw [lintegral_map hF hf, ← Measure.prodAssoc_prod, lintegral_map_equiv,
    lintegral_prod _ ((hF.comp hf).comp MeasurableEquiv.prodAssoc.measurable).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hF, mul_comm w, lintegral_prod _ (hF.mul hw).aemeasurable,
    lintegral_map ((hF.mul hw).lintegral_prod_right' (ν := stepReferenceMeasure ℓ n)) hg]
  exact lintegral_congr fun p =>
    hstep (topField ℓ s (n * ℓ.side) (g p)) (fun e => F (g p, e)) (hF.comp measurable_prodMk_left)
end SampleChainLaw
end YangMills.Construction.CellWindows
