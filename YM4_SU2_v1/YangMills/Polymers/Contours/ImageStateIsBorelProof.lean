import YangMills.Polymers.Contours.MassOfASetting
import YangMills.Polymers.Contours.MirrorOfABox
import YangMills.Polymers.Contours.AttachedClustersOfAStep
namespace YangMills.Construction.ShareMeasurability
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.ColdChain
open YangMills.Construction.HoledShares YangMills.Construction.StepCosts
def LevelShareOffHotMeasurable : Prop := ∀ (ℓ : StepParameters) (δ lam ρA σA cg : ℝ) (N : ℕ → ℝ), ℓ.Admissible →
    ColdChainConstants ℓ.coupling δ ℓ.side lam ρA σA cg N →
    ℓ.threshold ≤ σA → ∀ (t n : ℕ) [NeZero n], IsBlockTorusSide ℓ n → ∀ Y : TorusSite n,
      Measurable fun V : TorusField n => levelShare ℓ.coupling ℓ.side (t + 1) (coldRegion ℓ V) Y V
end YangMills.Construction.ShareMeasurability
open MeasureTheory
namespace YangMills.Construction.ClusterExpansionOfAStep
theorem measurableSet_setOf_isHullState (ℓ : TorusLumps.StepParameters) {n : ℕ} [NeZero n] (r : ℕ)
    (Y : Finset (TorusFields.TorusSite n)) :
    MeasurableSet {V : TorusFields.TorusField n | TorusLumps.IsHullState ℓ r V Y} := by
  classical
  exact TorusLumps.measurableSet_hotLumpPredicate ℓ n fun H =>
    TorusLumps.thickening (2 * r) (H.biUnion id) ⊆ Y ∧ ∀ X ∈ TorusLumps.chainComponents r Y, ∃ l ∈ H, (l ∩ X).Nonempty

theorem stepColdBounds {T : RenormalizationStepParameters.ParameterAssignment} {y : ℝ} {R : StepSettings.StepSetup}
    (hT : T.Admissible) (htab : R.OnParameters T y) :
    ColdChain.ColdChainConstants R.params.coupling T.δ₁ R.params.side T.lam R.anchorRadius T.σA T.cg T.N ∧
      R.params.threshold ≤ T.σA := by
  rw [htab.params_eq, htab.anchorRadius_eq]
  exact ⟨hT.chain, show T.threshold ≤ T.σA by linarith [hT.σ_le, hT.σ_pos]⟩

theorem stepFrameBounds {R : StepSettings.StepSetup} {n : ℕ} (hR : R.IsWellPosed)
    (hn : TorusLumps.IsBlockTorusSide R.params n) : 16 ≤ R.frameReach ∧ 64 ≤ n ∧ R.frameReach ≤ R.nextRange / 2 ∧
      (¬ 4 * R.frameReach + 5 < n → n / 2 ≤ R.nextRange / 2) := by
  have hr : 2 ^ 40 ≤ R.range := (Nat.le_mul_of_pos_right _ hR.admissible.L_odd.pos).trans hR.range_ge_side
  have hnext := hR.range_le
  have hn' := hR.admissible.n₀_ge.trans hn.coarse_floor
  unfold StepSettings.StepSetup.frameReach; omega

end YangMills.Construction.ClusterExpansionOfAStep
open scoped Classical
namespace YangMills.Construction
open scoped Quaternion ENNReal
open TorusFields TorusLumps StepSettings StepCosts StepFrames StateMeasurability RenormalizationStepParameters ColdChain BlockAverages
  ColdStepAtMirrorFrames StepGas
namespace CoarseMeasurability
section
variable {R : StepSetup} {n : ℕ} [NeZero n]
noncomputable def labelsWithDefault (q : CoarseState R n) (Yt S : Finset (TorusSite (n * R.params.side)))
    (d : Yt → R.labels.Ω) (ν : S → R.labels.Ω) : Yt → R.labels.Ω := fun z =>
  getOrDefault (q.labelAt z) (if h : (z : TorusSite (n * R.params.side)) ∈ S then ν ⟨z, h⟩ else d z)
variable {α : Type} [MeasurableSpace α] {Y : Finset (TorusSite n)}
theorem measurable_labelsWithDefault {ω : α → Y → CoarseLabel R.labels.Ω R.params.side} (hω : Measurable ω)
    (Yt S : Finset (TorusSite (n * R.params.side))) (d : Yt → R.labels.Ω) {β : Type} [MeasurableSpace β]
    {f : β → α} (hf : Measurable f) {g : β → S → R.labels.Ω} (hg : Measurable g) :
    Measurable fun x => labelsWithDefault (⟨Y, ω (f x)⟩ : CoarseState R n) Yt S d (g x) := by
  refine measurable_pi_iff.mpr fun z => ?_; unfold labelsWithDefault
  have h1 := (measurable_labelAt (R := R) Y z).comp (hω.comp hf)
  have h2 : Measurable fun x => if h : (z : TorusSite (n * R.params.side)) ∈ S then g x ⟨z, h⟩ else d z := by
    split_ifs
    · exact (measurable_pi_apply _).comp hg
    · exact measurable_const
  exact measurable_getOrDefault.comp (h1.prodMk h2)
theorem measurable_blockConfigAt (C Z : Finset (TorusSite n)) {W : α → TorusField (n * R.params.side)}
    (hW : Measurable W) (Yt : Finset (TorusSite (n * R.params.side))) {lab : α → Yt → R.labels.Ω}
    (hlab : Measurable lab) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
    (y : TorusSite n) : Measurable fun a => blockConfigAt R C Z (W a) Yt (lab a) bad b y := by
  refine measurable_comap_iff.2 ?_
  refine measurable_const.prodMk (measurable_const.prodMk
    ((Measurable.of_eval fun o => ?_).prodMk (measurable_const.prodMk (Measurable.of_eval fun c => ?_))))
  · show Measurable fun a => (blockConfigAt R C Z (W a) Yt (lab a) bad b y).siteLabel o
    simp only [blockConfigAt]; split_ifs
    · exact measurable_inr.comp ((measurable_pi_apply _).comp hlab)
    · exact measurable_const
  · show Measurable fun a => (blockConfigAt R C Z (W a) Yt (lab a) bad b y).linkValue c
    simp only [blockConfigAt]; split_ifs
    · exact measurable_inr.comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hW))
    · exact measurable_const
theorem measurableSet_coarseStateOf_eq [StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side)]
    (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
    (Yt : Finset (TorusSite (n * R.params.side))) (Y : Finset (TorusSite n))
    {ω : α → Y → CoarseLabel R.labels.Ω R.params.side} (hω : Measurable ω)
    {W : α → TorusField (n * R.params.side)} (hW : Measurable W) {lab : α → Yt → R.labels.Ω} (hlab : Measurable lab) :
    MeasurableSet {a | coarseStateOf R C (W a) Yt (lab a) bad b = (⟨Y, ω a⟩ : CoarseState R n)} := by
  by_cases hY : coarseHull R.params.side R.range R.nextRange bad Yt C = Y
  · subst Y; simp only [coarseStateOf, Sigma.mk.injEq, heq_eq_eq, true_and]
    refine measurableSet_eq_fun (measurable_pi_iff.mpr fun y => ?_) hω
    split_ifs
    · exact measurable_inr.comp (measurable_blockConfigAt _ _ hW Yt hlab bad b _)
    · exact measurable_const
  · simp [coarseStateOf, Sigma.mk.injEq, hY]
theorem measurable_markProduct (hcut : IsCutoff R.ballRadius R.barrierFn) (hch : ChartCoordMeasurable)
    (C : Finset (TorusSite n)) {v : α → TorusField n} (hv : Measurable v)
    {W : α → TorusField (n * R.params.side)} (hW : Measurable W) (bad : Finset (TorusBond (n * R.params.side)))
    (hf : ∀ b ∈ markedBonds R C, MeasurableQuaternion fun a =>
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach (v a) b : imaginaryQuaternions) : ℍ[ℝ])) :
    Measurable fun a => markProduct R C (v a) (W a) bad :=
  ChartMarkMeasurability.measurable_product_of_marks (markedBonds R C) bad (fun a => bondMark R (v a) (W a))
    fun b hb => ChartMarkMeasurability.measurable_bondMark hcut hch hv hW b (hf b hb)
theorem measurable_baseLaw (hK : BondKernelBorel) (b : BaseChoice R.params.side n) :
    Measurable fun W : TorusField (n * R.params.side) => baseLaw (R := R) W b := by
  exact MeasurableFibres.measurable_of_countable_fibres _ (hK.bases R.params n)
    (fun A _ => if b ∈ A then 1 / (A.card : ℝ) else 0) fun _ => measurable_const
theorem measurable_stepWeight_on_hull (hK : BondKernelBorel) (hrow : R.HasExpansions)
    (hblock : IsBlockTorusSide R.params (n * R.params.side))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
    {v : α → TorusField n} (hv : Measurable v) {W : α → TorusField (n * R.params.side)} (hW : Measurable W)
    {l : α → Yt → R.labels.Ω} (hl : Measurable l) {M : α → ℝ} (hm : Measurable M) :
    Measurable fun a => if IsHullState R.params R.range (W a) Yt then
      R.labelWeight (n * R.params.side) (W a) Yt (l a) * baseLaw (R := R) (W a) b *
        (∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
          bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 (W a))
            (readAtLevel (stepBlockFrame R.params.side n) 1 (v a)) b c) * M a else 0 := by
  have hD := ((hrow.2.borel _ hblock Yt).1).comp (hW.prodMk hl); have hB := (measurable_baseLaw (R := R) hK b).comp hW
  have hk : Measurable fun a => ∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
      bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 (W a))
        (readAtLevel (stepBlockFrame R.params.side n) 1 (v a)) b c := by
    refine Finset.measurable_fun_prod _ fun c _ => ?_
    simpa only [Function.comp_def, fineLevelField, coarseLevelField] using!
      (hK.bond R.params R.coupling n b c).comp (hW.prodMk hv)
  convert ((hD.mul hB).mul hk).mul hm using 1; funext a
  by_cases hh : IsHullState R.params (clusterRange R.coupling) (W a) Yt <;>
    simp [StepSetup.range, Function.comp_def, hh]
theorem measurable_realMassIntegrand (hK : BondKernelBorel) (hch : ChartCoordMeasurable)
    (hrow : R.HasExpansions) (hcut : IsCutoff R.ballRadius R.barrierFn)
    (hblock : IsBlockTorusSide R.params (n * R.params.side)) [StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side)]
    (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
    {v : α → TorusField n} (hv : Measurable v) {ω : α → Y → CoarseLabel R.labels.Ω R.params.side} (hω : Measurable ω)
    {W : α → TorusField (n * R.params.side)} (hW : Measurable W) {l : α → Yt → R.labels.Ω} (hl : Measurable l)
    (hf : ∀ b ∈ markedBonds R C, MeasurableQuaternion fun a =>
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach (v a) b : imaginaryQuaternions) : ℍ[ℝ])) :
    Measurable fun x => if IsHullState R.params R.range (W x) Yt ∧
        coarseStateOf R C (W x) Yt (l x) bad b = ⟨Y, ω x⟩ then
      stepWeight R C (v x) (W x) Yt (l x) bad b else 0 := by
  have hw := measurable_stepWeight_on_hull hK hrow hblock Yt b hv hW hl (measurable_markProduct hcut hch C hv hW bad hf)
  convert hw.indicator (measurableSet_coarseStateOf_eq C bad b Yt Y hω hW hl) using 1
  funext x
  by_cases h : coarseStateOf R C (W x) Yt (l x) bad b = ⟨Y, ω x⟩ <;> simp [Set.indicator, stepWeight, h]
theorem measurable_fillLabels_of_fixed_sets {β : Type} [MeasurableSpace β] [Zero β]
    (Yt : Finset (TorusSite (n * R.params.side))) {ω : α → Y → CoarseLabel R.labels.Ω R.params.side} (hω : Measurable ω)
    (J : (S : Finset (TorusSite (n * R.params.side))) → ((S → R.labels.Ω) → β) → β)
    (hJ : ∀ (S : Finset (TorusSite (n * R.params.side))) (g : α × (S → R.labels.Ω) → β), Measurable g → Measurable fun a => J S (fun ν => g (a, ν)))
    (hzero : ∀ (S : Finset (TorusSite (n * R.params.side))), IsEmpty (S → R.labels.Ω) → ∀ g, J S g = 0)
    (F : α → (Yt → R.labels.Ω) → β)
    (hF : ∀ (S : Finset (TorusSite (n * R.params.side))) d, Measurable fun p : α × (S → R.labels.Ω) =>
      F p.1 (labelsWithDefault (⟨Y, ω p.1⟩ : CoarseState R n) Yt S d p.2)) :
    Measurable fun a => J (CoarseState.unlabelled (⟨Y, ω a⟩ : CoarseState R n) Yt)
      (fun ν => F a (CoarseState.fillLabels (⟨Y, ω a⟩ : CoarseState R n) Yt ν)) := by
  by_cases hne : Nonempty (Yt → R.labels.Ω)
  · obtain ⟨d⟩ := hne
    have hs : MeasurableSet ({Sum.inl ()} : Set (WithNone R.labels.Ω)) := by
      rw [← Set.image_singleton (f := Sum.inl)]; exact (measurableSet_singleton ()).inl_image
    refine MeasurableFibres.measurable_of_eqOn_fibres (fun a => CoarseState.unlabelled (⟨Y, ω a⟩ : CoarseState R n) Yt)
      (MeasurableFibres.measurableSet_filter_eq Yt
        (fun z a => CoarseState.labelAt (⟨Y, ω a⟩ : CoarseState R n) z = Sum.inl ())
        (fun z => ((measurable_labelAt (R := R) Y z).comp hω) hs) (fun _ => inferInstance)) fun a => ?_
    refine ⟨_, hJ (CoarseState.unlabelled (⟨Y, ω a⟩ : CoarseState R n) Yt) _ (hF _ d), fun x hx => ?_⟩
    generalize CoarseState.unlabelled (⟨Y, ω a⟩ : CoarseState R n) Yt = S at hx ⊢; subst S
    simp only [StateMeasurability.fillLabels_apply_or_default _ Yt d]; rfl
  · convert (measurable_const : Measurable fun _ : α => (0 : β)) using 2 with a
    exact hzero _ ⟨fun ν => hne ⟨CoarseState.fillLabels (⟨Y, ω a⟩ : CoarseState R n) Yt ν⟩⟩ _
theorem measurable_massTerm (hK : BondKernelBorel) (hch : ChartCoordMeasurable)
    (hrow : R.HasExpansions) (hfit : R.params.Admissible) (hcut : IsCutoff R.ballRadius R.barrierFn)
    (hblock : IsBlockTorusSide R.params (n * R.params.side)) [StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side)]
    (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
    {v : α → TorusField n} (hv : Measurable v) {ω : α → Y → CoarseLabel R.labels.Ω R.params.side} (hω : Measurable ω)
    (hf : ∀ b ∈ markedBonds R C, MeasurableQuaternion fun a =>
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach (v a) b : imaginaryQuaternions) : ℍ[ℝ])) :
    Measurable fun a => ClusterExpansionOfAStep.configurationMass R C (v a) bad Yt b ⟨Y, ω a⟩ := by
  let F (p : α × TorusField (n * R.params.side)) (l : Yt → R.labels.Ω) : ℝ≥0∞ :=
    let q : CoarseState R n := ⟨Y, ω p.1⟩
    let W := q.fieldWithStoredLinks p.2
    if IsHullState R.params R.range W Yt ∧ coarseStateOf R C W Yt l bad b = q then
      ENNReal.ofReal (stepWeight R C (v p.1) W Yt l bad b) else 0
  have hi := CoarseMeasurability.measurable_fillLabels_of_fixed_sets (β := ℝ≥0∞) Yt
    (ω := fun p : α × TorusField (n * R.params.side) => ω p.1) (hω.comp measurable_fst)
    (fun S g => ∫⁻ ν, g ν ∂(Measure.pi fun _ : S => R.labels.μ)) (fun S g hg => hg.lintegral_prod_right')
    (fun S hempty g => by simp [Measure.eq_zero_of_isEmpty (Measure.pi fun _ : S => R.labels.μ)]) F
    (fun S d => by
      have hA : Measurable fun p : (α × TorusField (n * R.params.side)) × (S → R.labels.Ω) => p.1.1 :=
        measurable_fst.comp measurable_fst
      have hW := (measurable_fieldWithStoredLinks (R := R) Y).comp
        ((hω.comp hA).prodMk (measurable_snd.comp measurable_fst))
      have hm := measurable_realMassIntegrand hK hch hrow hcut hblock C bad Yt b
        (hv.comp hA) (hω.comp hA) hW (measurable_labelsWithDefault hω Yt S d hA measurable_snd)
        (fun b hb => by
          have hq := hf b hb; unfold MeasurableQuaternion at hq
          exact (hq.comp hA))
      convert hm.ennreal_ofReal using 1
      funext p
      simp only [F, Function.comp_apply, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero])
  exact hi.lintegral_prod_right' (ν := fieldHaar (n * R.params.side))
end
section
variable {R : StepSetup} {n : ℕ} [NeZero n]
attribute [local instance] quaternionBorel quaternionBorelSpace
theorem measurableQuaternion_of_continuousOn {s : Set (TorusField n)} {f : TorusField n → ℍ[ℝ]}
    (hf : ContinuousOn f s) {α : Type} [MeasurableSpace α] {v : α → TorusField n} (hv : Measurable v)
    (hs : ∀ a, v a ∈ s) : MeasurableQuaternion fun a => f (v a) := by
  exact (continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp (hv.subtype_mk (h := hs))
theorem continuousOn_frameCoord_on_core (hfr : continuousOn_frameCoord_of_cold)
    {δ lam σA cg : ℝ} {N : ℕ → ℝ} (hfit : R.params.Admissible) (hLn : R.params.side ∣ n)
    (hch : ColdChainConstants R.params.coupling δ R.params.side lam R.anchorRadius σA cg N)
    (hσ : R.params.threshold ≤ σA) (hm : 16 ≤ R.frameReach) (hn : 64 ≤ n) (hm2 : R.frameReach ≤ 2 * R.nextRange)
    (hsm : ¬ 4 * R.frameReach + 5 < n → n / 2 ≤ 2 * R.nextRange)
    (C : Finset (TorusSite n)) (b : TorusBond (n * R.params.side)) (hb : b ∈ markedBonds R C) :
    ContinuousOn (fun V : TorusField n =>
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach V b : imaginaryQuaternions) : ℍ[ℝ]))
      {V | hotCoreSites R V = C} := by
  have hb' := Finset.mem_filter.mp hb
  refine (hfr R.params δ lam R.anchorRadius σA cg N hfit hch hσ R.depth R.frameReach n
    hm hn b hb'.1 _ hm2 hsm).mono fun V (hV : hotCoreSites R V = C) x μ ν hlt hbox => ?_
  by_contra! hs; have hbase := base_mem_plaquetteVertices x μ ν
  have hz := mem_torusHotSites_of_mem_plaquetteVertices hfit hLn hlt hs hbase; apply hb'.2
  rw [← hV]; exact (mem_thickening _ _ _).mpr ⟨x, hz, hbox x hbase⟩
end
theorem continuousOn_frameCoord_of_hotCoreSites (hfr : continuousOn_frameCoord_of_cold)
    {T : ParameterAssignment} (hT : T.Admissible) {y : ℝ} {R : StepSetup} (hOn : R.OnParameters T y)
    (hS : R.IsWellPosed) {n : ℕ} [NeZero n] (hn : IsBlockTorusSide R.params n) (C : Finset (TorusSite n))
    (b : TorusBond (n * R.params.side)) (hb : b ∈ markedBonds R C) :
    ContinuousOn (fun V : TorusField n =>
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach V b : imaginaryQuaternions) : ℍ[ℝ]))
      {V | hotCoreSites R V = C} := by
  obtain ⟨hchain, hσA⟩ := ClusterExpansionOfAStep.stepColdBounds hT hOn
  obtain ⟨hm16, n64, hm, hsm⟩ := ClusterExpansionOfAStep.stepFrameBounds hS hn
  exact continuousOn_frameCoord_on_core hfr hS.admissible hn.1 hchain hσA hm16 n64
    (by omega) (fun hs => by have := hsm hs; omega) C b hb
theorem measurable_by_hotCore {R : StepSetup} {n : ℕ} [NeZero n]
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {v : α → TorusField n} (hv : Measurable v)
    (hfit : R.params.Admissible) (hdvd : R.params.side ∣ n)
    (hcont : ∀ C b, b ∈ markedBonds R C → ContinuousOn (fun V : TorusField n =>
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach V b : imaginaryQuaternions) : ℍ[ℝ]))
      {V | hotCoreSites R V = C})
    (F : Finset (TorusSite n) → α → β)
    (hF : ∀ C, Measurable (fun a : {p : α | hotCoreSites R (v p) = C} => v a.1) →
      (∀ b ∈ markedBonds R C, MeasurableQuaternion fun a : {p : α | hotCoreSites R (v p) = C} =>
        ((frameCoord R.params R.anchorRadius R.depth R.frameReach (v a.1) b : imaginaryQuaternions) : ℍ[ℝ])) →
      Measurable (fun a : {p : α | hotCoreSites R (v p) = C} => F C a.1)) :
    Measurable fun p => F (hotCoreSites R (v p)) p := by
  refine measurable_of_countable_cover (fun C : Finset (TorusSite n) => {p : α | hotCoreSites R (v p) = C})
    (fun C => hv (TorusLumps.measurableSet_hotLumpPredicate R.params n fun H => thickening (2 * R.nextRange) (H.biUnion id) = C))
    (fun p => ⟨_, rfl⟩) fun C => ?_
  have hsub : Measurable (fun a : {p : α | hotCoreSites R (v p) = C} => v a.1) := hv.comp measurable_subtype_coe
  have e : (fun a : {p : α | hotCoreSites R (v p) = C} => F (hotCoreSites R (v a.1)) a.1) =
      fun a => F C a.1 := funext fun a => congrArg (fun D => F D a.1) a.2
  rw [e]; exact hF C hsub fun b hb => measurableQuaternion_of_continuousOn (hcont C b hb) hsub fun a => a.2

theorem measurable_coarseWeight_on_hull (hK : BondKernelBorel) (hch : ChartCoordMeasurable)
    (hfr : continuousOn_frameCoord_of_cold) (hlb : CoarseLabelMeasureByShapes)
    {T : ParameterAssignment} (hT : T.Admissible) {y : ℝ} {R : StepSetup} (hOn : R.OnParameters T y)
    (hS : R.IsWellPosed) {n : ℕ} [NeZero n] (hn : IsBlockTorusSide R.params n) (Y : Finset (TorusSite n)) :
    Measurable fun p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) =>
      if IsHullState R.params R.nextRange p.1 Y then coarseWeightExpansion R n p.1 Y p.2 else 0 := by
  have hfit := hS.admissible
  have : StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side) :=
    (hlb R.labels.Ω R.labels.μ R.params.side).2.1 inferInstance
  have hmass : Measurable fun p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) =>
      coarseStateMass R (hotCoreSites R p.1) p.1 (⟨Y, p.2⟩ : CoarseState R n) := by
    refine measurable_by_hotCore measurable_fst hfit hn.1 (continuousOn_frameCoord_of_hotCoreSites hfr hT hOn hS hn)
      (fun C p => coarseStateMass R C p.1 (⟨Y, p.2⟩ : CoarseState R n)) fun C hv hfq => ?_
    refine Finset.measurable_fun_sum _ fun bad _ => Finset.measurable_fun_sum _ fun Yt _ =>
      Finset.measurable_fun_sum _ fun b _ => ?_
    exact measurable_massTerm hK hch hS.hasExpansions hfit hS.isCutoff hn.mul_side C bad Yt b
      hv (measurable_snd.comp measurable_subtype_coe) hfq
  simp only [coarseWeightExpansion, dif_neg (NeZero.ne n)]
  exact Measurable.ite (measurable_fst (ClusterExpansionOfAStep.measurableSet_setOf_isHullState R.params R.nextRange Y))
    (ENNReal.measurable_toReal.comp hmass) measurable_const
theorem coarseWeightExpansionMeasurable_holds (hK : BondKernelBorel) (hch : ChartCoordMeasurable)
    (hfr : continuousOn_frameCoord_of_cold) (hlb : CoarseLabelMeasureByShapes) : CoarseWeightExpansionMeasurable :=
  fun T hT => ⟨0, fun _ _ _ hOn hS _ _ hn Y => measurable_coarseWeight_on_hull hK hch hfr hlb hT hOn hS hn Y⟩
end CoarseMeasurability
end YangMills.Construction
