import YangMills.Polymers.Contours.FitsOfASetting
import YangMills.Polymers.Contours.HaarOfFieldsIsKept
import YangMills.Polymers.Contours.LeastLogOfTheGroup
import YangMills.Polymers.Contours.ImageStateKeepsTranslationsProof
namespace YangMills.Construction.TorusLumps
open scoped Quaternion
open BlockAverages LumpContours TorusContours TorusFields
namespace KernelGauge
variable {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters} {n : ℕ} [NeZero n]
theorem fineLevelField_gaugeTransform (G : TorusSite (n * ℓ.side) → UnitQuaternion) (W : TorusField (n * ℓ.side)) :
    fineLevelField ℓ n (TorusFields.gaugeTransform G W) = BlockAverages.gaugeTransform
    (fun x => G (toTorusSite (n * ℓ.side) x)) (fineLevelField ℓ n W) := SettingFits.readAtLevel_gaugeTransform
    (F := stepBlockFrame ℓ.side n) (j := 0) TorusContours.stepBlockFrame_period_zero G W
theorem fineHotLumps_gaugeTransform (γ : (stepBlockFrame ℓ.side n).Site 0 → UnitQuaternion)
    (W : (stepBlockFrame ℓ.side n).GaugeField 0) :
    fineHotLumps ℓ (BlockAverages.gaugeTransform γ W) = fineHotLumps ℓ W := by
  simp only [fineHotLumps, LumpContours.hotLumps, GaugeFixing.plaquetteDefect_gaugeTransform]
/-- Both the kernel and its score depend only on these two scalar invariants. -/
noncomputable def bondScalar (f : ℝ → ℝ → ℝ) (m : ℍ[ℝ]) (V : UnitQuaternion) : ℝ :=
  f ‖m‖ (m * ((V⁻¹ : UnitQuaternion) : ℍ[ℝ])).re
theorem observable_mul_mul_inv (f : ℝ → ℝ → ℝ) (m : ℍ[ℝ]) (u v V : UnitQuaternion) :
    bondScalar f ((u : ℍ[ℝ]) * m * ((v⁻¹ : UnitQuaternion) : ℍ[ℝ])) (u * V * v⁻¹) = bondScalar f m V := by
  have hn : ‖(u : ℍ[ℝ]) * m * ((v⁻¹ : UnitQuaternion) : ℍ[ℝ])‖ = ‖m‖ := by
    simp only [norm_mul, BlockAverages.norm_coe_unitQuaternion, one_mul, mul_one]
  have hr := GaugedChains.norm_sub_re_conj u v m V; rw [hn, sub_right_inj] at hr
  unfold bondScalar; rw [hn, hr]
noncomputable def bondObservable (ℓ : StepParameters) (f : ℝ → ℝ → ℝ) (W : (stepBlockFrame ℓ.side n).GaugeField 0)
    (V : (stepBlockFrame ℓ.side n).GaugeField 1) (b : (stepBlockFrame ℓ.side n).Cell →
    (stepBlockFrame ℓ.side n).Site 0) (c : (stepBlockFrame ℓ.side n).Cell × Fin 4) : ℝ :=
  bondScalar f (contourMean ℓ.baseDepth (fineHotLumps ℓ W) b W c) (V c.1 c.2)
theorem bondObservable_gauge (f : ℝ → ℝ → ℝ) (hfit : ℓ.Admissible)
    (g : TorusSite n → UnitQuaternion) (W : TorusField (n * ℓ.side)) (V : TorusField n)
    (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
    (hb : b ∈ baseChoices ℓ (fineLevelField ℓ n W)) (c : (stepBlockFrame ℓ.side n).Cell × Fin 4) :
    bondObservable ℓ f (fineLevelField ℓ n (TorusFields.gaugeTransform (blockConstantGauge ℓ.side g) W))
      (coarseLevelField ℓ n (TorusFields.gaugeTransform g V)) b c =
    bondObservable ℓ f (fineLevelField ℓ n W) (coarseLevelField ℓ n V) b c := by
  have hL : 1 ≤ ℓ.side := by have := hfit.L_ge; omega
  have hfine := fineLevelField_gaugeTransform (ℓ := ℓ) (blockConstantGauge ℓ.side g) W
  have hisb : IsBaseChoice ℓ.baseDepth (fineHotLumps ℓ (fineLevelField ℓ n W)) b := by
    classical
    exact (Finset.mem_filter.mp hb).2
  have hcoarse := SettingFits.readAtLevel_gaugeTransform (F := stepBlockFrame ℓ.side n) (j := 1)
    TorusContours.stepBlockFrame_period_one g V
  have hγ (y : (stepBlockFrame ℓ.side n).Cell) :
      blockConstantGauge ℓ.side g (toTorusSite (n * ℓ.side) (b y)) = g (toTorusSite n y) := by
    obtain ⟨z, hz, he⟩ := exists_centredCube_of_isBaseChoice (F := stepBlockFrame ℓ.side n) hL hisb y
    rw [he]; exact congrArg g (parentBlock_siteAtOffset y hz)
  unfold coarseLevelField bondObservable; rw [hfine, hcoarse, fineHotLumps_gaugeTransform]
  erw [TorusContours.contourMean_gaugeTransform (F := stepBlockFrame ℓ.side n), hγ, hγ]
  exact observable_mul_mul_inv _ _ _ _ _
end KernelGauge
open KernelGauge in
theorem KernelGaugeInvariance.holds : KernelGaugeInvariance := by
  intro ℓ hfit n _ g W V
  have hfine := _root_.YangMills.Construction.TorusLumps.KernelGauge.fineLevelField_gaugeTransform (ℓ := ℓ) (blockConstantGauge ℓ.side g) W
  have hlumps : fineHotLumps ℓ (fineLevelField ℓ n (TorusFields.gaugeTransform (blockConstantGauge ℓ.side g) W)) =
      fineHotLumps ℓ (fineLevelField ℓ n W) :=
    hfine.symm ▸ _root_.YangMills.Construction.TorusLumps.KernelGauge.fineHotLumps_gaugeTransform _ _
  have hbases : baseChoices ℓ (fineLevelField ℓ n (TorusFields.gaugeTransform (blockConstantGauge ℓ.side g) W)) =
      baseChoices ℓ (fineLevelField ℓ n W) := by rw [baseChoices_eq, baseChoices_eq, hlumps]
  refine ⟨hlumps, hbases, fun x => ?_⟩
  have hk (b) (hb : b ∈ baseChoices ℓ (fineLevelField ℓ n W)) (c : (stepBlockFrame ℓ.side n).Cell × Fin 4) :
    bondKernel ℓ x (fineLevelField ℓ n (TorusFields.gaugeTransform (blockConstantGauge ℓ.side g) W))
    (coarseLevelField ℓ n (TorusFields.gaugeTransform g V)) b c = bondKernel ℓ x
    (fineLevelField ℓ n W) (coarseLevelField ℓ n V) b c := bondObservable_gauge
    (fun r q => Real.exp (ℓ.coupling * x * q) / partitionFn (ℓ.coupling * x * r)) hfit g W V b hb c
  refine ⟨hk, ?_⟩; unfold averagedKernel; rw [hbases]
  exact congrArg (fun t => (1 / ((baseChoices ℓ (fineLevelField ℓ n W)).card : ℝ)) * t)
    (Finset.sum_congr rfl fun b hb => Finset.prod_congr rfl fun c _ => hk b hb c)
end YangMills.Construction.TorusLumps
open scoped Classical
namespace YangMills.Construction.ClusterExpansionOfAStep
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Quaternion
open MeasureTheory Set
open BlockAverages LumpContours ColdStepAtMirrorFrames GaugeFixing TorusContours TorusFields TorusLumps
  StepSettings StepCosts StepFrames StepMarks QuaternionLog BlockPlaces TopLevelSites FieldHaar
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem fieldWithStoredLinks_gaugeTransform (q : CoarseState R n) (g : TorusSite n → UnitQuaternion)
    (W : TorusField (n * R.params.side)) : (q.gaugeTransform g).fieldWithStoredLinks
        (TorusFields.gaugeTransform (blockConstantGauge R.params.side g) W) =
      TorusFields.gaugeTransform (blockConstantGauge R.params.side g) (q.fieldWithStoredLinks W) := by
  funext x i; have hst := markAt_gaugeTransform q g (parentBlock R.params.side x)
  rcases h : q.markAt (parentBlock R.params.side x) with ⟨⟩ | s
  · simp only [CoarseState.fieldWithStoredLinks, hst, h, Option.map_none, TorusFields.gaugeTransform]
  · simp only [CoarseState.fieldWithStoredLinks, hst, h, Option.map_some, gaugeOnCoarseState,
      TorusFields.gaugeTransform, blockSite_parentBlock_siteOffset x]
    rcases hf : s.linkValue (siteOffset x, i) with ⟨⟩ | w <;> simp
def FitsWithin (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side))) : Prop :=
  q.labelSet ⊆ Yt ∧ ∀ z ∈ q.labelSet, ∀ u ∈ Yt, _root_.YangMills.Construction.TorusFields.supDist u z ≤ 1 → u ∈ q.labelSet
theorem fitsWithin_coarseStateOf (hL : R.params.side ≤ 6 * R.range) (C : Finset (TorusSite n))
    (F : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (L : Yt → R.labels.Ω)
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) :
    FitsWithin (coarseStateOf R C F Yt L bad b) Yt := by
  have hmem : ∀ {u}, u ∈ (coarseStateOf R C F Yt L bad b).labelSet ↔ u ∈ Yt ∧ parentBlock R.params.side u ∈
    storedBlocks R.params.side R.range bad Yt C := mem_labelSet_coarseStateOf C F Yt L bad b
  refine ⟨fun z hz => (hmem.mp hz).1, fun z hz u hu hd => ?_⟩; obtain ⟨h1, h2⟩ := hmem.mp hz
  have hθ := mem_attachedSites_of_parentBlock_mem R.range bad Yt C hL
    (Finset.mem_union_left _ (Finset.mem_union_right _ h1)) h2
  have hLp : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne _)
  exact hmem.mpr ⟨hu, parentBlock_mem_storedBlocks_of_near R.range bad Yt C hθ (by omega)⟩
theorem coarseStateOf_gaugeTransform (hL : R.params.side ≤ 6 * R.range) (C : Finset (TorusSite n)) (g : TorusSite n →
    UnitQuaternion) (F : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side)))
    (L : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) :
    coarseStateOf R C (TorusFields.gaugeTransform (blockConstantGauge R.params.side g) F) Yt (R.labels.act Yt
    (blockConstantGauge R.params.side g) L) bad b = (coarseStateOf R C F Yt L bad b).gaugeTransform g := by
  refine coarseState_ext _ _ rfl fun y => ?_
  rw [markAt_gaugeTransform, markAt_coarseStateOf, markAt_coarseStateOf]
  by_cases hy : y ∈ storedBlocks R.params.side R.range bad Yt C
  · simp only [if_pos hy, Option.map_some, Option.some.injEq]
    set q := coarseStateOf R C F Yt L bad b with hq
    refine blockConfig_ext rfl rfl ?_ rfl ?_ <;> funext o
    · simp only [blockConfigAt, gaugeOnCoarseState]
      have hfit : FitsWithin q Yt := fitsWithin_coarseStateOf hL C F Yt L bad b
      by_cases hz : blockSite y o ∈ Yt
      · have hzq : blockSite y o ∈ q.labelSet :=
          (mem_labelSet_coarseStateOf C F Yt L bad b).mpr ⟨hz, by rwa [parentBlock_blockSite]⟩
        rw [dif_pos hz, dif_pos hzq]; congr 1
        exact R.labels.act_local Yt q.labelSet _ _ _ _ _ hz hzq (fun _ _ => rfl)
          (fun u hu => ⟨fun h => hfit.2 _ hzq u h hu, fun h => hfit.1 h⟩)
          (fun u h1 h2 _ => (labeling_coarseStateOf C F Yt L bad b u h1 h2).symm)
      · have hzq : blockSite y o ∉ q.labelSet := fun h => hz (hfit.1 h); rw [dif_neg hz, dif_neg hzq, dif_neg hz]
    · simp only [blockConfigAt, gaugeOnCoarseState]
      by_cases h : parentBlock R.params.side
          (blockSite (L := R.params.side) y o.1 + TorusFields.unitStep (n * R.params.side) o.2) ∈
          storedBlocks R.params.side R.range bad Yt C
      · simp only [if_pos h]; rfl
      · simp only [if_neg h]
  · rw [if_neg hy, if_neg hy]; rfl
theorem cutoffFactor_minimalLog_conj {ρ : ℝ} {p : ℝ → ℝ} (hρ : ρ ≤ 1) (u Γ Γ' : UnitQuaternion)
    (f f' : imaginaryQuaternions)
    (hf : (f' : ℍ[ℝ]) = (u : ℍ[ℝ]) * (f : ℍ[ℝ]) * ((u⁻¹ : UnitQuaternion) : ℍ[ℝ])) (hs : ‖(f : ℍ[ℝ])‖ ≤ 1)
    (he : Γ' = u * Γ * u⁻¹) : cutoffFactor ρ p ‖((minimalLog Γ' : imaginaryQuaternions) : ℍ[ℝ]) - (f' : ℍ[ℝ])‖ =
      cutoffFactor ρ p ‖((minimalLog Γ : imaginaryQuaternions) : ℍ[ℝ]) - (f : ℍ[ℝ])‖ := by
  subst Γ'
  if hΓ : Γ = -1 then ?pos else rw [coe_minimalLog_conj u Γ hΓ, hf, ← sub_mul, ← mul_sub, norm_conj_unit]
  · have hc : u * Γ * u⁻¹ = -1 := by rw [hΓ]; simp
    have hs' : ‖(f' : ℍ[ℝ])‖ ≤ 1 := by rwa [hf, norm_conj_unit]
    have hzero (a : ℍ[ℝ]) (ha : ‖a‖ ≤ 1) :
        cutoffFactor ρ p ‖((minimalLog (-1 : UnitQuaternion) : imaginaryQuaternions) : ℍ[ℝ]) - a‖ = 0 := by
      have h1 := norm_sub_norm_le ((minimalLog (-1 : UnitQuaternion) : imaginaryQuaternions) : ℍ[ℝ]) a
      rw [norm_minimalLog_neg_one] at h1; unfold cutoffFactor
      exact if_neg (by linarith [Real.pi_gt_three])
    rw [hc, hΓ, hzero _ hs', hzero _ hs]
theorem bondMark_gaugeTransform_of_stepSituation (hfit : R.params.Admissible)
    (hrf : RangesAdmissible R.range R.nextRange) (hF : R.ColdChainFits) (hfr : FrameCovariance)
    {S C : Finset (TorusSite n)} {s : ℝ} (V : TorusField n)
    (hsit : IsStepSituation R.params R.nextRange V S C s) (g : TorusSite n → UnitQuaternion)
    (W : TorusField (n * R.params.side)) (c : TorusBond (n * R.params.side)) (hc : c ∈ chartBonds R.params.side n)
    (hC : parentBlock R.params.side c.1 ∉ C) : bondMark R (TorusFields.gaugeTransform g V)
        (TorusFields.gaugeTransform (blockConstantGauge R.params.side g) W) c = bondMark R V W c := by
  obtain ⟨δ, lam, σA, cg, N, hch, hσ, hσ1⟩ := hF
  have hfr1 := (hfr R.params δ lam R.anchorRadius σA cg N hfit hch hσ R.depth R.range R.nextRange n V _ _ _
    hrf hsit c hc hC).1 g
  have hsmall : ‖(frameCoord R.params R.anchorRadius R.depth R.frameReach V c : ℍ[ℝ])‖ ≤ 1 :=
    (StepCosts.frameCoord_norm_le _ hch.2.2.2.1.le _ _ _ _).trans hch.2.2.2.2.1
  set h : UnitQuaternion := g (parentBlock R.params.side c.1) with hh
  have hodd := hfit.L_odd
  set F₀ := stepBlockFrame R.params.side n with hF₀
  set γ : F₀.Site F₀.depth → UnitQuaternion :=
    fun x' => blockConstantGauge R.params.side g (toTorusSite (n * R.params.side) x') with hγ
  have hcentre (x' : F₀.Site F₀.depth) : γ (cellCentre F₀.depth (enclosingCell x')) = γ x' := by
    have parent (z : F₀.Site F₀.depth) : γ z = g (toTorusSite n (enclosingCell z)) :=
      congrArg g (TopLevelSites.parentBlock_at_fineSite (F := F₀) (n := n) (fun _ => rfl) z)
    rw [parent, parent x', GaugeChangeDensity.enclosingCell_cellCentre (F := F₀) hodd]
  have hfine := SettingFits.readAtLevel_gaugeTransform (F := stepBlockFrame R.params.side n) (j := 0)
    TorusContours.stepBlockFrame_period_zero (blockConstantGauge R.params.side g) W
  have htree (y : TorusSite (n * R.params.side)) :
      BlockTrees.blockGauge R.params.side (TorusFields.gaugeTransform (blockConstantGauge R.params.side g) W) y =
        g (parentBlock R.params.side y) * BlockTrees.blockGauge R.params.side W y * (g (parentBlock R.params.side y))⁻¹ := by
    have he : γ (torusSiteInFrame F₀ 0 y) = g (parentBlock R.params.side y) := by
      show g (parentBlock R.params.side _) = _
      erw [toTorusSite_torusSiteInFrame (F := F₀) (j := 0) (N := n * R.params.side) (fun i => TorusContours.stepBlockFrame_period_zero i)]
    let x := torusSiteInFrame F₀ 0 y
    have hxe := (cellOffset_mem_and_eq (F := F₀) (fun _ => NeZero.pos n) hodd x).2
    unfold BlockTrees.blockGauge; rw [hfine]
    change axialGauge 1 (BlockAverages.gaugeTransform γ (readAtLevel F₀ 0 W)) x = _; unfold axialGauge
    erw [GaugeFixing.pathHolonomy_gaugeTransform, GaugeFixing.pathDisplacement_axisPath, hxe, hcentre, he]
  have hρ1 : R.ballRadius ≤ 1 := by unfold StepSetup.ballRadius; linarith
  unfold bondMark; rw [BlockTrees.chartCoord_eq, BlockTrees.chartCoord_eq]
  refine cutoffFactor_minimalLog_conj hρ1 h _ _ _ _ hfr1 hsmall ?_; simp only [htree, hh]
  simp only [TorusFields.gaugeTransform, TorusLumps.blockConstantGauge]
  by_cases hcr : IsCrossingBond (F := stepBlockFrame R.params.side n)
      (torusSiteInFrame (stepBlockFrame R.params.side n) 0 c.1, c.2)
  · have hstep : parentBlock R.params.side (c.1 + TorusFields.unitStep (n * R.params.side) c.2) =
        parentBlock R.params.side c.1 + TorusFields.unitStep n c.2 := by
      apply BlockTrees.torusSiteInFrame_injective (stepBlockFrame R.params.side n) 1 BlockTrees.stepBlockFrame_period_one
      rw [← BlockTrees.enclosingCell_torusSiteInFrame,
        TopLevelSites.torusSiteInFrame_step BlockTrees.stepBlockFrame_period_zero,
        TopLevelSites.torusSiteInFrame_step BlockTrees.stepBlockFrame_period_one,
        ← BlockTrees.enclosingCell_torusSiteInFrame]
      exact (LumpContours.BlockLevels.enclosingCell_add_unitStep
        (F := stepBlockFrame R.params.side n) (Nat.le_succ 0) hodd _ c.2).resolve_left hcr
    simp only [if_pos hcr, hstep]; group
  · simp only [if_neg hcr, BlockTrees.parentBlock_add_unitStep_of_not_crossing hcr]; group
theorem fillLabels_gaugeTransform (q : CoarseState R n) (g : TorusSite n → UnitQuaternion)
    (Yt : Finset (TorusSite (n * R.params.side)))
    (hAY : q.labelSet ⊆ Yt) (hsep : ∀ z ∈ q.labelSet, ∀ u ∈ Yt, _root_.YangMills.Construction.TorusFields.supDist u z ≤ 1 → u ∈ q.labelSet)
    (ν : q.unlabelled Yt → R.labels.Ω) (ν' : (q.gaugeTransform g).unlabelled Yt → R.labels.Ω)
    (hν : ∀ z hz hz', ν' ⟨z, hz⟩ = R.labels.act (q.unlabelled Yt) (blockConstantGauge R.params.side g) ν ⟨z, hz'⟩) :
    (q.gaugeTransform g).fillLabels Yt ν' =
      R.labels.act Yt (blockConstantGauge R.params.side g) (q.fillLabels Yt ν) := by
  have hrest : (q.gaugeTransform g).unlabelled Yt = q.unlabelled Yt := by
    rw [unlabelled_eq_sdiff, unlabelled_eq_sdiff, labelSet_gaugeTransform]
  funext ⟨z, hz⟩; by_cases hL : z ∈ q.labelSet
  · rw [fillLabels_of_labelled ν' hz ((labelAt_gaugeTransform q g z).trans (dif_pos hL))]
    refine R.labels.act_local q.labelSet Yt _ _ _ _ _ hL hz (fun _ _ => rfl) (fun u hu => ?_) (fun u h1 h2 hu => ?_)
    · exact ⟨fun h => hAY h, fun h => hsep z hL u h hu⟩
    · exact (fillLabels_of_mem q Yt ν u h2 h1).symm
  · have hr : z ∈ q.unlabelled Yt := by rw [unlabelled_eq_sdiff]; exact Finset.mem_sdiff.mpr ⟨hz, hL⟩
    have hr' : z ∈ (q.gaugeTransform g).unlabelled Yt := hrest ▸ hr
    rw [fillLabels_of_mem_unlabelled _ Yt ν' z hz hr', hν z hr' hr]
    refine R.labels.act_local (q.unlabelled Yt) Yt _ _ _ _ _ hr hz (fun _ _ => rfl) (fun u hu => ?_)
      (fun u h1 h2 hu => ?_)
    · rw [unlabelled_eq_sdiff]
      refine ⟨fun h => (Finset.mem_sdiff.mp h).1, fun h => Finset.mem_sdiff.mpr ⟨h, fun hu' => hL ?_⟩⟩
      exact hsep u hu' z hz (by rw [_root_.YangMills.Construction.TorusFields.supDist_comm]; exact hu)
    · exact (fillLabels_of_mem_unlabelled q Yt ν u h2 h1).symm
theorem torusHotLumps_gaugeTransform (hfit : R.params.Admissible) {m : ℕ} [NeZero m] (hLn : R.params.side ∣ m)
    (G : TorusSite m → UnitQuaternion) (W : TorusField m) :
    torusHotLumps R.params (TorusFields.gaugeTransform G W) = torusHotLumps R.params W := by
  ext l; simp only [mem_torusHotLumps_iff R.params hfit hLn, curvature_gaugeTransform]
theorem isHullState_gaugeTransform_iff (hfit : R.params.Admissible) {m : ℕ} [NeZero m] (hLn : R.params.side ∣ m)
    (G : TorusSite m → UnitQuaternion) (W : TorusField m) (r : ℕ) (Y : Finset (TorusSite m)) :
    IsHullState R.params r (TorusFields.gaugeTransform G W) Y ↔ IsHullState R.params r W Y := by
  unfold IsHullState torusHotSites; rw [torusHotLumps_gaugeTransform (R := R) hfit hLn G W]
theorem gaugeState_eq_iff (hl : CoarseLabelFacts R) (g : TorusSite n → UnitQuaternion) (p q : CoarseState R n) :
    p.gaugeTransform g = q.gaugeTransform g ↔ p = q := by
  suffices cancel : Function.LeftInverse (fun x : CoarseState R n => x.gaugeTransform g⁻¹)
      (fun x : CoarseState R n => x.gaugeTransform g) from cancel.injective.eq_iff
  rintro ⟨Y, ω⟩; have h := (hl.act_mul Y g⁻¹ g ω).symm; rw [inv_mul_cancel] at h
  exact congrArg (fun ρ => (⟨Y, ρ⟩ : CoarseState R n)) (h.trans (hl.act_one Y ω))
theorem fitsWithin_gaugeTransform_iff (q : CoarseState R n) (g : TorusSite n → UnitQuaternion)
    (Yt : Finset (TorusSite (n * R.params.side))) : FitsWithin (q.gaugeTransform g) Yt ↔ FitsWithin q Yt := by
  unfold FitsWithin; rw [labelSet_gaugeTransform]
theorem lintegral_labelAct (Λ : LabelSpace) {m : ℕ} [NeZero m] (G : TorusSite m → UnitQuaternion)
    {S S' : Finset (TorusSite m)} (h : S' = S) (f' : (S' → Λ.Ω) → ENNReal) (f : (S → Λ.Ω) → ENNReal)
    (hf : ∀ ν ν', (∀ z hz hz', ν' ⟨z, hz⟩ = Λ.act S G ν ⟨z, hz'⟩) → f' ν' = f ν) :
    ∫⁻ ν', f' ν' ∂(Measure.pi fun _ : S' => Λ.μ) = ∫⁻ ν, f ν ∂(Measure.pi fun _ : S => Λ.μ) := by
  subst h; rw [← (Λ.act_keeps S' G).lintegral_comp_emb (Λ.gaugeMeasurableEquiv S' G).measurableEmbedding f']
  exact lintegral_congr fun ν => hf ν _ fun _ _ _ => rfl
theorem baseLaw_gaugeTransform (g : TorusFields.TorusSite (n * R.params.side) → BlockAverages.UnitQuaternion)
    (W : TorusFields.TorusField (n * R.params.side)) (b : BaseChoice R.params.side n) :
    baseLaw (R := R) (TorusFields.gaugeTransform g W) b = baseLaw (R := R) W b := by
  simp only [baseLaw, TorusContours.baseChoices_eq,
    SettingFits.readAtLevel_gaugeTransform (F := stepBlockFrame R.params.side n) (j := 0) TorusContours.stepBlockFrame_period_zero,
    TorusLumps.KernelGauge.fineHotLumps_gaugeTransform]
  exact if_congr Iff.rfl rfl rfl
theorem stepWeight_gaugeTransform_of_stepSituation (hR : R.IsWellPosed) (hF : R.ColdChainFits) (hfr : FrameCovariance)
    (hk : KernelGaugeInvariance) (hn : R.params.n₀ ≤ n) {S C : Finset (TorusSite n)} {s : ℝ} (V : TorusField n)
    (hsit : IsStepSituation R.params R.nextRange V S C s) (g : TorusSite n → UnitQuaternion)
    (F : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (L : Yt → R.labels.Ω)
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
    (hh : IsHullState R.params R.range F Yt) :
    stepWeight R C (TorusFields.gaugeTransform g V) (TorusFields.gaugeTransform (blockConstantGauge R.params.side g) F) Yt
        (R.labels.act Yt (blockConstantGauge R.params.side g) L) bad b = stepWeight R C V F Yt L bad b := by
  have hsideL : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have hD := hR.hasExpansions.2.gauge (n * R.params.side) hsideL F Yt L (blockConstantGauge R.params.side g) hh
  have hB := baseLaw_gaugeTransform (R := R) (blockConstantGauge R.params.side g) F b
  have hM : markProduct R C (TorusFields.gaugeTransform g V)
      (TorusFields.gaugeTransform (blockConstantGauge R.params.side g) F) bad = markProduct R C V F bad := by
    refine Finset.prod_congr rfl fun c hc => ?_; have hm := Finset.mem_filter.mp hc
    rw [bondMark_gaugeTransform_of_stepSituation hR.admissible (ranges_of_wellPosed hR) hF hfr V hsit g F c hm.1 hm.2]
  unfold stepWeight; rw [hD, hB, hM]
  by_cases hb : b ∈ baseChoices R.params (fineLevelField R.params n F)
  · have hK := ((hk R.params hR.admissible n g F V).2.2 R.coupling).1 b hb
    unfold fineLevelField coarseLevelField at hK; simp only [hK]
  · have h0 : baseLaw (R := R) F b = 0 := if_neg hb; rw [h0]; simp
theorem coarseStateWeight_gauge (hl : CoarseLabelFacts R) (hR : R.IsWellPosed) (hF : R.ColdChainFits)
    (hfr : FrameCovariance) (hk : KernelGaugeInvariance) (hh : HaarInvariantUnderSymmetries)
    (hn : R.params.n₀ ≤ n) {S C : Finset (TorusSite n)} {s : ℝ} (V : TorusField n)
    (hsit : IsStepSituation R.params R.nextRange V S C s) (g : TorusSite n → UnitQuaternion) (q : CoarseState R n) :
    coarseStateWeight R C (TorusFields.gaugeTransform g V) (q.gaugeTransform g) = coarseStateWeight R C V q := by
  have hL6 := hR.readsCaseTests.side_le_six_mul_range
  have hLn' : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
  refine congrArg ENNReal.toReal (Finset.sum_congr rfl fun bad _ => Finset.sum_congr rfl fun Yt _ =>
    Finset.sum_congr rfl fun b _ => ?_)
  rw [← ((hh (n * R.params.side)).1 (blockConstantGauge R.params.side g)).lintegral_comp_emb
    (TorusLumps.gaugeMeasurableEquiv (blockConstantGauge R.params.side g)).measurableEmbedding]
  refine lintegral_congr fun W => ?_
  have hrest : (q.gaugeTransform g).unlabelled Yt = q.unlabelled Yt := by
    rw [unlabelled_eq_sdiff, unlabelled_eq_sdiff, labelSet_gaugeTransform]
  refine lintegral_labelAct R.labels (blockConstantGauge R.params.side g) hrest _ _ fun ν ν' hν => ?_
  by_cases hfit : FitsWithin q Yt
  · have hf := fieldWithStoredLinks_gaugeTransform q g W
    rw [hf, (fillLabels_gaugeTransform q g Yt hfit.1 hfit.2 ν ν' hν), coarseStateOf_gaugeTransform hL6,
      isHullState_gaugeTransform_iff (R := R) hR.admissible hLn' (blockConstantGauge R.params.side g) _ R.range Yt]
    simp only [gaugeState_eq_iff hl g]
    by_cases h : IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt ∧
        coarseStateOf R C (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = q
    · simp only [if_pos h, stepWeight_gaugeTransform_of_stepSituation hR hF hfr hk hn V hsit g _ Yt _ bad b h.1]
    · simp only [if_neg h]
  · have impossible {p : CoarseState R n} (hp : ¬ FitsWithin p Yt) (F L) : coarseStateOf R C F Yt L bad b ≠ p :=
      fun h => hp (h ▸ fitsWithin_coarseStateOf hL6 C F Yt L bad b)
    simp only [impossible hfit, impossible (mt (fitsWithin_gaugeTransform_iff q g Yt).mp hfit), and_false, if_false]
theorem coarseWeightExpansionGaugeInvariant_holds (hlab : CoarseLabelsStandard) (hfr : FrameCovariance)
    (hk : KernelGaugeInvariance) (hh : HaarInvariantUnderSymmetries) : CoarseWeightExpansionGaugeInvariant := by
  intro R hR hF n _ hside V Y ω g hY; have hfit := hR.admissible
  have hl := hlab R (by have := hfit.L_ge; omega)
  have hC : hotCoreSites R (TorusFields.gaugeTransform g V) = hotCoreSites R V := by
    unfold hotCoreSites torusHotSites; rw [torusHotLumps_gaugeTransform (R := R) hfit hside.1]
  simp only [coarseWeightExpansion, dif_neg (NeZero.ne n), hC]
  exact coarseStateWeight_gauge hl hR hF hfr hk hh hside.coarse_floor V
    (S := Finset.univ \ thickening lumpRange (torusHotSites R.params V)) (C := hotCoreSites R V)
    (s := R.params.threshold) (Or.inl ⟨hside, rfl, rfl, rfl⟩) g ⟨Y, ω⟩
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.StepInvariance
open scoped Quaternion
open MeasureTheory
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.StepSettings YangMills.Construction.StepMarks YangMills.Construction.StepCosts YangMills.Construction.MarkedIntegrals YangMills.Construction.StepFrames YangMills.Construction.FieldHaar YangMills.Construction.ColdChain
open ClusterExpansionOfAStep.TranslationInvariance
section Lower
variable {n : ℕ} [NeZero n]
variable (R : StepSetup)
    (hH : HullExpansion R.params R.depth R.coupling R.functional R.density R.labels R.labelWeight
      R.clusterFactor R.siteDensity)
    (hfit : R.params.Admissible)
include R hH hfit
theorem avoidingPart_gaugeTransform (hn : R.params.n₀ ≤ n)
    (A : Finset (TorusSite n)) (γ : TorusSite (n * R.params.side) → UnitQuaternion)
    (W : TorusField (n * R.params.side)) : R.avoidingPart A (TorusFields.gaugeTransform γ W) = R.avoidingPart A W := by
  have hLn : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
  have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  unfold StepSetup.avoidingPart
  refine congrArg ENNReal.toReal (Finset.sum_congr (Finset.filter_congr fun Y _ => ?_) fun Y hY => ?_)
  · rw [ClusterExpansionOfAStep.isHullState_gaugeTransform_iff (R := R) hfit hLn]
  have h := (R.labels.act_keeps Y γ).lintegral_comp_emb (R.labels.gaugeMeasurableEquiv Y γ).measurableEmbedding
    (fun ω => ENNReal.ofReal (R.labelWeight (n * R.params.side) (TorusFields.gaugeTransform γ W) Y ω))
  exact h ▸ lintegral_congr fun ω => by rw [hH.gauge _ hside W Y ω γ ((Finset.mem_filter.mp hY).2.1)]
theorem avoidingPart_translate (hn : R.params.n₀ ≤ n) (A : Finset (TorusSite n))
    (v : Fin 4 → ℤ) (W : TorusField (n * R.params.side)) : R.avoidingPart (translateSet (siteOfInt v) A)
    (TorusFields.translate (siteOfInt (scaleCoords R.params.side v)) W) = R.avoidingPart A W := by
  have hLn : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
  have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  let w : TorusSite (n * R.params.side) := siteOfInt (scaleCoords R.params.side v)
  unfold StepSetup.avoidingPart; rw [sitesInBlocks_translateSet]
  refine congrArg ENNReal.toReal ?_; symm
  refine Finset.sum_equiv (translateSetEquiv w) (fun Y => ?_) (fun Y hY => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, translateSetEquiv, Equiv.coe_fn_mk, w,
      isHullState_translate_iff hfit hLn v, Finset.disjoint_iff_inter_eq_empty,
      ← Finset.not_nonempty_iff_eq_empty, translateSet_inter_nonempty]
  · have hhull := (Finset.mem_filter.mp hY).2.1
    let e : translateSet w Y ≃ Y := ⟨fun z => ⟨z.1 + w, mem_translateSet.mp z.2⟩,
       fun z => ⟨z.1 - w, mem_translateSet.mpr (by simp)⟩, by intro z; simp, by intro z; simp⟩
    refine Eq.trans ?_ (lintegral_pi_comp_equiv R.labels.μ e
      (fun ω => ENNReal.ofReal (R.labelWeight _ (TorusFields.translate w W) (translateSet w Y) ω)))
    symm; exact lintegral_congr fun ω => congrArg ENNReal.ofReal (hH.translation _ hside W Y ω w ⟨v, rfl⟩ hhull)
end Lower

theorem integral_translate {m : ℕ} [NeZero m] (a : TorusSite m) (f : TorusField m → ℝ) :
    ∫ W, f (TorusFields.translate a W) ∂(fieldHaar m) = ∫ W, f W ∂(fieldHaar m) := by
  let e := Equiv.addRight a
  let E := (MeasurableEquiv.piCongrLeft (fun _ : TorusSite m => Fin 4 → UnitQuaternion) e).symm
  exact (ClusterExpansionOfAStep.measurePreserving_comp_equiv
    (Measure.pi fun _ : Fin 4 => haarUnit) e).integral_comp E.measurableEmbedding f

theorem markedIntegralInvariance (hfr : FrameCovariance) (hk : KernelGaugeInvariance)
    (hi : IsometriesPreserveAveragedKernel) (hh : HaarInvariantUnderSymmetries) : MarkedIntegralInvariance := by
  let P : ℝ := ((2 ^ 16 : ℕ) : ℝ) ^ 100
  have hlarge (x : ℝ) (hx : P ≤ x) : 2 ^ 16 ≤ clusterRange x := TorusLumps.le_clusterRange_of_nat_pow_le hx
  refine ⟨fun _ => 1, fun _ => one_pos, fun T hd _ => ⟨max T.floorMin (2 * P), fun y hy R hR _ => ?_⟩⟩
  intro n _ hn V A hV; obtain ⟨hy0, hy1⟩ := max_le_iff.mp hy
  have hfit : R.params.Admissible := hR.params_admissible hd hy0
  have hstep := hR.isStep; have hH := hstep.1.2
  have hrf : RangesAdmissible R.range R.nextRange := by
    have hp : 0 ≤ P := by unfold P; positivity
    have hx := hy1.trans hR.le_coupling; have hr : 2 ^ 16 ≤ R.range := hlarge R.coupling (by linarith)
    exact ⟨hstep.2.2, hlarge R.nextCoupling (by linarith [hstep.2.1]), by omega⟩
  have hch := hR.chainConstants hd
  have hσ2 : 2 * R.params.threshold ≤ T.σA := hR.threshold_eq.symm ▸ hd.σ_le
  have hσ1 : R.params.threshold ≤ 1 := hR.threshold_eq.symm ▸ hd.σ_one
  have hF : R.ColdChainFits := ⟨T.δ₁, T.lam, T.σA, T.cg, T.N, hch, hσ2, hσ1⟩
  have h2 : 2 ≤ n := (by decide : 2 ≤ 4096).trans (hfit.n₀_ge.trans hn)
  have hsit : IsStepSituation R.params R.nextRange V Finset.univ ∅ (9 / 8 * R.params.threshold) :=
    Or.inr ⟨hn, hV, rfl, rfl, rfl⟩
  refine ⟨fun g => ?_, fun u => ?_⟩
  · unfold StepSetup.markedIntegral; let G := blockConstantGauge R.params.side g
    rw [← ((hh _).1 G).integral_comp (TorusLumps.gaugeMeasurableEquiv G).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (avoidingPart_gaugeTransform R hH hfit hn A G W)
      ((hk R.params hfit n g W V).2.2 R.coupling).2) ?_
    refine Finset.prod_congr rfl fun b hb => ?_
    exact ClusterExpansionOfAStep.bondMark_gaugeTransform_of_stepSituation hfit hrf hF hfr V hsit g W b
      (Finset.mem_filter.mp hb).1 (Finset.notMem_empty _)
  · let v : Fin 4 → ℤ := fun i => ((u i).cast : ℤ)
    let w : TorusSite (n * R.params.side) := siteOfInt (scaleCoords R.params.side v)
    rw [(eq_siteOfInt_cast u : u = siteOfInt v)]
    have hA : translateSet (siteOfInt v) (A.image (· + siteOfInt v)) = A := by ext x; simp [mem_translateSet]
    unfold StepSetup.markedIntegral; rw [← integral_translate w]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    have hker := hi R.params hfit R.coupling n hn (TranslationKernel.translation v) W
      (TorusFields.translate w W) V (TorusFields.translate (siteOfInt v) V)
      (by
        rw [TranslationKernel.scaledLift_translation]
        exact TranslationKernel.translation_transports (scaleCoords R.params.side v) W)
      (TranslationKernel.translation_transports v V)
    have havoid := hA ▸ avoidingPart_translate R hH hfit hn (A.image (· + siteOfInt v)) v W
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) havoid hker) ?_
    refine Finset.prod_equiv (Equiv.prodCongr (Equiv.addRight w) (Equiv.refl (Fin 4))) ?_ ?_
    · rintro ⟨x, i⟩
      change (x, i) ∈ chartBondsInBlocks R.params.side A ↔
        (x + siteOfInt (scaleCoords R.params.side v), i) ∈ chartBondsInBlocks R.params.side (A.image (· + siteOfInt v))
      simp only [chartBondsInBlocks, Finset.mem_filter, add_mem_chartBonds_iff (ℓ := R.params) hfit.L_odd h2, parentBlock_add_scale]
      simp
    · rintro ⟨x, i⟩ hb
      have hc := (add_mem_chartBonds_iff (ℓ := R.params) hfit.L_odd h2 v x i).mpr (Finset.mem_filter.mp hb).1
      have hf := (hfr R.params T.δ₁ T.lam R.anchorRadius T.σA T.cg T.N hfit hch hσ2 R.depth R.range
        R.nextRange n V Finset.univ ∅ _ hrf hsit _ hc (Finset.notMem_empty _)).2 v
      simp only [add_sub_cancel_right] at hf; exact bondMark_translate (R := R) hfit.L_odd h2 v V W x i hf
end YangMills.Construction.StepInvariance
