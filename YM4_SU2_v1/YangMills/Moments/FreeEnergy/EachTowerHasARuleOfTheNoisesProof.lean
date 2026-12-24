import YangMills.Moments.Correlations.TheChainMovesWithATranslationProof
import YangMills.Moments.FreeEnergy.ARuleDrawsTheChainProof
import YangMills.Flow.Towers.TheChainHasASamplerProof
open scoped unitInterval Quaternion Classical
set_option linter.unusedSectionVars false
open MeasureTheory
namespace YangMills.Construction
open BlockAverages TorusLumps TorusFields StepSettings StepCosts ChainNoise CellWindows LumpContours HullTrees
  WeightedResponses ClusterExpansionOfAStep
namespace ChainNoise
open StepGas (frameBlockSite)
namespace RuleFromSampler
-- Sites
variable (ℓ : StepParameters) {n : ℕ} [NeZero n]
-- Sampling the offsets themselves makes translation natural at every site.
noncomputable def offsetsAt (y : TorusSite n) (A : Finset ((stepBlockFrame ℓ.side n).Site 0)) : Finset (BlockOffset ℓ.side) :=
  Finset.univ.filter fun o => frameBlockSite ℓ.side n y o ∈ A
theorem volume_base (hfit : ℓ.Admissible) (W : TorusField (n * ℓ.side))
    (y : TorusSite n) (z : (stepBlockFrame ℓ.side n).Site 0) :
    (volume : Measure I) {u | frameBlockSite ℓ.side n y
      (uniformChoice _ (offsetsAt ℓ y (baseSitesAt ℓ.baseDepth (stepHotLumps ℓ W)
        (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y))) u) = z} =
      ENNReal.ofReal (blockBaseWeight ℓ (stepHotLumps ℓ W)
        (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y) z) := by
  let Y := torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y
  let A : Finset ((stepBlockFrame ℓ.side n).Site 0) := baseSitesAt ℓ.baseDepth (stepHotLumps ℓ W) Y
  have hinj : Function.Injective (frameBlockSite ℓ.side n y) := fun {a b} h => by
    simpa only [frameBlockSite, TopLevelSites.toTorusSite_torusSiteInFrame TorusContours.stepBlockFrame_period_zero,
      BlockPlaces.siteOffset_blockSite] using congrArg (fun z : (stepBlockFrame ℓ.side n).Site 0 =>
      siteOffset (n := n) (L := ℓ.side) (toTorusSite (n * ℓ.side) z)) h
  have hm (o) : o ∈ offsetsAt ℓ y A ↔ frameBlockSite ℓ.side n y o ∈ A := by simp [offsetsAt]
  have him : (offsetsAt ℓ y A).image (frameBlockSite ℓ.side n y) = A := by
    ext z; refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz; exact (hm a).mp ha
    · have hs : z ∈ sitesBelow 0 Y :=
        TorusContours.baseSitesAt_subset_sitesBelow (F := stepBlockFrame ℓ.side n) hfit.L_odd.pos hz
      have ha := frameBlockSite_siteOffset ℓ y hs
      refine Finset.mem_image.mpr ⟨siteOffset (n := n) (L := ℓ.side) (toTorusSite (n * ℓ.side) z), ?_, ha⟩
      exact (hm _).mpr (ha.symm ▸ hz)
  obtain ⟨b, hb⟩ := TorusLumps.baseChoices_nonempty ℓ hfit hfit.depth_lt n (fineLevelField ℓ n W)
  have hne : A.Nonempty := ⟨b Y, ClusterExpansionOfAStep.CoarseWeightZero.mem_baseSitesAt (Finset.mem_filter.mp hb).2 Y⟩
  have hcard : (offsetsAt ℓ y A).card = A.card :=
    (Finset.card_image_of_injective _ hinj).symm.trans (congrArg Finset.card him)
  rw [← him, Finset.image_nonempty] at hne
  obtain ⟨hp, hz⟩ := (exists_uniformChoice (BlockOffset ℓ.side) _).choose_spec.2 hne
  by_cases himage : ∃ o, frameBlockSite ℓ.side n y o = z
  · obtain ⟨o, rfl⟩ := himage; simp only [hinj.eq_iff]
    by_cases ho : frameBlockSite ℓ.side n y o ∈ A
    · erw [hp o ((hm o).mpr ho), hcard, blockBaseWeight, if_pos ho]; rfl
    · erw [hz o (mt (hm o).mp ho), blockBaseWeight, if_neg ho, ENNReal.ofReal_zero]
  · have hnot : z ∉ A := by
      rw [← him]
      intro hz; obtain ⟨o, -, he⟩ := Finset.mem_image.mp hz; exact himage ⟨o, he⟩
    have he : {u | frameBlockSite ℓ.side n y (uniformChoice _ (offsetsAt ℓ y A) u) = z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => himage ⟨_, hu⟩
    erw [he, measure_empty, blockBaseWeight, if_neg hnot, ENNReal.ofReal_zero]
theorem shift_base (y : TorusSite n) (h : Fin 4 → ℤ) (o : BlockOffset ℓ.side) :
    frameBlockSite ℓ.side n y o + siteOfCoords 0 (fun i => (ℓ.side : ℤ) * h i) = frameBlockSite ℓ.side n (y + siteOfInt h) o := by
  unfold frameBlockSite
  rw [CoarseFactorLocality.torusSiteInFrame_blockSite_eq, CoarseFactorLocality.torusSiteInFrame_blockSite_eq,
    ← InBoxTransfer.torusSiteInFrame_one_add_siteOfInt]
  unfold siteAtOffset
  erw [BlockLocality.cellCentre_add_siteOfCoords (F := stepBlockFrame ℓ.side n)]; exact add_right_comm _ _ _
end RuleFromSampler
open RuleFromSampler ClusterExpansionOfAStep.BlockActivityMeasurability
attribute [local instance] quaternionBorel quaternionBorelSpace
theorem existsNoiseRule (hK : BondKernelBorel) (hT : translationCarriesBasesStatement) : existsNoiseRuleStatement := by
  intro ℓ hfit T
  choose Q hQ using fun s => exists_link_sampler (ℓ.coupling * (T.stage s).coupling)
  let rule : NoiseRule ℓ :=
    { base := fun _ n _ W y => uniformChoice _ (offsetsAt ℓ y
        (baseSitesAt ℓ.baseDepth (stepHotLumps ℓ W) (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y)))
      value := fun s n _ W o c => Q s (contourMean ℓ.baseDepth
        (fineHotLumps ℓ (fineLevelField ℓ n W)) o (fineLevelField ℓ n W)
        (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2)) }
  have hv (s n : ℕ) [NeZero n] (o : BaseChoice ℓ.side n) (c : TorusBond n) :
      Measurable fun p : TorusField (n * ℓ.side) × I => rule.value s n p.1 o c p.2 := by
    have hm : Measurable fun W : TorusField (n * ℓ.side) =>
        contourMean ℓ.baseDepth (fineHotLumps ℓ (fineLevelField ℓ n W))
          o (fineLevelField ℓ n W)
          (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2) :=
      hK.mean ℓ n _ _
    exact (hQ s).1.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  refine ⟨rule, ?_, hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact @fun s n _ y => MeasurableFibres.measurable_of_countable_fibres (fun p : TorusField (n * ℓ.side) × I =>
      fineHotLumps ℓ (fineLevelField ℓ n p.1)) (fun H => measurable_fst (hK.lumps ℓ n H)) (fun H p => uniformChoice _
      (offsetsAt ℓ y (baseSitesAt ℓ.baseDepth H (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y))) p.2)
      (fun H => (exists_uniformChoice (BlockOffset ℓ.side) _).choose_spec.1.comp measurable_snd)
  · intro s n _ W b
    let e : TorusSite n ≃ (stepBlockFrame ℓ.side n).Cell := TopLevelSites.torusSiteEquiv
      (F := stepBlockFrame ℓ.side n) (j := 1) (N := n) TorusContours.stepBlockFrame_period_one
    have he : ((fun U : TorusSite n → I => baseChoiceOfOffsets (fun y => rule.base s n W y (U y))) ⁻¹' {b}) =
        Set.univ.pi fun y => {u : I | frameBlockSite ℓ.side n y (rule.base s n W y u) = b (e y)} := by
      ext U
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_setOf_eq]
      have ho := baseChoiceOfOffsets_apply ℓ (fun y => rule.base s n W y (U y))
      constructor
      · exact fun h y => (ho y).symm.trans (congrFun h (e y))
      · intro h; funext z
        obtain ⟨y, rfl⟩ := e.surjective z; exact (ho y).trans (h y)
    rw [he, Measure.pi_pi, ClusterExpansionOfAStep.baseLawIsProduct_holds (T.stage s).toStepSetup n W b,
      ← e.prod_comp (fun y => blockBaseWeight ℓ (stepHotLumps ℓ W) y (b y)), ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_congr rfl fun y _ => volume_base ℓ hfit W y (b (e y))
    · intro y _; unfold blockBaseWeight; split_ifs
      · positivity
      · exact le_rfl
  · exact @fun s n _ W o c => (hQ s).2 (contourMean ℓ.baseDepth (fineHotLumps ℓ (fineLevelField ℓ n W))
      o (fineLevelField ℓ n W) (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2))
  · intro s n _ W W' y v hag
    have he := InBoxTransfer.baseSitesAt_congr (F := stepBlockFrame ℓ.side n) (J₀ := ℓ.baseDepth)
      (nearbyLumps_eq_of_agree (y := y) hfit subset_rfl hag)
    exact congrArg (fun A => uniformChoice _ (offsetsAt ℓ y A) v) he
  · intro s n _ W W' o o' c v hag h₁ h₂
    have hm (x : TorusSite n) : baseChoiceOfOffsets o (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 x) ∈
        sitesBelow 0 (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 x) := by
      rw [baseChoiceOfOffsets_apply ℓ, frameBlockSite, CoarseFactorLocality.torusSiteInFrame_blockSite_eq]
      exact (TorusContours.mem_sitesBelow_iff _ _).mpr ⟨_, CongruentAdmission.refinedOffset_mem_centredCube hfit.L_odd _, rfl⟩
    refine congrArg (fun w => Q s w v)
      (contourMean_eq_of_agree (c := c) (b' := baseChoiceOfOffsets o') hfit hag (hm _) (hm _) ?_ ?_)
    · rw [baseChoiceOfOffsets_apply ℓ, baseChoiceOfOffsets_apply ℓ, h₁]
    · rw [baseChoiceOfOffsets_apply ℓ, baseChoiceOfOffsets_apply ℓ, h₂]
  · intro s n _ W h y v; dsimp only [rule]
    refine congrArg (fun A => uniformChoice (BlockOffset ℓ.side) A v) ?_
    ext o; simp only [offsetsAt, Finset.mem_filter, Finset.mem_univ, true_and]
    have ht := (hT ℓ hfit.L_odd n h W).1 (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y) (frameBlockSite ℓ.side n y o)
    erw [InBoxTransfer.torusSiteInFrame_one_add_siteOfInt (L := ℓ.side) y h, shift_base] at ht; exact ht
  · intro s n _ W o h c v
    have ht := (hT ℓ hfit.L_odd n h W).2 (baseChoiceOfOffsets o) (baseChoiceOfOffsets fun y => o (y + siteOfInt h))
      (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2) (fun y => by
        rw [MomentLaw.LimitScoreMeans.baseChoice_translate (ℓ := ℓ)]
        exact sub_add_cancel _ _)
    erw [InBoxTransfer.torusSiteInFrame_one_add_siteOfInt (L := ℓ.side) c.1 h] at ht
    exact congrArg (fun w => Q s w v) ht
end ChainNoise
end YangMills.Construction
