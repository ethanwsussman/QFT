import YangMills.Polymers.Contours.NearAFreeBond
import YangMills.Polymers.Contours.GaugeOfACaseProof
open scoped Classical
namespace YangMills.Construction
open BlockAverages TorusFields TorusLumps StepSettings StepGas StepCosts
variable {R : StepSetup} {n : ℕ} [NeZero n]
section Ground
open LumpContours ColdStepAtMirrorFrames BlockOffsets
namespace ColdCaseGround
omit [NeZero n] in
theorem chartSetting_eq_of {s s' : ChartSetting R n} (hV : s.coarse = s'.coarse)
    (hreg : s.region = s'.region) (hfine : s.fine = s'.fine) (hY : s.support = s'.support)
    (hω : ∀ z (h : z ∈ s.support) (h' : z ∈ s'.support), s.labelling ⟨z, h⟩ = s'.labelling ⟨z, h'⟩)
    (hb : s.bases = s'.bases) (hf : s.free = s'.free) (hd : s.bad = s'.bad) : s = s' := by
  obtain ⟨V, reg, fine, Y, ω, bases, free, bad⟩ := s
  obtain ⟨V', reg', fine', Y', ω', bases', free', bad'⟩ := s'
  dsimp only at hV hreg hfine hY hb hf hd hω; subst hV hreg hfine hY hb hf hd
  rw [(funext fun z => hω z.1 z.2 z.2 : ω = ω')]
open ClusterExpansionOfAStep.ColdGasIdentity
theorem settingWithFamily_empty_coldCaseGround (V : TorusField n) :
    (coldCaseGround R V).settingWithFamily GasFamily.empty = coldChartSetting R V := by
  have hY : ((coldCaseGround R V).settingWithFamily GasFamily.empty).support = ∅ :=
    (StepGas.groundSetting_support (coldCaseGround R V)).trans (recordedSites_coldCase R V)
  refine chartSetting_eq_of rfl rfl ?_ hY ?_ ?_ ?_ ?_
  · rw [ClusterExpansionOfAStep.BlockActivityMeasurability.settingWithFamily_empty_fine]
    exact fieldWithStoredLinks_empty R (trivialField (n * R.params.side))
  · exact fun z _ h' => absurd h' (Finset.notMem_empty z)
  · change (coldCaseGround R V).groundSetting.bases = _
    rw [ClusterExpansionOfAStep.BlockActivityMeasurability.groundSetting_bases]
    funext c; unfold GasGround.groundBases
    have hm : ∀ y, (coldCaseGround R V).state.markAt y = none := markAt_empty R; rw [hm]; rfl
  · change (coldCaseGround R V).groundSetting.free = chartBonds R.params.side n
    rw [ClusterExpansionOfAStep.BlockActivityMeasurability.groundSetting_free]; ext b
    simp [GasGround.freeBonds, markedBonds, GasGround.IsRecorded, coldCaseGround, markAt_empty]
  · show (coldCaseGround R V).recordedBad ∪ _ ∪ _ = ∅; rw [recordedBad_coldCase]
    have h1 : (Finset.univ.filter fun θ => (GasFamily.empty : GasFamily R n).Occupies θ) = ∅ :=
      Finset.filter_false_of_mem fun θ _ => InBoxTransfer.not_occupies_empty
    rw [h1, Finset.biUnion_empty, Finset.empty_union, Finset.empty_union]
    exact Finset.filter_false_of_mem fun b _ => Finset.notMem_empty _
theorem groundSetting_coldCaseGround (V : TorusField n) : (coldCaseGround R V).groundSetting =
      ({ coldChartSetting R V with fine := (coldChartSetting R V).field 0 } : ChartSetting R n) :=
  congrArg (fun s : ChartSetting R n => { s with fine := s.field 0 }) (settingWithFamily_empty_coldCaseGround V)
end ColdCaseGround
open ColdCaseGround in
theorem StepGas.coldCaseGroundActivityEq_holds : StepGas.ColdCaseGroundActivityEq := by
  intro R n _ V lam Y hodd hn; rw [groundSetting_coldCaseGround]
  unfold ChartSetting.blockActivity ChartSetting.interpolatedDensity ChartSetting.perturbedDensity
    ChartSetting.totalInteraction ChartSetting.blockInteraction ChartSetting.totalCost
    ChartSetting.blockCostAt ChartSetting.logJacobianAt ChartSetting.blockDensityAt
  simp only [field_fine_field_zero (coldChartSetting R V) hodd hn (Finset.Subset.refl _)]; rfl
end Ground
section Weights
open MeasureTheory BlockTrees BlockZones FreeBondNeighborhood LumpContours StepFrames
namespace GroundWeight
variable {G : GasGround R n}
theorem isGasFamily_empty : G.IsGasFamily GasFamily.empty :=
  ⟨fun _ h => (InBoxTransfer.not_occupies_empty h).elim, fun _ _ h => (InBoxTransfer.not_occupies_empty h).elim⟩
theorem mem_free_settingOf_empty_iff {b : TorusBond (n * R.params.side)} :
    b ∈ (G.settingOf GasFamily.empty).free ↔ b ∈ markedBonds R G.cut ∧ ¬ G.IsRecorded b := by
  change b ∈ G.groundSetting.free ↔ _
  rw [ClusterExpansionOfAStep.BlockActivityMeasurability.groundSetting_free]; exact Finset.mem_filter
theorem fine_of_not_mem_free {b : TorusBond (n * R.params.side)} (hb : b ∉ (G.settingOf GasFamily.empty).free) :
    (G.settingOf GasFamily.empty).fine b.1 b.2 = G.state.fieldWithStoredLinks (trivialField _) b.1 b.2 := by
  have h := field_of_not_mem_free (s := G.settingWithFamily GasFamily.empty) (η := 0) (b := b) hb
  rwa [ClusterExpansionOfAStep.BlockActivityMeasurability.settingWithFamily_empty_fine] at h
variable {δ lam σA cg : ℝ} {N : ℕ → ℝ} {s₀ : ℝ}
section Main
variable (hS : StepHypotheses R δ lam σA cg N G s₀)
include hS
theorem hasWeightAt_empty (hGood : coldPlaquette_of_small_frameDeviation) : G.HasWeightAt GasFamily.empty 0 := by
  have h0 (b : (G.settingOf GasFamily.empty).free) :
      coordNorm ((0 : FreeCoords (G.settingOf GasFamily.empty).free) b) < R.ballRadius := by
    simpa [coordNorm, norm_toImaginary, Pi.zero_apply] using R.ballRadius_pos_of_threshold hS.admissible.σ_pos
  rcases hS.admissibleGround with hc | hot
  · have he := ClusterExpansionOfAStep.ColdGasIdentity.eq_coldCaseGround hc
    have hsetting := (congrArg GasGround.groundSetting he).trans (ColdCaseGround.groundSetting_coldCaseGround G.coarse)
    have hfree : (G.settingOf GasFamily.empty).free = chartBonds R.params.side n := congrArg ChartSetting.free hsetting
    have hsup : (G.settingOf GasFamily.empty).support = ∅ := congrArg ChartSetting.support hsetting
    let W := (G.settingOf GasFamily.empty).field 0
    have hhot : torusHotLumps R.params W = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => by
      obtain ⟨x, μ, ν, hμ, h, _⟩ := (mem_torusHotLumps_iff R.params hS.admissible (side_dvd hS) W l).mp hl
      apply h.not_gt
      refine lt_trans (hGood R.params δ lam R.anchorRadius σA cg N hS.admissible hS.chainConstants hS.two_threshold_le
        R.depth R.range R.nextRange n G.coarse G.region G.cut s₀ hS.rangesAdmissible hS.situation hS.decay_gap
        W x μ ν hμ ?_ ?_) (by linarith only [hS.admissible.σ_pos])
      · intro z _; rw [hc.cut_eq]; exact Finset.notMem_empty _
      · intro b hb _
        exact deviation_le_of_mem_free (γ := GasFamily.empty) hS 0 (fun b => (h0 b).le) ⟨b, hfree.symm ▸ hb⟩
    refine ⟨h0, ?_, ?_, ?_, fun c hc hnf _ => (hnf (hfree.symm ▸ hc)).elim⟩
    · change IsHullState R.params R.range W _
      simp [hsup, IsHullState, torusHotSites, hhot, chainComponents, thickening]
    · intro X hX; simp [hsup, chainComponents] at hX
    · let b : BaseChoice R.params.side n := fun y => cellCentre 0 y
      have hbase : (G.settingOf GasFamily.empty).bases = b := congrArg ChartSetting.bases hsetting; rw [hbase]
      rw [← ClusterExpansionOfAStep.CoarseFactors.image_stepHotLumps] at hhot
      apply InBoxTransfer.baseLaw_ne_zero_iff.mpr; rw [Finset.image_eq_empty.mp hhot]
      exact fun y => ⟨fun _ => rfl, fun h => absurd (Or.inl (Finset.filter_empty _)) h⟩
  · obtain ⟨-, hhull, -, -, hΦ, hmk, hlaw⟩ := hot.realized
    have hfz : (G.settingOf GasFamily.empty).field 0 = G.groundSetting.fine :=
      (InBoxTransfer.fine_eq_field_zero (G := G) (γ := GasFamily.empty) hS.admissible.L_odd hS.two_le).symm
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · simpa only [hfz] using! hhull
    · simpa only [hfz] using! hΦ
    · simpa only [hfz] using! hlaw
    intro c hc hnf hnb
    have hC : parentBlock R.params.side c.1 ∉ G.cut := fun h => hnb (mem_bad_settingOf.mpr (Or.inr ⟨hc, h⟩))
    have hcb : c ∉ G.recordedBad := fun h => hnb (mem_bad_settingOf.mpr (Or.inl (Or.inl h)))
    have hmk' : c ∈ markedBonds R G.cut := Finset.mem_filter.mpr ⟨hc, hC⟩
    have hst : G.IsRecorded c := Decidable.byContradiction fun hn' => hnf (mem_free_settingOf_empty_iff.mpr ⟨hmk', hn'⟩)
    have hmW := hmk c hmk' hst; rw [if_neg hcb] at hmW; simpa only [hfz] using hmW
end Main
open ClusterExpansionOfAStep ClusterExpansionOfAStep.SettingOfWeight ColdStepAtMirrorFrames
theorem familyAdmissionAtParameters_holds (hGood : coldPlaquette_of_small_frameDeviation)
    (hFrame : FrameNearMinimizer) (hContour : ChartedFieldContourBound) :
    FamilyAdmissionAtParameters := fun T hT => by
  obtain ⟨y₀, h⟩ := exists_stepHypotheses_of_admissible T hT; refine ⟨y₀, fun y hy R hOn n _ G hG => ?_⟩
  obtain ⟨s₀, hS⟩ := h y hy R hOn n G hG
  have ha (γ : GasFamily R n) (η) (hp : G.HasWeightAt γ η) : (G.settingOf γ).IsAdmissible :=
    isAdmissible_settingOf hS hGood hFrame hContour hp
      (IsBlockTorusSide.of_coarse_floor (GasGround.canonical_side_le hG))
  exact ⟨hS.admissible, hS.side_le_range, hasWeightAt_empty hS hGood, ha⟩
end GroundWeight
end Weights
noncomputable section
open StepMarks RenormalizationStepParameters StepFrames
  BlockTrees BlockZones LumpContours BlockPlaces TorusBlocks TorusBalls TopLevelSites
  ColdStepAtMirrorFrames BlockSites HoleSites ColdChain
namespace HullStates
open ClusterExpansionOfAStep (mem_controlRegion mem_controlRegion_restrict mem_labelSet_restrict
  mem_storedBadBonds_restrict parentBlock_mem_markedZone_of_label parentBlock_mem_markedZone_of_bad)
structure HullStateHypotheses (δ lam σA cg : ℝ) (N : ℕ → ℝ) (V : TorusField n) (q : CoarseState R n) : Prop where
  wellPosed : R.IsWellPosed
  isBlockSide : IsBlockTorusSide R.params n
  coldChain : ColdChainConstants R.params.coupling δ R.params.side lam R.anchorRadius σA cg N
  two_threshold_le : 2 * R.params.threshold ≤ σA
  decay_le : N 0 * R.params.threshold * Real.exp (-(δ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) ≤ R.params.threshold / 128
  isHull : IsHullState R.params R.nextRange V q.1
  factor_ne_zero : ∀ X ∈ chainComponents R.nextRange q.1, coarseFactor V q X ≠ 0
variable {δ lam σA cg : ℝ} {N : ℕ → ℝ} {V : TorusField n} {q : CoarseState R n}
variable (H : HullStateHypotheses δ lam σA cg N V q)
section Admitted
include H
theorem two_le_size : 2 ≤ n := by
  nlinarith [H.isBlockSide.2, H.wellPosed.admissible.n₀_ge, H.wellPosed.admissible.L_ge]
private theorem factors_ne_zero {X : Finset (TorusSite n)} (hX : X ∈ chainComponents R.nextRange q.1) :
    ((admissibilityIndicator V q X ≠ 0 ∧ clusterFactorProduct q X ≠ 0) ∧
      markFactorProduct V q X ≠ 0) ∧ baseFactorProduct q X ≠ 0 := by
  simpa only [coarseFactor, mul_ne_zero_iff] using H.factor_ne_zero X hX
theorem restrict_isAdmissibleState {X : Finset (TorusSite n)} (hX : X ∈ chainComponents R.nextRange q.1) :
    (q.restrict X).IsAdmissibleCoarseState (hotNeighbourhoodOn R X V) X := by
  by_contra hn; exact (factors_ne_zero H hX).1.1.1 (if_neg hn)
theorem exists_component_of_mem_supportZone {y : TorusSite n} (h : y ∈ q.markedZone) :
    ∃ X ∈ chainComponents R.nextRange q.1, y ∈ X ∧ y ∈ (q.restrict X).markedZone := by
  obtain ⟨X, hX, hy⟩ := exists_mem_chainComponents (r := R.nextRange)
    (ClusterExpansionOfAStep.CoarseFactors.markedZone_subset q h)
  exact ⟨X, hX, hy, mem_controlRegion_restrict.mpr ⟨h, hy⟩⟩
end Admitted
-- Field
abbrev emptyFamilySetting (V : TorusField n) (q : CoarseState R n) : ChartSetting R n :=
  (hotCaseGround R V q).settingWithFamily GasFamily.empty
abbrev frameGaugeField (V : TorusField n) (q : CoarseState R n) : TorusField (n * R.params.side) :=
  (emptyFamilySetting V q).field 0
theorem mem_emptyFamilySetting_free_iff (b : TorusBond (n * R.params.side)) :
    b ∈ (emptyFamilySetting V q).free ↔ b ∈ markedBonds R (hotCoreSites R V) ∧ b ∉ q.storedFieldBonds := by
  simpa only [BlockZones.isRecorded_iff_storedFieldBonds] using!
    GroundWeight.mem_free_settingOf_empty_iff (G := hotCaseGround R V q) (b := b)
theorem baseChoice_at (q : CoarseState R n) (y : TorusSite n) :
    q.baseChoice (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) =
      match q.markAt y with
      | some s => torusSiteInFrame (stepBlockFrame R.params.side n) 0 (blockSite y s.basePoint)
      | none => cellCentre (stepBlockFrame R.params.side n).depth (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) := by
  unfold CoarseState.baseChoice
  erw [toTorusSite_torusSiteInFrame (j := (stepBlockFrame R.params.side n).top) stepBlockFrame_period_one]
  cases q.markAt y <;> rfl
section Coordinates
include H
theorem isExtension_frameGaugeField :
    q.IsExtension (hotCoreSites R V) (frameGaugeField V q) q.labelSet q.labeling q.storedBadBonds q.baseChoice := by
  refine ⟨fun c hc => ?_, fun z => ⟨fun h => ⟨h, parentBlock_mem_markedZone_of_label h⟩, And.left⟩, fun z _ _ => rfl,
    fun c => ⟨fun h => ⟨h, parentBlock_mem_markedZone_of_bad h⟩, And.left⟩,
    fun y s hs => by
      simp only [baseOffset, baseChoice_at, hs, toTorusSite_torusSiteInFrame stepBlockFrame_period_zero, siteOffset_blockSite],
    fun c hc hn => absurd (parentBlock_mem_markedZone_of_bad hc) hn,
    fun z hz hn => absurd (parentBlock_mem_markedZone_of_label hz) hn⟩
  exact GroundWeight.fine_of_not_mem_free (G := hotCaseGround R V q) (b := c)
    (fun h => ((mem_emptyFamilySetting_free_iff c).mp h).2 hc)

-- The converse to component admission needs only an extension, so it applies
-- before we know that the fine field has the claimed hot hull.
private theorem frameState : coarseStateOf R (hotCoreSites R V) (frameGaugeField V q) q.labelSet q.labeling
      q.storedBadBonds q.baseChoice = q :=
  ClusterExpansionOfAStep.ComponentAdmission.coarseStateOf_eq_of_isAdmissibleState
    H.wellPosed.readsCaseTests H.isBlockSide.1 V (frameGaugeField V q) q.labelSet q.labeling
    q.storedBadBonds q.baseChoice q H.isHull (fun _ hX => restrict_isAdmissibleState H hX)
    (isExtension_frameGaugeField H)
private theorem frameZone :
    q.markedZone = storedBlocks R.params.side R.range q.storedBadBonds q.labelSet (hotCoreSites R V) := by
  have h := ClusterExpansionOfAStep.markedZone_coarseStateOf (hotCoreSites R V)
    (frameGaugeField V q) q.labelSet q.labeling q.storedBadBonds q.baseChoice
  rwa [frameState H] at h
private theorem frameAttached : ClusterExpansionOfAStep.clusterSites q.storedBadBonds q.labelSet (hotCoreSites R V) ⊆
      attachedSites R.params.side R.range q.storedBadBonds q.labelSet (hotCoreSites R V) := by
  have h := ClusterExpansionOfAStep.storedSites_subset_attached (hotCoreSites R V) (frameGaugeField V q)
    q.labelSet q.labeling q.storedBadBonds q.baseChoice
    H.wellPosed.readsCaseTests.side_le_six_mul_range
  rwa [frameState H] at h
private theorem nearFrameCluster {z x : TorusSite (n * R.params.side)}
    (hz : z ∈ ClusterExpansionOfAStep.clusterSites q.storedBadBonds q.labelSet (hotCoreSites R V))
    (hd : TorusFields.supDist x z ≤ 4 * R.range) : parentBlock R.params.side x ∈ q.markedZone := by
  rw [frameZone H]
  exact ClusterExpansionOfAStep.parentBlock_mem_storedBlocks_of_near R.range _ _ _ (frameAttached H hz) hd
open ClusterExpansionOfAStep.CoarseFactors in
private theorem frameMark_ne_zero {c : TorusBond (n * R.params.side)}
    (hm : c ∈ markedBonds R (hotCoreSites R V)) (hst : c ∈ q.storedFieldBonds) :
    (open Classical in if c ∈ q.storedBadBonds then 1 - bondMark R V (frameGaugeField V q) c
      else bondMark R V (frameGaugeField V q) c) ≠ 0 := by
  have hp : ∏ X ∈ chainComponents R.nextRange q.1, markFactorProduct V q X ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun X hX => (factors_ne_zero H hX).1.2
  rw [prod_markFactorProduct_of_readsCaseTests H.wellPosed.readsCaseTests V (frameGaugeField V q)
    q.labelSet q.labeling q.storedBadBonds q.baseChoice H.isBlockSide.1 (frameState H) H.isHull] at hp
  have hend := ClusterExpansionOfAStep.mem_storedFieldBonds_coarseStateOf (hotCoreSites R V)
    (frameGaugeField V q) q.labelSet q.labeling q.storedBadBonds q.baseChoice (c := c)
  rw [frameState H, ← frameZone H] at hend
  exact Finset.prod_ne_zero_iff.mp hp c (Finset.mem_inter.mpr ⟨hm, mem_bondsOverBlocks_iff.mpr (hend.mp hst)⟩)
end Coordinates
section FrameState
variable (hGood : StepFrames.coldPlaquette_of_small_frameDeviation)
include H hGood
theorem curvature_lt_of_vertex_outside {x : TorusSite (n * R.params.side)} {μ ν : Fin 4} (hlt : μ < ν) {z₀ : TorusSite
    (n * R.params.side)} (hz₀ : z₀ ∈ plaquetteVertices x μ ν) (hout : parentBlock R.params.side z₀ ∉ q.markedZone) :
    TorusFields.curvature (frameGaugeField V q) x μ ν < R.params.threshold / 4 := by
  have hr := H.wellPosed.range_ge_side
  have hL1 : 1 ≤ R.params.side := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hclose (z) (hz : z ∈ plaquetteVertices x μ ν) : TorusFields.supDist z₀ z ≤ 4 :=
    TorusLumps.supDist_le_four_of_mem_plaquetteVertices (x, μ, ν) hz₀ hz
  have hC : ∀ z ∈ plaquetteVertices x μ ν, parentBlock R.params.side z ∉ hotCoreSites R V := fun z hz hc => by
    exact hout (nearFrameCluster H (z := z) (Finset.mem_union_right _ (ClusterExpansionOfAStep.mem_sitesInBlocks.mpr hc))
      (by have := hclose z hz; omega))
  have hradius : 16 ≤ R.range / 2 ^ 11 := by
    have : 2 ^ 40 ≤ R.range := by nlinarith
    omega
  refine hGood R.params δ lam R.anchorRadius σA cg N H.wellPosed.admissible H.coldChain H.two_threshold_le
    R.depth R.range R.nextRange n V
    (Finset.univ \ thickening lumpRange (torusHotSites R.params V)) (hotCoreSites R V) R.params.threshold
    ⟨H.wellPosed.range_le, H.wellPosed.nextRange_ge, hradius⟩ (Or.inl ⟨H.isBlockSide, rfl, rfl, rfl⟩) H.decay_le
    (frameGaugeField V q) x μ ν hlt hC ?_
  rintro b hb ⟨z, hz, hbz⟩; have hσ := H.wellPosed.admissible.σ_pos
  by_cases hf : b ∈ (emptyFamilySetting V q).free
  · have hzero : coordNorm ((0 : FreeCoords (emptyFamilySetting V q).free) ⟨b, hf⟩) = 0 := by
      simp [coordNorm, norm_toImaginary]
    have hdev := FreeBondNeighborhood.deviation_eq_of_mem_free (G := hotCaseGround R V q) (γ := GasFamily.empty)
      H.wellPosed.admissible.L_odd (two_le_size H) H.coldChain 0 ⟨b, hf⟩ (hzero.le.trans zero_le_one)
    rw [← InBoxTransfer.fine_eq_field_zero H.wellPosed.admissible.L_odd (two_le_size H)] at hdev
    exact (hdev.trans hzero).trans_le (by positivity : (0 : ℝ) ≤ R.params.threshold / 64)
  · have hm : b ∈ markedBonds R (hotCoreSites R V) := Finset.mem_filter.mpr ⟨hb, by rw [hbz]; exact hC z hz⟩
    have hst : b ∈ q.storedFieldBonds := Decidable.byContradiction fun hn => hf ((mem_emptyFamilySetting_free_iff b).mpr ⟨hm, hn⟩)
    have hbad : b ∉ q.storedBadBonds := fun hbd => by
      apply hout
      refine nearFrameCluster H (z := b.1) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b, hbd, rfl⟩))) ?_
      have h1 := BlockPlaces.sameParent_supDist_le hbz
      nlinarith [hclose z hz, TorusFields.supDist_triangle_right z₀ z b.1]
    have hk := frameMark_ne_zero H hm hst; rw [if_neg hbad] at hk
    exact (FreeBondNeighborhood.deviation_lt_of_bondMark_ne_zero hk).le
theorem parentBlock_mem_markedZone_of_hot {x : TorusSite (n * R.params.side)} {μ ν : Fin 4} (hlt : μ < ν)
    (hs : R.params.threshold ≤ TorusFields.curvature (frameGaugeField V q) x μ ν) {z : TorusSite (n * R.params.side)}
    (hz : z ∈ plaquetteVertices x μ ν) : parentBlock R.params.side z ∈ q.markedZone := by
  by_contra hn; linarith [curvature_lt_of_vertex_outside H hGood hlt hz hn, H.wellPosed.admissible.σ_pos]
omit hGood in
theorem frameHotLumpSites_restrict (X : Finset (TorusSite n)) :
    frameHotLumpSites R.params (sitesInBlocks R.params.side (q.restrict X).markedZone) (q.restrict X).storedField =
      hotLumpsOn R.params (sitesInBlocks R.params.side (q.restrict X).markedZone) (frameGaugeField V q) := by
  rw [CongruentAdmission.frameHotLumpSites_eq_hotLumpsOn]
  exact ClusterExpansionOfAStep.CoarseFactors.hotLumpsOn_restrict V (frameGaugeField V q)
    q.labelSet q.labeling q.storedBadBonds q.baseChoice H.wellPosed.admissible (frameState H) X
theorem exists_component_of_mem_torusHotLumps {l : Finset (TorusSite (n * R.params.side))}
    (hl : l ∈ torusHotLumps R.params (frameGaugeField V q)) : ∃ X ∈ chainComponents R.nextRange q.1,
      l ∈ frameHotLumpSites R.params (sitesInBlocks R.params.side (q.restrict X).markedZone) (q.restrict X).storedField := by
  have hLn : R.params.side ∣ n * R.params.side := Dvd.intro_left _ rfl
  obtain ⟨x, μ, ν, hlt, hs, z, hz, rfl⟩ := (mem_torusHotLumps_iff R.params H.wellPosed.admissible hLn _ l).mp hl
  have h0 := parentBlock_mem_markedZone_of_hot H hGood hlt hs (z := x) (by simp [plaquetteVertices])
  obtain ⟨X, hX, hy, _⟩ := exists_component_of_mem_supportZone H h0; refine ⟨X, hX, ?_⟩
  rw [frameHotLumpSites_restrict H, mem_hotLumpsOn_iff R.params H.wellPosed.admissible hLn]
  refine ⟨x, μ, ν, hlt, hs, fun z' hz' => ClusterExpansionOfAStep.mem_sitesInBlocks.mpr ?_, z, hz, rfl⟩
  have h1 := parentBlock_mem_markedZone_of_hot H hGood hlt hs hz'
  refine mem_controlRegion_restrict.mpr ⟨h1, mem_of_mem_chainComponents_of_supDist_le hX hy
    (ClusterExpansionOfAStep.CoarseFactors.markedZone_subset q h1) ?_⟩
  have hr := H.wellPosed.nextRange_ge
  have h2 := TorusBlocks.supDist_parentBlock_le H.wellPosed.admissible.L_odd x z'
  have h3 := InBoxTransfer.supDist_le_two_of_mem_plaquetteVertices hz'; omega
theorem thickening_torusHotSites_subset_labelSet :
    thickening (2 * R.range) (torusHotSites R.params (frameGaugeField V q)) ⊆ q.labelSet := fun {z} hz => by
  obtain ⟨u, hu, hd⟩ := (mem_thickening _ _ _).mp hz
  obtain ⟨l, hl, hul⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨X, hX, hcut⟩ := exists_component_of_mem_torusHotLumps H hGood hl
  exact (mem_labelSet_restrict.mp ((restrict_isAdmissibleState H hX).hotHull_subset
    ((mem_thickening _ _ _).mpr ⟨u, Finset.mem_biUnion.mpr ⟨l, hcut, hul⟩, hd⟩) :)).1
theorem isHullState_frameGaugeField : IsHullState R.params R.range (frameGaugeField V q) q.labelSet := by
  refine ⟨thickening_torusHotSites_subset_labelSet H hGood, fun Xc hXc => ?_⟩
  rw [ClusterExpansionOfAStep.CoarseFactors.labelComponents_eq_biUnion H.wellPosed.readsCaseTests] at hXc
  obtain ⟨X, hX, hc⟩ := Finset.mem_biUnion.mp hXc
  obtain ⟨l, hl, hne⟩ := (restrict_isAdmissibleState H hX).component_meets Xc hc
  have hLn : R.params.side ∣ n * R.params.side := Dvd.intro_left _ rfl
  rw [frameHotLumpSites_restrict H] at hl
  exact ⟨l, hotLumpsOn_subset_torusHotLumps H.wellPosed.admissible hLn _ _ hl, hne⟩
omit hGood in
theorem storedBadBonds_subset_markedBonds : q.storedBadBonds ⊆ markedBonds R (hotCoreSites R V) := by
  intro c hc
  obtain ⟨X, hX, hy, _⟩ := exists_component_of_mem_supportZone H (parentBlock_mem_markedZone_of_bad hc)
  have h1 := (restrict_isAdmissibleState H hX).badBonds_subset (mem_storedBadBonds_restrict.mpr ⟨hc, hy⟩)
  unfold markedBonds at h1 ⊢
  have he := StepSettings.mem_hotNeighbourhoodOn_iff R H.wellPosed.admissible H.isBlockSide.1
    H.wellPosed.nextRange_ge (V := V) H.isHull.1 hX hy
  exact match Finset.mem_filter.mp h1 with | ⟨hb, hn⟩ => Finset.mem_filter.mpr ⟨hb, fun h => hn (he.mpr h)⟩
theorem nearbyLumps_stepHotLumps_eq_empty {y : TorusSite n} (hy : q.markAt y = none) :
    nearbyLumps (stepHotLumps R.params (frameGaugeField V q)) (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) = ∅ := by
  refine InBoxTransfer.nearbyLumps_eq_empty_of_no_hot_site H.wellPosed.admissible _ _ fun z hsite hd => ?_
  have h1 := _root_.YangMills.Construction.TorusBlocks.supDist_le_mul_supDist_parentBlock_add_one H.wellPosed.admissible.L_odd
    (blockSite (L := R.params.side) y (fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩)) z
  rw [parentBlock_blockSite] at h1; have h2 := h1.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hd))
  have hr := H.wellPosed.range_ge_side
  have hlab := thickening_torusHotSites_subset_labelSet H hGood
    ((mem_thickening _ _ _).mpr ⟨z, hsite, h2.trans (by omega)⟩)
  have hm := mem_controlRegion.mp (parentBlock_mem_markedZone_of_label hlab)
  simp [parentBlock_blockSite, hy] at hm
open ClusterExpansionOfAStep.CoarseFactors in
theorem baseLaw_frameGaugeField_ne_zero (hB : ClusterExpansionOfAStep.BaseLawIsProduct) :
    baseLaw (frameGaugeField V q) q.baseChoice ≠ 0 := by
  rw [hB R n (frameGaugeField V q) q.baseChoice]; refine Finset.prod_ne_zero_iff.mpr fun c _ => ?_
  obtain ⟨y, rfl⟩ := torusSiteInFrame_surjective (stepBlockFrame R.params.side n) 1 stepBlockFrame_period_one c
  rw [baseChoice_at]
  cases hs : q.markAt y with
  | none =>
    simp [blockBaseWeight, TorusLumps.baseSitesAt, nearbyLumps_stepHotLumps_eq_empty H hGood hs]
    exact Finset.mem_singleton_self _
  | some s =>
    have hz : y ∈ q.markedZone := mem_controlRegion.mpr (by rw [hs]; rfl)
    obtain ⟨X, hX, hyX, hyz⟩ := exists_component_of_mem_supportZone H hz
    have hbase := (factors_ne_zero H hX).2; unfold baseFactorProduct at hbase
    have hf := (Finset.prod_ne_zero_iff.mp hbase) y hyz
    rw [ClusterExpansionOfAStep.markAt_restrict, if_pos hyX, hs] at hf
    have he := nearbyLumps_frameHotLumps_restrict_of_readsCaseTests H.wellPosed.readsCaseTests V
      (frameGaugeField V q) q.labelSet q.labeling q.storedBadBonds q.baseChoice
      (frameState H) (isHullState_frameGaugeField H hGood) hX hyz
    rwa [← blockBaseWeight_congr R.params _ he]
open ClusterExpansionOfAStep.CoarseFactors in
theorem isHotCase_hotCaseGround (hB : ClusterExpansionOfAStep.BaseLawIsProduct) :
    (hotCaseGround R V q).IsCanonicalHot := by
  refine ⟨H.isBlockSide, rfl, rfl, H.isHull, H.factor_ne_zero, ?_⟩
  let G := hotCaseGround R V q
  have hY : G.groundSetting.support = q.labelSet :=
    (StepGas.groundSetting_support G).trans (BlockZones.labelSet_state_eq (G := G)).symm
  have hsig : (⟨G.groundSetting.support, G.groundSetting.labelling⟩ : Σ Y : Finset (TorusSite (n * R.params.side)),
    (Y → R.labels.Ω)) = ⟨q.labelSet, q.labeling⟩ := FamilyZones.sigma_labelling_ext hY fun z h₁ h₂ =>
    Sum.inr.inj ((StepGas.labelAt_of_mem_groundSetting_support G z h₁).symm.trans
    (ClusterExpansionOfAStep.labelAt_eq_inr_labeling q ⟨z, h₂⟩))
  let P (u : Σ Y : Finset (TorusSite (n * R.params.side)), (Y → R.labels.Ω)) :=
    G.Realizes (frameGaugeField V q) u.1 u.2 q.storedBadBonds q.baseChoice
  rw [ClusterExpansionOfAStep.BlockActivityMeasurability.groundSetting_bases]
  change P ⟨G.groundSetting.support, G.groundSetting.labelling⟩
  rw [hsig]; unfold P GasGround.Realizes
  refine ⟨ frameState H, isHullState_frameGaugeField H hGood, storedBadBonds_subset_markedBonds H,
    fun z hz => frameAttached H (Finset.mem_union_left _ hz), ?_, fun c hm hst => frameMark_ne_zero H hm
    ((BlockZones.isRecorded_iff_storedFieldBonds G c).mp hst), baseLaw_frameGaugeField_ne_zero H hGood hB⟩
  have hp : ∏ X ∈ chainComponents R.nextRange q.1, clusterFactorProduct q X ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun X hX => (factors_ne_zero H hX).1.1.2
  rw [prod_clusterFactorProduct_of_readsCaseTests H.wellPosed.readsCaseTests V (frameGaugeField V q)
    q.labelSet q.labeling q.storedBadBonds q.baseChoice H.isBlockSide (frameState H)] at hp
  exact Finset.prod_ne_zero_iff.mp hp
end FrameState
theorem hullStateIsHotCase_holds (hB : ClusterExpansionOfAStep.BaseLawIsProduct)
    (hGood : StepFrames.coldPlaquette_of_small_frameDeviation)
    : StepGas.HullStateIsHotCase := fun T hD => by
  obtain ⟨yF, hyF⟩ := StepFloors.eventuallyAbove T hD _ 1 (mul_pos (StepFloors.N_pos hD 0) hD.σ_pos) one_pos
  refine ⟨yF, fun y hy R hR hF n _ hside V q hq hphi => ?_⟩
  have fl := hyF R.coupling (hy.trans hR.le_coupling); have hchain := hR.chainConstants hD
  have hgap : T.N 0 * R.params.threshold * Real.exp (-(T.δ₁ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) ≤
      R.params.threshold / 128 := by
    rw [hR.threshold_eq]; exact (StepFloors.cold_tail_le hD fl le_rfl).trans (by linarith [hD.σ_pos])
  exact isHotCase_hotCaseGround (V := V) (q := q) (δ := T.δ₁) (lam := T.lam) (σA := T.σA) (cg := T.cg) (N := T.N)
    ⟨hF, hside, hchain, by rw [hR.threshold_eq]; exact hD.σ_le, hgap, hq, hphi⟩ hGood hB
end HullStates
end
set_option linter.unusedSectionVars false
open MeasureTheory RenormalizationStepParameters
namespace ClusterExpansionOfAStep
open ColdStepAtMirrorFrames BlockZones SpinFamilies FamilyZones
namespace FamilyInner
variable {G : GasGround R n} {Γ : Finset G.GasSpin}
theorem bondMark_nonneg (V : TorusField n) (W : TorusField (n * R.params.side)) (b : TorusBond (n * R.params.side)) :
    0 ≤ bondMark R V W b := CoarseFactorLocality.cutoffFactor_nonneg _
theorem caseIntegrand_eq_restIntegrand_mul (F : CaseFunctional R n) {bad : Finset (TorusBond (n * R.params.side))}
    {Yt : Finset (TorusSite (n * R.params.side))} {b : BaseChoice R.params.side n}
    {free : Finset (TorusBond (n * R.params.side))}
    (hf : free ⊆ markedBonds R G.cut) (hb : Disjoint free bad) (W : TorusField (n * R.params.side))
    (ν : G.state.unlabelled Yt → R.labels.Ω) :
    G.caseIntegrand F bad Yt b W ν = G.restIntegrand F bad Yt b free ν (G.state.fieldWithStoredLinks W) *
        ∏ β : free, ENNReal.ofReal (bondMark R G.coarse (G.state.fieldWithStoredLinks W) β.1) := by
  unfold GasGround.caseIntegrand GasGround.restIntegrand
  by_cases ht : IsHullState R.params R.range (G.state.fieldWithStoredLinks W) Yt ∧
      coarseStateOf R G.cut (G.state.fieldWithStoredLinks W) Yt (G.state.fillLabels Yt ν) bad b = G.state
  · rw [if_pos ht, if_pos ht, mul_assoc]; congr 1
    have hsplit : markProduct R G.cut G.coarse (G.state.fieldWithStoredLinks W) bad = G.remainingMarks free bad
      (G.state.fieldWithStoredLinks W) * ∏ β : free, bondMark R G.coarse (G.state.fieldWithStoredLinks W) β.1 := by
      unfold markProduct GasGround.remainingMarks; rw [← Finset.prod_sdiff hf]; congr 1
      rw [Finset.prod_coe_sort free (fun β => bondMark R G.coarse (G.state.fieldWithStoredLinks W) β)]
      exact Finset.prod_congr rfl fun β hβ => by rw [if_neg (Finset.disjoint_left.mp hb hβ)]
    unfold stepWeight
    rw [hsplit, ← mul_assoc, ENNReal.ofReal_mul' (Finset.prod_nonneg fun β _ => bondMark_nonneg _ _ _),
      ENNReal.ofReal_prod_of_nonneg fun β _ => bondMark_nonneg _ _ _]
  · rw [if_neg ht, if_neg ht, zero_mul]
-- Facts
theorem activity_nonneg (hc : IsCutoff R.ballRadius R.barrierFn) (hrow : R.HasExpansions)
    (hside : IsBlockTorusSide R.params (n * R.params.side))
    (θ : GasSupport R n) (s : SupportState θ) : 0 ≤ G.activity θ s := by
  refine mul_nonneg (mul_nonneg ?_ (Finset.prod_nonneg fun _ _ => hrow.2.factor_nonneg _ hside _ _ _ _))
    (Finset.prod_nonneg fun y _ => ?_)
  · exact (prod_marks_bounds R hc G.coarse (G.frameField (GasFamily.single θ s))
      (θ.coreBonds ∩ markedBonds R G.cut) θ.1).1
  · exact (CoarseFactorLocality.blockBaseWeight_mem_unit (R := R) (n := n) _ _ _).1
theorem isGasFamily_familyData (hΓ : G.IsPairwiseFarApart Γ) (c : FamilyState G Γ) :
    G.IsGasFamily (G.familyData c) := by
  refine ⟨fun θ h => ?_, fun θ θ' h h' e => ?_⟩
  · obtain ⟨i, rfl⟩ := (occupies_familyData_iff c).mp h; exact i.1.2
  · obtain ⟨i, rfl⟩ := (occupies_familyData_iff c).mp h; obtain ⟨j, rfl⟩ := (occupies_familyData_iff c).mp h'
    exact hΓ i.1 i.2 j.1 j.2 fun h => e (congrArg Subtype.val h)
end FamilyInner
open FamilyInner in
theorem familyInnerLintegral_proof (hSw : FamilyAdmissionAtParameters) (hFc : CaseFactorProductStatement)
    (hTe : FamilyRecoversState) (hBo : CaseIntegrandMeasurable)
    (hPo : PotentialFactorization) (hFr : HaarInChartCoordinates) : FamilyInnerLintegral := by
  intro T hT; obtain ⟨y₁, hSw⟩ := hSw T hT; refine ⟨y₁, fun y hy R hR hx' n _ G hG => ?_⟩
  have ha := hSw y hy R hR n G hG
  have hfit := ha.admissible; have hblock := ha.range_ge
  have hL1 : 1 ≤ R.params.side := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hfar : 64 * R.params.side ≤ R.range := by omega
  refine ⟨hfar, fun F hF Γ hΓ c ν hν => ?_⟩
  have hbig : 1 ≤ R.range := by omega
  have hr2 : R.params.side ≤ 2 * R.range := by omega
  have hcut : IsCutoff R.ballRadius R.barrierFn := hR.cutoff_at_ball hT
  have hrow : R.HasExpansions := hR.isStep.1
  have hRC : R.ReadsCaseTests :=
    ⟨hrow, hfit, hR.isStep.2.2, by have := hR.isStep.2.2; omega, hblock⟩
  have hread := readable_of_admissibleGround hG hfit hrow hfar (by omega) ha.weight_empty (isGasFamily_familyData hΓ c)
  have hn2 := hread.two_le; have hside := hread.blockSide
  obtain ⟨Z, hZ⟩ := hread.exists_zone; have hsep := coresDisjoint_familyData hΓ hr2 c
  have hsub : (G.familySetting c).free ⊆ markedBonds R G.cut := fun b hb => (mem_free_settingOf hb).1
  have hdis : Disjoint (G.familySetting c).free (G.familyBadBonds Γ) := Finset.disjoint_left.mpr fun b hb hb' => by
    have h1 := far_of_mem_bad hZ hb (familyBadBonds_subset_bad c hb')
    rw [supDist_self] at h1; omega
  have hHm := (hBo R hfit hrow hcut n G hG).2.1 F hF (G.familyBadBonds Γ) (G.familySetting c).free (G.familySites Γ)
    (G.familySetting c).bases ν
  refine Eq.trans ?_ ((hFr R hfit.L_odd hcut n hn2 (G.familySetting c) (G.freeBlocks Γ)
    (isChartCover_familySetting hZ hbig c) _ hHm
    (restIntegrandGaugeInvariant_of_range R hfit hrow hfar n G hG F hF Γ hΓ c ν)).trans ?_)
  · refine lintegral_congr fun W => ?_
    rw [caseIntegrand_eq_restIntegrand_mul F hsub hdis, fieldWithStoredLinks_insertLinks hZ hbig hfar c hsep]
    rfl
  have hpos := StepSetup.chartRadius_bounds hT hR.params_eq hR.anchorRadius_eq
  have hfin : ENNReal.ofReal (R.functional (n * R.params.side) (trivialField (n * R.params.side))) * ENNReal.ofReal
    (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) * G.familyActivity c ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    unfold GasGround.familyActivity; split
    · exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  -- Pull the finite family factor inside before comparing the integrands.
  rw [ChartSetting.settingIntegral, ← mul_assoc _ (G.familyActivity c), ← lintegral_const_mul' _ _ hfin]
  refine lintegral_congr fun η => ?_; by_cases hc : (G.familySetting c).cutoffProduct η = 0
  · rw [hc, zero_mul, zero_mul, ENNReal.ofReal_zero, mul_zero, mul_zero, mul_zero]
  have hlt : η ∈ openBallsIn R (G.familySetting c).free :=
    Classical.byContradiction fun hn => hc (cutoffProd_eq_zero hn)
  have hin : (G.familySetting c).InBalls η := fun b => (hlt b).le
  have hcpos : 0 < (G.familySetting c).cutoffProduct η := cutoffProd_pos hlt
  have hsig := familySites_fillLabels_eq c ν hsep hν
  have htest := hTe R hread.far n G hG Γ hΓ c
  have hDq (w) : R.labelWeight (n * R.params.side) w (G.familySites Γ) (G.state.fillLabels _ ν) = R.labelWeight
    (n * R.params.side) w (G.familySetting c).support (G.familySetting c).labelling := congrArg (fun p : Σ Y : Finset
    (TorusSite (n * R.params.side)), Y → R.labels.Ω => R.labelWeight (n * R.params.side) w p.1 p.2) hsig
  have hFe : ∀ w, F w (G.familySites Γ) (G.state.fillLabels _ ν) (G.familyBadBonds Γ) (G.familySetting c).bases =
      F w (G.familySetting c).support (G.familySetting c).labelling (G.familyBadBonds Γ) (G.familySetting c).bases :=
    fun w => congrArg (fun p : Σ Y : Finset (TorusSite (n * R.params.side)), Y → R.labels.Ω =>
      F w p.1 p.2 (G.familyBadBonds Γ) (G.familySetting c).bases) hsig
  by_cases hall : ∀ i : Γ, G.IsAllowed i.1.1 (c i)
  · have hs : (G.familySetting c).IsAdmissible := by
      refine ha.of_weight (G.familyData c) 0 (GasSettings.hasWeightAt_family hread (@fun θ h => ?_))
      obtain ⟨i, rfl⟩ := (occupies_familyData_iff c).mp h; simpa only [state_familyData] using hall i
    obtain ⟨hD, hj, he⟩ := hPo R hfit hrow hpos.1 hpos.2 n (GasGround.canonical_side_le hG)
      (G.familySetting c) hs η hin
    have hull : IsHullState R.params R.range ((G.familySetting c).field η) (G.familySites Γ) := by
      simpa only [support_familySetting] using hs.isHull η hin
    unfold GasGround.restIntegrand; rw [if_pos (And.intro hull (htest η ν)), hDq, hFe]
    have hst := congrArg (fun p : Σ Y : Finset (TorusSite (n * R.params.side)), Y → R.labels.Ω =>
      coarseStateOf R G.cut ((G.familySetting c).field 0) p.1 p.2 (G.familyBadBonds Γ) (G.familySetting c).bases) hsig
    have hfa := familyFactorization_of_readable hFc hRC hG hΓ c hread hs (by
      rw [← InBoxTransfer.field_zero_eq_frameField (G := G) (γ := G.familyData c) hfit.L_odd hread.two_le]
      exact hst.symm.trans (htest 0 ν)) η hin
    have hP := (G.coarseFactorProduct_pos hG hrow hcut).le
    have hclass (i : Γ) : 0 ≤ G.activity i.1.1 (c i) := activity_nonneg hcut hrow hside _ _
    have hkey : R.labelWeight (n * R.params.side) ((G.familySetting c).field η) (G.familySetting c).support
            (G.familySetting c).labelling *
          baseLaw ((G.familySetting c).field η) (G.familySetting c).bases * (G.familySetting c).kernelProduct η *
          G.remainingMarks (G.familySetting c).free (G.familyBadBonds Γ) ((G.familySetting c).field η) *
          ((G.familySetting c).cutoffProduct η * (G.familySetting c).haarJacobian η) =
        R.functional (n * R.params.side) (trivialField (n * R.params.side)) *
          (((∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) *
              ∏ i : Γ, G.activity i.1.1 (c i)) *
            ((G.familySetting c).cutoffProduct η * Real.exp (-(G.familySetting c).potential η))) := by
      rw [← hfa]
      linear_combination (baseLaw (R := R) ((G.familySetting c).field η) (G.familySetting c).bases *
        G.remainingMarks (G.familySetting c).free (G.familyBadBonds Γ) ((G.familySetting c).field η) *
        (G.familySetting c).cutoffProduct η) * he
    have hCJ : 0 ≤ (G.familySetting c).cutoffProduct η * (G.familySetting c).haarJacobian η := (mul_pos hcpos hj).le
    have hker : (∏ e : (stepBlockFrame R.params.side n).Cell × Fin 4,
        bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 ((G.familySetting c).field η))
          (readAtLevel (stepBlockFrame R.params.side n) 1 G.coarse) (G.familySetting c).bases e) =
        (G.familySetting c).kernelProduct η := rfl
    rw [hker, mul_assoc, ← ENNReal.ofReal_mul' hCJ, hkey, GasGround.familyActivity, if_pos hall,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hclass i), ENNReal.ofReal_mul hD.le,
      ENNReal.ofReal_mul (mul_nonneg hP (Finset.prod_nonneg fun i _ => hclass i)), ENNReal.ofReal_mul hP]
    ring
  · rw [GasGround.familyActivity, if_neg hall, mul_zero, zero_mul]
    push Not at hall; obtain ⟨i, hi⟩ := hall
    suffices h0 : G.restIntegrand F (G.familyBadBonds Γ) (G.familySites Γ) (G.familySetting c).bases
        (G.familySetting c).free ν ((G.familySetting c).field η) = 0 by rw [h0, zero_mul]
    · by_contra hne; unfold GasGround.restIntegrand at hne
      split at hne
      · rename_i ht
        have hn := (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp hne).2)).ne'
        rw [hDq] at hn; simp only [mul_ne_zero_iff] at hn; obtain ⟨⟨⟨h5, h6⟩, -⟩, h4⟩ := hn
        have hull' : IsHullState R.params R.range ((G.familySetting c).field η) (G.familySetting c).support := by
          exact (support_familySetting c).symm ▸ ht.1
        apply hi
        have hw : G.HasWeightAt (G.familyData c) η := by
          refine ⟨hlt, hull', ?_, h6, @fun b hb hnf hnb => ?_⟩
          · rw [hrow.2.form _ hside _ _ _ hull'] at h5
            exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h5).2
          · have hm : b ∈ markedBonds R G.cut := Finset.mem_filter.mpr
              ⟨hb, fun hC => hnb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hC⟩))⟩
            have := Finset.prod_ne_zero_iff.mp h4 b (Finset.mem_sdiff.mpr ⟨hm, hnf⟩)
            rwa [if_neg fun h => hnb (familyBadBonds_subset_bad c h)] at this
        have h := allowed_of_admissible_family hread (ha.of_weight (G.familyData c) η hw) i.1.1
          ((occupies_familyData_iff c).mpr ⟨i, rfl⟩)
        rwa [state_familyData] at h
      · exact hne rfl
end ClusterExpansionOfAStep
namespace StepGas
open ProbabilityTheory Dobrushin

/-- The current cold chart, including its potential and cutoff, is independent
of the inverse coupling assigned to the next scale. -/
private theorem coldImageIntegral_nextCoupling (R : StepSetup) (V : TorusField n) (b : ℝ) :
    coldImageIntegral R V = coldImageIntegral { R with nextCoupling := b } V := by
  cases R
  rfl

theorem coldGasBounds_holds (hz : MarkedIntegralEqPartitionOfCouplingLe)
    (hS : coarseStateGasStatement) (hc : ClusterExpansionOfAStep.GasColumnsSmall)
    (hf : ClusterExpansionOfAStep.GasDensityForgets) : ColdGasBounds := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hz (AtSmallStepRate.and hc (AtSmallStepRate.and hf hS))) ?_
  rintro T hT ⟨⟨y₁, hz⟩, ⟨y₂, hc⟩, ⟨y₃, hf⟩, ⟨y₄, hS⟩⟩
  refine ⟨max 0 (max y₁ (max y₂ (max y₃ y₄))), fun y hy R hR hA => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hy0, hy1, hy2, hy3, hy4⟩ := hy
  have hx : 0 ≤ R.coupling := hy0.trans hR.le_coupling
  -- The cold observables ignore nextCoupling, so fix it at the current coupling.
  let R₀ : StepSetup := { R with nextCoupling := R.coupling }
  have hnext : R.coupling ≤ 1.01 * R.coupling := by linarith
  have hR₀ : R₀.OnParameters T y :=
    ⟨hR.params_eq, hR.anchorRadius_eq, hR.barrierFn_eq, hR.le_coupling, hR.isStep.1, hnext, Nat.le_succ _⟩
  have tie := hz y hy1 R₀ hR₀ hnext; have col := hc y hy2 R₀ hR₀ hnext
  have fgt := hf y hy3 R₀ hR₀ hnext
  have cold : ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ V : TorusField n, IsCold (9 / 8 * R.params.threshold) V →
    (coldCaseGround R₀ V).IsCanonicalGround := fun n _ hn V hV => Or.inl ⟨hn, hV, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n _ hn V hV A Y; have hV' : IsCold (9 / 8 * T.threshold) V := hR.threshold_eq ▸ hV
    obtain ⟨hZ, -⟩ := tie n (hR.n₀_eq ▸ hn) V hV'
    let G := coldCaseGround R₀ V; have hall := col n G (cold n hn V hV)
    have hw := ClusterExpansionOfAStep.coldWeight_pos G hall
    have hp := ClusterExpansionOfAStep.xi_pos G hall A
    obtain ⟨hlo, hhi⟩ := ClusterExpansionOfAStep.xi_insert_ratio_bounds G hall A Y
    have hD := hR.functional_trivial_pos hT
      (hn.trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero R.params.side_ne.out)))
    have hscale := mul_pos hD hw
    have heq (B : Finset (TorusSite n)) : R.markedIntegral B V =
        R.functional (n * R.params.side) (trivialField _) * G.coldWeight * G.xi B := by
      rw [GasGround.xi, mul_assoc, mul_comm G.coldWeight, div_mul_cancel₀ _ hw.ne']; exact hZ B
    rw [heq A, heq (insert Y A)]
    refine ⟨mul_pos hscale hp, ?_, mul_le_mul_of_nonneg_left ((div_le_one hp).mp hhi) hscale.le⟩
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hlo) hscale.le
  · intro n n' _ _ hn hn' V V' Y Y' m hm h1 h2 hV hV' hag
    have c1 : IsCold (9 / 8 * T.threshold) V := hR.threshold_eq ▸ hV
    have c2 : IsCold (9 / 8 * T.threshold) V' := hR.threshold_eq ▸ hV'
    have e1 : (coldCaseGround R₀ V).blockDensity Y = R.blockDensity n Y V := (tie n (hR.n₀_eq ▸ hn) V c1).2 Y
    have e2 : (coldCaseGround R₀ V').blockDensity Y' = R.blockDensity n' Y' V' := (tie n' (hR.n₀_eq ▸ hn') V' c2).2 Y'
    have hg : GroundsAgreeNear (coldCaseGround R₀ V) (coldCaseGround R₀ V')
        Y Y' m :=
      ⟨h1, h2, hag, fun _ _ => by simp [coldCaseGround], fun _ _ => by
        simp [coldCaseGround, emptyCoarseState, CoarseState.markAt]⟩
    have := fgt n n' _ _ Y Y' m (cold n hn V hV) (cold n' hn' V' hV') hm hg; rwa [e1, e2, ← hR.rt_eq] at this
  · intro n _ hn V hV
    -- All spins are vacant when every block is marked. The resulting chart
    -- differs from the cold chart only by resetting the field at zero.
    let G := coldCaseGround R₀ V
    have hground : G.IsCanonicalGround := cold n (hR.n₀_eq.symm ▸ hn) V (hR.threshold_eq.symm ▸ hV)
    obtain ⟨hw, _⟩ := col n G hground (fun _ => False)
    obtain ⟨_, hpos, he, _⟩ := hS y hy4 R₀ hR₀ hnext n G hground
    have hd := ClusterExpansionOfAStep.partitionFunction_univ_of_measurable G hw.measurable_weightDensity
    have hv : R.markedIntegral Finset.univ V = R.functional (n * R.params.side) (trivialField _) *
      (G.partitionFunction Finset.univ).toReal := (tie n hn V hV).1 _
    rw [hv, hd, ENNReal.toReal_ofReal hpos.le, he, coldImageIntegral_nextCoupling R V R.coupling]
    unfold coldImageIntegral
    refine congrArg (fun a : ℝ => R.functional (n * R.params.side) (trivialField _) * a) ?_
    dsimp only [G]; rw [ColdCaseGround.groundSetting_coldCaseGround]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only; unfold ChartSetting.potential
    have hOdd : Odd R.params.side := hR.side_eq.symm ▸ hT.L_odd
    rw [ColdCaseGround.field_fine_field_zero (coldChartSetting R₀ V)
      hOdd ((by norm_num : 2 ≤ 4096).trans (hT.n₀_ge.trans hn)) (Finset.Subset.refl _) η]
    rfl
end StepGas
end YangMills.Construction
