import YangMills.Polymers.Contours.ClassesOfTheGas
import YangMills.Polymers.Contours.AttachedClustersOfAStep
import YangMills.Polymers.Contours.TreesOfABlock
open scoped Classical
open scoped Quaternion
namespace YangMills.Construction
open BlockAverages TorusFields TorusLumps StepSettings StepGas StepCosts BlockTrees ColdStepAtMirrorFrames
variable {R : StepSetup} {n : ℕ} [NeZero n]
namespace StepGas.GasGround.IsCanonicalGround
variable {n' : ℕ} [NeZero n'] {G : GasGround R n} {G' : GasGround R n'}
/-- The mark already records core membership. For a hot ground this is part
of the realization of its state, and a cold ground has no marks at all. -/
theorem mem_cut_iff (hG : G.IsCanonicalGround) (z : TorusSite n) :
    z ∈ G.cut ↔ ∃ s, G.state.markAt z = some s ∧ s.isCore = true := by
  rcases hG with h | h
  · have hem : z ∉ G.state.1 := by simp [h.state_empty]
    simp [h.cut_eq, CoarseState.markAt, hem]
  rw [← h.realized.1, ClusterExpansionOfAStep.markAt_coarseStateOf]; split_ifs with hm
  · simp [blockConfigAt]
  · exact iff_of_false (fun hz => hm (Finset.mem_union_left _ hz)) (by simp)
theorem agreeNear (hG : G.IsCanonicalGround) (hG' : G'.IsCanonicalGround) {y : TorusSite n} {y' : TorusSite n'} {m : ℕ}
    (hag : StatesAgreeNear R.params G.coarse G'.coarse G.state.1 G'.state.1 G.state.2 G'.state.2 y y' m) :
    GroundsAgreeNear G G' y y' m := by
  obtain ⟨hn, hn', hfields, hmem, hlab, -⟩ := hag
  have marks (h) (hh : OffsetInBox m h) : G.state.markAt (y + siteOfInt h) = G'.state.markAt (y' + siteOfInt h) := by
    unfold CoarseState.markAt; by_cases h₁ : y + siteOfInt h ∈ G.state.1
    · have h₂ := (hmem h hh).mp h₁
      simp only [dite_eq_left h₁, dite_eq_left h₂]; rw [hlab h hh h₁ h₂ (Finset.mem_univ _)]
    · simp only [dite_eq_right h₁, dite_eq_right (mt (hmem h hh).mpr h₁)]
  refine ⟨hn, hn', hfields, fun h hh => ?_, marks⟩; rw [hG.mem_cut_iff, hG'.mem_cut_iff, marks h hh]
end StepGas.GasGround.IsCanonicalGround

theorem ClusterExpansionOfAStep.BlockActivityMeasurability.sites_empty :
    (GasFamily.empty : GasFamily R n).sites = ∅ := by simp [GasFamily.sites, GasFamily.Occupies, GasFamily.empty]
namespace ClusterExpansionOfAStep.ColdGasIdentity
variable (R)
theorem markAt_empty (y : TorusSite n) : (emptyCoarseState R : CoarseState R n).markAt y = none := by
  simp [CoarseState.markAt, emptyCoarseState]
theorem labelAt_empty (z : TorusSite (n * R.params.side)) :
    (emptyCoarseState R : CoarseState R n).labelAt z = Sum.inl () := by rw [CoarseState.labelAt, markAt_empty]
theorem fieldWithStoredLinks_empty (W : TorusField (n * R.params.side)) :
    (emptyCoarseState R (n := n)).fieldWithStoredLinks W = W := funext fun x => funext fun i => by
  unfold CoarseState.fieldWithStoredLinks; rw [markAt_empty]
theorem recordedBad_coldCase (V : TorusField n) : (coldCaseGround R V).recordedBad = ∅ := by
  unfold GasGround.recordedBad
  have : ∀ y, (coldCaseGround R V).state.markAt y = none := fun y => markAt_empty R y
  simp [this]
theorem recordedSites_coldCase (V : TorusField n) : (coldCaseGround R V).recordedSites = ∅ := by
  unfold GasGround.recordedSites
  have : ∀ z, (coldCaseGround R V).state.labelAt z = Sum.inl () := fun z => labelAt_empty R z
  simp [this]
theorem eq_emptyCoarseState (q : CoarseState R n) (he : q.1 = ∅) : q = emptyCoarseState R := by
  rcases q with ⟨Y, f⟩; change Y = ∅ at he; subst Y
  unfold emptyCoarseState; congr 1; exact funext fun z => absurd z.2 (Finset.notMem_empty _)
theorem coarseStateOf_empty (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side)))
    (ωt : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) :
    coarseStateOf R (∅ : Finset (TorusSite n)) W Yt ωt bad b = emptyCoarseState R := by
  apply eq_emptyCoarseState
  change coarseHull R.params.side R.range R.nextRange bad Yt (∅ : Finset (TorusSite n)) = ∅
  have he : attachedSites R.params.side R.range bad Yt (∅ : Finset (TorusSite n)) = ∅ := by
    simp [attachedSites, sitesInBlocks]
  simp [coarseHull, storedBlocks, coreBlocks, he, thickening]
theorem eq_coldCaseGround {R : StepSetup} {G : GasGround R n} (hc : G.IsColdCase) : G = coldCaseGround R G.coarse := by
  have hr := hc.region_eq; have ht := hc.cut_eq
  have hq := ClusterExpansionOfAStep.ColdGasIdentity.eq_emptyCoarseState R G.state hc.state_empty
  cases G
  dsimp only [coldCaseGround] at hr ht hq ⊢; rw [hr, ht, hq]
end ClusterExpansionOfAStep.ColdGasIdentity
namespace StepGas
theorem groundSetting_support (G : GasGround R n) : G.groundSetting.support = G.recordedSites := by
  show G.recordedSites ∪ (GasFamily.empty : GasFamily R n).sites = _
  rw [ClusterExpansionOfAStep.BlockActivityMeasurability.sites_empty, Finset.union_empty]
theorem labelAt_of_mem_groundSetting_support (G : GasGround R n) (z : TorusSite (n * R.params.side))
    (hz : z ∈ G.groundSetting.support) : G.state.labelAt z = Sum.inr (G.groundSetting.labelling ⟨z, hz⟩) := by
  have hz' : z ∈ G.recordedSites := by rwa [groundSetting_support] at hz
  have hs : z ∉ (GasFamily.empty : GasFamily R n).sites := by rw [ClusterExpansionOfAStep.BlockActivityMeasurability.sites_empty]; simp
  rw [(show G.groundSetting.labelling ⟨z, hz⟩ = G.recordedLabel ⟨z, hz'⟩ from by
    show (if h : z ∈ (GasFamily.empty : GasFamily R n).sites then _ else _) = _
    rw [dif_neg hs])]
  unfold GasGround.recordedLabel; exact (Sum.inr_getRight _ _).symm
end StepGas
namespace BlockZones
variable {L : ℕ} [NeZero L] in
theorem attachedSites_eq_of_subset {r : ℕ} {bad : Finset (TorusBond (n * L))} {Yt : Finset (TorusSite (n * L))}
    {C : Finset (TorusSite n)} (h : bad.image Prod.fst ∪ Yt ⊆ attachedSites L r bad Yt C) :
    attachedSites L r bad Yt C = sitesInBlocks L C ∪ bad.image Prod.fst ∪ Yt := by
  rw [Finset.union_assoc, Finset.union_comm]
  exact Finset.Subset.antisymm (ClusterExpansionOfAStep.attachedSites_subset r bad Yt C)
    (Finset.union_subset h (ClusterExpansionOfAStep.sitesInBlocks_subset_attachedSites r bad Yt C))
theorem _root_.YangMills.Construction.StepGas.GasGround.sitesInBlocks_cut_subset_anchorSites (G : GasGround R n) :
    sitesInBlocks R.params.side G.cut ⊆ G.anchorSites := by
  exact @fun z hz => Finset.mem_union_left _ (Finset.mem_union_left _ hz)
-- The core already contains every block in the cut.
structure IsRetainedZone (G : GasGround R n) (Z : Finset (TorusSite n)) : Prop where
  zone_eq : Z = coreBlocks R.params.side R.range G.anchorSites
  recorded_iff : ∀ y, (G.state.markAt y).isSome = true ↔ y ∈ Z
  bond_iff : ∀ b, G.IsRecorded b ↔ parentBlock R.params.side b.1 ∈ Z ∧
      parentBlock R.params.side (b.1 + TorusFields.unitStep (n * R.params.side) b.2) ∈ Z
theorem isRecorded_iff_storedFieldBonds (G : GasGround R n) (b : TorusBond (n * R.params.side)) :
    G.IsRecorded b ↔ b ∈ G.state.storedFieldBonds := by
  simp only [ClusterExpansionOfAStep.mem_storedFieldBonds, GasGround.IsRecorded, StateMeasurability.present_iff_isRight]
theorem labelSet_state_eq {G : GasGround R n} : G.state.labelSet = G.recordedSites :=
  Finset.filter_congr fun _ _ => StateMeasurability.present_iff_isRight _
theorem markedZone_state_eq {G : GasGround R n} {Z : Finset (TorusSite n)} (hZ : IsRetainedZone G Z) :
    G.state.markedZone = Z := by ext y; rw [ClusterExpansionOfAStep.mem_controlRegion, hZ.recorded_iff]
open ClusterExpansionOfAStep.ColdGasIdentity in
theorem canonical_ground_data {G : GasGround R n} (hG : G.IsCanonicalGround) :
    coarseStateOf R G.cut G.groundSetting.fine G.groundSetting.support G.groundSetting.labelling
      G.recordedBad G.groundSetting.bases = G.state ∧
    G.recordedBad ⊆ markedBonds R G.cut ∧ (open Classical in G.recordedBad.image Prod.fst ∪ G.groundSetting.support ⊆
      attachedSites R.params.side R.range G.recordedBad G.groundSetting.support G.cut) := by
  rcases hG with hc | hh
  · have he := eq_coldCaseGround hc; refine ⟨?_, ?_, ?_⟩
    · rw [hc.cut_eq, coarseStateOf_empty, eq_emptyCoarseState R G.state hc.state_empty]
    · rw [he, recordedBad_coldCase]; exact Finset.empty_subset _
    · rw [he, groundSetting_support, recordedSites_coldCase, recordedBad_coldCase]; simp
  · obtain ⟨hq, -, hm, ha, -⟩ := hh.realized; exact ⟨hq, hm, ha⟩
theorem canonical_ground_zone {G : GasGround R n} (hG : G.IsCanonicalGround) :
    IsRetainedZone G (storedBlocks R.params.side R.range G.recordedBad G.groundSetting.support G.cut) := by
  obtain ⟨hq, -, hall⟩ := canonical_ground_data hG
  refine ⟨?_, fun y => ?_, fun c => ?_⟩
  · unfold storedBlocks; rw [attachedSites_eq_of_subset hall, groundSetting_support]; ext y
    exact (ClusterExpansionOfAStep.mem_union_coreBlocks_iff (r := R.range)
      (y := y) G.sitesInBlocks_cut_subset_anchorSites).trans ClusterExpansionOfAStep.mem_coreBlocks_iff_exists.symm
  · rw [← hq, ClusterExpansionOfAStep.markAt_coarseStateOf]
    split <;> simp [*]
  · rw [isRecorded_iff_storedFieldBonds, ← hq, ClusterExpansionOfAStep.mem_storedFieldBonds_coarseStateOf]
section Distance
variable {G : GasGround R n} {γ : GasFamily R n} {Z : Finset (TorusSite n)}
theorem parentBlock_mem_coreBlocks_of_near {L : ℕ} [NeZero L] {r : ℕ} {θ : Finset (TorusSite (n * L))}
    {x z : TorusSite (n * L)} (hz : z ∈ θ) (h : supDist x z ≤ 4 * r) :
    parentBlock L x ∈ coreBlocks L r θ := ClusterExpansionOfAStep.mem_coreBlocks_iff_exists.mpr ⟨x, rfl, z, hz, h⟩
theorem mem_free_settingOf {b : TorusBond (n * R.params.side)} (hb : b ∈ (G.settingOf γ).free) :
    b ∈ markedBonds R G.cut ∧ ¬ G.IsRecorded b ∧ γ.fieldAt b = Sum.inl () := by
  obtain ⟨h2, h3⟩ := Finset.mem_filter.mp (hb : b ∈ (G.freeBonds.filter fun b => γ.fieldAt b = Sum.inl ()))
  unfold StepGas.GasGround.freeBonds at h2
  exact match Finset.mem_filter.mp h2 with | ⟨h4, h5⟩ => ⟨h4, h5, h3⟩
theorem mem_bad_settingOf {b : TorusBond (n * R.params.side)} : b ∈ (G.settingOf γ).bad ↔ (b ∈ G.recordedBad ∨
    ∃ θ, γ.Occupies θ ∧ b ∈ θ.1) ∨ (b ∈ chartBonds R.params.side n ∧ parentBlock R.params.side b.1 ∈ G.cut) := by
  simp only [GasGround.settingOf, GasGround.settingWithFamily, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
theorem supDist_bond_ends_le (b : TorusBond (n * R.params.side)) {z : TorusSite (n * R.params.side)}
    (h : supDist b.1 z + R.params.side + 1 < 4 * R.range) : supDist b.1 z ≤ 4 * R.range ∧
      supDist (b.1 + TorusFields.unitStep (n * R.params.side) b.2) z ≤ 4 * R.range := by
  refine ⟨by omega, ?_⟩
  have h1 := supDist_triangle (b.1 + TorusFields.unitStep (n * R.params.side) b.2) b.1 z
  have h2 := supDist_add_unitStep_le b.1 b.2; rw [supDist_comm] at h2; omega
theorem far_of_mem_anchorSites (hZ : IsRetainedZone G Z) {b : TorusBond (n * R.params.side)}
    (hb : b ∈ (G.settingOf γ).free) {z : TorusSite (n * R.params.side)} (hz : z ∈ G.anchorSites) :
    4 * R.range ≤ supDist b.1 z + R.params.side + 1 := by
  refine le_of_not_gt fun hlt => ?_; obtain ⟨h1, h2⟩ := supDist_bond_ends_le b hlt
  apply (mem_free_settingOf hb).2.1; rw [hZ.bond_iff, hZ.zone_eq]
  exact ⟨parentBlock_mem_coreBlocks_of_near hz h1, parentBlock_mem_coreBlocks_of_near hz h2⟩
theorem far_of_mem_supportSites {b : TorusBond (n * R.params.side)} (hb : b ∈ (G.settingOf γ).free)
    {θ : GasSupport R n} (hθ : γ.Occupies θ) {z : TorusSite (n * R.params.side)} (hz : z ∈ θ.sites) :
    4 * R.range ≤ supDist b.1 z + R.params.side + 1 := by
  refine le_of_not_gt fun hlt => ?_; obtain ⟨h1, h2⟩ := supDist_bond_ends_le b hlt
  have hst : b ∈ θ.coreBonds := Finset.mem_filter.mpr ⟨Finset.mem_univ _, parentBlock_mem_coreBlocks_of_near hz h1,
      parentBlock_mem_coreBlocks_of_near hz h2⟩
  exact BoxAgreement.fieldAt_eq_inl_iff.mp (mem_free_settingOf hb).2.2 ⟨θ, hθ, hst⟩
theorem far_of_mem_support (hZ : IsRetainedZone G Z) {b : TorusBond (n * R.params.side)}
    (hb : b ∈ (G.settingOf γ).free) {z : TorusSite (n * R.params.side)} (hz : z ∈ (G.settingOf γ).support) :
    4 * R.range ≤ supDist b.1 z + R.params.side + 1 := by
  rcases Finset.mem_union.mp (hz : z ∈ G.recordedSites ∪ γ.sites) with h | h
  · exact far_of_mem_anchorSites hZ hb (Finset.mem_union_right _ h)
  · obtain ⟨θ, hθ, hzθ⟩ := GasFamily.exists_of_mem_sites h
    refine far_of_mem_supportSites hb hθ (show z ∈ clusterSupportSites R.params.side θ from ?_)
    exact Finset.mem_union_right _ hzθ
theorem far_of_parentBlock_mem_cut (hZ : IsRetainedZone G Z) {b : TorusBond (n * R.params.side)}
    (hb : b ∈ (G.settingOf γ).free) {z : TorusSite (n * R.params.side)}
    (hz : parentBlock R.params.side z ∈ G.cut) : 4 * R.range ≤ supDist b.1 z + R.params.side + 1 := by
  exact far_of_mem_anchorSites hZ hb
    (G.sitesInBlocks_cut_subset_anchorSites (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))
theorem far_of_mem_bad (hZ : IsRetainedZone G Z) {b c : TorusBond (n * R.params.side)} (hb : b ∈ (G.settingOf γ).free)
    (hc : c ∈ (G.settingOf γ).bad) : 4 * R.range ≤ supDist b.1 c.1 + R.params.side + 1 := by
  rcases mem_bad_settingOf.mp hc with (h | ⟨θ, hθ, hc'⟩) | h
  · exact far_of_mem_anchorSites hZ hb
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
  · exact far_of_mem_supportSites hb hθ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc'))
  · exact far_of_parentBlock_mem_cut hZ hb h.2
end Distance
section Fields
variable {s : ChartSetting R n}
theorem not_mem_free_of_isAxialTreeBond (hc : s.free ⊆ chartBonds R.params.side n)
    {z : TorusSite (n * R.params.side)} {i : Fin 4}
    (ht : IsAxialTreeBond (F := stepBlockFrame R.params.side n)
      (torusSiteInFrame (stepBlockFrame R.params.side n) 0 z, i)) : (z, i) ∉ s.free := fun h => by
  have := hc h; unfold chartBonds at this; exact (Finset.mem_filter.mp this).2 ht
theorem blockGauge_field (hc : s.free ⊆ chartBonds R.params.side n) (hL : Odd R.params.side) (hn : 2 ≤ n)
    (η : FreeCoords s.free) (x : TorusSite (n * R.params.side)) :
    blockGauge R.params.side (s.field η) x = blockGauge R.params.side s.fine x := by
  apply blockGauge_congr hL hn; intro z i _ ht
  unfold StepSettings.ChartSetting.field; rw [dif_neg (not_mem_free_of_isAxialTreeBond hc ht)]
omit [NeZero n] in
theorem field_of_not_mem_free {η : FreeCoords s.free} {b : TorusBond (n * R.params.side)} (hb : b ∉ s.free) :
    s.field η b.1 b.2 = s.fine b.1 b.2 := dif_neg hb
theorem chartCoord_field_of_not_mem_free (hc : s.free ⊆ chartBonds R.params.side n) (hL : Odd R.params.side)
    (hn : 2 ≤ n) (η : FreeCoords s.free) {b : TorusBond (n * R.params.side)} (hb : b ∉ s.free) :
    chartCoord R.params s.coarse (s.field η) b = chartCoord R.params s.coarse s.fine b := by
  exact BlockTrees.chartCoord_eq_of_bond_data R.params s.coarse b (blockGauge_field hc hL hn η _)
    (blockGauge_field hc hL hn η _) (field_of_not_mem_free hb)
theorem chartCoord_field_of_mem_free (hc : s.free ⊆ chartBonds R.params.side n) (hL : Odd R.params.side) (hn : 2 ≤ n)
    (η : FreeCoords s.free) (b : s.free) (hw : ‖((s.frame b.1 + toImaginary (η b) : imaginaryQuaternions) : ℍ[ℝ])‖ <
    Real.pi) : chartCoord R.params s.coarse (s.field η) b.1 = s.frame b.1 + toImaginary (η b) := by
  have hv : s.field η b.1.1 b.1.2 = chartLink s b.1.1 b.1.2 (s.frame b.1 + toImaginary (η b)) := by
    rw [StepSettings.ChartSetting.field, dif_pos b.2]
  rw [chartCoord_eq_minimalLog R.params s.coarse _ b.1 (expUnit (s.frame b.1 + toImaginary (η b))) ?_]
  · exact minimalLog_expUnit hw
  · rw [blockGauge_field hc hL hn, blockGauge_field hc hL hn, hv]; rfl
end Fields
end BlockZones
theorem ColdCaseGround.field_fine_field_zero (s : ChartSetting R n) (hodd : Odd R.params.side) (hn : 2 ≤ n)
    (hf : s.free ⊆ chartBonds R.params.side n) (η : FreeCoords s.free) :
    ({ s with fine := s.field 0 } : ChartSetting R n).field η = s.field η := by
  have hstored (b : TorusBond (n * R.params.side)) (hb : b ∉ s.free) :
      s.field 0 b.1 b.2 = s.fine b.1 b.2 := BlockZones.field_of_not_mem_free hb
  have hgauge (x) : gaugeAt (R := R) (s.field 0) x = gaugeAt (R := R) s.fine x :=
    BlockZones.blockGauge_field hf hodd hn 0 x
  funext x i; unfold ChartSetting.field
  by_cases hb : (x, i) ∈ s.free
  · rw [dif_pos hb, dif_pos (show (x, i) ∈ ({ s with fine := s.field 0 } : ChartSetting R n).free from hb)]
    show (gaugeAt (R := R) (s.field 0) x)⁻¹ * _ *
      gaugeAt (R := R) (s.field 0) (x + TorusFields.unitStep (n * R.params.side) i) = _
    rw [hgauge, hgauge]; rfl
  · rw [dif_neg hb, dif_neg (show (x, i) ∉ ({ s with fine := s.field 0 } : ChartSetting R n).free from hb)]
    exact hstored (x, i) hb
open StepMarks in
theorem GasStep.deviation_ge_of_mark_ne (V : TorusField n) (hρ : 0 < R.ballRadius)
    (hp : IsCutoff R.ballRadius R.barrierFn) {W W' : TorusField (n * R.params.side)}
    {b : TorusBond (n * R.params.side)} (hne : 1 - bondMark R V W b ≠ 0)
    (hch : chartCoord R.params V W' b = chartCoord R.params V W b) : 5 * R.ballRadius / 8 ≤
      ‖(frameDeviation R.params R.anchorRadius R.depth R.frameReach V W' b : ℍ[ℝ])‖ := Decidable.byContradiction fun hlt => by
  push Not at hlt; apply hne
  have h1 : ‖((chartCoord R.params V W b : imaginaryQuaternions) : ℍ[ℝ]) -
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach V b : imaginaryQuaternions) : ℍ[ℝ])‖ <
      5 * R.ballRadius / 8 := by
    unfold frameDeviation at hlt; rwa [hch] at hlt
  unfold bondMark cutoffFactor
  rw [if_pos (by linarith), hp.vanish_small _ (norm_nonneg _) h1.le]; simp
end YangMills.Construction
