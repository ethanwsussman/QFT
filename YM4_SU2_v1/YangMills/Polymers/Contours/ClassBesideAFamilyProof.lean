import YangMills.Polymers.Observables.SettingsOfConfigurationsAgreeProof
open scoped Classical
open MeasureTheory
namespace YangMills.Construction.ClusterExpansionOfAStep
open TorusFields TorusLumps StepGas StepSettings StepCosts BlockOffsets BlockPlaces
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem _root_.YangMills.Construction.StepGas.GasGround.recordsCore (G : GasGround R n)
    (h : G.IsCanonicalGround) : BlockZones.IsRetainedZone G (coreBlocks R.params.side R.range G.anchorSites) := by
  have hZ := BlockZones.canonical_ground_zone h; exact hZ.zone_eq ▸ hZ
section Membership
variable (G : GasGround R n) (γ : GasFamily R n)
theorem mem_coreBonds_iff {θ : GasSupport R n} {b : TorusBond (n * R.params.side)} :
    b ∈ θ.coreBonds ↔ parentBlock R.params.side b.1 ∈ θ.core ∧
      parentBlock R.params.side (b.1 + unitStep (n * R.params.side) b.2) ∈ θ.core := by
  unfold GasSupport.coreBonds; simp
theorem mem_gatheredSites_iff {z : TorusSite (n * R.params.side)} :
    z ∈ (G.familyCore γ).badBonds.image Prod.fst ∪ (G.settingOf γ).support ∪
    sitesInBlocks R.params.side (G.familyCore γ).core ↔ z ∈ G.anchorSites ∨ ∃ θ, γ.Occupies θ ∧ z ∈ θ.sites := by
  show z ∈ (G.recordedBad ∪ (Finset.univ.filter fun θ => γ.Occupies θ).biUnion Prod.fst).image Prod.fst ∪
    (G.recordedSites ∪ γ.sites) ∪ sitesInBlocks R.params.side G.cut ↔ _
  simp only [GasGround.anchorSites, GasFamily.sites, GasSupport.sites, clusterSupportSites,
    Finset.image_union, Finset.biUnion_image, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, and_or_left, exists_or]
  have regroup (a b c d e : Prop) : (((a ∨ b) ∨ (c ∨ d)) ∨ e) ↔ (((e ∨ a) ∨ c) ∨ (b ∨ d)) := by tauto
  exact regroup _ _ _ _ _
theorem mem_storedBlockSet_iff {y : TorusSite n} : y ∈ (G.settingOf γ).storedBlockSet (G.familyCore γ) ↔
    y ∈ coreBlocks R.params.side R.range G.anchorSites ∨ ∃ θ, γ.Occupies θ ∧ y ∈ θ.core := by
  rw [ClassNeighbourhood.mem_storedBlockSet]; refine ⟨fun ⟨p, hp, z, hz, hpz⟩ => ?_, ?_⟩
  · rcases (mem_gatheredSites_iff G γ).mp hz with hz | ⟨θ, hθ, hz⟩
    · exact Or.inl (mem_coreBlocks_iff_exists.mpr ⟨p, hp, z, hz, hpz⟩)
    · exact Or.inr ⟨θ, hθ, GasSupport.mem_core.mpr ⟨p, hp, z, hz, hpz⟩⟩
  · rintro (hy | ⟨θ, hθ, hy⟩)
    · obtain ⟨p, hp, z, hz, hpz⟩ := mem_coreBlocks_iff_exists.mp hy
      exact ⟨p, hp, z, (mem_gatheredSites_iff G γ).mpr (Or.inl hz), hpz⟩
    · obtain ⟨p, hp, z, hz, hpz⟩ := GasSupport.mem_core.mp hy
      exact ⟨p, hp, z, (mem_gatheredSites_iff G γ).mpr (Or.inr ⟨θ, hθ, hz⟩), hpz⟩
theorem false_of_adjacent_in_far_cores {L r : ℕ} [NeZero L] (hL : 2 * L + 1 ≤ 2 * r) {A B : Finset (TorusSite (n * L))}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 10 * r < _root_.YangMills.Construction.TorusFields.supDist a b) {p q : TorusSite (n * L)}
    (hp : parentBlock L p ∈ coreBlocks L r A)
    (hq : parentBlock L q ∈ coreBlocks L r B) (hpq : _root_.YangMills.Construction.TorusFields.supDist p q ≤ 1) : False := by
  obtain ⟨a, ha, h1⟩ := exists_near_of_mem_coreBlocks hp
  obtain ⟨b, hb, h2⟩ := exists_near_of_mem_coreBlocks hq
  have h3 := hAB a ha b hb
  have t1 := supDist_via_pair a p q b; omega
variable {G γ}
theorem isCoreOf_familyCore (hG : G.IsCanonicalGround) (hfam : G.IsGasFamily γ)
    (hL : ∀ θ, γ.Occupies θ → 2 * R.params.side + 1 ≤ 2 * R.range) : (G.settingOf γ).IsCoreOf (G.familyCore γ) := by
  have hst := G.recordsCore hG; refine ⟨?_, hG.situation, fun b hb htree => ?_⟩
  · ext b; show b ∈ G.freeBonds.filter (fun b => γ.fieldAt b = Sum.inl ()) ↔ _
    simp only [ChartSetting.freeBondsLeft, StepGas.GasGround.freeBonds, markedBonds, Finset.mem_filter]
    have hnear : _root_.YangMills.Construction.TorusFields.supDist b.1 (b.1 + unitStep (n * R.params.side) b.2) ≤ 1 := _root_.YangMills.Construction.TorusFields.supDist_add_unitStep_le _ _
    have hcase : (parentBlock R.params.side b.1 ∈ (G.settingOf γ).storedBlockSet (G.familyCore γ) ∧
      parentBlock R.params.side (b.1 + unitStep (n * R.params.side) b.2) ∈
      (G.settingOf γ).storedBlockSet (G.familyCore γ)) ↔ G.IsRecorded b ∨ ∃ θ, γ.Occupies θ ∧ b ∈ θ.coreBonds := by
      rw [hst.bond_iff b, mem_storedBlockSet_iff, mem_storedBlockSet_iff]; constructor
      · rintro ⟨h1 | ⟨θ, hθ, h1⟩, h2 | ⟨θ', hθ', h2⟩⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact (false_of_adjacent_in_far_cores (hL θ' hθ') (fun a ha c hc => by
            rw [_root_.YangMills.Construction.TorusFields.supDist_comm]
            exact (hfam.1 θ' hθ').far_from_anchor c hc a ha) h1 h2 hnear).elim
        · exact (false_of_adjacent_in_far_cores (hL θ hθ)
            (fun a ha c hc => (hfam.1 θ hθ).far_from_anchor a ha c hc) h1 h2 hnear).elim
        · rcases (open Classical in Decidable.em (θ = θ')) with rfl | he
          · exact Or.inr ⟨θ, hθ, mem_coreBonds_iff.mpr ⟨h1, h2⟩⟩
          · exact (false_of_adjacent_in_far_cores (hL θ hθ) (hfam.2 θ θ' hθ hθ' he) h1 h2 hnear).elim
      · rintro (⟨h1, h2⟩ | ⟨θ, hθ, hb⟩)
        · exact ⟨Or.inl h1, Or.inl h2⟩
        · obtain ⟨h1, h2⟩ := mem_coreBonds_iff.mp hb; exact ⟨Or.inr ⟨θ, hθ, h1⟩, Or.inr ⟨θ, hθ, h2⟩⟩
    rw [BoxAgreement.fieldAt_eq_inl_iff]
    show _ ↔ b ∈ chartBonds R.params.side n ∧ parentBlock R.params.side b.1 ∉ G.cut ∧ _
    rw [hcase, not_or]; tauto
  have hnot : ∀ θ, γ.Occupies θ → b ∉ θ.coreBonds := fun θ hθ hs =>
    hb ((mem_storedBlockSet_iff G γ).mpr (Or.inr ⟨θ, hθ, (mem_coreBonds_iff.mp hs).1⟩))
  have hfree : b ∉ (G.settingWithFamily γ).free := fun h => by
    exact (Finset.mem_filter.mp (InBoxTransfer.free_subset_chartBonds (G := G) (γ := γ) h)).2 htree
  show (G.settingWithFamily γ).field 0 b.1 b.2 = 1
  rw [ChartSetting.field_zero, StepSettings.frameField, if_neg hfree]
  show (match γ.fieldAt (b.1, b.2) with
    | Sum.inr g => g
    | Sum.inl _ => G.state.fieldWithStoredLinks (trivialField _) b.1 b.2) = 1
  rw [(BoxAgreement.fieldAt_eq_inl_iff.mpr fun ⟨θ, hθ, h⟩ => hnot θ hθ h : γ.fieldAt (b.1, b.2) = Sum.inl ())]
  show G.state.fieldWithStoredLinks (trivialField _) b.1 b.2 = 1; unfold CoarseState.fieldWithStoredLinks
  have hnone : G.state.markAt (parentBlock R.params.side b.1) = none := by
    by_contra hn
    exact hb ((mem_storedBlockSet_iff G γ).mpr (Or.inl ((hst.recorded_iff _).mp (Option.isSome_iff_ne_none.mpr hn))))
  rw [hnone]; rfl
end Membership
-- Charts
variable {G : GasGround R n} {γ : GasFamily R n}
-- Components
theorem lt_supDist_of_rest {θ : GasSupport R n} (hsup : G.IsGasSupport θ)
    (hap : ∀ θ', γ.Occupies θ' → θ' ≠ θ → θ.FarApart θ') {a z : TorusSite (n * R.params.side)} (ha : a ∈ θ.sites)
    (hz : z ∈ G.anchorSites ∨ ∃ θ', γ.Occupies θ' ∧ θ' ≠ θ ∧ z ∈ θ'.sites) : 10 * R.range < _root_.YangMills.Construction.TorusFields.supDist a z := by
  rcases hz with hz | ⟨θ', h, hne, hz⟩
  · exact hsup.far_from_anchor a ha z hz
  · exact hap θ' h hne a ha z hz
theorem lt_supDist_of_mem_support {θ : GasSupport R n} (hsup : G.IsGasSupport θ) (hap : ∀ θ', γ.Occupies θ' → θ' ≠
    θ → θ.FarApart θ') {a z : TorusSite (n * R.params.side)} (ha : a ∈ θ.sites) (hz : z ∈ (G.settingOf γ).support)
    (hzθ : z ∉ θ.2) : 10 * R.range < _root_.YangMills.Construction.TorusFields.supDist a z := by
  rcases Finset.mem_union.mp hz with hz | hz
  · exact lt_supDist_of_rest hsup hap ha (Or.inl (Finset.mem_union_right _ hz))
  · obtain ⟨θ', h, hz'⟩ := GasFamily.exists_of_mem_sites hz
    exact lt_supDist_of_rest hsup hap ha (Or.inr ⟨θ', h, fun e => hzθ (e ▸ hz'), Finset.mem_union_right _ hz'⟩)
-- Insertion
theorem chartCoord_insertClass_eq_single (hodd : Odd R.params.side) {θ : GasSupport R n} (s : SupportState θ)
    (hs : γ.CoresDisjoint) (hc : ∀ θ', γ.Occupies θ' → ∀ y, y ∈ θ.core → y ∈ θ'.core → False)
    {b : TorusBond (n * R.params.side)} (hb : b ∈ θ.coreBonds) : chartCoord R.params G.coarse (G.settingOf
    (γ.insertClass θ s)).fine b = chartCoord R.params G.coarse (G.frameField (GasFamily.single θ s)) b := by
  obtain ⟨h1, h2⟩ := mem_coreBonds_iff.mp hb
  refine BlockTrees.chartCoord_eq_on_blocks R.params hodd (fun y => y ∈ θ.core) G.coarse ?_ b h1 h2
  intro x i hx hi; have hc' : (x, i) ∈ θ.coreBonds := mem_coreBonds_iff.mpr ⟨hx, hi⟩
  change G.frameField (γ.insertClass θ s) x i = _
  rw [G.frameField_insertClass s hs hc, ActivityMeasurable.frameField_single G s]
  rw [GasGround.fieldSingle, G.frameWithClass_of_mem hc', G.frameWithClass_of_mem hc']
theorem piece_of_occupied (hr8 : 2 ^ 8 * R.params.side ≤ R.range) (hρ : 0 < R.ballRadius)
    (hfam : G.IsGasFamily γ) (hset : (G.settingOf γ).IsAdmissible) {θ} (hθ : γ.Occupies θ) :
    (G.settingOf γ).IsPiece (G.familyCore γ) θ.sites ∧ (∀ z ∈ (G.settingOf γ).support \ θ.2,
      ∀ y ∈ sitesInBlocks R.params.side (blocksNear R.params.side R.range θ.sites), (R.range : ℝ) / 4 ≤ supDist y z) ∧
    (∀ b ∈ (G.familyCore γ).badBonds, b.1 ∈ θ.sites → b ∈ θ.1) ∧ θ.1.image (fun b => parentBlock R.params.side b.1) ⊆
      badBlocksOff R.params.side (G.familyCore γ).badBonds (G.familyCore γ).core θ.sites ∧
    ∀ l ∈ torusHotLumps R.params ((G.settingOf γ).field 0), l ⊆ θ.sites → l ⊆ θ.2 := by
  have hsup := hfam.1 θ hθ
  have hap : ∀ θ', γ.Occupies θ' → θ' ≠ θ → θ.FarApart θ' := fun θ' h hne => hfam.2 θ θ' hθ h (Ne.symm hne)
  have hself : ∀ {a}, a ∈ θ.sites → a ∈ G.anchorSites → False := fun ha hb => by
    have := hsup.far_from_anchor _ ha _ hb; rw [supDist_self] at this; omega
  have hclass : θ.sites ∈ (G.settingOf γ).storedComponents (G.familyCore γ) := by
    have hsubU : θ.sites ⊆ (G.familyCore γ).badBonds.image Prod.fst ∪ (G.settingOf γ).support ∪
        sitesInBlocks R.params.side (G.familyCore γ).core :=
      fun z hz => (mem_gatheredSites_iff G γ).mpr (Or.inr ⟨θ, hθ, hz⟩)
    unfold ChartSetting.storedComponents clusterComponents; rw [← Finset.union_sdiff_of_subset hsubU]
    refine self_mem_chainComponents_union_of_separated (fun a ha b hb => ?_) hsup.isCluster.1 hsup.isCluster.2
    obtain ⟨hbU, hbn⟩ := Finset.mem_sdiff.mp hb; rcases (mem_gatheredSites_iff G γ).mp hbU with h | ⟨θ', h', hz⟩
    · exact lt_supDist_of_rest hsup hap ha (Or.inl h)
    · exact lt_supDist_of_rest hsup hap ha (Or.inr ⟨θ', h', fun e => hbn (e ▸ hz), hz⟩)
  refine ⟨⟨⟨{θ.sites}, by simpa using hclass, by simp⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u hu hcore
    exact (hself hu (G.sitesInBlocks_cut_subset_anchorSites (CongruentBoxes.mem_sitesInBlocks.mpr hcore))).elim
  · intro z hz y hy; obtain ⟨hzY, hzθ⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨p, hp, a, ha, hpa⟩ := StepSettings.mem_blocksNear.mp (CongruentBoxes.mem_sitesInBlocks.mp hy)
    have h1 := lt_supDist_of_mem_support hsup hap ha hzY hzθ
    have h2 : _root_.YangMills.Construction.TorusFields.supDist p y ≤ R.params.side := _root_.YangMills.Construction.BlockPlaces.sameParent_supDist_le hp
    have t1 := TorusFields.supDist_via_pair a p y z
    have h3 : R.range ≤ 4 * _root_.YangMills.Construction.TorusFields.supDist y z := by omega
    linarith [(show (R.range : ℝ) ≤ 4 * (_root_.YangMills.Construction.TorusFields.supDist y z : ℝ) by exact_mod_cast h3)]
  · intro b hb hb1; rcases Finset.mem_union.mp hb with h | h
    · exact (hself hb1 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))).elim
    · obtain ⟨θ', hθ', hb'⟩ := Finset.mem_biUnion.mp h
      have hh : γ.Occupies θ' := (Finset.mem_filter.mp hθ').2
      if he : θ' = θ then exact he ▸ hb' else ?neg
      · have := hap θ' hh he _ hb1 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb'))
        rw [_root_.YangMills.Construction.TorusFields.supDist_self] at this; omega
  · intro y hy; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hs : b.1 ∈ θ.sites := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨b.1, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨b,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩, hb⟩), rfl⟩,
      hs⟩, rfl⟩, ?_⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hsup.bad_subset_free hb)).1).2
  · intro l hl hsub z hz; have hhull := (hset.isHull 0 ((G.settingOf γ).inBalls_zero hρ.le)).1
    have hzh : z ∈ torusHotSites R.params ((G.settingOf γ).field 0) := Finset.mem_biUnion.mpr ⟨l, hl, hz⟩
    have hzY : z ∈ (G.settingOf γ).support := hhull ((mem_thickening _ _ _).mpr ⟨z, hzh, by simp [_root_.YangMills.Construction.TorusFields.supDist_self]⟩)
    by_contra hzθ; have := lt_supDist_of_mem_support hsup hap (hsub hz) hzY hzθ
    rw [supDist_self] at this; omega
theorem away_of_farApart (hr8 : 2 ^ 8 * R.params.side ≤ R.range) (hodd : Odd R.params.side)
    {θ : GasSupport R n} (s : SupportState θ) (hsup : G.IsGasSupport θ) (hap : ∀ θ', γ.Occupies θ' → θ.FarApart θ') :
    (∀ Y ∈ blocksNear R.params.side R.range θ.sites, (G.settingOf γ).AwayFromCore (G.familyCore γ) Y) ∧
    ∀ (Y : TorusSite n) (m : ℕ), (∀ y ∈ θ.core, m + 2 ≤ supDist y Y) → 2 * m + 2 < n →
      SettingsAgreeNear (G.settingOf (γ.insertClass θ s)) (G.settingOf γ) Y Y m := by
  refine ⟨@fun Y hY Z hZ => ?_, @fun Y m hcore hside => ?_⟩
  · obtain ⟨p, hp, a, ha, hpa⟩ := StepSettings.mem_blocksNear.mp hY
    obtain ⟨p', hp', a', ha', hpa'⟩ := (ClassNeighbourhood.mem_storedBlockSet _ _).mp hZ
    have hfar : 10 * R.range < supDist a a' := by
      rcases (mem_gatheredSites_iff G γ).mp ha' with h | ⟨θ', h', hZ'⟩
      · exact hsup.far_from_anchor a ha a' h
      · exact hap θ' h' a ha a' hZ'
    have hd := CongruentBoxes.supDist_le_mul_parentBlock_add p p'; rw [hp, hp'] at hd
    have t1 := supDist_via_pair a p p' a'; omega
  · refine ConfigurationSettings.settingsAgreeNear_settingOf G _ _ Y m hodd hside (@fun θ' h hh hin => ?_)
    apply GasFamily.insertClass_apply_of_ne; rintro rfl
    have h1 := hcore _ hin; have h2 := TorusFields.supDist_add_le_of_offsetInBox Y hh
    rw [TorusFields.supDist_comm] at h2; omega
end YangMills.Construction.ClusterExpansionOfAStep
