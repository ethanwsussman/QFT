import YangMills.Polymers.Contours.SettingsOfASharedGasProof
import YangMills.Polymers.Contours.WeightOfTheGasIsBorelProof
open scoped Classical
noncomputable section
namespace YangMills.Construction
set_option linter.unusedSectionVars false
open scoped Quaternion
open MeasureTheory
variable {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
section
open InBoxTransfer (AgreeNear frameField_eq_of_agreeNear)
namespace GasSettings
open TorusFields TorusLumps StepGas StepSettings StepCosts BlockAverages BlockTrees BlockZones LumpContours
  HoleSites BlockSites TopLevelSites RenormalizationStepParameters
theorem chartCoord_eq_of_agreeNear {G : GasGround R n} {γ γ₁ : GasFamily R n} (hL : Odd R.params.side) (hn : 2 ≤ n)
    {V : TorusField n} {b : TorusBond (n * R.params.side)} (h : AgreeNear γ γ₁ b.1 (R.params.side + 3)) :
    chartCoord R.params V (G.frameField γ) b = chartCoord R.params V (G.frameField γ₁) b := by
  have e := _root_.YangMills.Construction.TorusFields.supDist_add_unitStep_le (n := n * R.params.side) b.1 b.2
  refine BlockTrees.chartCoord_eq_on_blocks R.params hL
    (fun y => y = parentBlock R.params.side b.1 ∨ y = parentBlock R.params.side (b.1 + TorusFields.unitStep _ b.2))
    V (W := G.frameField γ) (W' := G.frameField γ₁) ?_ b (Or.inl rfl) (Or.inr rfl)
  intro z i hz _; rcases hz with hz | hz
  · have h1 := BlockPlaces.sameParent_supDist_le hz; rw [TorusFields.supDist_comm] at h1
    exact frameField_eq_of_agreeNear hL hn h i (by omega)
  · have h1 := BlockPlaces.sameParent_supDist_le hz; rw [TorusFields.supDist_comm] at h1
    have h2 := _root_.YangMills.Construction.TorusFields.supDist_triangle b.1 (b.1 + TorusFields.unitStep (n * R.params.side) b.2) z
    exact frameField_eq_of_agreeNear hL hn h i (by omega)
end GasSettings
open BlockAverages LumpContours HoleSavings HoleSites StepCosts TorusLumps TorusFields StepGas
  StepSettings BlockZones BlockPlaces BlockTrees
open BlockSites hiding supDist_comm
open TopLevelSites hiding torusSiteInFrame_add
namespace FamilyRestrictions
open GasSettings
open InBoxTransfer (curvature_eq_of_agreeNear field_zero_eq_frameField
  mem_sites_iff mem_sites_of_mem_snd mem_sites_single parentBlock_mem_core supDist_le_two_of_mem_plaquetteVertices)
open InBoxTransfer (apply_eq_inl_of_not_occupies occupies_single_iff
  exists_site_near_of_mem_core)
structure IsReadable (G : GasGround R n) (γ : GasFamily R n) : Prop where
  isFamily : G.IsGasFamily γ
  admissible : R.params.Admissible
  hasExpansions : R.HasExpansions
  blockSide : IsBlockTorusSide R.params (n * R.params.side)
  two_le : 2 ≤ n
  far : 64 * R.params.side ≤ R.range
  big : 2 ^ 16 ≤ R.range
  groundWeight : G.HasWeightAt GasFamily.empty 0
  exists_zone : ∃ Z, IsRetainedZone G Z
-- Fields
variable {G : GasGround R n} {γ : GasFamily R n} (hF : IsReadable G γ)
include hF
theorem agreeNear_single_of_mem_sites {θ : GasSupport R n} (h : γ.Occupies θ) {z x : TorusSite (n * R.params.side)}
    {d : ℕ} (hz : z ∈ θ.sites) (hd : _root_.YangMills.Construction.TorusFields.supDist x z + d + R.params.side ≤ 6 * R.range) :
    AgreeNear γ (GasFamily.single θ (γ.state h)) x d := by
  intro θ' u hu hc
  open Classical in rcases Decidable.em (θ' = θ) with rfl | e
  · rw [InBoxTransfer.single_apply_self]; exact InBoxTransfer.eq_inr_state h
  · rw [InBoxTransfer.single_apply_of_ne _ e]; apply apply_eq_inl_of_not_occupies; intro h'
    obtain ⟨z', hz', hd'⟩ := exists_site_near_of_mem_core hc
    have ap := hF.isFamily.2 θ θ' h h' (Ne.symm e) z hz z' hz'
    have t1 := TorusFields.supDist_via_pair z x u z'; omega
theorem agreeNear_single_of_mem_core {θ : GasSupport R n} (h : γ.Occupies θ) {v x : TorusSite (n * R.params.side)}
    {d : ℕ} (hv : parentBlock R.params.side v ∈ θ.core) (hd : _root_.YangMills.Construction.TorusFields.supDist x v + d + 2 * R.params.side ≤ 2 * R.range) :
    AgreeNear γ (GasFamily.single θ (γ.state h)) x d := by
  obtain ⟨z, hz, hvz⟩ := exists_site_near_of_mem_core hv
  have t := _root_.YangMills.Construction.TorusFields.supDist_triangle x v z
  exact agreeNear_single_of_mem_sites hF h hz (by omega)
theorem agreeNear_empty_of_mem_anchor {v x : TorusSite (n * R.params.side)} {d : ℕ} (hv : v ∈ G.anchorSites)
    (hd : _root_.YangMills.Construction.TorusFields.supDist x v + d + R.params.side ≤ 6 * R.range) : AgreeNear γ GasFamily.empty x d := by
  exact InBoxTransfer.agreeNear_ground hF.isFamily.1 hv hd
theorem side_dvd : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
theorem isReadable_single {θ : GasSupport R n} (h : γ.Occupies θ) (s : SupportState θ) :
    IsReadable G (GasFamily.single θ s) :=
  { hF with isFamily := InBoxTransfer.single_is_family (hF.isFamily.1 θ h) s }
theorem clusterFactor_eq_of_agreeNear {δ : GasFamily R n} {X : Finset (TorusSite (n * R.params.side))}
    (hs : X ⊆ (G.settingOf γ).support) (ht : X ⊆ (G.settingOf δ).support) (hag : ∀ z ∈ X, AgreeNear γ δ z 1) :
    R.clusterFactor (n * R.params.side) (G.frameField γ) (G.settingOf γ).support (G.settingOf γ).labelling X =
      R.clusterFactor (n * R.params.side) (G.frameField δ) (G.settingOf δ).support (G.settingOf δ).labelling X := by
  refine hF.hasExpansions.2.reads_class (n * R.params.side) hF.blockSide _ _ _ _ _ _ X hs ht ?_ ?_
  · intro b hb _
    exact frameField_eq_of_agreeNear hF.admissible.L_odd hF.two_le (hag _ hb) b.2 (by rw [TorusFields.supDist_self])
  · intro w hw hw' hwX
    exact ConfigurationSettings.labelling_congr _ _ fun θ hθ => hag w hwX θ w (by rw [TorusFields.supDist_self]; omega)
      (parentBlock_mem_core θ (mem_sites_of_mem_snd θ hθ) (by rw [TorusFields.supDist_self]; omega))
theorem clusterFactor_eq_single {θ : GasSupport R n} (h : γ.Occupies θ)
    {X : Finset (TorusSite (n * R.params.side))} (hs : X ⊆ θ.2) : R.clusterFactor (n * R.params.side)
    (G.frameField γ) (G.settingOf γ).support (G.settingOf γ).labelling X = R.clusterFactor (n * R.params.side)
    (G.frameField (GasFamily.single θ (γ.state h))) (G.settingOf (GasFamily.single θ (γ.state h))).support
    (G.settingOf (GasFamily.single θ (γ.state h))).labelling X := by
  have hfar := hF.far; have hbig := hF.big
  refine clusterFactor_eq_of_agreeNear hF (fun z hz => Finset.mem_union_right _ (mem_sites_iff.mpr ⟨θ, h, hs hz⟩))
    (fun z hz => Finset.mem_union_right _ ((mem_sites_single _).mpr (hs hz))) (fun z hz => ?_)
  exact agreeNear_single_of_mem_sites hF h (mem_sites_of_mem_snd θ (hs hz)) (by rw [TorusFields.supDist_self]; omega)
theorem bondMark_eq_single {θ : GasSupport R n} (h : γ.Occupies θ) {b : TorusBond (n * R.params.side)}
    (hst : b ∈ θ.coreBonds) :
    bondMark R G.coarse (G.frameField γ) b = bondMark R G.coarse (G.frameField (GasFamily.single θ (γ.state h))) b := by
  have hfar := hF.far; have hbig := hF.big
  have ag := agreeNear_single_of_mem_core hF h (v := b.1) (x := b.1) (d := R.params.side + 3)
    (Finset.mem_filter.mp hst).2.1 (by rw [TorusFields.supDist_self]; omega)
  unfold bondMark; rw [chartCoord_eq_of_agreeNear hF.admissible.L_odd hF.two_le ag]
theorem bases_eq_single {θ : GasSupport R n} (h : γ.Occupies θ) {y : TorusSite n} (hy : y ∈ θ.core) :
    (G.settingOf γ).bases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) =
      (G.settingOf (GasFamily.single θ (γ.state h))).bases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) := by
  have hfar := hF.far; refine InBoxTransfer.bases_congr fun θ' hθ' => ?_
  obtain ⟨v, hv⟩ : ∃ v : TorusSite (n * R.params.side), parentBlock R.params.side v = y :=
    ⟨blockSite y (fun _ => 0), parentBlock_blockSite _ _⟩
  have ag := agreeNear_single_of_mem_core hF h (x := v) (d := 0) (v := v) (by rw [hv]; exact hy)
    (by rw [TorusFields.supDist_self]; omega)
  exact ag θ' v (by rw [TorusFields.supDist_self]) (by rw [hv]; exact hθ')
theorem nearbyLumps_eq_single {θ : GasSupport R n} (h : γ.Occupies θ) {c₀ : TorusSite n} (hy : c₀ ∈ θ.core) :
    nearbyLumps (stepHotLumps R.params (G.frameField γ)) (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c₀) =
      nearbyLumps (stepHotLumps R.params (G.frameField (GasFamily.single θ (γ.state h))))
        (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c₀) := by
  have hfar := hF.far; have hbig := hF.big
  obtain ⟨v, hv⟩ : ∃ v : TorusSite (n * R.params.side), parentBlock R.params.side v = c₀ :=
    ⟨blockSite c₀ (fun _ => 0), parentBlock_blockSite _ _⟩
  have ag (x : TorusSite (n * R.params.side)) (hd : TorusFields.supDist c₀ (parentBlock R.params.side x) ≤ 2) :
      AgreeNear γ (GasFamily.single θ (γ.state h)) x (2 ^ 15 + 4) := by
    have h1 := InBoxTransfer.supDist_le_of_parentBlock_near hv hd
    exact agreeNear_single_of_mem_core hF h (v := v) (by rw [hv]; exact hy) (by omega)
  apply Finset.Subset.antisymm
  · exact InBoxTransfer.nearbyLumps_subset hF.admissible _ _ _ fun _ hl x hx hd =>
      (InBoxTransfer.hot_lump_local (G := G) hF.admissible hF.two_le hx (ag x hd)).mp hl
  · exact InBoxTransfer.nearbyLumps_subset hF.admissible _ _ _ fun _ hl x hx hd =>
      (InBoxTransfer.hot_lump_local (G := G) hF.admissible hF.two_le hx (ag x hd)).mpr hl
end FamilyRestrictions
end
namespace GasSettings
open TorusFields TorusLumps StepGas StepSettings StepCosts BlockAverages BlockTrees BlockZones LumpContours
  HoleSites BlockSites TopLevelSites RenormalizationStepParameters
section Fields
open FamilyRestrictions (IsReadable agreeNear_single_of_mem_sites
  agreeNear_empty_of_mem_anchor side_dvd isReadable_single nearbyLumps_eq_single)
open InBoxTransfer (field_zero_eq_frameField baseLaw_ne_zero_iff
  mem_sites_iff mem_sites_of_mem_snd)
variable {G : GasGround R n} {γ : GasFamily R n} (hF : IsReadable G γ)
include hF
theorem mem_torusHotLumps_cases {l : Finset (TorusSite (n * R.params.side))}
    (hl : l ∈ torusHotLumps R.params (G.frameField γ)) {w} (hw : w ∈ l) : (∃ θ, γ.Occupies θ ∧ ∃ a ∈ θ.sites,
    TorusFields.supDist w a ≤ 5 * R.range) ∨ l ∈ torusHotLumps R.params (G.frameField GasFamily.empty) := by
  have hfar := hF.far; have hbig := hF.big
  refine or_iff_not_imp_left.mpr fun h =>
    (InBoxTransfer.hot_lump_local (G := G) (γ := γ) (γ' := GasFamily.empty) hF.admissible hF.two_le hw
      (fun θ u hu hc => InBoxTransfer.apply_eq_inl_of_not_occupies fun hθ => ?_)).mp hl
  obtain ⟨a, ha, hd⟩ := InBoxTransfer.exists_site_near_of_mem_core hc
  exact h ⟨θ, hθ, a, ha, (TorusFields.supDist_triangle w u a).trans (by omega)⟩
theorem mem_torusHotLumps_iff_single {θ : GasSupport R n} (h : γ.Occupies θ)
    {l : Finset (TorusSite (n * R.params.side))} {w u} (hw : w ∈ l) (hu : u ∈ θ.sites)
    (hd : TorusFields.supDist w u ≤ 5 * R.range) : l ∈ torusHotLumps R.params (G.frameField γ) ↔
      l ∈ torusHotLumps R.params (G.frameField (GasFamily.single θ (γ.state h))) := by
  have hfar := hF.far; have hbig := hF.big
  exact InBoxTransfer.hot_lump_local hF.admissible hF.two_le hw (agreeNear_single_of_mem_sites hF h hu (by omega))
-- Transfer either from the single-support families or from a larger family.
theorem isHullState_of_sources (sources : ∀ θ, ∀ h : γ.Occupies θ, ∃ δ : GasFamily R n, IsReadable G δ ∧
    ∃ hδ : δ.Occupies θ, δ.state hδ = γ.state h ∧ IsHullState R.params R.range (G.frameField δ)
    (G.settingOf δ).support) : IsHullState R.params R.range (G.frameField γ) (G.settingOf γ).support := by
  have ground := InBoxTransfer.isHull_ground hF.admissible.L_odd hF.two_le hF.groundWeight
  refine ⟨?_, ?_⟩ <;> intro X hX
  · obtain ⟨x, hx, hzx⟩ := (mem_thickening _ _ _).mp hX; obtain ⟨l, hl, hxl⟩ := mem_torusHotSites_iff.mp hx
    rcases mem_torusHotLumps_cases hF hl hxl with ⟨θ, h, a, ha, hd⟩ | hl'
    · obtain ⟨δ, hr, hδ, he, hu⟩ := sources θ h
      have hl' := (mem_torusHotLumps_iff_single hF h hxl ha hd).mp hl
      rw [← he, ← mem_torusHotLumps_iff_single hr hδ hxl ha hd] at hl'
      have hs := hu.1 ((mem_thickening _ _ _).mpr ⟨x, mem_torusHotSites_iff.mpr ⟨l, hl', hxl⟩, hzx⟩)
      rcases Finset.mem_union.mp hs with h0 | h0
      · exact Finset.mem_union_left _ h0
      obtain ⟨θ', h', hz⟩ := mem_sites_iff.mp h0
      by_cases e : θ' = θ
      · subst θ'; exact Finset.mem_union_right _ (mem_sites_iff.mpr ⟨θ, h, hz⟩)
      have hsep := hr.isFamily.2 θ' θ h' hδ e X (mem_sites_of_mem_snd θ' hz) a ha
      exact (hsep.not_ge ((TorusFields.supDist_triangle X x a).trans (by omega))).elim
    · exact Finset.mem_union_left _ (ground.1
        ((mem_thickening _ _ _).mpr ⟨x, mem_torusHotSites_iff.mpr ⟨l, hl', hxl⟩, hzx⟩))
  · rcases (InBoxTransfer.family_component_iff hF.isFamily).mp hX with hrec | ⟨θ, h, h1⟩
    · obtain ⟨l, hl, hw⟩ := ground.2 X hrec
      exact ⟨l, InBoxTransfer.ground_lump_mem hF.admissible hF.two_le hF.far hF.big hF.isFamily.1
        hF.groundWeight hl, hw⟩
    · have h2 : X ⊆ θ.2 := subset_of_mem_chainComponents h1; obtain ⟨δ, hr, hδ, he, hu⟩ := sources θ h
      obtain ⟨l, hl, w, hw⟩ := hu.2 X ((InBoxTransfer.family_component_iff hr.isFamily).mpr (Or.inr ⟨θ, hδ, h1⟩))
      obtain ⟨hwl, hwX⟩ := Finset.mem_inter.mp hw; have hwθ := mem_sites_of_mem_snd θ (h2 hwX)
      have hd : TorusFields.supDist w w ≤ 5 * R.range := by rw [TorusFields.supDist_self]; omega
      rw [mem_torusHotLumps_iff_single hr hδ hwl hwθ hd, he, ← mem_torusHotLumps_iff_single hF h hwl hwθ hd] at hl
      exact ⟨l, hl, w, hw⟩
variable (hall : ∀ θ : GasSupport R n, ∀ h : γ.Occupies θ, G.IsAllowed θ (γ.state h))
include hall
theorem isHullState_family : IsHullState R.params R.range (G.frameField γ) (G.settingOf γ).support := by
  refine isHullState_of_sources hF fun θ h => ?_
  have hs := (InBoxTransfer.occupies_single_iff (θ' := θ) (γ.state h)).mpr rfl
  exact ⟨_, isReadable_single hF h (γ.state h), hs, InBoxTransfer.state_single _ hs, (hall θ h).1⟩
theorem clusterFactor_ne_zero : ∀ X ∈ chainComponents R.range (G.settingOf γ).support,
    R.clusterFactor (n * R.params.side) (G.frameField γ) (G.settingOf γ).support (G.settingOf γ).labelling X ≠ 0 := by
  intro X hX; have hfar := hF.far; have hbig := hF.big
  rcases (InBoxTransfer.family_component_iff hF.isFamily).mp hX with hrec | ⟨θ, h, h1⟩
  · have hs := subset_of_mem_chainComponents hrec
    have hc : X ∈ chainComponents R.range (G.settingOf GasFamily.empty).support := by
      rwa [show (G.settingOf GasFamily.empty).support = G.recordedSites from StepGas.groundSetting_support G]
    have e := FamilyRestrictions.clusterFactor_eq_of_agreeNear hF (subset_of_mem_chainComponents hX)
      (subset_of_mem_chainComponents hc) fun z hz =>
        agreeNear_empty_of_mem_anchor hF (InBoxTransfer.mem_anchorSites_of_mem_recorded (hs hz))
          (by rw [supDist_self]; omega)
    rw [e]
    simpa only [field_zero_eq_frameField hF.admissible.L_odd hF.two_le] using hF.groundWeight.factor_ne_zero X hc
  · rw [FamilyRestrictions.clusterFactor_eq_single hF h (subset_of_mem_chainComponents h1)]
    exact (hall θ h).2.1 X h1
theorem bondMark_ne_zero_family : ∀ b ∈ chartBonds R.params.side n, b ∉ (G.settingOf γ).free →
    b ∉ (G.settingOf γ).bad → bondMark R G.coarse (G.frameField γ) b ≠ 0 := fun b hc hnf hnb => by
  have hfar := hF.far; have hbig := hF.big
  have hnC : parentBlock R.params.side b.1 ∉ G.cut := fun hC =>
    hnb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hC⟩))
  have hmk : b ∈ markedBonds R G.cut := Finset.mem_filter.mpr ⟨hc, hnC⟩
  by_cases hf : γ.fieldAt b = Sum.inl ()
  · have hst : G.IsRecorded b := Decidable.byContradiction fun hns => by
      exact hnf (show b ∈ G.freeBonds.filter (fun b => γ.fieldAt b = Sum.inl ()) from
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmk, hns⟩, hf⟩)
    obtain ⟨Z, hZ⟩ := hF.exists_zone
    have hz := ((hZ.bond_iff b).mp hst).1; rw [hZ.zone_eq] at hz
    obtain ⟨v, hv, hd⟩ := ClusterExpansionOfAStep.exists_near_of_mem_coreBlocks hz
    have ag := agreeNear_empty_of_mem_anchor hF (x := b.1) (d := R.params.side + 3) hv (by omega)
    have hnf₀ : b ∉ (G.settingOf GasFamily.empty).free := fun hb => (mem_free_settingOf hb).2.1 hst
    have hnb₀ : b ∉ (G.settingOf GasFamily.empty).bad := fun hb => by
      rcases mem_bad_settingOf.mp hb with (h | ⟨θ, hθ, -⟩) | h
      · exact hnb (mem_bad_settingOf.mpr (Or.inl (Or.inl h)))
      · exact InBoxTransfer.not_occupies_empty hθ
      · exact hnC h.2
    have h0 := hF.groundWeight.bondMark_ne_zero b hc hnf₀ hnb₀
    rw [field_zero_eq_frameField hF.admissible.L_odd hF.two_le] at h0
    unfold bondMark at h0 ⊢; rwa [chartCoord_eq_of_agreeNear hF.admissible.L_odd hF.two_le ag]
  · obtain ⟨θ, h, hst⟩ := not_not.mp (mt BoxAgreement.fieldAt_eq_inl_iff.mpr hf)
    have hbad : b ∉ θ.1 := fun hb => hnb (mem_bad_settingOf.mpr (Or.inl (Or.inr ⟨θ, h, hb⟩)))
    have h3 := (hall θ h).2.2.1 b (Finset.mem_inter.mpr ⟨hst, hmk⟩) hbad
    rwa [FamilyRestrictions.bondMark_eq_single hF h hst]
theorem baseLaw_ne_zero_family : baseLaw (R := R) (G.frameField γ) (G.settingOf γ).bases ≠ 0 := by
  refine baseLaw_ne_zero_iff.mpr (InBoxTransfer.isBaseChoice_of_cores hF.admissible hF.two_le hF.far hF.big
    hF.isFamily.1 hF.groundWeight (isHullState_family hF hall).1 (@fun θ h c₀ hy => ?_))
  rw [FamilyRestrictions.bases_eq_single hF h hy, InBoxTransfer.baseSitesAt_congr (nearbyLumps_eq_single hF h hy)]
  exact Classical.byContradiction fun hn => (hall θ h).2.2.2 c₀ hy (if_neg hn)
theorem hasWeightAt_family : G.HasWeightAt γ 0 := by
  have hz := field_zero_eq_frameField (G := G) (γ := γ) hF.admissible.L_odd hF.two_le
  have hρ : 0 < R.ballRadius := R.ballRadius_pos_of_threshold (by have := hF.admissible.σ_pos; positivity)
  refine ⟨fun b => ?_, hz.symm ▸ isHullState_family hF hall, hz.symm ▸ clusterFactor_ne_zero hF hall, ?_, ?_⟩
  · simpa [coordNorm, norm_toImaginary, Pi.zero_apply] using hρ
  · exact hz.symm ▸ baseLaw_ne_zero_family hF hall
  · exact hz.symm ▸ bondMark_ne_zero_family hF hall
end Fields
-- Configurations
variable {G : GasGround R n}
theorem isAllowed_familyOf {σ : G.Config} {θ : GasSupport R n} (h : (G.familyOf σ).Occupies θ) :
    G.IsAllowed θ ((G.familyOf σ).state h) := by
  obtain ⟨hs, s, _, e⟩ := G.occupiedSpinState h
  rw [(Sum.inr.inj ((InBoxTransfer.eq_inr_state h).symm.trans e) : (G.familyOf σ).state h = s.1)]; exact s.2
end GasSettings
namespace ClusterExpansionOfAStep
open TorusFields TorusLumps StepGas StepSettings StepCosts RenormalizationStepParameters BlockZones GasSettings
theorem readable_of_admissibleGround {R : StepSetup} {n : ℕ} [NeZero n]
    {G : GasGround R n} {γ : GasFamily R n} (hG : G.IsCanonicalGround) (hfit : R.params.Admissible)
    (hex : R.HasExpansions) (hfar : 64 * R.params.side ≤ R.range) (hbig : 2 ^ 16 ≤ R.range)
    (hw : G.HasWeightAt GasFamily.empty 0) (hγ : G.IsGasFamily γ) : FamilyRestrictions.IsReadable G γ := by
  have hn := GasGround.canonical_side_le hG
  exact ⟨hγ, hfit, hex, IsBlockTorusSide.of_coarse_floor hn, by have := hfit.n₀_ge; omega,
    hfar, hbig, hw, ⟨_, canonical_ground_zone hG⟩⟩
theorem gasConfigIsAdmissibleSetting_holds (hs : FamilyAdmissionAtParameters) :
    GasConfigIsAdmissibleSetting := fun T hT => by
  obtain ⟨y₀, h⟩ := hs T hT; refine ⟨y₀, fun y hy R hOn _ n _ G hG σ hσ => ?_⟩
  have ha := h y hy R hOn n G hG
  have hr := ha.range_ge; have hL := ha.admissible.L_ge
  have hF := readable_of_admissibleGround hG ha.admissible hOn.isStep.1
    (by omega) (by omega) ha.weight_empty (SharedGasSettings.isGasFamily_familyOf (H := G) hσ)
  exact ha.of_weight _ 0 (hasWeightAt_family hF (fun _ h => isAllowed_familyOf h))
end ClusterExpansionOfAStep

open scoped ENNReal
section Zones
open BlockAverages LumpContours BlockSites BlockZones BlockTrees SpinFamilies TopLevelSites TorusFields TorusLumps
  StepSettings StepGas StepCosts BlockPlaces ClusterExpansionOfAStep
namespace FamilyZones
variable {G : GasGround R n} {Γ : Finset G.GasSpin}
section Geometry
variable {Z : Finset (TorusSite n)}
theorem not_mem_zone_of_mem_core (hZ : IsRetainedZone G Z) (hfar : 64 * R.params.side ≤ R.range) (i : G.GasSpin)
    {y : TorusSite n} (hy : y ∈ i.1.core) : y ∉ Z := by
  rw [hZ.zone_eq]
  exact Finset.disjoint_left.mp (disjoint_coreBlocks
    (A := i.1.sites) (B := G.anchorSites) (r := R.range) i.2.far_from_anchor (by omega)) hy
theorem mem_freeBlocks_iff {y : TorusSite n} (hZ : IsRetainedZone G Z) :
    y ∈ G.freeBlocks Γ ↔ y ∉ Z ∧ ∀ i : Γ, y ∉ i.1.1.core := by
  rw [GasGround.freeBlocks, hZ.zone_eq]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion, not_or, not_exists,
    not_and]
  exact and_congr_right fun _ => ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
theorem isRecorded_of_mem_cut (hZ : IsRetainedZone G Z) (hbig : 1 ≤ R.range) {x : TorusSite (n * R.params.side)}
    {i : Fin 4} (hx : parentBlock R.params.side x ∈ G.cut) : G.IsRecorded (x, i) := by
  have hat : x ∈ G.anchorSites := G.sitesInBlocks_cut_subset_anchorSites (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hd : supDist (x + TorusFields.unitStep (n * R.params.side) i) x ≤ 4 * R.range := by
    have := supDist_add_unitStep_le x i
    exact le_of_eq_of_le (TorusFields.supDist_comm _ _) (by omega)
  rw [hZ.bond_iff, hZ.zone_eq]
  exact ⟨parentBlock_mem_coreBlocks_of_near hat (by simp [supDist_self]), parentBlock_mem_coreBlocks_of_near hat hd⟩
theorem not_isRecorded_of_mem_coreBonds (hZ : IsRetainedZone G Z) (hfar : 64 * R.params.side ≤ R.range)
    {β : TorusBond (n * R.params.side)} {i : G.GasSpin} (hb : β ∈ i.1.coreBonds) : ¬ G.IsRecorded β :=
  fun hs => not_mem_zone_of_mem_core hZ hfar i (Finset.mem_filter.mp hb).2.1 ((hZ.bond_iff β).mp hs).1
theorem mem_free_familySetting_iff (c : FamilyState G Γ) {β : TorusBond (n * R.params.side)} :
    β ∈ (G.familySetting c).free ↔ β ∈ markedBonds R G.cut ∧ ¬ G.IsRecorded β ∧ ∀ i : Γ, β ∉ i.1.1.coreBonds := by
  show β ∈ G.freeBonds.filter (fun b => (G.familyData c).fieldAt b = Sum.inl ()) ↔ _
  simp only [GasGround.freeBonds, Finset.mem_filter, BoxAgreement.fieldAt_eq_inl_iff, and_assoc]
  rw [exists_occupied_familyData c (fun θ => β ∈ θ.coreBonds), not_exists]
theorem fine_familySetting_of_not_mem_free (c : FamilyState G Γ) {x : TorusSite (n * R.params.side)} {i : Fin 4}
    (h : (x, i) ∉ (G.familySetting c).free) :
    (G.familySetting c).fine x i = (G.settingWithFamily (G.familyData c)).fine x i := by
  show (G.settingWithFamily (G.familyData c)).field 0 x i = _; exact dif_neg h
theorem fine_familySetting_eq_ground (c : FamilyState G Γ) {x : TorusSite (n * R.params.side)} {i : Fin 4}
    (hf : (x, i) ∉ (G.familySetting c).free) (h : ∀ j : Γ, (x, i) ∉ j.1.1.coreBonds) :
    (G.familySetting c).fine x i = G.state.fieldWithStoredLinks (trivialField _) x i := by
  rw [fine_familySetting_of_not_mem_free c hf]; simp only [GasGround.settingWithFamily]
  have he : (G.familyData c).fieldAt (x, i) = Sum.inl () := BoxAgreement.fieldAt_eq_inl_iff.mpr
    ((exists_occupied_familyData c (fun θ => (x, i) ∈ θ.coreBonds)).not.mpr (not_exists.mpr h))
  rw [he]
theorem isChartCover_familySetting (hZ : IsRetainedZone G Z) (hbig : 1 ≤ R.range) (c : FamilyState G Γ)
    : (G.familySetting c).IsChartCover (G.freeBlocks Γ) := by
  refine ⟨InBoxTransfer.free_subset_chartBonds (G := G) (γ := G.familyData c), fun b hb ho => ?_⟩
  have hnr : ¬ G.IsRecorded b := fun hs => by
    obtain ⟨h1, h2⟩ := (hZ.bond_iff b).mp hs
    exact ho.elim (fun h => ((mem_freeBlocks_iff hZ).mp h).1 h1) (fun h => ((mem_freeBlocks_iff hZ).mp h).1 h2)
  have hC := mt (isRecorded_of_mem_cut (i := b.2) hZ hbig) hnr
  refine (mem_free_familySetting_iff c).mpr ⟨Finset.mem_filter.mpr ⟨hb, hC⟩, hnr, fun i hi => ?_⟩
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hi
    exact Or.elim (ho) (fun h => ((mem_freeBlocks_iff hZ).mp h).2 i h1) (fun h => ((mem_freeBlocks_iff hZ).mp h).2 i h2)
theorem fieldWithStoredLinks_insertLinks (hZ : IsRetainedZone G Z) (hbig : 1 ≤ R.range)
    (hfar : 64 * R.params.side ≤ R.range) (c : FamilyState G Γ) (hsep : (G.familyData c).CoresDisjoint)
    (W : TorusField (n * R.params.side)) :
    G.state.fieldWithStoredLinks (G.insertLinks Γ (fun i => (c i).1) W) = (G.familySetting c).glueOver (G.freeBlocks Γ) W := by
  funext x i
  have stored (U : TorusField (n * R.params.side)) : G.state.fieldWithStoredLinks U x i =
      if G.IsRecorded (x, i) then G.state.fieldWithStoredLinks (trivialField _) x i else U x i := by
    unfold CoarseState.fieldWithStoredLinks GasGround.IsRecorded
    rcases hm : G.state.markAt (parentBlock R.params.side x) with _ | st
    · simp [hm]
    · cases hv : st.linkValue (siteOffset x, i) <;> simp [hm, hv]
  rw [stored]; unfold ChartSetting.glueOver
  by_cases hs : G.IsRecorded (x, i)
  · have hnf : (x, i) ∉ (G.familySetting c).free := fun h => ((mem_free_familySetting_iff c).mp h).2.1 hs
    have hj : ∀ j : Γ, (x, i) ∉ j.1.1.coreBonds := fun j h => not_isRecorded_of_mem_coreBonds hZ hfar h hs
    have hnt : (x, i) ∉ axialTreeBonds R.params.side (G.freeBlocks Γ) := fun h =>
      ((mem_freeBlocks_iff hZ).mp (Finset.mem_filter.mp h).2.1).1 ((hZ.bond_iff _).mp hs).1
    rw [if_pos hs, if_neg (fun h => h.elim hnf hnt), fine_familySetting_eq_ground c hnf hj]
  · rw [if_neg hs, GasGround.insertLinks]; by_cases hcore : ∃ j : Γ, (x, i) ∈ j.1.1.coreBonds
    · rw [dif_pos hcore]; let j := hcore.choose
      have hj := hcore.choose_spec
      have hnf : (x, i) ∉ (G.familySetting c).free := fun h => ((mem_free_familySetting_iff c).mp h).2.2 j hj
      have hnt : (x, i) ∉ axialTreeBonds R.params.side (G.freeBlocks Γ) := fun h =>
        ((mem_freeBlocks_iff hZ).mp (Finset.mem_filter.mp h).2.1).2 j (Finset.mem_filter.mp hj).2.1
      rw [if_neg (fun h => h.elim hnf hnt), fine_familySetting_of_not_mem_free c hnf]
      simp only [GasGround.settingWithFamily]
      have ho : (G.familyData c).Occupies j.1.1 := (occupies_familyData_iff c).mpr ⟨j, rfl⟩
      rw [BoxAgreement.fieldAt_eq_of_mem_coreBonds hsep ho hj, state_familyData]
    · have hj' : ∀ j : Γ, (x, i) ∉ j.1.1.coreBonds := fun j h => hcore ⟨j, h⟩
      rw [dif_neg hcore, if_pos]
      by_cases ht : IsAxialTreeBond (F := stepBlockFrame R.params.side n)
          (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i)
      · right
        have hsame := BlockTrees.parentBlock_add_unitStep_of_not_crossing ht.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_freeBlocks_iff hZ).mpr ⟨fun h => hs ?_, fun j h => hj' j ?_⟩, ht⟩
        · exact (hZ.bond_iff _).mpr ⟨h, by simpa only [hsame] using h⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by simpa only [hsame] using h⟩
      · left
        refine (mem_free_familySetting_iff c).mpr
          ⟨Finset.mem_filter.mpr ⟨?_, fun hC => hs (isRecorded_of_mem_cut hZ hbig hC)⟩, hs, hj'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
end Geometry
theorem not_mem_recordedSites_of_mem_sites (i : G.GasSpin) {z : TorusSite (n * R.params.side)} (hz : z ∈ i.1.2) :
    z ∉ G.recordedSites := fun hs => by
  have h1 := i.2.far_from_anchor z (Finset.mem_union_right _ hz) z (by
    exact Finset.mem_union_right _ hs)
  rw [supDist_self] at h1; omega
theorem labelAt_eq_inl_of_not_mem_recordedSites {z : TorusSite (n * R.params.side)} (hz : z ∉ G.recordedSites) :
    G.state.labelAt z = Sum.inl () := by
  by_contra h
  exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (StateMeasurability.present_iff_isRight _).mp h⟩)
theorem sigma_labelling_ext {Ω : Type} {m : ℕ} {Y Y' : Finset (TorusSite m)} (e : Y = Y') {ω : Y → Ω}
    {ω' : Y' → Ω} (h : ∀ z (hz : z ∈ Y) (hz' : z ∈ Y'), ω ⟨z, hz⟩ = ω' ⟨z, hz'⟩) :
    (⟨Y, ω⟩ : Σ Y : Finset (TorusSite m), Y → Ω) = ⟨Y', ω'⟩ := by
  subst e; congr 1; exact funext fun z => h z.1 z.2 z.2
theorem coarseStateOf_congr {C : Finset (TorusSite n)} {W W' : TorusField (n * R.params.side)}
    {Y Y' : Finset (TorusSite (n * R.params.side))} {ω : Y → R.labels.Ω} {ω' : Y' → R.labels.Ω}
    {bad bad' : Finset (TorusBond (n * R.params.side))} {b b' : BaseChoice R.params.side n}
    (hZ : storedBlocks R.params.side R.range bad Y C = storedBlocks R.params.side R.range bad' Y' C)
    (hs : ∀ y ∈ storedBlocks R.params.side R.range bad Y C,
      blockConfigAt R C (storedBlocks R.params.side R.range bad Y C) W Y ω bad b y =
      blockConfigAt R C (storedBlocks R.params.side R.range bad Y C) W' Y' ω' bad' b' y) :
    coarseStateOf R C W Y ω bad b = coarseStateOf R C W' Y' ω' bad' b' := by
  unfold coarseStateOf
  refine sigma_labelling_ext (by unfold coarseHull; rw [hZ]) fun y hy hy' => ?_
  by_cases h : y ∈ storedBlocks R.params.side R.range bad Y C
  · rw [if_pos h, if_pos (hZ ▸ h), hs y h, hZ]
  · rw [if_neg h, if_neg (hZ ▸ h)]
theorem linkValue_eq_of_agree {C Z : Finset (TorusSite n)} {W W' : TorusField (n * R.params.side)}
    {Y Y' : Finset (TorusSite (n * R.params.side))} {ω : Y → R.labels.Ω} {ω' : Y' → R.labels.Ω}
    {bad bad' : Finset (TorusBond (n * R.params.side))} {b b' : BaseChoice R.params.side n}
    {y : TorusSite n} (hy : y ∈ Z) (h : ∀ x i, parentBlock R.params.side x ∈ Z →
      parentBlock R.params.side (x + TorusFields.unitStep (n * R.params.side) i) ∈ Z → W x i = W' x i) :
    (blockConfigAt R C Z W Y ω bad b y).linkValue = (blockConfigAt R C Z W' Y' ω' bad' b' y).linkValue := by
  funext q; simp only [blockConfigAt]
  by_cases hp : parentBlock R.params.side (StepSettings.blockSite (L := R.params.side) y q.1 +
      TorusFields.unitStep (n * R.params.side) q.2) ∈ Z
  · have hs : parentBlock R.params.side (StepSettings.blockSite (L := R.params.side) y q.1) ∈ Z := by
      simpa only [parentBlock_blockSite] using hy
    rw [if_pos hp, if_pos hp, h _ _ hs hp]
  · rw [if_neg hp, if_neg hp]
theorem frameBlockSite_injective {L : ℕ} [NeZero L] (y : TorusSite n) {o o' : BlockOffset L}
    (h : frameBlockSite L n y o = frameBlockSite L n y o') : o = o' := by
  have e := congrArg (fun x => siteOffset (n := n) (L := L)
    (toTorusSite (F := stepBlockFrame L n) (j := 0) (n * L) x)) h
  simpa only [frameBlockSite, toTorusSite_torusSiteInFrame BlockTrees.stepBlockFrame_period_zero,
    BlockPlaces.siteOffset_blockSite] using e
theorem familySites_fillLabels_eq (c : FamilyState G Γ) (ν : G.state.unlabelled (G.familySites Γ) → R.labels.Ω)
    (hsep : (G.familyData c).CoresDisjoint) (hν : ∀ (i : Γ) (z : TorusSite (n * R.params.side)) (hz : z ∈ i.1.1.2)
    (hr : z ∈ G.state.unlabelled (G.familySites Γ)), ν ⟨z, hr⟩ = (c i).2.1 ⟨z, hz⟩) :
    (⟨G.familySites Γ, G.state.fillLabels _ ν⟩ : Σ Y : Finset (TorusSite (n * R.params.side)), Y → R.labels.Ω) =
    ⟨(G.familySetting c).support, (G.familySetting c).labelling⟩ := by
  refine sigma_labelling_ext (support_familySetting c).symm fun z hz hz' => ?_
  show _ = (G.settingWithFamily (G.familyData c)).labelling ⟨z, hz'⟩; simp only [GasGround.settingWithFamily]
  by_cases hs : z ∈ (G.familyData c).sites
  · rw [dif_pos hs]
    have hs' := hs; rw [sites_familyData] at hs'
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hs'
    have hl := labelAt_eq_inl_of_not_mem_recordedSites (not_mem_recordedSites_of_mem_sites i hzi)
    have hr : z ∈ G.state.unlabelled (G.familySites Γ) := Finset.mem_filter.mpr ⟨hz, hl⟩
    rw [ClusterExpansionOfAStep.fillLabels_of_mem_unlabelled G.state _ ν z hz hr, hν ⟨i, hi⟩ z hzi hr,
      GasFamily.labelAt_eq_of_mem _ hsep hs ((occupies_familyData_iff c).mpr ⟨⟨i, hi⟩, rfl⟩) hzi, state_familyData]
  · rw [dif_neg hs]
    have hst : z ∈ G.recordedSites := (Finset.mem_union.mp hz').elim id (fun a => absurd a hs)
    exact ClusterExpansionOfAStep.fillLabels_of_labelled ν hz
      (InBoxTransfer.eq_inr_getRight _ (Finset.mem_filter.mp hst).2)
end FamilyZones
end Zones
namespace ClusterExpansionOfAStep
open BlockAverages TorusFields TorusLumps StepGas StepSettings StepCosts RenormalizationStepParameters SpinFamilies FamilyZones TopLevelSites
namespace FamilyCaseSum
section Products
variable {I : Type} [Fintype I] {X Y : I → Type} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
theorem lintegral_pi_count_eq_sum [Fintype (∀ i, X i)] [∀ i, Countable (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (f : (∀ i, X i) → ℝ≥0∞) : ∫⁻ o, f o ∂Measure.pi (fun i => (Measure.count : Measure (X i))) = ∑ o, f o := by
  rw [lintegral_fintype]; refine Finset.sum_congr rfl fun o _ => ?_
  rw [Measure.pi_singleton]; simp
theorem lintegral_pi_prod_prod_count {Z : I → Type} [∀ i, MeasurableSpace (Z i)] [Fintype (∀ i, Z i)] [∀ i, Countable (Z i)]
    [∀ i, MeasurableSingletonClass (Z i)] (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (E : (∀ i, X i × Y i × Z i) → ℝ≥0∞) (hE : Measurable E) :
    ∫⁻ c, E c ∂Measure.pi (fun i => (μ i).prod ((ν i).prod (Measure.count : Measure (Z i)))) =
      ∑ o : ∀ i, Z i, ∫⁻ a : ∀ i, X i, ∫⁻ l : ∀ i, Y i, E (fun i => (a i, l i, o i)) ∂Measure.pi ν ∂Measure.pi μ := by
  let κ := fun i => (Measure.count : Measure (Z i))
  have hp := FiniteProductMeasures.measurePreserving_piProdSplit μ (fun i => (ν i).prod (κ i))
  have hq := (MeasurePreserving.id (Measure.pi μ)).prod (FiniteProductMeasures.measurePreserving_piProdSplit ν κ)
  -- Keep the offsets in the last factor so reverse Tonelli sums over them first.
  have h := hp.comp (hq.comp (measurePreserving_prodAssoc (Measure.pi μ) (Measure.pi ν) (Measure.pi κ)))
  have hm := hE.comp h.measurable
  erw [← h.lintegral_comp hE, lintegral_prod_symm' _ hm, lintegral_pi_count_eq_sum]
  exact Finset.sum_congr rfl fun o _ => lintegral_prod _ (hm.comp (measurable_prodMk_right (y := o))).aemeasurable
end Products
variable {I : Type} [Fintype I] {X : I → Type} [∀ i, MeasurableSpace (X i)] in
theorem lintegral_pi_withDensity_subtype (m : ∀ i, Measure (X i)) [∀ i, SigmaFinite (m i)] (P : ∀ i, X i → Prop)
    (hP : ∀ i, MeasurableSet {x | P i x}) (fac : ∀ i, {x // P i x} → ℝ≥0∞) (hfac : ∀ i, Measurable (fac i))
    [∀ i, SigmaFinite (((m i).comap (Subtype.val : {x // P i x} → X i)).withDensity (fac i))]
    (h : (∀ i, {x // P i x}) → ℝ≥0∞) (hh : Measurable h) (E : (∀ i, X i) → ℝ≥0∞)
    (hE : ∀ c, E c = if hc : ∀ i, P i (c i) then (∏ i, fac i ⟨c i, hc i⟩) * h (fun i => ⟨c i, hc i⟩) else 0) :
    Measurable E ∧
      ∫⁻ τ, h τ ∂Measure.pi (fun i => ((m i).comap (Subtype.val : {x // P i x} → X i)).withDensity (fac i)) =
        ∫⁻ c, E c ∂Measure.pi m := by
  let box : Set (∀ i, X i) := {c | ∀ i, P i (c i)}
  have hbox : box = Set.univ.pi fun i => {x | P i x} := by ext c; simp [box, Set.mem_pi]
  have hb : MeasurableSet box := hbox.symm ▸ MeasurableSet.univ_pi hP
  let lift (c : box) : ∀ i, {x // P i x} := fun i => ⟨c.1 i, c.2 i⟩
  have hl : Measurable lift := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_subtype_coe).subtype_mk
  have hprod : Measurable fun c : ∀ i, {x // P i x} => ∏ i, fac i (c i) :=
    Finset.measurable_prod _ fun i _ => (hfac i).comp (measurable_pi_apply i)
  have hEm : Measurable E := by
    convert Measurable.dite (f := fun c : box => (∏ i, fac i (lift c i)) * h (lift c))
      (g := fun _ => 0) ((hprod.mul hh).comp hl) measurable_const hb using 2 with c
    rw [hE]; by_cases hc : ∀ i, P i (c i)
    · rw [dif_pos hc, dif_pos (show c ∈ box from hc)]
    · rw [dif_neg hc, dif_neg (show c ∉ box from hc)]
  refine ⟨hEm, ?_⟩
  have hv := measurePreserving_pi (fun i => (m i).comap (Subtype.val : {x // P i x} → X i))
    (fun i => (m i).restrict {x | P i x}) (f := fun i => Subtype.val)
    (fun i => ⟨measurable_subtype_coe, map_comap_subtypeVal (hP i) (m i)⟩)
  rw [FiniteProductMeasures.pi_withDensity_eq _ fac hfac, lintegral_withDensity_eq_lintegral_mul _ hprod hh]
  have e2 (τ : ∀ i, {x // P i x}) : ((∏ i, fac i (τ i)) * h τ) = E fun i => (τ i).1 := by
    rw [hE, dif_pos fun i => (τ i).2]
  simp only [Pi.mul_apply, e2]
  rw [← lintegral_map hEm hv.measurable, hv.map_eq, ← Measure.restrict_pi_pi, ← hbox, ← lintegral_indicator hb]
  rw [Set.indicator_eq_self.mpr (show Function.support E ⊆ box from fun c hc => by
    by_contra h
    exact hc (by rw [hE, dif_neg (show ¬ ∀ i, P i (c i) from h)]))]
variable {G : GasGround R n} {Γ : Finset G.GasSpin}
/-- The inserted field is a projection of a product of independent Haar measures.
The inverse on coordinates just forgets which family member supplied a link. -/
theorem measurePreserving_insertLinks (G : GasGround R n) (Γ : Finset G.GasSpin) : MeasurePreserving
    (fun p : (∀ i : Γ, i.1.1.coreBonds → UnitQuaternion) × TorusField (n * R.params.side) => G.insertLinks Γ p.1 p.2)
    ((Measure.pi fun i : Γ => Measure.pi fun _ : i.1.1.coreBonds => haarUnit).prod (fieldHaar (n * R.params.side)))
    (fieldHaar (n * R.params.side)) := by
  let read : TorusBond (n * R.params.side) → (Σ i : Γ, i.1.1.coreBonds) ⊕ TorusBond (n * R.params.side) := fun b =>
    if h : ∃ i : Γ, b ∈ i.1.1.coreBonds then .inl ⟨h.choose, ⟨b, h.choose_spec⟩⟩ else .inr b
  have hinj : Function.Injective read :=
    Function.LeftInverse.injective (g := Sum.elim (fun p => p.2.1) id) fun b => by
      unfold read
      split_ifs <;> rfl
  have h := measurePreserving_uncurry_fieldHaar (n := n * R.params.side)
  have hflat := (FiniteProductMeasures.measurePreserving_piSigmaUncurry
    (fun (i : Γ) (_ : i.1.1.coreBonds) => haarUnit)).prod h
  convert h.symm.comp ((measurePreserving_readPair haarUnit hinj).comp hflat) using 1
  funext p x k
  change G.insertLinks Γ p.1 p.2 x k = Sum.elim (Sigma.uncurry p.1) (Function.uncurry p.2) (read (x, k))
  unfold GasGround.insertLinks read
  split_ifs <;> rfl
def familyStateOf {Γ : Finset G.GasSpin} (a : ∀ i : Γ, i.1.1.coreBonds → UnitQuaternion) (l : ∀ i : Γ, i.1.1.2 → R.labels.Ω)
    (o : ∀ i : Γ, i.1.1.core → BlockOffset R.params.side) : FamilyState G Γ := fun i => (a i, l i, o i)
theorem measurable_familyStateOf (o : ∀ i : Γ, i.1.1.core → BlockOffset R.params.side) :
    Measurable fun p : (∀ i : Γ, i.1.1.coreBonds → UnitQuaternion) × (∀ i : Γ, i.1.1.2 → R.labels.Ω) => familyStateOf (G := G) p.1 p.2 o :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const)
theorem mem_unlabelled_of_mem_sites (i : Γ) (t : i.1.1.2) : t.1 ∈ G.state.unlabelled (G.familySites Γ) :=
  Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, i.2, t.2⟩),
    labelAt_eq_inl_of_not_mem_recordedSites (not_mem_recordedSites_of_mem_sites i.1 t.2)⟩
/-- The unlabelled sites are partitioned by the sites of the separated family. -/
def familySitesEquiv (hΓ : G.IsPairwiseFarApart Γ) : (Σ i : Γ, i.1.1.2) ≃ G.state.unlabelled (G.familySites Γ) := by
  refine Equiv.ofBijective (fun p => ⟨p.2.1, mem_unlabelled_of_mem_sites p.1 p.2⟩) ⟨?_, fun z => ?_⟩
  · rintro ⟨i, t⟩ ⟨j, u⟩ e; have e' : t.1 = u.1 := congrArg Subtype.val e
    rcases Decidable.em (i = j) with rfl | hij
    · rw [(Subtype.ext e' : t = u)]
    · have h1 := hΓ i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) t.1 (Finset.mem_union_right _ t.2) u.1
        (Finset.mem_union_right _ u.2)
      rw [e', supDist_self] at h1; omega
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp z.2; unfold GasGround.familySites at h1
    rcases Finset.mem_union.mp h1 with h | h
    · have := (Finset.mem_filter.mp h).2; rw [h2] at this; simp at this
    · obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.mp h; exact ⟨⟨⟨i, hi⟩, ⟨z.1, hz⟩⟩, rfl⟩
theorem basesOfOffsets_injective (hΓ : G.IsPairwiseFarApart Γ) (hr : R.params.side ≤ 2 * R.range) :
    Function.Injective (G.basesOfOffsets Γ) := by
  intro o o' he; funext i y; let e := torusSiteInFrame (stepBlockFrame R.params.side n) 1 y.1
  have hcell : cellBlock R.params.side n e = y.1 := toTorusSite_torusSiteInFrame
    (F := stepBlockFrame R.params.side n) (j := 1) (fun k => BlockTrees.stepBlockFrame_period_one k) y.1
  have hex : ∃ j : Γ, cellBlock R.params.side n e ∈ j.1.1.core := ⟨i, hcell.symm ▸ y.2⟩
  have h := congrFun he e; unfold GasGround.basesOfOffsets at h
  rw [dif_pos hex, dif_pos hex] at h
  -- Separation identifies the selected core, then the frame base recovers its offset.
  have recover (j : Γ) (z : j.1.1.core) (hz : z.1 = y.1) (heq : o j z = o' j z) : o i y = o' i y := by
    have hji : j = i := by
      by_contra hne
      exact (hΓ _ j.2 _ i.2 fun e => hne (Subtype.ext e)).false_of_mem_cores hr z.2 (hz.symm ▸ y.2)
    subst j; rwa [Subtype.ext hz] at heq
  exact recover hex.choose ⟨_, hex.choose_spec⟩ hcell (frameBlockSite_injective _ h)
end FamilyCaseSum
open FamilyCaseSum in
theorem familyCaseSumEqIntegral_holds (hi : FamilyInnerLintegral)
    (hb : CaseIntegrandMeasurable) (hB : NonzeroCaseBasesAreGroundOffsets) : FamilyCaseSumEqIntegral := by
  intro T hT; obtain ⟨y₀, hi⟩ := hi T hT
  refine ⟨max y₀ T.floorMin, fun y hy R hR hx' n _ G hG => ?_⟩
  obtain ⟨hy₀, hfit⟩ := max_le_iff.mp hy
  obtain ⟨hfar, inner⟩ := hi y hy₀ R hR hx' n G hG; refine ⟨hfar, fun F hF hM Γ hΓ => ?_⟩
  have adm := hR.params_admissible hT hfit; have hr : R.params.side ≤ 2 * R.range := by omega
  obtain ⟨c1, -, c2⟩ := hb R adm hR.isStep.1 (hR.cutoff_at_ball hT) n G hG
  let K := ENNReal.ofReal (R.functional (n * R.params.side) (trivialField (n * R.params.side))) *
    ENNReal.ofReal (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X)
  -- First remove the activity weights, then sum over the possible offsets.
  set E : FamilyState G Γ → ℝ≥0∞ := fun c =>
    G.familyActivity c * (G.familySetting c).settingIntegral F (G.familyBadBonds Γ) with hE
  have s2 : ∀ i : Γ, SigmaFinite (((supportStateMeasure i.1.1).comap (Subtype.val : {x // G.IsAllowed i.1.1 x} → _)).withDensity
      fun s => ENNReal.ofReal (G.activity i.1.1 s.1)) := fun i => inferInstanceAs (SigmaFinite (G.spinStateMeasure i.1))
  obtain ⟨hEm, hgas⟩ := lintegral_pi_withDensity_subtype (fun i : Γ => supportStateMeasure i.1.1) (fun i c => G.IsAllowed i.1.1 c)
    (fun i => (c2 i.1).1) (fun i s => ENNReal.ofReal (G.activity i.1.1 s.1))
    (fun i => ENNReal.measurable_ofReal.comp (c2 i.1).2)
    (fun τ : ∀ i : Γ, G.SpinState i.1 => G.gasIntegrand F (valuesOn Γ τ))
    (hM.comp (WithNoneProduct.measurable_valuesOn (S := fun i : G.GasSpin => G.SpinState i) Γ)) E (by
      intro c; by_cases hc : ∀ i : Γ, G.IsAllowed i.1.1 (c i)
      · simp only [dif_pos hc, hE, GasGround.familyActivity, if_pos hc, gasIntegrand_valuesOn hΓ]
      · simp only [dif_neg hc, hE, GasGround.familyActivity, if_neg hc, zero_mul])
  have hsplit := lintegral_pi_prod_prod_count (Z := fun i : Γ => i.1.1.core → BlockOffset R.params.side) (fun i : Γ =>
    Measure.pi fun _ : i.1.1.coreBonds => haarUnit) (fun i : Γ => Measure.pi fun _ : i.1.1.2 => R.labels.μ) E hEm
  symm; refine (congrArg (K * ·) (hgas.trans hsplit)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_of_injOn (G.basesOfOffsets Γ) (basesOfOffsets_injective hΓ hr).injOn (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
  · intro b _ hb; unfold GasGround.caseIntegral
    suffices ∀ W (ν : G.state.unlabelled (G.familySites Γ) → R.labels.Ω),
        G.caseIntegrand F (G.familyBadBonds Γ) (G.familySites Γ) b W ν = 0 by simp [this]
    · intro W ν; by_contra h0
      obtain ⟨o, ho⟩ := hB R adm hfar n G hG F Γ hΓ b W ν h0
      exact hb ⟨o, Finset.mem_coe.mpr (Finset.mem_univ _), ho.symm⟩
  · intro o _; unfold GasGround.caseIntegral
    have hsep := fun c => coresDisjoint_familyData hΓ hr (G := G) c
    have hEo := hEm.comp (measurable_familyStateOf o); let e := familySitesEquiv hΓ
    have hcf := c1 F hF (G.familyBadBonds Γ) (G.familySites Γ) (G.basesOfOffsets Γ o)
    have hlabel := (measurePreserving_comp_equiv R.labels.μ e.symm).comp
      (FiniteProductMeasures.measurePreserving_piSigmaUncurry (fun (i : Γ) (_ : i.1.1.2) => R.labels.μ))
    -- Group the inserted links with the Haar field, then integrate that field first.
    have h := ((measurePreserving_insertLinks G Γ).prod hlabel).comp (measurePreserving_prodAssoc
      (Measure.pi fun i : Γ => Measure.pi fun _ : i.1.1.coreBonds => haarUnit) (fieldHaar (n * R.params.side))
      (Measure.pi fun i : Γ => Measure.pi fun _ : i.1.1.2 => R.labels.μ)).symm
    have hm := hcf.comp h.measurable
    symm
    erw [← lintegral_prod _ hcf.aemeasurable, ← h.lintegral_comp hcf, lintegral_prod _ hm.aemeasurable,
      ← lintegral_const_mul K (hEo.lintegral_prod_right' (ν := Measure.pi fun i : Γ => Measure.pi fun _ : i.1.1.2 => R.labels.μ))]
    refine lintegral_congr fun a => ?_
    erw [lintegral_prod_symm' _ (hm.comp (measurable_prodMk_left (x := a))),
      ← lintegral_const_mul K (hEo.comp (measurable_prodMk_left (x := a)))]
    refine lintegral_congr fun l => ?_
    have h1 := inner F hF Γ hΓ (familyStateOf a l o) (fun b => Sigma.uncurry l (e.symm b))
      (fun i z hz hr' => congrArg (Sigma.uncurry l) (e.symm_apply_apply ⟨i, ⟨z, hz⟩⟩))
    rwa [bases_familySetting (hsep _)] at h1
end ClusterExpansionOfAStep
open BlockAverages LumpContours ColdStepAtMirrorFrames Dobrushin TorusFields TorusLumps StepGas StepSettings
  StepCosts StateMeasurability RenormalizationStepParameters ColdChain MarkedIntegrals StepFrames BlockTrees
namespace ClusterExpansionOfAStep
namespace GroundDensityMeasurability
theorem measurableSet_precedingBlocks_eq (y : TorusSite n) (A : Finset (TorusSite n)) :
    MeasurableSet {u : TorusSite n → ℝ | precedingBlocks u y = A} := by
  exact MeasurableFibres.measurableSet_filter_eq Finset.univ (fun i (u : TorusSite n → ℝ) => u i < u y)
    (fun i => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply y)) (fun _ => inferInstance) A

private theorem measurable_blockDensity_family {X : Type} [MeasurableSpace X] {Gf : X → GasGround R n}
    (hξ : ∀ A, Measurable fun x => (Gf x).xi A) (y : TorusSite n) : Measurable fun x => (Gf x).blockDensity y := by
  have hj : Measurable fun p : X × (TorusSite n → ℝ) => Real.log ((Gf p.1).xi (precedingBlocks p.2 y)) -
      Real.log ((Gf p.1).xi (insert y (precedingBlocks p.2 y))) := by
    exact MeasurableFibres.measurable_of_countable_fibres (fun p : X × (TorusSite n → ℝ) => precedingBlocks p.2 y)
      (fun A => measurable_snd (measurableSet_precedingBlocks_eq y A)) (fun A p => Real.log ((Gf p.1).xi A) - Real.log
      ((Gf p.1).xi (insert y A))) fun A => ((hξ A).comp measurable_fst).log.sub ((hξ _).comp measurable_fst).log
  have hfin : SFinite (randomOrderLaw n) := by unfold randomOrderLaw; infer_instance
  exact (hj.stronglyMeasurable.integral_prod_right' (ν := randomOrderLaw n)).measurable
variable {Y : Finset (TorusSite n)}
variable (R) in
abbrev hotGroundOf (p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side)) : GasGround R n :=
  hotCaseGround R p.1 ⟨Y, p.2⟩

/-- Integrate in the original fields and labels so that the domain is fixed
as the ground varies on a piece of given shape. -/
private theorem measurable_caseMass {P : Set (TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side))}
    [StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side)]
    (p₀ : P) (hcore : ∀ p ∈ P, hotCoreSites R p.1 = hotCoreSites R p₀.1.1)
    (hsh : ∀ p ∈ P, ∀ y, labelShape (p.2 y) = labelShape (p₀.1.2 y))
    (hC : ∀ C b, b ∈ markedBonds R C → ContinuousOn (fun V : TorusField n =>
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach V b : imaginaryQuaternions) : ℍ[ℝ]))
      {V | hotCoreSites R V = C})
    (hK : BondKernelBorel) (hch : ChartCoordMeasurable) (hs : R.IsWellPosed)
    (hb : IsBlockTorusSide R.params (n * R.params.side))
    (A : Finset (TorusSite n)) : Measurable fun x : P => (hotGroundOf R x.1).caseMass A (fun _ _ _ _ _ => 1) := by
  let G := fun x : P => hotGroundOf R x.1
  have hv : Measurable fun x : P => x.1.1 := measurable_fst.comp measurable_subtype_coe
  have hw : Measurable fun x : P => x.1.2 := measurable_snd.comp measurable_subtype_coe
  have hcut (x : P) : (G x).cut = (G p₀).cut := hcore _ x.2
  have hag (x : P) : ShapeEquivalent (G x).state (G p₀).state :=
    BlockActivityMeasurability.shapeEquivalent_of fun y => hsh _ x.2 y
  have hi (bad support b) : Measurable fun x : P => (G x).caseIntegral (fun _ _ _ _ _ => 1) bad support b := by
    have hm := CoarseMeasurability.measurable_massTerm hK hch hs.hasExpansions hs.admissible
      hs.isCutoff hb (G p₀).cut bad support b hv hw fun e he =>
        CoarseMeasurability.measurableQuaternion_of_continuousOn (hC _ e he) hv hcut
    convert hm using 1
    funext x; simp only [GasGround.caseIntegral, GasGround.caseIntegrand, one_mul, hcut]; rfl
  have he (x : P) (bad support) : (G x).CaseAvoids A bad support = (G p₀).CaseAvoids A bad support := by
    unfold GasGround.CaseAvoids
    have hbad : (G x).recordedBad = (G p₀).recordedBad := storedBadBonds_eq (hag x)
    rw [hbad, BlockActivityMeasurability.recordedSites_eq (hag x)]
  change Measurable fun x : P => (G x).caseMass A (fun _ _ _ _ _ => 1); simp only [GasGround.caseMass, hcut, he]
  refine Finset.measurable_fun_sum _ fun bad _ => Finset.measurable_fun_sum _ fun support _ => ?_
  split_ifs
  · exact Finset.measurable_fun_sum _ fun b _ => hi bad support b
  · exact measurable_const

end GroundDensityMeasurability
open GroundDensityMeasurability BlockActivityMeasurability in
theorem imageStateDensityMeasurable_of_components (hP : GroundGasPartition)
    (hHG : HullStateIsHotCase) (hF : CoarseFactorExpansionMeasurable) (hL : CoarseLabelMeasureByShapes)
    (hCC : ChartCoordMeasurable) (hFC : continuousOn_frameCoord_of_cold)
    (hK : BondKernelBorel) (hS : ShareMeasurability.LevelShareOffHotMeasurable)
    (hD : DensitySplitRegular) : ImageStateDensityMeasurable := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hP hD) ?_; rintro T hT ⟨⟨y₁, h₁⟩, y₄, h₄⟩
  obtain ⟨y₂, h₂⟩ := hHG T hT; obtain ⟨y₃, h₃⟩ := hF T hT
  refine ⟨max (max y₁ y₂) (max y₃ y₄), fun y hy R htab hform hx' n _ hB Y y' => ?_⟩
  obtain ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp
  have hfit := hform.admissible; have hblock := hB.mul_side
  obtain ⟨hch, hσ⟩ := stepColdBounds hT htab
  have : StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side) :=
    (hL R.labels.Ω R.labels.μ R.params.side).2.1 inferInstance
  have hfac := h₃ y hy₃ R htab hform n hB Y
  have hval (p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side)) (X : Finset (TorusSite n)) :
    coarseFactorExpansion R n p.1 Y p.2 X = coarseFactor p.1 (⟨Y, p.2⟩ : CoarseState R n) X := dif_neg (NeZero.ne n)
  have hρ := R.ballRadius_pos_of_threshold hfit.σ_pos
  apply BlockActivityMeasurability.measurable_ground_by_shape R Y hfac
    (fun p => R.stateDensity T.lam n y' p.1 Y p.2)
  intro P p₀ hP' hhot hsh; let G := fun x : P => hotGroundOf R x.1
  have hn (x : P) (X) (hX : X ∈ chainComponents R.nextRange Y) : coarseFactor (G x).coarse (G x).state X ≠ 0 := by
    change coarseFactor x.1.1 (⟨Y, x.1.2⟩ : CoarseState R n) X ≠ 0
    rw [← hval x.1]; exact (hP' x.2).2 X hX
  have hg (x : P) : (G x).IsCanonicalGround := Or.inr (h₂ y hy₂ R htab hform n hB x.1.1 ⟨Y, x.1.2⟩ (hP' x.2).1 (hn x))
  have hgas (x : P) := h₁ y hy₁ R htab hx' n _ (hg x)
  have hcont := CoarseMeasurability.continuousOn_frameCoord_of_hotCoreSites hFC hT htab hform hB
  have hcore : ∀ p ∈ P, hotCoreSites R p.1 = hotCoreSites R p₀.1.1 := fun p hp =>
    congrArg (fun H : Finset (Finset (TorusSite n)) => thickening (2 * R.nextRange) (H.biUnion id)) (hhot p hp)
  have hm := measurable_caseMass (R := R) p₀ hcore hsh hcont hK hCC hform hblock
  -- The common functional and coarse factors cancel in the ratio of case masses.
  have hxi (A) : Measurable fun x : P => (G x).xi A := by
    convert (hm A).ennreal_toReal.div (hm Finset.univ).ennreal_toReal using 1
    funext x; have hD := htab.functional_trivial_pos hT hblock.coarse_floor
    have hf := (G x).coarseFactorProduct_pos (hg x) hform.hasExpansions hform.isCutoff
    change (G x).xi A = ((G x).caseMass A (fun _ _ _ _ _ => 1)).toReal /
      ((G x).caseMass Finset.univ (fun _ _ _ _ _ => 1)).toReal
    simp only [GasGround.xi, (hgas x).2.2.2.2, partitionFunction_univ_of_measurable _ (hgas x).2.2.2.1,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal hf.le,
      ENNReal.toReal_ofReal (hgas x).2.1.le, mul_div_mul_left _ _ (mul_pos hD hf).ne']
  have hd := measurable_blockDensity_family (Gf := G) hxi y'
  have hnT : T.n₀ ≤ n := by simpa only [htab.n₀_eq] using hB.coarse_floor
  have ha := measurable_activity_on_piece hS hK.mean hfit hch hσ hblock hform.hasExpansions hρ hform.isCutoff
    Y P p₀ _ hcore hsh (hcont _) (fun x => (hgas x).1) (h₄ y hy₄ R htab n hnT) T.lam y'
  have hs := (hS R.params T.δ₁ T.lam R.anchorRadius T.σA T.cg T.N hfit hch hσ R.depth n hB y').comp
    (show Measurable fun x : P => x.1.1 from measurable_fst.comp measurable_subtype_coe)
  simp only [StepSetup.stateDensity, dif_neg (NeZero.ne n)]
  exact ((ha.add hd).add (hs.const_mul R.nextCoupling)).sub
    (measurable_const (a := (coldCaseGround R (trivialField n)).totalDensity T.lam y'))
end ClusterExpansionOfAStep
end YangMills.Construction
end
