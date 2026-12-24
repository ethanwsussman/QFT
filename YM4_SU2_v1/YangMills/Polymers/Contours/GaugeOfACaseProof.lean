import YangMills.Polymers.Contours.ImageStateKeepsTheGaugeProof
import YangMills.Polymers.Contours.ZonesOfAFamily
open scoped Classical
namespace YangMills.Construction.ClusterExpansionOfAStep
set_option linter.unusedSectionVars false
open scoped Quaternion
open MeasureTheory
section Gauge
open TorusLumps StepSettings StepCosts LumpContours BlockZones SpinFamilies FamilyZones BlockPlaces TopLevelSites
namespace GaugeInvariance
variable {R : StepSetup} {n : ℕ} [NeZero n] {G : StepGas.GasGround R n} {Γ : Finset G.GasSpin}
theorem isHullState_gaugeTransform_iff (hadm : R.params.Admissible)
    (g : TorusFields.TorusSite (n * R.params.side) → BlockAverages.UnitQuaternion)
    (W : TorusFields.TorusField (n * R.params.side)) (r : ℕ) (Y : Finset (TorusFields.TorusSite (n * R.params.side))) :
    IsHullState R.params r (TorusFields.gaugeTransform g W) Y ↔ IsHullState R.params r W Y :=
  ClusterExpansionOfAStep.isHullState_gaugeTransform_iff (R := R) hadm (Dvd.intro_left n rfl) g W r Y
open TorusFields BlockAverages in
theorem contourMean_gauge {u : TorusSite (n * R.params.side) → UnitQuaternion}
    (W : TorusField (n * R.params.side)) {b : BaseChoice R.params.side n}
    (hb : ∀ e, u (toTorusSite (n * R.params.side) (b e)) = 1) (c : (stepBlockFrame R.params.side n).Cell × Fin 4) :
    contourMean R.params.baseDepth (stepHotLumps R.params (TorusFields.gaugeTransform u W)) b
      (readAtLevel (stepBlockFrame R.params.side n) 0 (TorusFields.gaugeTransform u W)) c =
    contourMean R.params.baseDepth (stepHotLumps R.params W) b (readAtLevel (stepBlockFrame R.params.side n) 0 W) c := by
  simp only [stepHotLumps,
    SettingFits.readAtLevel_gaugeTransform (F := stepBlockFrame R.params.side n) (j := 0) TorusContours.stepBlockFrame_period_zero,
    hotLumps, GaugeFixing.plaquetteDefect_gaugeTransform]
  erw [TorusContours.contourMean_gaugeTransform]; simp [hb]
theorem bondKernel_gaugeTransform (x : ℝ) {g : TorusFields.TorusSite (n * R.params.side) → BlockAverages.UnitQuaternion}
    (W : TorusFields.TorusField (n * R.params.side)) (V : (stepBlockFrame R.params.side n).GaugeField 1)
    {b : BaseChoice R.params.side n} (hb : ∀ e, g (toTorusSite (n * R.params.side) (b e)) = 1)
    (c : (stepBlockFrame R.params.side n).Cell × Fin 4) :
    bondKernel R.params x (TorusFields.readAtLevel (stepBlockFrame R.params.side n) 0 (TorusFields.gaugeTransform g W)) V b c =
      bondKernel R.params x (TorusFields.readAtLevel (stepBlockFrame R.params.side n) 0 W) V b c := by
  have hm := contourMean_gauge (R := R) W hb c; unfold stepHotLumps at hm
  exact congrArg (fun q : ℍ[ℝ] => TorusContours.meanKernel (R.params.coupling * x) q (V c.1 c.2)) hm

theorem torusSiteInFrame_blockSite_centre (y : TorusFields.TorusSite n) :
    torusSiteInFrame (stepBlockFrame R.params.side n) 0 (blockSite (L := R.params.side) y fun _ => ⟨(R.params.side - 1) / 2, by
      have := NeZero.pos R.params.side
      omega⟩) =
      BlockAverages.cellCentre (F := stepBlockFrame R.params.side n) 0 (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) := by
  let o : BlockOffset R.params.side := fun _ => ⟨(R.params.side - 1) / 2, by
    have := NeZero.pos R.params.side
    omega⟩
  have hoff : CongruentBoxes.refinedOffset R.params.side 0 o = 0 := funext fun i => by
    have := NeZero.pos R.params.side
    simp only [CongruentBoxes.refinedOffset, Pi.zero_apply, mul_zero, zero_add, o]; omega
  have h := hoff ▸ CoarseFactorLocality.torusSiteInFrame_blockSite_eq y o
  unfold TorusLumps.siteAtOffset at h; simpa only [TorusContours.siteOfCoords_zero, add_zero] using! h
theorem cellOffset_cellCentre (hL : Odd R.params.side) (e : (stepBlockFrame R.params.side n).Cell) :
    BlockAverages.cellOffset (F := stepBlockFrame R.params.side n)
      (BlockAverages.cellCentre (F := stepBlockFrame R.params.side n) 0 e) = 0 := by
  have h := GaugeFixing.cellOffset_cellCentre_add (F := stepBlockFrame R.params.side n)
    (fun _ => NeZero.pos n) hL e 0 (BlockAverages.centredCube_origin hL.pos)
  simpa only [TorusContours.siteOfCoords_zero, add_zero] using! h
end GaugeInvariance
/-- A separated family contributes no new blocks to the stored part of its ground. -/
theorem storedBlocks_family {R : StepSetup} {n : ℕ} [NeZero n] (G : StepGas.GasGround R n) (Γ : Finset G.GasSpin) :
    storedBlocks R.params.side R.range (G.familyBadBonds Γ) (G.familySites Γ) G.cut =
      storedBlocks R.params.side R.range G.recordedBad G.groundSetting.support G.cut := by
  unfold storedBlocks StepGas.GasGround.familyBadBonds StepGas.GasGround.familySites
  rw [StepGas.groundSetting_support]
  have far := attachedSites_add_far n R.params.side R.range G.recordedBad (Γ.biUnion fun i => i.1.1)
    G.recordedSites (Γ.biUnion fun i => i.1.2) G.cut (by
      intro z hz u hu; rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨⟨x, k⟩, hb, rfl⟩ := Finset.mem_image.mp h; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
        exact i.2.far_from_anchor _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) u hu
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
        exact i.2.far_from_anchor z (Finset.mem_union_right _ hi) u hu)
  rw [far]
open GaugeInvariance in
theorem restIntegrandGaugeInvariant_of_range (R : StepSetup) (hadm : R.params.Admissible)
    (hrow : R.HasExpansions) (hfar : 64 * R.params.side ≤ R.range)
    (n : ℕ) [NeZero n] (G : StepGas.GasGround R n) (hG : G.IsCanonicalGround)
    (F : CaseFunctional R n) (hF : IsCaseFunctional F) (Γ : Finset G.GasSpin) (hΓ : G.IsPairwiseFarApart Γ)
    (c : FamilyState G Γ) (ν : G.state.unlabelled (G.familySites Γ) → R.labels.Ω)
    (g : TorusFields.TorusSite (n * R.params.side) → BlockAverages.UnitQuaternion)
    (hg : IsBlockGauge R.params.side (G.freeBlocks Γ) g) (W : TorusFields.TorusField (n * R.params.side)) :
    G.restIntegrand F (G.familyBadBonds Γ) (G.familySites Γ) (G.familySetting c).bases
        (G.familySetting c).free ν (TorusFields.gaugeTransform g W) =
      G.restIntegrand F (G.familyBadBonds Γ) (G.familySites Γ) (G.familySetting c).bases
        (G.familySetting c).free ν W := by
  have hL1 : 1 ≤ R.params.side := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hn₀ : R.params.n₀ ≤ n := StepGas.GasGround.canonical_side_le hG
  have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn₀
  let Z := storedBlocks R.params.side R.range G.recordedBad G.groundSetting.support G.cut
  have hZ : IsRetainedZone G Z := canonical_ground_zone hG
  have hsep := coresDisjoint_familyData hΓ (by omega) c
  have g1 : ∀ u, parentBlock R.params.side u ∈ Z → g u = 1 := fun u h =>
    hg.1 u fun ho => ((mem_freeBlocks_iff hZ).mp ho).1 h
  have g2 : ∀ (i : Γ) u, parentBlock R.params.side u ∈ i.1.1.core → g u = 1 := fun i u h =>
    hg.1 u fun ho => ((mem_freeBlocks_iff hZ).mp ho).2 i h
  have hp0 : ∀ k, (stepBlockFrame R.params.side n).period 0 k = n * R.params.side := fun k => BlockTrees.stepBlockFrame_period_zero k
  have hcen (e : (stepBlockFrame R.params.side n).Cell) :
      g (toTorusSite (n * R.params.side) (BlockAverages.cellCentre (F := stepBlockFrame R.params.side n) 0 e)) = 1 := by
    refine hg.2 _ ?_
    rw [torusSiteInFrame_toTorusSite hp0]; exact cellOffset_cellCentre hadm.L_odd e
  have hb (e) : g (toTorusSite (n * R.params.side) ((G.familySetting c).bases e)) = 1 := by
    rw [bases_familySetting hsep]; unfold StepGas.GasGround.basesOfOffsets
    by_cases hcore : ∃ i : Γ, cellBlock R.params.side n e ∈ i.1.1.core
    · rw [dif_pos hcore]; unfold StepGas.frameBlockSite; rw [toTorusSite_torusSiteInFrame hp0]
      exact g2 hcore.choose _ (by rw [parentBlock_blockSite]; exact hcore.choose_spec)
    · rw [dif_neg hcore]
      show g (toTorusSite (n * R.params.side) (match G.state.markAt (cellBlock R.params.side n e) with
        | some s => StepGas.frameBlockSite R.params.side n (cellBlock R.params.side n e) s.basePoint
        | none => BlockAverages.cellCentre (F := stepBlockFrame R.params.side n) 0 e)) = 1
      rcases hso : G.state.markAt (cellBlock R.params.side n e) with _ | s
      · exact hcen e
      · have hinZ : cellBlock R.params.side n e ∈ Z := (hZ.recorded_iff _).mp (by rw [hso]; rfl)
        show g (toTorusSite (n * R.params.side) (StepGas.frameBlockSite R.params.side n (cellBlock R.params.side n e) s.basePoint)) = 1
        rw [StepGas.frameBlockSite, toTorusSite_torusSiteInFrame hp0]
        exact g1 _ (by rw [parentBlock_blockSite]; exact hinZ)
  have hc : ∀ y : TorusFields.TorusSite n, g (blockSite y fun _ => ⟨(R.params.side - 1) / 2, by
      have := NeZero.pos R.params.side
      omega⟩) = 1 := fun y => by
    refine hg.2 _ ?_
    rw [torusSiteInFrame_blockSite_centre]; exact cellOffset_cellCentre hadm.L_odd _
  have hact : R.labels.act (G.familySites Γ) g (G.state.fillLabels _ ν) = G.state.fillLabels _ ν := funext fun z => by
    refine R.labels.act_free _ g _ z fun u hu => ?_
    have hd : TorusFields.supDist u z.1 ≤ 4 * R.range := by omega
    rcases Finset.mem_union.mp z.2 with a | a
    · refine g1 u ?_
      rw [hZ.zone_eq]; exact parentBlock_mem_coreBlocks_of_near (Finset.mem_union_right _ a) hd
    · obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp a
      exact g2 ⟨i, hi⟩ u (parentBlock_mem_coreBlocks_of_near (Finset.mem_union_right _ hzi) hd)
  have hrm : G.remainingMarks (G.familySetting c).free (G.familyBadBonds Γ) (TorusFields.gaugeTransform g W) =
      G.remainingMarks (G.familySetting c).free (G.familyBadBonds Γ) W := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    obtain ⟨hm, hnf⟩ := Finset.mem_sdiff.mp hβ
    have ht := (isChartCover_familySetting hZ (by omega) c).mem_of_touching β (Finset.mem_filter.mp hm).1
    have agree (x i) (hl : parentBlock R.params.side x ∉ G.freeBlocks Γ) (hr : parentBlock R.params.side
      (x + TorusFields.unitStep _ i) ∉ G.freeBlocks Γ) : TorusFields.gaugeTransform g W x i = W x i := by
      simp [TorusFields.gaugeTransform, hg.1 x hl, hg.1 _ hr]
    unfold bondMark
    rw [BlockTrees.chartCoord_eq_on_blocks R.params hadm.L_odd (fun y => y ∉ G.freeBlocks Γ)
      G.coarse agree β (fun h => hnf (ht (Or.inl h))) (fun h => hnf (ht (Or.inr h)))]
  have hstate : coarseStateOf R G.cut (TorusFields.gaugeTransform g W) (G.familySites Γ)
      (G.state.fillLabels _ ν) (G.familyBadBonds Γ) (G.familySetting c).bases =
      coarseStateOf R G.cut W (G.familySites Γ) (G.state.fillLabels _ ν) (G.familyBadBonds Γ)
        (G.familySetting c).bases := coarseStateOf_congr rfl fun y hy => by
    refine blockConfig_ext rfl rfl rfl rfl (FamilyZones.linkValue_eq_of_agree hy (@fun x i hx hi => ?_))
    rw [storedBlocks_family] at hx hi; simp [TorusFields.gaugeTransform, g1 _ hx, g1 _ hi]
  simp only [StepGas.GasGround.restIntegrand, GaugeInvariance.isHullState_gaugeTransform_iff hadm g W,
    hstate, hrm, baseLaw_gaugeTransform (R := R), GaugeInvariance.bondKernel_gaugeTransform (R := R) R.coupling W
    (TorusFields.readAtLevel (stepBlockFrame R.params.side n) 1 G.coarse) hb]
  split
  · rename_i ht
    have hDq : R.labelWeight (n * R.params.side) (TorusFields.gaugeTransform g W) (G.familySites Γ) (G.state.fillLabels _ ν) =
        R.labelWeight (n * R.params.side) W (G.familySites Γ) (G.state.fillLabels _ ν) := by
      simpa only [hact] using hrow.2.gauge _ hside W (G.familySites Γ) (G.state.fillLabels _ ν) g ht.1
    rw [hDq]
    by_cases hpos : 0 < R.labelWeight (n * R.params.side) W (G.familySites Γ) (G.state.fillLabels _ ν)
    · have := hF.gauge_invariant W (G.familySites Γ) (G.state.fillLabels _ ν) (G.familyBadBonds Γ) (G.familySetting c).bases g ht.1 hpos hb hc
      rw [hact] at this; rw [this]
    · have h0 := le_antisymm (not_lt.mp hpos) (hrow.2.nonneg _ hside W _ _ ht.1); exact h0.symm ▸ (by simp)
  · rfl
end Gauge
open BlockAverages LumpContours TorusLumps TorusFields StepSettings StepCosts in
theorem baseLawIsProduct_holds : BaseLawIsProduct := by
  intro R n _ W b
  have hB (c) : c ∈ baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W) ↔
    ∀ y, c y ∈ baseSitesAt (F := stepBlockFrame R.params.side n) R.params.baseDepth (stepHotLumps R.params W) y := by
    refine Iff.trans ?_ TorusLumps.isBaseChoice_iff_membership
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have he : baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W) = Fintype.piFinset
    (baseSitesAt (F := stepBlockFrame R.params.side n) R.params.baseDepth (stepHotLumps R.params W)) := by
    ext c; exact (hB c).trans Fintype.mem_piFinset.symm

  unfold baseLaw blockBaseWeight; rw [Fintype.prod_ite_zero, Finset.prod_div_distrib]
  refine if_congr (hB b) ?_ rfl
  rw [(congrArg Finset.card he).trans (Fintype.card_piFinset _), Nat.cast_prod, Finset.prod_const_one]

namespace FamilyBases
variable {R : StepSettings.StepSetup} {n : ℕ} [NeZero n] {G : StepGas.GasGround R n} {Γ : Finset G.GasSpin}
-- Outside the retained zone and every occupied core, no hot site can reach the cell.
theorem no_nearbyLumps_outside {Z : Finset (TorusFields.TorusSite n)}
    (hZ : BlockZones.IsRetainedZone G Z) (hfit : R.params.Admissible)
    (hfar : 64 * R.params.side ≤ R.range) (W : TorusFields.TorusField (n * R.params.side))
    (hcover : ∀ x ∈ TorusLumps.torusHotSites R.params W, x ∈ G.recordedSites ∨ ∃ i : Γ, x ∈ i.1.1.2)
    {y : TorusFields.TorusSite n} (hy : y ∉ Z) (hc : ∀ i : Γ, y ∉ i.1.1.core) :
    LumpContours.nearbyLumps (StepCosts.stepHotLumps R.params W)
      (StepCosts.torusSiteInFrame (TorusLumps.stepBlockFrame R.params.side n) 1 y) = ∅ := by
  refine InBoxTransfer.nearbyLumps_eq_empty_of_no_hot_site hfit W y fun x hx hd => ?_
  obtain ⟨v, hv⟩ : ∃ v : TorusFields.TorusSite (n * R.params.side), TorusLumps.parentBlock R.params.side v = y :=
    ⟨StepSettings.blockSite _ (fun _ => 0), BlockPlaces.parentBlock_blockSite _ _⟩
  have h1 := InBoxTransfer.supDist_le_of_parentBlock_near hv hd
  have h2 : TorusFields.supDist v x ≤ 4 * R.range := le_of_eq_of_le (TorusFields.supDist_comm _ _) (by omega)
  rcases hcover x hx with a | ⟨i, a⟩
  · apply hy; rw [hZ.zone_eq, ← hv]
    exact BlockZones.parentBlock_mem_coreBlocks_of_near (Finset.mem_union_right _ a) h2
  · apply hc i
    rw [← hv]; exact BlockZones.parentBlock_mem_coreBlocks_of_near (Finset.mem_union_right _ a) h2
end FamilyBases
open FamilyBases in
theorem nonzeroCaseBasesAreGroundOffsets_holds : NonzeroCaseBasesAreGroundOffsets := by
  intro R hfit hfar n _ G hG F Γ hΓ b W ν hne
  let Z := TorusLumps.storedBlocks R.params.side R.range G.recordedBad G.groundSetting.support G.cut
  have hZ : BlockZones.IsRetainedZone G Z := BlockZones.canonical_ground_zone hG
  unfold StepGas.GasGround.caseIntegrand at hne; split_ifs at hne with ht
  · have hx := (mul_ne_zero_iff.mp hne).2
    have hw := (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)).ne'; unfold StepSettings.stepWeight at hw
    have hbl : StepSettings.baseLaw (R := R) (G.state.fieldWithStoredLinks W) b ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).1).2
    have hb := InBoxTransfer.baseLaw_ne_zero_iff.mp hbl
    refine ⟨fun i y => StepSettings.baseOffset R b y.1, funext fun e => ?_⟩
    have hte : (StepCosts.torusSiteInFrame (TorusLumps.stepBlockFrame R.params.side n) 1
      (SpinFamilies.cellBlock R.params.side n e) : (TorusLumps.stepBlockFrame R.params.side n).Cell) = e :=
      TopLevelSites.torusSiteInFrame_toTorusSite (F := TorusLumps.stepBlockFrame R.params.side n)
      (j := 1) (fun k => BlockTrees.stepBlockFrame_period_one k) e
    have hsite := (ClusterExpansionOfAStep.CoarseFactors.torusSiteInFrame_blockSite_baseOffset
      (G.state.fieldWithStoredLinks W) b hfit.L_odd hb (SpinFamilies.cellBlock R.params.side n e)).symm
    rw [hte] at hsite; unfold StepGas.GasGround.basesOfOffsets
    by_cases hc : ∃ i : Γ, SpinFamilies.cellBlock R.params.side n e ∈ i.1.1.core
    · rwa [dif_pos hc]
    · rw [dif_neg hc]
      have hstore := fun y =>
        (congrArg (fun q => StepSettings.CoarseState.markAt q y) ht.2).symm.trans
          (ClusterExpansionOfAStep.markAt_coarseStateOf G.cut (G.state.fieldWithStoredLinks W)
            (G.familySites Γ) (G.state.fillLabels _ ν) (G.familyBadBonds Γ) b y)
      show b e = (match G.state.markAt (SpinFamilies.cellBlock R.params.side n e) with
        | some s => StepGas.frameBlockSite R.params.side n
            (SpinFamilies.cellBlock R.params.side n e) s.basePoint
        | none => BlockAverages.cellCentre (F := TorusLumps.stepBlockFrame R.params.side n) 0 e)
      rcases hso : G.state.markAt (SpinFamilies.cellBlock R.params.side n e) with _ | s
      · have hnZ : SpinFamilies.cellBlock R.params.side n e ∉ Z := fun h => by
          have := (hZ.recorded_iff _).mpr h; rw [hso] at this; simp at this
        suffices hno : LumpContours.nearbyLumps
            (StepCosts.stepHotLumps R.params (G.state.fieldWithStoredLinks W)) e = ∅ from (hb e).1 (Or.inl hno)
        · have hempty := no_nearbyLumps_outside (Γ := Γ) hZ hfit hfar (G.state.fieldWithStoredLinks W)
            (fun x hx => by
              have hY := ht.1.1 ((TorusFields.mem_thickening _ _ _).mpr
                ⟨x, hx, by rw [TorusFields.supDist_self]; omega⟩)
              rcases Finset.mem_union.mp hY with a | a
              · exact Or.inl a
              obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp a
              exact Or.inr ⟨⟨i, hi⟩, hzi⟩) hnZ (fun i hi => hc ⟨i, hi⟩)
          rwa [hte] at hempty
      · have h1 := hstore (SpinFamilies.cellBlock R.params.side n e)
        have hin : SpinFamilies.cellBlock R.params.side n e ∈ Z := (hZ.recorded_iff _).mp (by rw [hso]; rfl)
        rw [hso, storedBlocks_family, if_pos hin] at h1; have := Option.some.inj h1
        subst this; exact hsite
  · exact absurd rfl hne
section Weights
open BlockAverages Holes HoleSavings LumpContours FamilyRestrictions TorusLumps TorusFields StepGas
  StepSettings RenormalizationStepParameters StepCosts StepMarks BlockZones BlockTrees BlockPlaces TopLevelSites
open InBoxTransfer (field_zero_eq_frameField occupies_single_iff exists_site_near_of_mem_core)
namespace WeightAdmissible
variable {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n} {γ : GasFamily R n}
theorem not_mem_free_and_bad_of_coreBond (hB : IsReadable G γ) {θ : GasSupport R n} (h : γ.Occupies θ)
    {b : TorusBond (n * R.params.side)} (hst : b ∈ θ.coreBonds) (hm : b ∈ markedBonds R G.cut) (hb : b ∉ θ.1) :
    b ∉ (G.settingOf γ).free ∧ b ∉ (G.settingOf γ).bad := by
  have hfar := hB.far
  obtain ⟨a, ha, had⟩ := exists_site_near_of_mem_core (Finset.mem_filter.mp hst).2.1
  refine ⟨fun hf => ?_, fun hbad => ?_⟩
  · exact BoxAgreement.fieldAt_eq_inl_iff.mp (mem_free_settingOf hf).2.2 ⟨θ, h, hst⟩
  · rw [_root_.YangMills.Construction.TorusFields.supDist_comm] at had
    rcases mem_bad_settingOf.mp hbad with (h3 | ⟨θ', h', hb'⟩) | h2
    · have hat : b.1 ∈ G.anchorSites :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h3))
      have := (hB.isFamily.1 θ h).far_from_anchor a ha _ hat; omega
    · by_cases e : θ' = θ
      · exact hb (e ▸ hb')
      · have := hB.isFamily.2 θ θ' h h' (Ne.symm e) a ha b.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb'))
        omega
    · exact (Finset.mem_filter.mp hm).2 h2.2
end WeightAdmissible
open WeightAdmissible in
theorem allowed_of_admissible_family {R : StepSetup} {n : ℕ} [NeZero n]
    {G : GasGround R n} {γ : GasFamily R n} (hB : IsReadable G γ)
    (hs : (G.settingOf γ).IsAdmissible) (θ : GasSupport R n) (h : γ.Occupies θ) : G.IsAllowed θ (γ.state h) := by
  have hfit := hB.admissible; have hn2 := hB.two_le
  have hin0 := (G.settingOf γ).inBalls_zero (R.ballRadius_pos_of_threshold hfit.σ_pos).le
  have hz := field_zero_eq_frameField (G := G) (γ := γ) hfit.L_odd hn2
  refine ⟨?_, fun X hX => ?_, fun b hb hnb => ?_, fun c₀ hy => ?_⟩
  · refine GasSettings.isHullState_of_sources (isReadable_single hB h (γ.state h)) fun θ' h' => ?_
    obtain rfl := (occupies_single_iff _).mp h'
    refine ⟨γ, hB, h, (InBoxTransfer.state_single _ h').symm, ?_⟩
    rw [← hz]; exact hs.isHull 0 hin0
  · rw [← clusterFactor_eq_single hB h (subset_of_mem_chainComponents hX), ← hz]
    exact hs.factor_ne_zero 0 hin0 X ((InBoxTransfer.family_component_iff hB.isFamily).mpr (Or.inr ⟨_, h, hX⟩))
  · obtain ⟨hst, hm⟩ := Finset.mem_inter.mp hb
    obtain ⟨f1, f2⟩ := not_mem_free_and_bad_of_coreBond hB h hst hm hnb
    have hc : b ∈ chartBonds R.params.side n := (Finset.mem_filter.mp hm).1
    have hmark := hs.cutoff_ne_zero b hc f1 f2; rwa [← bondMark_eq_single hB h hst]
  · have hb₁ := InBoxTransfer.isBaseChoice_iff.mp hs.isBaseChoice
      (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c₀)
    change (G.settingOf γ).bases _ ∈ baseSitesAt R.params.baseDepth (stepHotLumps R.params (G.frameField γ)) _ at hb₁
    rw [bases_eq_single hB h hy, InBoxTransfer.baseSitesAt_congr (nearbyLumps_eq_single hB h hy)] at hb₁
    simp only [baseUniformWeight, blockBaseWeight, if_pos hb₁]
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hb₁))
end Weights
section Inner
set_option linter.unusedVariables false
open BlockAverages LumpContours HoleSavings ColdStepAtMirrorFrames BlockZones SpinFamilies FamilyZones BlockTrees
  FamilyRestrictions TorusLumps TorusFields StepSettings StepGas StepCosts RenormalizationStepParameters TopLevelSites BlockPlaces
open InBoxTransfer (field_zero_eq_frameField
  mem_sites_iff parentBlock_mem_core mem_sites_of_mem_snd)
namespace FamilyInner
variable {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n} {Γ : Finset G.GasSpin}
theorem familyBadBonds_subset_bad (c : FamilyState G Γ) : G.familyBadBonds Γ ⊆ (G.familySetting c).bad := by
  intro b hb; apply (mem_bad_settingOf (γ := G.familyData c) (G := G)).mpr
  rcases Finset.mem_union.mp hb with h | h
  · exact Or.inl (Or.inl h)
  · obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp h
    exact Or.inl (Or.inr ⟨i.1, (occupies_familyData_iff c).mpr ⟨⟨i, hi⟩, rfl⟩, hbi⟩)
end FamilyInner
namespace FamilyFactors
section Bases
variable {n : ℕ} [NeZero n] {R : StepSetup}
theorem prod_cells_eq_prod_sites (f : (stepBlockFrame R.params.side n).Cell → ℝ) :
    ∏ c, f c = ∏ y : TorusSite n, f (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) := by
  have hp (k) : (stepBlockFrame R.params.side n).period 1 k = n := stepBlockFrame_period_one k
  exact (Equiv.prod_comp (TopLevelSites.torusSiteEquiv hp) f).symm
end Bases
section Family
variable {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n} {Γ : Finset G.GasSpin} {Z : Finset (TorusSite n)}
  (c : FamilyState G Γ)
theorem occupies_familyData (i : Γ) : (G.familyData c).Occupies i.1.1 := (occupies_familyData_iff c).mpr ⟨i, rfl⟩
variable (hB : IsReadable G (G.familyData c))
include hB
theorem chainComponents_support_eq : chainComponents R.range (G.settingOf (G.familyData c)).support =
      chainComponents R.range G.recordedSites ∪
        (Finset.univ : Finset Γ).biUnion fun i => chainComponents R.range i.1.1.2 := by
  ext X
  simp only [InBoxTransfer.family_component_iff hB.isFamily, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, exists_occupied_familyData c (fun θ => X ∈ chainComponents R.range θ.2)]
omit hB in
theorem markedBonds_sdiff_free_eq (hZ : IsRetainedZone G Z) : markedBonds R G.cut \ (G.familySetting c).free =
      (markedBonds R G.cut ∩ bondsOverBlocks R.params.side Z) ∪
        (Finset.univ : Finset Γ).biUnion fun i => i.1.1.coreBonds ∩ markedBonds R G.cut := by
  ext β
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
    bondsOverBlocks, Finset.mem_filter, Finset.mem_univ, true_and, ← hZ.bond_iff, mem_free_familySetting_iff]
  by_cases hm : β ∈ markedBonds R G.cut <;> simp [hm] <;> tauto
theorem mem_familyBadBonds_iff (i : Γ) {β : TorusBond (n * R.params.side)}
    (hst : β ∈ i.1.1.coreBonds) (hm : β ∈ markedBonds R G.cut) : β ∈ G.familyBadBonds Γ ↔ β ∈ i.1.1.1 := by
  refine ⟨fun hb => ?_, fun h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, i.2, h⟩)⟩
  by_contra hn
  exact (WeightAdmissible.not_mem_free_and_bad_of_coreBond hB (occupies_familyData c i) hst hm hn).2
    (FamilyInner.familyBadBonds_subset_bad c hb)
theorem nearbyLumps_eq_empty (hZ : IsRetainedZone G Z) (hull0 : IsHullState R.params R.range
    (G.frameField (G.familyData c)) (G.settingOf (G.familyData c)).support) {y : TorusSite n} (h1 : y ∉ Z)
    (h2 : ∀ i : Γ, y ∉ i.1.1.core) : nearbyLumps (stepHotLumps R.params (G.frameField (G.familyData c)))
    (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) = ∅ := by
  refine FamilyBases.no_nearbyLumps_outside hZ hB.admissible hB.far _ (@fun x hx => ?_) h1 h2
  have hmem := hull0.1 ((mem_thickening _ _ _).mpr ⟨x, hx, by rw [supDist_self]; omega⟩)
  exact (Finset.mem_union.mp hmem).imp_right fun h =>
    (exists_occupied_familyData c (fun θ => x ∈ θ.2)).mp (mem_sites_iff.mp h)
end Family
-- Reduce
variable {R : StepSetup} {n : ℕ} [NeZero n]
private theorem prod_on_family {ι α : Type} [Fintype ι] [DecidableEq α]
    {T : Finset α} {A : ι → Finset α} {f : α → ℝ} (g : ι → α → ℝ) (heq : ∀ i, ∀ x ∈ A i, f x = g i x)
    (hdis : ∀ i j, i ≠ j → ∀ x ∈ A i, x ∈ A j → False) (haway : ∀ i, ∀ x ∈ A i, x ∉ T) :
    (∏ x ∈ T ∪ Finset.univ.biUnion A, f x) = (∏ x ∈ T, f x) * ∏ i, ∏ x ∈ A i, g i x := by
  rw [Finset.prod_union, Finset.prod_biUnion]
  · exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl (heq i))
  · exact fun i _ j _ e => Finset.disjoint_left.mpr (hdis i j e)
  · refine Finset.disjoint_left.mpr fun x hx h => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h; exact haway i x hi hx
end FamilyFactors
open FamilyFactors in
theorem familyFactorization_of_readable (hFc : CaseFactorProductStatement)
    {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n} (hRC : R.ReadsCaseTests) (hG : G.IsCanonicalGround)
    {Γ : Finset G.GasSpin} (hΓ : G.IsPairwiseFarApart Γ) (c : FamilyState G Γ)
    (hB : IsReadable G (G.familyData c)) (hset : (G.familySetting c).IsAdmissible)
    (hst : coarseStateOf R G.cut (G.frameField (G.familyData c)) (G.familySetting c).support
      (G.familySetting c).labelling (G.familyBadBonds Γ) (G.familySetting c).bases = G.state)
    (η : FreeCoords (G.familySetting c).free) (hin : (G.familySetting c).InBalls η) :
      (∏ X ∈ chainComponents R.range (G.familySetting c).support,
          R.clusterFactor (n * R.params.side) ((G.familySetting c).field η) (G.familySetting c).support
            (G.familySetting c).labelling X) *
        baseLaw (R := R) ((G.familySetting c).field η) (G.familySetting c).bases *
        G.remainingMarks (G.familySetting c).free (G.familyBadBonds Γ) ((G.familySetting c).field η) =
      (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) *
        ∏ i : Γ, G.activity i.1.1 (c i) := by
  have hfit := hB.admissible
  have hfar := hB.far; have hn2 := hB.two_le
  obtain ⟨Z, hZ⟩ := hB.exists_zone
  have hsep := coresDisjoint_familyData hΓ (by omega) c
  have hin0 := (G.familySetting c).inBalls_zero (R.ballRadius_pos_of_threshold hfit.σ_pos).le
  have hz := field_zero_eq_frameField (G := G) (γ := G.familyData c) hfit.L_odd hn2
  have hull0 : IsHullState R.params R.range (G.frameField (G.familyData c)) (G.settingOf (G.familyData c)).support := by
    rw [← hz]; exact hset.isHull 0 hin0
  have hb := hset.isBaseChoice
  have hPhi : (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) =
      (∏ X ∈ chainComponents R.range G.recordedSites, R.clusterFactor (n * R.params.side)
        (G.frameField (G.familyData c))
        (G.settingOf (G.familyData c)).support (G.settingOf (G.familyData c)).labelling X) *
      (∏ β ∈ markedBonds R G.cut ∩ bondsOverBlocks R.params.side Z,
        if β ∈ G.familyBadBonds Γ then 1 - bondMark R G.coarse (G.frameField (G.familyData c)) β
        else bondMark R G.coarse (G.frameField (G.familyData c)) β) *
      ∏ y ∈ Z, blockBaseWeight R.params (stepHotLumps R.params (G.frameField (G.familyData c)))
        (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y)
        ((G.settingOf (G.familyData c)).bases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y)) := by
    rcases hG with hc | hh
    · have hstore (y) : G.state.markAt y = none := by rw [CoarseState.markAt, dif_neg]; simp [hc.state_empty]
      have hZe : Z = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by
        have := (hZ.recorded_iff y).mpr hy; simp [hstore] at this
      simp [hc.state_empty, GasGround.recordedSites, CoarseState.labelAt, hstore, hZe, bondsOverBlocks, chainComponents]
    · obtain ⟨-, -, hm, -⟩ := hh.realized
      have hbm : G.familyBadBonds Γ ⊆ markedBonds R G.cut := Finset.union_subset hm
        (Finset.biUnion_subset.mpr fun i _ _ hci => (Finset.mem_filter.mp (i.2.bad_subset_free hci)).1)
      have hcase := hFc R hRC n hh.isBlockSide G.coarse G.state (G.frameField (G.familyData c))
        (G.settingOf (G.familyData c)).support (G.settingOf (G.familyData c)).labelling (G.familyBadBonds Γ)
        (G.settingOf (G.familyData c)).bases hh.isHull (hh.cut_eq ▸ hbm) hull0 hb (hh.cut_eq ▸ hst)
      rwa [labelSet_state_eq, markedZone_state_eq hZ, ← hh.cut_eq] at hcase
  have e1 : (∏ X ∈ chainComponents R.range (G.familySetting c).support, R.clusterFactor (n * R.params.side)
    ((G.familySetting c).field η) (G.familySetting c).support (G.familySetting c).labelling X) = ∏ X ∈
    chainComponents R.range (G.settingOf (G.familyData c)).support, R.clusterFactor (n * R.params.side) (G.frameField
    (G.familyData c)) (G.settingOf (G.familyData c)).support (G.settingOf (G.familyData c)).labelling X := by
    exact Finset.prod_congr rfl fun X hX =>
      hset.clusterFactor_eq_of_agree hB.hasExpansions hB.blockSide (by have := hB.big; omega)
        ((G.familySetting c).field_apply_of_not_mem η) hX
  have e2 : baseLaw (R := R) ((G.familySetting c).field η) (G.familySetting c).bases =
      baseLaw (R := R) (G.frameField (G.familyData c)) (G.settingOf (G.familyData c)).bases :=
    by
      rw [baseLawIsProduct_holds R n _ _, baseLawIsProduct_holds R n _ _,
        CoarseFactors.stepHotLumps_congr R.params (hset.hotLumps_eq η hin)]
      rfl
  have e3 : G.remainingMarks (G.familySetting c).free (G.familyBadBonds Γ) ((G.familySetting c).field η) =
      G.remainingMarks (G.familySetting c).free (G.familyBadBonds Γ) (G.frameField (G.familyData c)) := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    have hnb := (Finset.mem_sdiff.mp hβ).2
    suffices key : bondMark R G.coarse ((G.familySetting c).field η) β =
        bondMark R G.coarse (G.frameField (G.familyData c)) β by rw [key]
    · unfold bondMark
      have := chartCoord_field_of_not_mem_free (s := G.familySetting c) hset.subset_chart hfit.L_odd hn2 η hnb
      exact congrArg (fun w => cutoffFactor R.ballRadius R.barrierFn ‖((w : imaginaryQuaternions) : ℍ[ℝ]) -
        ((frameCoord R.params R.anchorRadius R.depth R.frameReach G.coarse β : imaginaryQuaternions) : ℍ[ℝ])‖) this
  rw [e1, e2, e3, hPhi]; have hbig := hB.big
  have hcore : ∀ i : Γ, ∀ y ∈ i.1.1.core, y ∉ Z := fun i y hy => not_mem_zone_of_mem_core hZ hfar i.1 hy
  have hdisj (i j : Γ) (e : i ≠ j) (y) (h1 : y ∈ i.1.1.core) (h2 : y ∈ j.1.1.core) : False :=
    e (Subtype.ext (Subtype.ext (hsep _ _ (occupies_familyData c i) (occupies_familyData c j) y h1 h2)))
  rw [chainComponents_support_eq c hB, prod_on_family (fun i : Γ =>
    R.clusterFactor (n * R.params.side) (G.frameField (GasFamily.single i.1.1 (c i)))
      (G.settingOf (GasFamily.single i.1.1 (c i))).support (G.settingOf (GasFamily.single i.1.1 (c i))).labelling)]
  case heq =>
    intro i X hX; have h := occupies_familyData c i
    rw [← state_familyData c i h]; exact clusterFactor_eq_single hB h (subset_of_mem_chainComponents hX)
  case hdis =>
    intro i j e X h1 h2; obtain ⟨z, hz⟩ := nonempty_of_mem_chainComponents h1
    have hc (k : Γ) (hk : X ∈ chainComponents R.range k.1.1.2) : parentBlock R.params.side z ∈ k.1.1.core :=
      parentBlock_mem_core _ (mem_sites_of_mem_snd _ (subset_of_mem_chainComponents hk hz)) (by rw [supDist_self]; omega)
    exact hdisj i j e _ (hc i h1) (hc j h2)
  case haway =>
    intro i X h1 h2; obtain ⟨z, hz⟩ := nonempty_of_mem_chainComponents h1
    exact not_mem_recordedSites_of_mem_sites i.1 (subset_of_mem_chainComponents h1 hz)
      (subset_of_mem_chainComponents h2 hz)
  unfold GasGround.remainingMarks
  rw [markedBonds_sdiff_free_eq c hZ, prod_on_family (fun (i : Γ) β =>
    let m := bondMark R G.coarse (G.frameField (GasFamily.single i.1.1 (c i))) β
    if β ∈ i.1.1.1 then 1 - m else m)]
  case heq =>
    intro i β hβ; obtain ⟨hst, hm⟩ := Finset.mem_inter.mp hβ
    simp only [bondMark_eq_single hB (occupies_familyData c i) hst, state_familyData,
      mem_familyBadBonds_iff c hB i hst hm]
  case hdis =>
    exact fun i j e β h1 h2 => hdisj i j e _ (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2.1
      (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2.1
  case haway =>
    exact fun i β h1 h2 => hcore i _ (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2.1
      (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1
  rw [baseLawIsProduct_holds R n _ _, prod_cells_eq_prod_sites, ← Finset.prod_subset
    (Finset.subset_univ (Z ∪ (Finset.univ : Finset Γ).biUnion (fun i => i.1.1.core)))]
  swap
  · intro y _ hy; have h1 : y ∉ Z := fun h => hy (Finset.mem_union_left _ h)
    have h2 : ∀ i : Γ, y ∉ i.1.1.core := fun i h =>
      hy (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))
    have hno := nearbyLumps_eq_empty c hB hZ hull0 h1 h2
    simp only [blockBaseWeight]; erw [if_pos (InBoxTransfer.isBaseChoice_iff.mp hb _), baseSitesAt, if_pos (Or.inl hno),
      Finset.card_singleton, Nat.cast_one, div_one]
  rw [prod_on_family (fun i : Γ => baseUniformWeight (G.frameField (GasFamily.single i.1.1 (c i)))
    (G.settingOf (GasFamily.single i.1.1 (c i))).bases) (hdis := hdisj) (haway := hcore)]
  swap
  · intro i y hy; have h := occupies_familyData c i
    simp only [baseUniformWeight, blockBaseWeight]
    rw [← state_familyData c i h, bases_eq_single hB h hy,
      InBoxTransfer.baseSitesAt_congr (nearbyLumps_eq_single hB h hy)]
  unfold GasGround.activity GasGround.supportMarks
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
end Inner
open TorusFields StepSettings TorusLumps in
theorem familyRecoversState_holds : FamilyRecoversState := by
  intro R hfar n _ G hG Γ hΓ c η ν; have hdisj := SpinFamilies.coresDisjoint_familyData hΓ (by omega) c
  have hq := (BlockZones.canonical_ground_data hG).1
  have hZ := BlockZones.canonical_ground_zone hG
  refine Eq.trans ?_ hq; have hstored := storedBlocks_family G Γ
  refine FamilyZones.coarseStateOf_congr (R := R) (C := G.cut) (W := (G.familySetting c).field η)
    (W' := G.groundSetting.fine) (Y := G.familySites Γ) (Y' := G.groundSetting.support)
    (ω := G.state.fillLabels _ ν) (ω' := G.groundSetting.labelling) (b := (G.familySetting c).bases)
    (b' := G.groundSetting.bases) (bad := G.familyBadBonds Γ) (bad' := G.recordedBad) hstored fun y hy => ?_
  rw [hstored] at hy ⊢
  have hnc (i : Γ) : y ∉ i.1.1.core := fun h => FamilyZones.not_mem_zone_of_mem_core hZ hfar i.1 h hy
  have hclear (o : TorusLumps.BlockOffset R.params.side) (i : G.GasSpin) (hi : i ∈ Γ)
      (h : StepSettings.blockSite y o ∈ i.1.sites) : False := by
    have hb := StepGas.GasSupport.parentBlock_mem_core h
    rw [BlockPlaces.parentBlock_blockSite] at hb; exact hnc ⟨i, hi⟩ hb
  apply ClusterExpansionOfAStep.blockConfig_ext
  · simp only [StepSettings.blockConfigAt]
  · funext q
    show decide ((StepSettings.blockSite y q.1, q.2) ∈ G.familyBadBonds Γ) =
      decide ((StepSettings.blockSite y q.1, q.2) ∈ G.recordedBad)
    refine decide_eq_decide.mpr ⟨fun h => (Finset.mem_union.mp h).resolve_right ?_, fun h => Finset.mem_union_left _ h⟩
    intro hb; obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp hb
    exact hclear q.1 i hi (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hbi))
  · funext o
    have hiff : StepSettings.blockSite y o ∈ G.familySites Γ ↔ StepSettings.blockSite y o ∈ G.groundSetting.support := by
      rw [StepGas.groundSetting_support, StepGas.GasGround.familySites, Finset.mem_union]
      refine or_iff_left (fun hb => ?_)
      obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hb; exact hclear o i hi (Finset.mem_union_right _ hzi)
    simp only [StepSettings.blockConfigAt]
    by_cases hz : StepSettings.blockSite y o ∈ G.groundSetting.support
    · rw [dif_pos (hiff.mpr hz), dif_pos hz]
      exact congrArg Sum.inr (fillLabels_of_labelled ν _ (StepGas.labelAt_of_mem_groundSetting_support G _ hz))
    · rw [dif_neg (fun h => hz (hiff.mp h)), dif_neg hz]
  · have hon : TorusLumps.toTorusSite (F := TorusLumps.stepBlockFrame R.params.side n) (j := 1) n
        (StepCosts.torusSiteInFrame (TorusLumps.stepBlockFrame R.params.side n) 1 y) = y :=
      TopLevelSites.toTorusSite_torusSiteInFrame BlockTrees.stepBlockFrame_period_one y
    change StepSettings.baseOffset R (G.familySetting c).bases y = StepSettings.baseOffset R G.groundSetting.bases y
    rw [SpinFamilies.bases_familySetting hdisj, BlockActivityMeasurability.groundSetting_bases]
    unfold StepSettings.baseOffset StepGas.GasGround.basesOfOffsets; rw [dif_neg]
    exact fun ⟨i, hi⟩ => hnc i (hon ▸ hi)
  · refine FamilyZones.linkValue_eq_of_agree hy fun x i hx hi => ?_
    have hst : G.IsRecorded (x, i) := (hZ.bond_iff _).mpr ⟨hx, hi⟩
    have hnf : (x, i) ∉ (G.familySetting c).free := fun h => ((FamilyZones.mem_free_familySetting_iff c).mp h).2.1 hst
    have hj : ∀ j : Γ, (x, i) ∉ j.1.1.coreBonds := fun j h => FamilyZones.not_isRecorded_of_mem_coreBonds hZ hfar h hst
    rw [BlockZones.field_of_not_mem_free hnf, FamilyZones.fine_familySetting_eq_ground c hnf hj, ← hq]
    exact fieldWithStoredLinks_coarseStateOf G.cut G.groundSetting.fine G.groundSetting.support G.groundSetting.labelling G.recordedBad G.groundSetting.bases _ (x, i)
      ((mem_storedFieldBonds_coarseStateOf G.cut G.groundSetting.fine G.groundSetting.support G.groundSetting.labelling G.recordedBad G.groundSetting.bases).mpr ⟨hx, hi⟩)
end YangMills.Construction.ClusterExpansionOfAStep
