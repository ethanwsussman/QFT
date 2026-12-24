import YangMills.Polymers.Defects.SitesOfBlocksAndCells
import YangMills.Polymers.Contours.AllowedStatesReadTheirBoxProof
import YangMills.Polymers.Contours.AdmissionAtAStepProof
open scoped Classical
namespace YangMills.Construction
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory BlockAverages TorusFields TorusLumps StepSettings
namespace ClusterExpansionOfAStep.InnerSupports
open Dobrushin StepGas RenormalizationStepParameters StepFloors LumpContours ColdStepAtMirrorFrames
  CongruentBoxes CongruentAdmission CongruentStates BoxAgreement BlockOffsets
open InBoxTransfer (InnerBoxPair ballsInBox_of_inner fineSite_eq_blockCentre_add offsetInBox_mono)
section Translation
variable {p p' : ℕ} [NeZero p] [NeZero p'] {y : TorusSite p} {y' : TorusSite p'} {M : ℕ}
theorem congruentInBoxes_image_boxTranslate (hp : 2 * M + 2 < p) (hp' : 2 * M + 2 < p') {X : Finset (TorusSite p)}
    (hX : ∀ z ∈ X, ∃ a, OffsetInBox M a ∧ z = y + siteOfInt a) :
    CongruentInBoxes X (X.image (boxTranslate y y' M)) y y' M := by
  refine congruentInBoxes_of_lifts hp hp' (@fun x hx => ?_) (@fun z hz => ?_)
  · obtain ⟨a, ha, rfl⟩ := hX x hx; exact ⟨a, ha, rfl, Finset.mem_image.mpr ⟨_, hx, boxTranslate_apply hp ha⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, rfl⟩ := hX x hx; exact ⟨a, ha, boxTranslate_apply hp ha, hx⟩
theorem mem_image_bond_boxTranslate_iff (hp : 2 * M + 2 < p) (hp' : 2 * M + 2 < p') {B : Finset (TorusSite p × Fin 4)}
    (hB : ∀ b ∈ B, ∃ a, OffsetInBox M a ∧ b.1 = y + siteOfInt a) {a : Fin 4 → ℤ} (ha : OffsetInBox M a) (i : Fin 4) :
    (y + siteOfInt a, i) ∈ B ↔ (y' + siteOfInt a, i) ∈ B.image fun b => (boxTranslate y y' M b.1, b.2) := by
  constructor <;> intro h
  · exact Finset.mem_image.2 ⟨_, h, by simp only [boxTranslate_apply hp ha]⟩
  · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h; obtain ⟨c, hc, e1⟩ := hB b hb
    have e2 : boxTranslate y y' M b.1 = y' + siteOfInt a := congrArg Prod.fst e
    have e3 : b.2 = i := congrArg Prod.snd e
    rw [e1, boxTranslate_apply hp hc] at e2
    have : b = (y + siteOfInt a, i) := Prod.ext (by rw [e1, (eq_of_add_siteOfInt_eq hp' hc ha e2)]) e3
    rwa [this] at hb
theorem card_eq_of_congruentInBoxes (hp : 2 * M + 2 < p) (hp' : 2 * M + 2 < p') {A : Finset (TorusSite p)}
    {A' : Finset (TorusSite p')} (h : CongruentInBoxes A A' y y' M) : A.card = A'.card := by
  have h' := congruentInBoxes_symm h; apply Nat.le_antisymm
  · rw [eq_of_congruentInBoxes_of_congruentInBoxes h' (congruentInBoxes_image_boxTranslate hp' hp h'.1)]
    exact Finset.card_image_le
  · rw [eq_of_congruentInBoxes_of_congruentInBoxes h (congruentInBoxes_image_boxTranslate hp hp' h.1)]
    exact Finset.card_image_le
theorem ballCoverNumber_le_of_congruent (hp : 2 * M + 2 < p) {X : Finset (TorusSite p)}
    {X' : Finset (TorusSite p')} {ρ : ℕ} (hS : CongruentInBoxes X X' y y' M) (hd : BallsInBox y M X ρ) :
    ballCoverNumber ρ X' ≤ ballCoverNumber ρ X := by
  have hne : {k | ∃ C : Finset (TorusSite p), C.card = k ∧ X ⊆ thickening ρ C}.Nonempty :=
    ⟨X.card, X, rfl, subset_thickening_self _ _⟩
  obtain ⟨C, hC, hcov⟩ := Nat.sInf_mem hne
  have hcard : (C.image (boxTranslate y y' M)).card ≤ C.card := Finset.card_image_le
  refine le_trans ?_ (hcard.trans_eq hC)
  refine Nat.sInf_le ⟨C.image (boxTranslate y y' M), rfl, fun z' hz' => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hS.2.1 z' hz'; have hz := (hS.2.2 a ha).2 hz'
  obtain ⟨c, hc, hd'⟩ := (mem_thickening _ _ _).1 (hcov hz)
  obtain ⟨e, hb, he⟩ := exists_offset_of_supDist_le c (y + siteOfInt a) ρ (by rw [TorusFields.supDist_comm]; exact hd')
  have hbox := hd a ha hz e hb; rw [he, ← add_siteOfInt_add] at hc hd'
  exact (mem_thickening _ _ _).2 ⟨_, Finset.mem_image.2 ⟨_, hc, boxTranslate_apply hp hbox⟩,
    supDist_le_transfer hp (hd a ha hz) hbox hd'⟩
end Translation
section Grounds
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n'] {G : GasGround R n} {G' : GasGround R n'}
  {Y : TorusSite n} {Y' : TorusSite n'} {N m : ℕ} {A : Finset (TorusSite n)} {A' : Finset (TorusSite n')}
theorem mem_gasSupport_sites {θ : GasSupport R n} {z : TorusSite (n * R.params.side)} :
    z ∈ θ.sites ↔ (∃ b ∈ θ.1, b.1 = z) ∨ z ∈ θ.2 := by simp [GasSupport.sites, clusterSupportSites]
theorem siteOffset_fineSite_eq (Y : TorusSite n) (Y' : TorusSite n') (h o : Fin 4 → ℤ) :
    siteOffset (fineSite R.params.side Y h o : TorusSite (n * R.params.side)) =
      siteOffset (fineSite R.params.side Y' h o : TorusSite (n' * R.params.side)) := by
  rw [siteOffset_fineSite, siteOffset_fineSite]
theorem mem_freeBonds_iff (B : InnerBoxPair G G' Y Y' N m) {a : Fin 4 → ℤ}
    (ha : OffsetInBox (refinedRadius R.params.side N) a) (i : Fin 4) :
    ((blockCentre R.params.side Y + siteOfInt a, i) : TorusBond (n * R.params.side)) ∈ G.freeBonds ↔
      ((blockCentre R.params.side Y' + siteOfInt a, i) : TorusBond (n' * R.params.side)) ∈ G'.freeBonds := by
  obtain ⟨h, o, hh, ho, rfl, -⟩ := InBoxTransfer.exists_split_of_offsetInBox B.side_odd ha
  rw [← fineSite_eq_blockCentre_add, ← fineSite_eq_blockCentre_add]
  exact freeBonds_iff_near (q := (h, o, i)) B.side_odd B.two_le B.symm.two_le B.groundsAgree ⟨hh, ho⟩
theorem mem_anchorSites_iff (B : InnerBoxPair G G' Y Y' N m) {a : Fin 4 → ℤ}
    (ha : OffsetInBox (refinedRadius R.params.side N) a) :
    (blockCentre R.params.side Y + siteOfInt a : TorusSite (n * R.params.side)) ∈ G.anchorSites ↔
      (blockCentre R.params.side Y' + siteOfInt a : TorusSite (n' * R.params.side)) ∈ G'.anchorSites := by
  obtain ⟨h, o, hh, ho, rfl, -⟩ := InBoxTransfer.exists_split_of_offsetInBox B.side_odd ha
  rw [← fineSite_eq_blockCentre_add, ← fineSite_eq_blockCentre_add]
  have hag := B.groundsAgree; have hblock := parentBlock_fineSite B.side_odd Y h o ho
  have hblock' := parentBlock_fineSite B.side_odd Y' h o ho
  have hst := hag.marking_eq h hh; have hp := siteOffset_fineSite_eq (R := R) Y Y' h o
  have h1 : fineSite R.params.side Y h o ∈ sitesInBlocks R.params.side G.cut ↔
      fineSite R.params.side Y' h o ∈ sitesInBlocks R.params.side G'.cut := by
    rw [mem_sitesInBlocks, mem_sitesInBlocks, hblock, hblock']; exact hag.cut_iff h hh
  have h2 : fineSite R.params.side Y h o ∈ G.recordedBad.image Prod.fst ↔
      fineSite R.params.side Y' h o ∈ G'.recordedBad.image Prod.fst := by
    rw [mem_bondStarts_iff, mem_bondStarts_iff]
    simp only [GasGround.recordedBad, Finset.mem_filter, Finset.mem_univ, true_and, hblock, hblock', hst, hp]
  have h3 := B.recorded_iff (offsetInBox_refinedRadius_of_block B.side_odd hh ho)
  rw [← fineSite_eq_blockCentre_add, ← fineSite_eq_blockCentre_add] at h3
  simp only [GasGround.anchorSites, Finset.mem_union]; rw [h1, h2, h3]
/-- Keep the fine support matching obtained in the construction. It determines the spin
and transports separation and cover numbers without rebuilding fine coordinates. -/
structure SupportsCorrespond (θ : GasSupport R n) (θ' : GasSupport R n') (Y : TorusSite n) (Y' : TorusSite n')
    (N : ℕ) : Prop where
  same : SameSupportNear θ θ' Y Y' N
  core : ∀ h, OffsetInBox N h → (Y + siteOfInt h ∈ θ.core ↔ Y' + siteOfInt h ∈ θ'.core)
  sites : CongruentInBoxes θ.sites θ'.sites (blockCentre R.params.side Y) (blockCentre R.params.side Y')
    (refinedRadius R.params.side N)
  extra : CongruentInBoxes θ.2 θ'.2 (blockCentre R.params.side Y) (blockCentre R.params.side Y')
    (refinedRadius R.params.side N)
  bad : ∀ a, OffsetInBox (refinedRadius R.params.side N) a → ∀ i,
    ((blockCentre R.params.side Y + siteOfInt a, i) ∈ θ.1 ↔ (blockCentre R.params.side Y' + siteOfInt a, i) ∈ θ'.1)
  deep : BallsInBox (blockCentre R.params.side Y) (refinedRadius R.params.side N) θ.sites (16 * R.range)
theorem SupportsCorrespond.symm {θ : GasSupport R n} {θ' : GasSupport R n'} (h : SupportsCorrespond θ θ' Y Y' N) :
    SupportsCorrespond θ' θ Y' Y N := ⟨⟨h.same.core_mem', h.same.core_mem, fun q hq => (h.same.bad_iff q hq).symm,
    fun a o ha ho => (h.same.sites_iff a o ha ho).symm⟩, fun a ha => (h.core a ha).symm,
    congruentInBoxes_symm h.sites, congruentInBoxes_symm h.extra, fun a ha i =>
    (h.bad a ha i).symm, h.deep.of_congruent h.sites⟩
theorem exists_corresponding_spin (B : InnerBoxPair G G' Y Y' N m) (hA : BlockSetsAgreeNear A A' Y Y' N)
    (i : G.GasSpin) (hi : G.IsInnerSpin Y m A i) :
    ∃ i' : G'.GasSpin, G'.IsInnerSpin Y' m A' i' ∧ SupportsCorrespond i.1 i'.1 Y Y' N := by
  set θ : GasSupport R n := i.1 with hθ
  set y := blockCentre R.params.side Y with hy
  set y' := blockCentre R.params.side Y' with hy'
  set M := refinedRadius R.params.side N with hM
  have hp := B.refinedRadius_lt
  have hp' := B.symm.refinedRadius_lt
  have hin (z) (hz : z ∈ θ.sites) := exists_refinedOffset_of_parentBlock B.side_odd (x := z)
    (hi.core_near _ (GasSupport.parentBlock_mem_core hz))
  have hinM : ∀ z ∈ θ.sites, ∃ a, OffsetInBox M a ∧ z = y + siteOfInt a := fun z hz => by
    obtain ⟨a, ha, e⟩ := hin z hz; exact ⟨a, offsetInBox_mono B.refinedRadius_mono ha, e⟩
  have h2M : ∀ z ∈ θ.2, ∃ a, OffsetInBox M a ∧ z = y + siteOfInt a := fun z hz =>
    hinM z (mem_gasSupport_sites.2 (Or.inr hz))
  have h1M : ∀ b ∈ θ.1, ∃ a, OffsetInBox M a ∧ b.1 = y + siteOfInt a := fun b hb =>
    hinM b.1 (mem_gasSupport_sites.2 (Or.inl ⟨b, hb, rfl⟩))
  obtain ⟨θ', hθ'⟩ := @_root_.exists_eq (GasSupport R n')
    (θ.1.image fun b => (boxTranslate y y' M b.1, b.2), θ.2.image (boxTranslate y y' M))
  have hsame2 : CongruentInBoxes θ.2 θ'.2 y y' M := hθ'.symm ▸ congruentInBoxes_image_boxTranslate hp hp' h2M
  have hsame1 (a) (ha : OffsetInBox M a) (i₁) : ((y + siteOfInt a, i₁) ∈ θ.1 ↔ (y' + siteOfInt a, i₁) ∈ θ'.1) :=
    hθ'.symm ▸ mem_image_bond_boxTranslate_iff hp hp' h1M ha i₁
  have h1M' (b) (hb : b ∈ θ'.1) : ∃ a, OffsetInBox M a ∧ b.1 = y' + siteOfInt a ∧ (y + siteOfInt a, b.2) ∈ θ.1 := by
    rw [hθ'] at hb; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨a, ha, e⟩ := h1M c hc; refine ⟨a, ha, ?_, ?_⟩
    · simp only [e]; exact boxTranslate_apply hp ha
    · simpa using (Prod.ext e rfl : c = (y + siteOfInt a, c.2)) ▸ hc
  have hsites : CongruentInBoxes θ.sites θ'.sites y y' M := by
    have he : θ'.sites = θ.sites.image (boxTranslate y y' M) := by
      rw [hθ']
      simp only [GasSupport.sites, clusterSupportSites, Finset.image_union, Finset.image_image, Function.comp_def]
    exact he.symm ▸ congruentInBoxes_image_boxTranslate hp hp' hinM
  have hdeep : ∀ ρ, ρ ≤ 16 * R.range → BallsInBox y M θ.sites ρ := fun ρ hρ => ballsInBox_of_inner B hρ hin
  have hcore : CongruentInBoxes θ.core θ'.core Y Y' N :=
    coreBlocks_congruent B.side_odd B.groundsAgree.lt_extent B.groundsAgree.lt_extent'
      (congruentInBoxes_thickening hp hp' hsites (hdeep (4 * R.range) (by omega)))
  have hcore' (w) (hw : w ∈ θ'.core) : ∃ h, OffsetInBox m h ∧ w = Y' + siteOfInt h := by
    obtain ⟨a, ha, rfl⟩ := hcore.2.1 w hw; obtain ⟨h₀, h0, e⟩ := hi.core_near _ ((hcore.2.2 a ha).2 hw)
    have e2 := eq_of_add_siteOfInt_eq B.groundsAgree.lt_extent ha
      (offsetInBox_mono (by have := B.gap_le; omega) h0) e
    exact ⟨h₀, h0, by rw [e2]⟩
  have hsup := i.2
  have hcl : IsClusterSupport R.params.side R.range θ' := by
    refine ⟨?_, fun u hu v hv => ?_⟩
    · obtain ⟨z, hz⟩ := hsup.isCluster.1
      obtain ⟨a, ha, rfl⟩ := hinM z hz; exact ⟨_, (hsites.2.2 a ha).1 hz⟩
    · obtain ⟨a, ha, rfl⟩ := hsites.2.1 u hu; obtain ⟨b, hb, rfl⟩ := hsites.2.1 v hv
      have hu' := (hsites.2.2 a ha).2 hu; have hv' := (hsites.2.2 b hb).2 hv
      exact chainConnected_transfer hp hsites (hdeep _ (by omega)) ha hb (hsup.isCluster.2 _ hu' _ hv')
  have hfree : θ'.1 ⊆ G'.freeBonds := fun {b} hb => by
    obtain ⟨a, ha, e, hb'⟩ := h1M' b hb; have h1 := (mem_freeBonds_iff B ha b.2).1 (hsup.bad_subset_free hb')
    rwa [(Prod.ext e rfl : b = (y' + siteOfInt a, b.2))]
  have happ (z) (hz : z ∈ θ'.sites) (z') (hz' : z' ∈ G'.anchorSites) : 10 * R.range < supDist z z' := by
    by_contra hc; have hle : supDist z z' ≤ 10 * R.range := by omega
    obtain ⟨a, ha, rfl⟩ := hsites.2.1 z hz; have hzs := (hsites.2.2 a ha).2 hz
    obtain ⟨e, habs, he⟩ := exists_offset_of_supDist_le z' (y' + siteOfInt a) (10 * R.range)
      (by rwa [TorusFields.supDist_comm])
    have hae : OffsetInBox M (a + e) := hdeep (10 * R.range) (by omega) a ha hzs e habs
    have e1 : z' = y' + siteOfInt (a + e) := by rw [he, add_siteOfInt_add]
    have h1 := hsup.far_from_anchor _ hzs _ ((mem_anchorSites_iff B hae).2 (e1 ▸ hz'))
    suffices h2 : TorusFields.supDist (y + siteOfInt a) (y + siteOfInt (a + e)) ≤ 10 * R.range from (not_le.2 h1) h2
    · exact supDist_le_of_abs_sub_le fun l => by simpa using habs l
  refine ⟨⟨θ', ⟨hcl, hfree, happ⟩⟩, ⟨?_, hcore'⟩,
    ⟨⟨hcore.1, hcore.2.1, ?_, ?_⟩, hcore.2.2, hsites, hsame2, hsame1, hdeep _ le_rfl⟩⟩
  · rintro (⟨b, hb, e⟩ | ⟨z, hz, e⟩)
    · obtain ⟨a, ha, e1, hb'⟩ := h1M' b hb; refine hi.not_touches (Or.inl ⟨_, hb', ?_⟩)
      have bs : OffsetInBox N (coarseOffset R.params.side a) := (offsetInBox_refinedRadius_iff B.side_odd).mp ha
      rw [e1, parentBlock_blockCentre_add] at e; show parentBlock R.params.side (y + siteOfInt a) ∈ A
      rw [parentBlock_blockCentre_add]; exact (hA _ bs).2 e
    · obtain ⟨a, ha, rfl⟩ := hsame2.2.1 z hz; refine hi.not_touches (Or.inr ⟨_, (hsame2.2.2 a ha).2 hz, ?_⟩)
      have bs : OffsetInBox N (coarseOffset R.params.side a) := (offsetInBox_refinedRadius_iff B.side_odd).mp ha
      rw [parentBlock_blockCentre_add] at e ⊢; exact (hA _ bs).2 e
  · rintro ⟨h, o, i₁⟩ ⟨hh, ho⟩; have e2 := fineSite_eq_blockCentre_add (L := R.params.side) Y' h o
    simp only [nearBond]; rw [fineSite_eq_blockCentre_add (L := R.params.side) Y h o, e2]
    exact hsame1 _ (offsetInBox_refinedRadius_of_block B.side_odd hh ho) i₁
  · intro h o hh ho; rw [fineSite_eq_blockCentre_add, fineSite_eq_blockCentre_add]
    exact hsame2.2.2 _ (offsetInBox_refinedRadius_of_block B.side_odd hh ho)
section Pairs
variable {θ : GasSupport R n} {θ' : GasSupport R n'}
section
variable (B : InnerBoxPair G G' Y Y' N m) (h : SupportsCorrespond θ θ' Y Y' N)
include B h
private theorem bad_parent {a : Fin 4 → ℤ} (ha : OffsetInBox N a) (hx : ∃ b ∈ θ.1, parentBlock R.params.side b.1 =
    Y + siteOfInt a) : ∃ b ∈ θ'.1, parentBlock R.params.side b.1 = Y' + siteOfInt a := by
  obtain ⟨⟨z,i⟩, hb, e⟩ := hx
  obtain ⟨o, ho, he⟩ := exists_fineSite_of_parentBlock B.side_odd _ z e
  rw [SettingShifts.fineSite_add_siteOfInt, add_zero] at he; subst z
  exact ⟨_, (h.same.bad_iff (a,o,i) ⟨ha, ho⟩).mp hb, parentBlock_fineSite B.side_odd Y' a o ho⟩
theorem SupportsCorrespond.meets (hm : θ.Meets Y) : θ'.Meets Y' := by
  have h0 : OffsetInBox N 0 := fun i => by simp
  rcases hm with hb | ⟨z, hz, e⟩
  · left
    simpa only [siteOfInt_zero_offset, add_zero] using
      bad_parent B h h0 (by simpa only [siteOfInt_zero_offset, add_zero] using hb)
  obtain ⟨o, ho, rfl⟩ := exists_fineSite_of_parentBlock B.side_odd Y z e
  refine Or.inr ⟨_, (h.same.sites_iff _ _ h0 ho).mp hz, ?_⟩
  rw [parentBlock_fineSite B.side_odd _ _ _ ho, siteOfInt_zero_offset, add_zero]
theorem congruent_badBlocks : CongruentInBoxes (open Classical in θ.1.image fun b => parentBlock R.params.side b.1)
      (open Classical in θ'.1.image fun b => parentBlock R.params.side b.1) Y Y' N := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact h.same.core_mem _ (GasSupport.parentBlock_mem_core (mem_gasSupport_sites.2 (Or.inl ⟨b, hb, rfl⟩)))
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact h.same.core_mem' _ (GasSupport.parentBlock_mem_core (mem_gasSupport_sites.2 (Or.inl ⟨b, hb, rfl⟩)))
  · rw [Finset.mem_image, Finset.mem_image]; exact ⟨bad_parent B h ha, bad_parent B.symm h.symm ha⟩
theorem supportUnitCount_eq : supportUnitCount R.params.side R.range θ = supportUnitCount R.params.side R.range θ' := by
  have h1 : badBlockCount R.params.side θ = badBlockCount R.params.side θ' :=
    card_eq_of_congruentInBoxes B.groundsAgree.lt_extent B.groundsAgree.lt_extent' (congruent_badBlocks B h)
  have hs := h.extra
  have d1 : BallsInBox (blockCentre R.params.side Y) (refinedRadius R.params.side N) θ.2 (4 * R.range) :=
    h.deep.mono (fun _ hz => Finset.mem_union_right _ hz) (by omega)
  have d2 := d1.of_congruent hs
  have h2 : ballCoverNumber (4 * R.range) θ.2 = ballCoverNumber (4 * R.range) θ'.2 :=
    le_antisymm (ballCoverNumber_le_of_congruent B.symm.refinedRadius_lt (congruentInBoxes_symm hs) d2)
      (ballCoverNumber_le_of_congruent B.refinedRadius_lt hs d1)
  unfold supportUnitCount; rw [h1, h2]
end
theorem GasSupport.FarApart.of_correspond (B : InnerBoxPair G G' Y Y' N m) {θ₂ : GasSupport R n}
    {θ₂' : GasSupport R n'} (h₁ : SupportsCorrespond θ θ' Y Y' N) (h₂ : SupportsCorrespond θ₂ θ₂' Y Y' N)
    (ha : θ.FarApart θ₂) : θ'.FarApart θ₂' := fun z hz w hw => by
  by_contra hc; have hle : supDist z w ≤ 10 * R.range := by omega
  have s₁ := h₁.sites; have s₂ := h₂.sites
  obtain ⟨a, haM, rfl⟩ := s₁.2.1 z hz; obtain ⟨b, hbM, rfl⟩ := s₂.2.1 w hw
  have d : BallsInBox (blockCentre R.params.side Y') (refinedRadius R.params.side N) θ'.sites (10 * R.range) :=
    h₁.symm.deep.mono (Finset.Subset.refl _) (by omega)
  have := supDist_le_transfer (y' := blockCentre R.params.side Y) B.symm.refinedRadius_lt (d a haM hz) hbM hle
  exact (not_le.2 (ha _ ((s₁.2.2 a haM).2 hz) _ ((s₂.2.2 b hbM).2 hw))) this
theorem SupportsCorrespond.unique {θ'' : GasSupport R n'}
    (h₁ : SupportsCorrespond θ θ' Y Y' N) (h₂ : SupportsCorrespond θ θ'' Y Y' N) : θ' = θ'' := by
  have sub {ϑ ϑ' : GasSupport R n'} (r : SupportsCorrespond θ ϑ Y Y' N)
      (r' : SupportsCorrespond θ ϑ' Y Y' N) : ϑ.1 ⊆ ϑ'.1 := fun {b} hb => by
    obtain ⟨a, ha, e⟩ := r.sites.2.1 b.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
    rw [(Prod.ext e rfl : b = (blockCentre R.params.side Y' + siteOfInt a, b.2))] at hb ⊢
    exact (r'.bad a ha b.2).1 ((r.bad a ha b.2).2 hb)
  exact Prod.ext (Finset.Subset.antisymm (sub h₁ h₂) (sub h₂ h₁))
    (eq_of_congruentInBoxes_of_congruentInBoxes h₁.extra h₂.extra)
end Pairs
end Grounds
theorem exists_equiv_of_bijective_relation {α β : Type} {P : α → Prop} {Q : β → Prop} (Rl : α → β → Prop)
    (h1 : ∀ a, P a → ∃ b, Q b ∧ Rl a b) (h2 : ∀ b, Q b → ∃ a, P a ∧ Rl a b)
    (u1 : ∀ a b b', P a → Q b → Q b' → Rl a b → Rl a b' → b = b') (u2 : ∀ a a' b,
    P a → P a' → Q b → Rl a b → Rl a' b → a = a') : ∃ e : {a // P a} ≃ {b // Q b}, ∀ a, Rl a.1 (e a).1 := by
  choose f hf using h1
  choose g hg using h2
  refine ⟨{ toFun := fun a => ⟨f a.1 a.2, (hf a.1 a.2).1⟩
            invFun := fun b => ⟨g b.1 b.2, (hg b.1 b.2).1⟩
            left_inv := fun a => ?_
            right_inv := fun b => ?_ }, fun a => (hf a.1 a.2).2⟩
  · exact Subtype.ext (u2 _ _ _ (hg _ _).1 a.2 (hf a.1 a.2).1 (hg _ _).2 (hf a.1 a.2).2)
  · exact Subtype.ext (u1 _ _ _ (hg b.1 b.2).1 (hf _ _).1 b.2 (hf _ _).2 (hg b.1 b.2).2)
end ClusterExpansionOfAStep.InnerSupports
namespace ClusterExpansionOfAStep
open StepGas BlockOffsets
namespace SharedCores
theorem measurePreserving_count_of_measurableEquiv {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (g : α ≃ᵐ β) : MeasurePreserving g Measure.count Measure.count := ⟨g.measurable, by
  ext t ht
  rw [Measure.map_apply g.measurable ht, Measure.count_apply ht, Measure.count_apply (g.measurable ht), ← g.image_symm,
    g.symm.injective.encard_image]⟩
/-- Corresponding finite sets are indexed by the same local coordinates. -/
theorem equivByCoordinates {α β ι : Type} (V : Type) [MeasurableSpace V] (S : Finset α) (T : Finset β)
    (p : ι → Prop) (f : ι → α) (g : ι → β) (hf : ∀ x ∈ S, ∃ i, p i ∧ x = f i) (hg : ∀ y ∈ T, ∃ i, p i ∧ y = g i)
    (hmem : ∀ i, p i → (f i ∈ S ↔ g i ∈ T)) (h₁ : ∀ {i j}, p i → p j → f i = f j → i = j)
    (h₂ : ∀ {i j}, p i → p j → g i = g j → i = j) : ∃ F : (S → V) ≃ᵐ (T → V),
      (∀ (μ : Measure V) [SigmaFinite μ],
        MeasurePreserving F (Measure.pi fun _ : S => μ) (Measure.pi fun _ : T => μ)) ∧
      ∀ (s : S → V) i, p i → ∀ hx : f i ∈ S, ∀ hy : g i ∈ T, s ⟨_, hx⟩ = F s ⟨_, hy⟩ := by
  obtain ⟨e, he⟩ := InnerSupports.exists_equiv_of_bijective_relation (P := fun x => x ∈ S) (Q := fun y => y ∈ T)
    (fun x y => ∃ i, p i ∧ x = f i ∧ y = g i)
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := hf x hx
      exact ⟨_, (hmem i hi).mp hx, i, hi, rfl, rfl⟩)
    (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := hg y hy
      exact ⟨_, (hmem i hi).mpr hy, i, hi, rfl, rfl⟩)
    (by rintro _ _ _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, h, rfl⟩; exact congrArg g (h₁ hi hj h))
    (by rintro _ _ _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, rfl, h⟩; exact congrArg f (h₂ hi hj h))
  refine ⟨MeasurableEquiv.piCongrLeft (fun _ : T => V) e,
    fun μ _ => measurePreserving_piCongrLeft (fun _ : T => μ) e, fun s i hi hx hy => ?_⟩
  have hval : e ⟨_, hx⟩ = ⟨_, hy⟩ := by
    obtain ⟨j, hj, h, h'⟩ := he ⟨_, hx⟩; obtain rfl := h₁ hi hj h; exact Subtype.ext h'
  exact hval ▸ (Equiv.piCongrLeft_apply_apply (fun _ : T => V) e s _).symm
end SharedCores
open SharedCores InBoxTransfer CongruentBoxes in
private theorem sharedCoreStates {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
    {θ : GasSupport R n} {θ' : GasSupport R n'} {Y : TorusSite n} {Y' : TorusSite n'} {N m : ℕ}
    {G : GasGround R n} {G' : GasGround R n'} (B : InnerBoxPair G G' Y Y' N m)
    (h : InnerSupports.SupportsCorrespond θ θ' Y Y' N) : ∃ f : SupportState θ ≃ᵐ SupportState θ', MeasurePreserving f
    (supportStateMeasure θ) (supportStateMeasure θ') ∧ ∀ s, SameStateNear θ θ' s (f s) Y Y' N := by
  obtain ⟨hs, hc, -, -, -, -⟩ := h
  have hodd := B.side_odd; have hn := B.groundsAgree.lt_extent
  have hn' := B.groundsAgree.lt_extent'
  obtain ⟨f₃, -, h₃⟩ := equivByCoordinates (BlockOffset R.params.side) θ.core θ'.core (OffsetInBox N)
    (fun h => Y + siteOfInt h) (fun h => Y' + siteOfInt h) hs.core_mem hs.core_mem' hc (fun
    {_i _j} ha hb e => eq_of_add_siteOfInt_eq hn ha hb e) (fun {_i _j} ha hb e => eq_of_add_siteOfInt_eq hn' ha hb e)
  obtain ⟨f₂, hp₂, h₂⟩ := equivByCoordinates R.labels.Ω θ.2 θ'.2
    (fun q : (Fin 4 → ℤ) × (Fin 4 → ℤ) => OffsetInBox N q.1 ∧ q.2 ∈ centredCube R.params.side)
    (fun q => fineSite R.params.side Y q.1 q.2) (fun q => fineSite R.params.side Y' q.1 q.2)
    (fun z hz => by
      obtain ⟨h, o, hh, ho, e⟩ := fineSite_of_core hodd hs.core_mem (GasSupport.parentBlock_mem_core_of_mem_sites hz)
      exact ⟨(h, o), ⟨hh, ho⟩, e⟩)
    (fun z hz => by
      obtain ⟨h, o, hh, ho, e⟩ := fineSite_of_core hodd hs.core_mem' (GasSupport.parentBlock_mem_core_of_mem_sites hz)
      exact ⟨(h, o), ⟨hh, ho⟩, e⟩)
    (fun q h => hs.sites_iff q.1 q.2 h.1 h.2)
    (fun {_i _j} h k e => (SettingShifts.fineSite_unique hodd Y hn h.1 k.1 h.2 k.2 e).elim Prod.ext)
    (fun {_i _j} h k e => (SettingShifts.fineSite_unique hodd Y' hn' h.1 k.1 h.2 k.2 e).elim Prod.ext)
  obtain ⟨f₁, hp₁, h₁⟩ := equivByCoordinates UnitQuaternion θ.coreBonds θ'.coreBonds (IsNearIndex R.params.side N)
    (nearBond R.params.side Y) (nearBond R.params.side Y')
    (fun _ hb => exists_index_of_mem_coreBonds hodd hs.core_mem hb)
    (fun _ hb => exists_index_of_mem_coreBonds hodd hs.core_mem' hb)
    (nearBond_mem_iff_of_congruent_cores (N := N) (Y := Y) (Y' := Y') (θ := θ) (θ' := θ') hodd (by omega) (by omega)
      ⟨hs.core_mem, hs.core_mem', hc⟩)
    (fun {_i _j} h k e => SettingShifts.eq_of_nearBond_eq (R := R) hodd hn h k e)
    (fun {_i _j} h k e => SettingShifts.eq_of_nearBond_eq (R := R) hodd hn' h k e)
  refine ⟨f₁.prodCongr (f₂.prodCongr f₃),
    (hp₁ haarUnit).prod ((hp₂ R.labels.μ).prod (measurePreserving_count_of_measurableEquiv f₃)), fun s => ?_⟩
  exact ⟨fun q hb hb' hq => h₁ s.1 q hq hb hb', fun h o hz hz' hh ho => h₂ s.2.1 (h, o) ⟨hh, ho⟩ hz hz',
    fun h hy hy' hh => h₃ s.2.2 h hh hy hy'⟩
open InnerSupports InBoxTransfer StepFloors RenormalizationStepParameters
theorem groundsShareInnerGas_of_correspondences (hM : AllowedStatesMeasurable) (hGW : FamilyAdmissionAtParameters)
    (hFr : FrameLocality.FrameCoordLocal) (hK : BondKernelLocality) : GroundsShareInnerGas := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun T hT _ => ?_⟩
  obtain ⟨y₁, h₁⟩ := hGW T hT; obtain ⟨y₂, h₂⟩ := eventually_frame_bounds T hT
  refine ⟨max y₁ y₂, fun y hy R hR _ n n' _ _ G G' Y Y' N A A' hG hG' hN hag hbl => ?_⟩
  obtain ⟨a₁, a₂⟩ := max_le_iff.mp hy; obtain ⟨hfit, hr, hm2, hbig⟩ := h₂ y a₂ R hR
  have hmeas := hM R hfit hR.isStep.1 (hR.cutoff_at_ball hT)
  set m := N - 6 * R.frameReach with hm
  have B : InnerBoxPair G G' Y Y' N m := ⟨hfit.L_odd, hag, by omega, hbig⟩
  have hbl' : BlockSetsAgreeNear A' A Y' Y N := fun a ha => (hbl a ha).symm
  obtain ⟨e, he⟩ := exists_equiv_of_bijective_relation (P := G.IsInnerSpin Y m A) (Q := G'.IsInnerSpin Y' m A')
    (fun i i' => SupportsCorrespond i.1 i'.1 Y Y' N) (fun i hi => exists_corresponding_spin B hbl i hi)
    (fun i' hi => by
      obtain ⟨i, h1, h2⟩ := exists_corresponding_spin B.symm hbl' i' hi
      exact ⟨i, h1, h2.symm⟩)
    (fun _ _ _ _ _ _ r r' => Subtype.ext (SupportsCorrespond.unique r r'))
    (fun _ _ _ _ _ _ r r' => Subtype.ext (SupportsCorrespond.unique r.symm r'.symm))
  choose f hfm hfs using fun j => sharedCoreStates B (he j)
  have transfer {p q : ℕ} [NeZero p] [NeZero q] {H : GasGround R p} {H' : GasGround R q}
      {U : TorusSite p} {U' : TorusSite q} {D : Finset (TorusSite p)} {D' : Finset (TorusSite q)}
      (box : InnerBoxPair H H' U U' N m) (hh : H.IsCanonicalGround) (hh' : H'.IsCanonicalGround)
      (i : H.InnerSpin U m D) (i' : H'.InnerSpin U' m D') (hc : SupportsCorrespond i.1.1 i'.1.1 U U' N)
      {s : SupportState i.1.1} {s' : SupportState i'.1.1} (hst : SameStateNear i.1.1 i'.1.1 s s' U U' N) :
      TransferData H H' U U' N m i.1.1 i'.1.1 s s' :=
    { admissible := hfit
      hasExpansions := hR.isStep.1
      box := box
      deep := hN
      frameReach_pos := by omega
      side_le_range := by omega
      range_ge := by omega
      isBlockSide := IsBlockTorusSide.of_coarse_floor (GasGround.canonical_side_le hh)
      isBlockSide' := IsBlockTorusSide.of_coarse_floor (GasGround.canonical_side_le hh')
      isSupport := i.1.2
      isSupport' := i'.1.2
      core_mem_box := i.2.core_near
      core_mem_box' := i'.2.core_near
      sameSupport := hc.same
      congruent_snd := hc.extra
      ballsInBox_snd := hc.deep.mono (fun _ hz => Finset.mem_union_right _ hz) (by omega)
      core_iff := hc.core
      sameState := hst
      ground_weight' := (h₁ y a₁ R hR q H' hh').weight_empty
      frameLocal := hFr
      kernelLocal := hK }
  have front := fun (j : G.InnerSpin Y m A) (s : SupportState j.1.1) =>
    transfer (D := A) (D' := A') B hG hG' j (e j) (he j) (hfs j s)
  have back := fun (j : G.InnerSpin Y m A) (s : SupportState j.1.1) =>
    transfer (D := A') (D' := A) B.symm hG' hG (e j) j (he j).symm (s := f j s) (s' := s)
      ⟨fun q hb hb' hq => ((hfs j s).field_eq q hb' hb hq).symm,
        fun a o hz hz' ha ho => ((hfs j s).label_eq a o hz' hz ha ho).symm,
        fun a hy hy' ha => ((hfs j s).base_eq a hy' hy ha).symm⟩
  have hg := fun j : G.InnerSpin Y m A =>
    measurePreserving_subtype_of_equiv (P := G.IsAllowed j.1.1) (Q := G'.IsAllowed (e j).1.1) (f j) (hfm j)
      (hmeas n G j.1 hG) (hmeas n' G' (e j).1 hG') (fun s => ⟨(front j s).isAllowed, (back j s).isAllowed⟩)
  choose g hgv hgm using hg
  have hd (j : G.InnerSpin Y m A) : MeasurePreserving (g j) (G.spinStateMeasure j.1) (G'.spinStateMeasure (e j).1) := by
    refine measurePreserving_withDensity_of_equiv (g j) (hgm j) fun s => ?_
    show ENNReal.ofReal (G.activity j.1.1 s.1) = ENNReal.ofReal (G'.activity (e j).1.1 (g j s).1)
    rw [hgv j s, (front j s.1).activity_eq s.2]
  have hv := fun j : G.InnerSpin Y m A => measurePreserving_withNone_of_equiv (g j) (hd j)
  choose v hvl hvr hvm using hv
  exact ⟨{ spinEquiv := e
           valueEquiv := v
           sameSupport := fun j => (he j).same
           core_iff := fun j => (he j).core
           meets_iff := fun j => ⟨SupportsCorrespond.meets B (he j), SupportsCorrespond.meets B.symm (he j).symm⟩
           unitCount_eq := fun j => supportUnitCount_eq B (he j)
           map_vacant := hvl
           map_occupied := fun j s => ⟨g j s, hvr j s, by rw [hgv j s]; exact hfs j s.1⟩
           farApart_iff := fun j j' _ =>
             ⟨GasSupport.FarApart.of_correspond B (he j) (he j'),
               GasSupport.FarApart.of_correspond B.symm (he j).symm (he j').symm⟩
           measurePreserving := hvm }⟩
end ClusterExpansionOfAStep
open LumpContours GaugeFixing BlockSites TorusContours TopLevelSites TorusBlocks TorusBalls BlockPlaces StepCosts
namespace ClusterExpansionOfAStep
namespace CoarseFactors
variable {m : ℕ} [NeZero m]
theorem chainComponents_eq_biUnion {ι : Type} [DecidableEq (Finset (TorusSite m))] {r : ℕ} {S : Finset (TorusSite m)}
    (I : Finset ι) (P : ι → Finset (TorusSite m)) (hsub : ∀ i ∈ I, P i ⊆ S) (hcov : ∀ z ∈ S, ∃ i ∈ I, z ∈ P i)
    (hsep : ∀ i ∈ I, ∀ u ∈ P i, ∀ v ∈ S, _root_.YangMills.Construction.TorusFields.supDist u v ≤ r → v ∈ P i) :
    chainComponents r S = I.biUnion fun i => chainComponents r (P i) := by
  ext A; simp only [Finset.mem_biUnion]
  refine ⟨fun hA => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_chainComponents.mp hA; obtain ⟨i, hi, hyi⟩ := hcov y hy
    exact ⟨i, hi, mem_chainComponents.mpr ⟨y, hyi, filter_chainConnected_eq_of_closed (hsub i hi) (hsep i hi) hyi⟩⟩
  · exact fun ⟨i, hi, hA⟩ => mem_chainComponents_of_closed (hsub i hi) (hsep i hi) hA
theorem eq_of_mem_chainComponents_of_mem {r : ℕ} {Y X X' : Finset (TorusSite m)}
    (hX : X ∈ chainComponents r Y) (hX' : X' ∈ chainComponents r Y) {u : TorusSite m} (hu : u ∈ X)
    (hu' : u ∈ X') : X = X' := eq_of_chainConnected_of_mem_chainComponents hX hX' hu hu' Relation.ReflTransGen.refl
section Bases
theorem blockBaseWeight_congr {n : ℕ} (ℓ : StepParameters) {h h' : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0))}
    {y : (stepBlockFrame ℓ.side n).Cell} (z : (stepBlockFrame ℓ.side n).Site 0)
    (e : nearbyLumps (F := stepBlockFrame ℓ.side n) h y = nearbyLumps (F := stepBlockFrame ℓ.side n) h' y) :
    blockBaseWeight ℓ h y z = blockBaseWeight ℓ h' y z := by
  unfold blockBaseWeight
  rw [InBoxTransfer.baseSitesAt_congr (F := stepBlockFrame ℓ.side n) (J₀ := ℓ.baseDepth) e]
end Bases
variable {R : StepSetup} {n : ℕ} [NeZero n]
variable (hCase : R.ReadsCaseTests) (hodd : Odd R.params.side) (hR : R.IsWellPosed) (V : TorusField n) (W : TorusField (n * R.params.side))
  (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
  (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
variable {q : CoarseState R n} {X : Finset (TorusSite n)}
include hCase in
theorem nearbyLumps_frameHotLumps_restrict_of_readsCaseTests (hq : coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q)
    (hW : IsHullState R.params R.range W Yt)
    (hX : X ∈ chainComponents R.nextRange q.1) {y : TorusSite n} (hy : y ∈ (q.restrict X).markedZone) :
    nearbyLumps (F := stepBlockFrame R.params.side n)
        (frameHotLumps R.params (sitesInBlocks R.params.side (q.restrict X).markedZone) (q.restrict X).storedField)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) =
      nearbyLumps (F := stepBlockFrame R.params.side n) (stepHotLumps R.params W)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) := by
  have hfit := hCase.admissible
  have hLn' : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
  have hyz := mem_controlRegion_restrict.mp hy
  have hzone : q.markedZone = storedBlocks R.params.side R.range bad Yt (hotCoreSites R V) :=
    by rw [← hq, markedZone_coarseStateOf]
  rw [hzone] at hyz; obtain ⟨v, hv, t, ht, hvt⟩ := (mem_storedBlocks_iff R.range bad Yt _).mp hyz.1
  refine TorusLumps.nearbyLumps_eq_of_mem_iff fun l hU => ?_
  refine (image_toTorusSite_injective R.params (n := n)).mem_finset_image.symm.trans (Iff.trans ?_ (mem_stepHotLumps_iff R.params W l).symm)
  change l.image (toTorusSite (n * R.params.side)) ∈
    frameHotLumpSites R.params (sitesInBlocks R.params.side (q.restrict X).markedZone) (q.restrict X).storedField ↔ _
  rw [CongruentAdmission.frameHotLumpSites_eq_hotLumpsOn, hotLumpsOn_restrict V W Yt ωt bad b hfit hq X]
  refine ⟨?_, fun hl => ?_⟩
  · exact fun hl => hotLumpsOn_subset_torusHotLumps hfit hLn' _ W hl
  · obtain ⟨z, hzl, hd, x, μ, ν, h1, h2, hz, e⟩ := InBoxTransfer.exists_corner_of_hotLump_below hfit hl hU
    have hzhot : z ∈ torusHotSites R.params W := TorusLumps.mem_torusHotSites_iff.mpr ⟨_, hl, hzl⟩
    erw [TorusFields.supDist_comm, toTorusSite_torusSiteInFrame stepBlockFrame_period_one] at hd
    have hvz := TorusBlocks.supDist_le_mul_supDist_parentBlock_add_one hfit.L_odd v z; rw [hv] at hvz
    have hfar := hvz.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hd))
    have hblock := hCase.range_ge_side; have hLge := hfit.L_ge
    have hall (u) (hu : u ∈ plaquetteVertices x μ ν) : parentBlock R.params.side u ∈ (q.restrict X).markedZone := by
      have huz := TorusLumps.supDist_le_four_of_mem_plaquetteVertices (x, μ, ν) hu hz
      have hvu := TorusFields.supDist_triangle_right v z u
      have huY := hW.1 ((mem_thickening _ _ u).mpr ⟨z, hzhot, by omega⟩)
      have hm : parentBlock R.params.side u ∈ q.markedZone := by
        rw [hzone]
        refine parentBlock_mem_storedBlocks _ _ _ _ (mem_attachedSites_of_supDist_le _ _ _ _ ht
          (Finset.mem_union_left _ (Finset.mem_union_right _ huY)) ?_)
        exact (TorusFields.supDist_triangle_left t v u).trans (by omega)
      refine mem_controlRegion_restrict.mpr ⟨hm, mem_of_mem_chainComponents_of_supDist_le hX hyz.2
        (Finset.mem_filter.mp hm).1 ?_⟩
      simpa only [hv] using ComponentAdmission.supDist_parentBlock_le_nextRange hCase (u := v) (v := u) (by omega)
    refine (mem_hotLumpsOn_iff R.params hfit hLn' _ _ _).mpr
      ⟨x, μ, ν, h1, h2, fun u hu => mem_sitesInBlocks.mpr (hall u hu), _, hz, e⟩
-- Splitting a coarse state into components
theorem markedZone_subset (q : CoarseState R n) : q.markedZone ⊆ q.1 := Finset.filter_subset _ _
theorem markedZone_eq_biUnion (q : CoarseState R n) : q.markedZone = open Classical in
    (chainComponents R.nextRange q.1).biUnion fun X => (q.restrict X).markedZone := by
  ext y; simp only [Finset.mem_biUnion]
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨X, hX, hyX⟩ := exists_mem_chainComponents (r := R.nextRange) (markedZone_subset q hy)
    exact ⟨X, hX, mem_controlRegion_restrict.mpr ⟨hy, hyX⟩⟩
  · rintro ⟨X, -, hy⟩; exact (mem_controlRegion_restrict.mp hy).1
theorem mem_markedBonds_iff {C : Finset (TorusSite n)} {c : TorusBond (n * R.params.side)} :
    c ∈ markedBonds R C ↔ c ∈ chartBonds R.params.side n ∧ parentBlock R.params.side c.1 ∉ C := by
  simp only [markedBonds, Finset.mem_filter]
theorem mem_bondsOverBlocks_iff {L : ℕ} [NeZero L] {Z : Finset (TorusSite n)} {c : TorusBond (n * L)} :
    c ∈ bondsOverBlocks L Z ↔ parentBlock L c.1 ∈ Z ∧ parentBlock L (c.1 + TorusFields.unitStep (n * L) c.2) ∈ Z := by
  simp only [bondsOverBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
include hCase in
theorem labelComponents_eq_biUnion : chainComponents R.range q.labelSet = open Classical in
    (chainComponents R.nextRange q.1).biUnion fun X => chainComponents R.range (q.restrict X).labelSet := by
  refine chainComponents_eq_biUnion _ _ (fun X _ z hz => (mem_labelSet_restrict.mp hz).1) (fun z hz => ?_)
    (fun X hX u hu v hv hd => ?_)
  · obtain ⟨X, hX, hbX⟩ := exists_mem_chainComponents (r := R.nextRange) (markedZone_subset q (parentBlock_mem_markedZone_of_label hz))
    exact ⟨X, hX, mem_labelSet_restrict.mpr ⟨hz, hbX⟩⟩
  · obtain ⟨h1, h2⟩ := mem_labelSet_restrict.mp hu
    have hd' := ComponentAdmission.supDist_parentBlock_le_nextRange hCase (u := u) (v := v) (by omega)
    exact mem_labelSet_restrict.mpr
      ⟨hv, mem_of_mem_chainComponents_of_supDist_le hX h2 (markedZone_subset q (parentBlock_mem_markedZone_of_label hv)) hd'⟩
theorem prod_clusterFactorProduct_on (hrow : R.HasExpansions) (hside' : IsBlockTorusSide R.params (n * R.params.side))
    (hq : coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q) {P : Finset (Finset (TorusSite n))}
    (hP : P ⊆ chainComponents R.nextRange q.1) : ∏ X ∈ P, clusterFactorProduct q X =
    open Classical in ∏ Xc ∈ (P.biUnion fun X => chainComponents R.range (q.restrict X).labelSet),
    R.clusterFactor (n * R.params.side) W Yt ωt Xc := by
  have hdis : (↑P : Set (Finset (TorusSite n))).PairwiseDisjoint
      fun X => chainComponents R.range (q.restrict X).labelSet := by
    intro X hX X' hX' hne; rw [Function.onFun, Finset.disjoint_left]
    intro A hA hA'; obtain ⟨u, hu⟩ := nonempty_of_mem_chainComponents hA
    exact hne (eq_of_mem_chainComponents_of_mem (hP hX) (hP hX')
      (mem_labelSet_restrict.mp (subset_of_mem_chainComponents hA hu)).2
      (mem_labelSet_restrict.mp (subset_of_mem_chainComponents hA' hu)).2)
  rw [Finset.prod_biUnion hdis]; refine Finset.prod_congr rfl fun X hX => ?_
  refine Finset.prod_congr rfl fun Xc hXc => ?_
  have hsubX : Xc ⊆ (q.restrict X).labelSet := subset_of_mem_chainComponents hXc
  have hsubY : Xc ⊆ Yt := fun z hz => by
    have h := (mem_labelSet_restrict.mp (hsubX hz)).1
    rw [← hq, mem_labelSet_coarseStateOf] at h; exact h.1
  refine hrow.2.reads_class (n * R.params.side) hside' _ _ _ _ _ _ Xc hsubX hsubY
    (fun c h1 h2 => ?_) (fun z hz hz' _ => ?_)
  · exact storedField_restrict_eq_of_coarseStateOf V W Yt ωt bad b hq c.1 c.2
      (parentBlock_mem_markedZone_of_label (hsubX h1)) (parentBlock_mem_markedZone_of_label (hsubX h2))
  · have h := labelAt_eq_inr_labeling (q.restrict X) ⟨z, hz⟩
    obtain ⟨hu, hv⟩ := mem_labelSet_restrict.mp hz
    simp only at h; rw [labelAt_restrict, if_pos hv] at h
    refine (Sum.inr_injective (h.symm.trans (labelAt_eq_inr_labeling q ⟨z, hu⟩))).trans ?_
    subst hq; exact labeling_coarseStateOf _ _ _ _ _ _ z hz' hu
include hCase in
theorem prod_clusterFactorProduct_of_readsCaseTests (hside : IsBlockTorusSide R.params n) (hq : coarseStateOf R
    (hotCoreSites R V) W Yt ωt bad b = q) : ∏ X ∈ chainComponents R.nextRange q.1, clusterFactorProduct q X =
    ∏ Xc ∈ chainComponents R.range q.labelSet, R.clusterFactor (n * R.params.side) W Yt ωt Xc := by
  rw [labelComponents_eq_biUnion hCase]
  exact prod_clusterFactorProduct_on V W Yt ωt bad b hCase.hasExpansions (IsBlockTorusSide.mul_side hside) hq
    (Finset.Subset.refl _)
include hCase in
theorem prod_markFactorProduct_of_readsCaseTests (hLn : R.params.side ∣ n)
    (hq : coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q) (hv : IsHullState R.params R.nextRange V q.1) :
    open Classical in ∏ X ∈ chainComponents R.nextRange q.1, markFactorProduct V q X =
      ∏ c ∈ markedBonds R (hotCoreSites R V) ∩ bondsOverBlocks R.params.side q.markedZone,
        if c ∈ bad then 1 - bondMark R V W c else bondMark R V W c := by
  have hfit := hCase.admissible; have hr' := hCase.nextRange_ge
  have hL2 : 2 ≤ R.params.side := by have := hfit.L_ge; omega
  have hCX : ∀ {X y}, X ∈ chainComponents R.nextRange q.1 → y ∈ X → (y ∈ hotNeighbourhoodOn R X V ↔
    y ∈ hotCoreSites R V) := fun hX hy => mem_hotNeighbourhoodOn_iff R hfit hLn hr' hv.1 hX hy
  -- Group each bond by the component of its initial block. Its other end,
  -- if stored, belongs to this same component by the one-step bound.
  let part (c : TorusBond (n * R.params.side)) :=
    q.1.filter (ChainConnected R.nextRange q.1 (parentBlock R.params.side c.1))
  rw [← Finset.prod_fiberwise_of_maps_to (g := part) (t := chainComponents R.nextRange q.1)
    (s := markedBonds R (hotCoreSites R V) ∩ bondsOverBlocks R.params.side q.markedZone)
    (fun c hc => mem_chainComponents.mpr ⟨_, markedZone_subset q
      (mem_bondsOverBlocks_iff.mp (Finset.mem_inter.mp hc).2).1, rfl⟩)]
  refine Finset.prod_congr rfl fun X hX => ?_; refine (Finset.prod_congr ?_ fun c hc => ?_).symm
  · symm; ext c
    simp only [Finset.mem_filter, Finset.mem_inter, mem_bondsOverBlocks_iff, mem_markedBonds_iff,
      mem_controlRegion_restrict]
    refine ⟨?_, fun ⟨⟨⟨h1, h2⟩, h3, h4⟩, he⟩ => ?_⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, hx⟩, h4, -⟩
      exact ⟨⟨⟨h1, fun h => h2 ((hCX hX hx).mpr h)⟩, h3, h4⟩, (eq_filter_of_mem_chainComponents hX hx).symm⟩
    · have hx : parentBlock R.params.side c.1 ∈ X := he ▸ (show parentBlock R.params.side c.1 ∈ part c from
          Finset.mem_filter.mpr ⟨markedZone_subset q h3, Relation.ReflTransGen.refl⟩)
      have hnear := BlockPlaces.supDist_parentBlock_le_one hL2 c.1 _ (TorusFields.supDist_add_unitStep_le _ c.2)
      exact ⟨⟨h1, fun h => h2 ((hCX hX hx).mp h)⟩, ⟨h3, hx⟩, h4,
        mem_of_mem_chainComponents_of_supDist_le hX hx (markedZone_subset q h4) (hnear.trans (by omega))⟩
  obtain ⟨h3, h4⟩ := mem_bondsOverBlocks_iff.mp (Finset.mem_inter.mp hc).2
  have h3' := mem_controlRegion_restrict.mp h3
  have hbad : c ∈ (q.restrict X).storedBadBonds ↔ c ∈ bad := by
    have hb := h3'.1; rw [← hq, markedZone_coarseStateOf] at hb
    rw [mem_storedBadBonds_restrict, ← hq, mem_storedBadBonds_coarseStateOf]
    exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hb⟩, h3'.2⟩⟩
  suffices hm : bondMark R V (q.restrict X).storedField c = bondMark R V W c by simp only [hbad, hm]
  · unfold bondMark
    rw [BlockTrees.chartCoord_eq_on_blocks R.params hfit.L_odd (fun y => y ∈ (q.restrict X).markedZone) V
      (fun x i h1 h2 => storedField_restrict_eq_of_coarseStateOf V W Yt ωt bad b hq x i h1 h2) c h3 h4]
theorem exists_supportAt_of_eq (hq : coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q)
    {y : TorusSite n} (hy : y ∈ q.markedZone) : ∃ s, q.markAt y = some s ∧ s.basePoint = baseOffset R b y := by
  subst hq; rw [markedZone_coarseStateOf] at hy
  exact ⟨blockConfigAt R (hotCoreSites R V) (storedBlocks R.params.side R.range bad Yt (hotCoreSites R V))
      W Yt ωt bad b y,
    by rw [markAt_coarseStateOf, if_pos hy], rfl⟩
theorem torusSiteInFrame_blockSite_baseOffset (hodd : Odd R.params.side) (hB : IsBaseChoice R.params.baseDepth
    (stepHotLumps R.params W) b) (y : TorusSite n) : torusSiteInFrame (stepBlockFrame R.params.side n) 0
    (blockSite y (baseOffset R b y)) = b (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) := by
  have hp0 (i) : (stepBlockFrame R.params.side n).period 0 i = n * R.params.side := stepBlockFrame_period_zero i
  have hp1 (i) : (stepBlockFrame R.params.side n).period 1 i = n := stepBlockFrame_period_one i
  set y' : (stepBlockFrame R.params.side n).Cell := torusSiteInFrame (stepBlockFrame R.params.side n) 1 y
    with hy'
  have hcell : (enclosingCell (b y') : (stepBlockFrame R.params.side n).Cell) = y' := by
    exact (LumpContours.mem_sitesBelow_iff (F := stepBlockFrame R.params.side n) hodd (b y') y').mp
      (TorusContours.mem_sitesBelow_of_isBaseChoice hodd.pos hB y')
  have hblock : parentBlock R.params.side (toTorusSite (n * R.params.side) (b y')) = y :=
    (TopLevelSites.parentBlock_at_fineSite (F := stepBlockFrame R.params.side n) (n := n) (fun _ => rfl) (b y')).trans
    ((congrArg (toTorusSite n) hcell).trans (toTorusSite_torusSiteInFrame hp1 y))
  have e := blockSite_parentBlock_siteOffset (n := n) (L := R.params.side) (toTorusSite (n * R.params.side) (b y'))
  rw [hblock] at e; unfold baseOffset
  rw [e]; exact torusSiteInFrame_toTorusSite hp0 _
include hCase in
theorem prod_baseFactorProduct_of_readsCaseTests (hq : coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q)
    (hW : IsHullState R.params R.range W Yt) (hB : IsBaseChoice R.params.baseDepth (stepHotLumps R.params W) b) :
    ∏ X ∈ chainComponents R.nextRange q.1, baseFactorProduct q X = ∏ y ∈ q.markedZone,
    blockBaseWeight R.params (stepHotLumps R.params W) (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y)
    (b (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y)) := by
  have hdis : (↑(chainComponents R.nextRange q.1) : Set (Finset (TorusSite n))).PairwiseDisjoint
      fun X => (q.restrict X).markedZone := by
    intro X hX X' hX' hne; rw [Function.onFun, Finset.disjoint_left]
    exact fun y hy hy' => hne (eq_of_mem_chainComponents_of_mem hX hX'
      (mem_controlRegion_restrict.mp hy).2 (mem_controlRegion_restrict.mp hy').2)
  conv_rhs => rw [markedZone_eq_biUnion q]
  rw [Finset.prod_biUnion hdis]; refine Finset.prod_congr rfl fun X hX => ?_
  refine Finset.prod_congr rfl fun y hy => ?_
  have hyz := mem_controlRegion_restrict.mp hy
  obtain ⟨s, hs, hbase⟩ := exists_supportAt_of_eq V W Yt ωt bad b hq hyz.1
  rw [show (q.restrict X).markAt y = some s by rw [markAt_restrict, if_pos hyz.2, hs]]
  show blockBaseWeight R.params _ _ (torusSiteInFrame (stepBlockFrame R.params.side n) 0 (blockSite y s.basePoint)) = _
  rw [hbase, torusSiteInFrame_blockSite_baseOffset W b hCase.admissible.L_odd hB y]
  exact blockBaseWeight_congr R.params _
    (nearbyLumps_frameHotLumps_restrict_of_readsCaseTests hCase V W Yt ωt bad b hq hW hX hy)
end CoarseFactors
open CoarseFactors in
theorem caseFactorProduct (hA : AdmissionIffComponentTests) : CaseFactorProductStatement := by
  intro R hR n _ hside V q W Yt ωt bad b hq hbad hW hB hstate
  have hadm := ((hA R hR n hside V q hq W Yt ωt bad b hbad hW).mp hstate).1
  have h1 (X) (hX : X ∈ chainComponents R.nextRange q.1) :
      coarseFactor V q X = clusterFactorProduct q X * markFactorProduct V q X * baseFactorProduct q X := by
    unfold coarseFactor admissibilityIndicator; rw [if_pos (hadm X hX), one_mul]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_clusterFactorProduct_of_readsCaseTests hR V W Yt ωt bad b hside hstate,
    prod_markFactorProduct_of_readsCaseTests hR V W Yt ωt bad b hside.1 hstate hq,
    prod_baseFactorProduct_of_readsCaseTests hR V W Yt ωt bad b hstate hW hB]
end ClusterExpansionOfAStep
end YangMills.Construction
