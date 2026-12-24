import YangMills.Lattice.Coordinates.LayerBondsCoarseSpacesAndAverages
import YangMills.Polymers.Contours.AdmissionReadsVOnItsHullProof
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory
namespace YangMills.Construction
open BlockAverages LumpContours BlockTrees BlockZones CongruentBoxes CongruentAdmission BoxAgreement TorusFields
  TorusLumps StepGas StepSettings StepCosts BlockOffsets BlockPlaces
namespace InBoxTransfer
variable {R : StepSetup} {n : ℕ} [sizeNonzero : NeZero n]
section Places
variable {L : ℕ} [sideNonzero : NeZero L]
theorem torusSiteInFrame_one_add_siteOfInt (x : TorusSite n) (h : Fin 4 → ℤ) : torusSiteInFrame
    (stepBlockFrame L n) 1 x + siteOfCoords 1 h = torusSiteInFrame (stepBlockFrame L n) 1 (x + siteOfInt h) := by
  rw [TopLevelSites.torusSiteInFrame_add stepBlockFrame_period_one,
    TopLevelSites.torusSiteInFrame_siteOfInt stepBlockFrame_period_one]
theorem supDist_le_parentBlock (x z : TorusSite (n * L)) :
    _root_.YangMills.Construction.TorusFields.supDist x z ≤ L * (_root_.YangMills.Construction.TorusFields.supDist (parentBlock L x) (parentBlock L z) + 2) := by
  have h := CongruentBoxes.supDist_le_mul_parentBlock_add x z
  rw [Nat.mul_add]; exact h.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)) _)
end Places
section Data
variable {γ γ' : GasFamily R n} {θ θ' : GasSupport R n}
theorem single_apply_self (s : SupportState θ) : GasFamily.single θ s θ = Sum.inr s := by
  rw [GasFamily.single, Function.update_self]
theorem single_apply_of_ne (s : SupportState θ) (h : θ' ≠ θ) : GasFamily.single θ s θ' = Sum.inl () := by
  rw [GasFamily.single, Function.update_of_ne h]; rfl
theorem occupies_single_iff (s : SupportState θ) : (GasFamily.single θ s).Occupies θ' ↔ θ' = θ := by
  change (GasFamily.empty.insertClass θ s).Occupies θ' ↔ _
  rw [GasFamily.occupies_insertClass, or_iff_left not_occupies_empty]
theorem mem_sites_iff {z : TorusSite (n * R.params.side)} : z ∈ γ.sites ↔ ∃ θ, γ.Occupies θ ∧ z ∈ θ.2 := by
  simp only [GasFamily.sites, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
theorem mem_sites_single (s : SupportState θ) {z : TorusSite (n * R.params.side)} :
    z ∈ (GasFamily.single θ s).sites ↔ z ∈ θ.2 := by simp [mem_sites_iff, occupies_single_iff]
theorem not_mem_sites_empty {z : TorusSite (n * R.params.side)} : z ∉ (GasFamily.empty : GasFamily R n).sites := by
  simp [mem_sites_iff, not_occupies_empty]
end Data
section EvaluationMaps
variable {G : GasGround R n} {γ γ₁ : GasFamily R n}
theorem free_subset_chartBonds : (G.settingOf γ).free ⊆ chartBonds R.params.side n :=
  fun {b} hb => (Finset.mem_filter.mp (mem_free_settingOf hb).1).1
theorem fine_eq_field_zero (hL : Odd R.params.side) (hn : 2 ≤ n) : (G.settingOf γ).fine = (G.settingOf γ).field 0 :=
  (ColdCaseGround.field_fine_field_zero (G.settingWithFamily γ) hL hn (free_subset_chartBonds (G := G) (γ := γ)) 0).symm
theorem field_zero_eq_frameField (hL : Odd R.params.side) (hn : 2 ≤ n) :
    (G.settingOf γ).field 0 = G.frameField γ := (fine_eq_field_zero hL hn).symm
def AgreeNear (γ γ₁ : GasFamily R n) (x : TorusSite (n * R.params.side)) (d : ℕ) : Prop :=
  ∀ θ : GasSupport R n, ∀ u, _root_.YangMills.Construction.TorusFields.supDist x u ≤ d → parentBlock R.params.side u ∈ θ.core → γ θ = γ₁ θ
theorem settingWithFamily_fine_congr (x : TorusSite (n * R.params.side)) (i : Fin 4) (h : ∀ θ : GasSupport R n,
    (x, i) ∈ θ.coreBonds → γ θ = γ₁ θ) : (G.settingWithFamily γ).fine x i = (G.settingWithFamily γ₁).fine x i := by
  simp only [GasGround.settingWithFamily]; rw [fieldAt_congr h]
theorem blockGauge_settingWithFamily_congr (hL : Odd R.params.side) (hn : 2 ≤ n) {x : TorusSite (n * R.params.side)}
    (h : ∀ θ : GasSupport R n, parentBlock R.params.side x ∈ θ.core → γ θ = γ₁ θ) :
    gaugeAt (R := R) (G.settingWithFamily γ).fine x = gaugeAt (R := R) (G.settingWithFamily γ₁).fine x := by
  apply blockGauge_congr hL hn; intro z i hz _
  apply settingWithFamily_fine_congr; intro θ hst; apply h
  rw [← hz]; exact (Finset.mem_filter.mp hst).2.1
theorem frameField_congr (hL : Odd R.params.side) (hn : 2 ≤ n) {x : TorusSite (n * R.params.side)} {i : Fin 4}
    (h : ∀ θ : GasSupport R n, parentBlock R.params.side x ∈ θ.core ∨
      parentBlock R.params.side (x + TorusFields.unitStep (n * R.params.side) i) ∈ θ.core → γ θ = γ₁ θ) :
    G.frameField γ x i = G.frameField γ₁ x i := by
  have hst : ∀ θ : GasSupport R n, (x, i) ∈ θ.coreBonds → γ θ = γ₁ θ := fun θ hs =>
    h θ (Or.inl (Finset.mem_filter.mp hs).2.1)
  have hf : γ.fieldAt (x, i) = γ₁.fieldAt (x, i) := fieldAt_congr hst
  have t1 := blockGauge_settingWithFamily_congr (G := G) hL hn (x := x) fun θ hθ => h θ (Or.inl hθ)
  have t2 := blockGauge_settingWithFamily_congr (G := G) hL hn (x := x + TorusFields.unitStep (n * R.params.side) i)
    fun θ hθ => h θ (Or.inr hθ)
  have hiff : (x, i) ∈ (G.settingWithFamily γ).free ↔ (x, i) ∈ (G.settingWithFamily γ₁).free := by
    show (x, i) ∈ G.freeBonds.filter (fun b => γ.fieldAt b = Sum.inl ()) ↔
      (x, i) ∈ G.freeBonds.filter (fun b => γ₁.fieldAt b = Sum.inl ())
    simp only [Finset.mem_filter]; rw [hf]
  show (G.settingWithFamily γ).field 0 x i = (G.settingWithFamily γ₁).field 0 x i; unfold ChartSetting.field
  by_cases hm : (x, i) ∈ (G.settingWithFamily γ).free
  · rw [dif_pos hm, dif_pos (hiff.mp hm)]; unfold chartLink
    have hcoarse : (G.settingWithFamily γ).coarse = (G.settingWithFamily γ₁).coarse := rfl
    simp only [t1, t2, ChartSetting.frame, hcoarse, Pi.zero_apply]
  · rw [dif_neg hm, dif_neg fun c => hm (hiff.mpr c)]; exact settingWithFamily_fine_congr x i hst
theorem frameField_eq_of_agreeNear (hL : Odd R.params.side) (hn : 2 ≤ n) {x : TorusSite (n * R.params.side)} {d : ℕ}
    (h : AgreeNear γ γ₁ x d) {z : TorusSite (n * R.params.side)} (i : Fin 4) (hz : _root_.YangMills.Construction.TorusFields.supDist x z + 1 ≤ d) :
    G.frameField γ z i = G.frameField γ₁ z i := by
  apply frameField_congr hL hn; rintro θ (hθ | hθ)
  · exact h θ z (by omega) hθ
  · refine h θ _ ?_ hθ
    have h1 := _root_.YangMills.Construction.TorusFields.supDist_triangle x z (z + TorusFields.unitStep (n * R.params.side) i)
    have h2 := _root_.YangMills.Construction.TorusFields.supDist_add_unitStep_le z i; omega
theorem curvature_eq_of_agreeNear (hL : Odd R.params.side) (hn : 2 ≤ n) {x : TorusSite (n * R.params.side)}
    {μ ν : Fin 4} (h : AgreeNear γ γ₁ x 2) : curvature (G.frameField γ) x μ ν = curvature (G.frameField γ₁) x μ ν := by
  have e1 := _root_.YangMills.Construction.TorusFields.supDist_add_unitStep_le (n := n * R.params.side) x μ
  have e2 := _root_.YangMills.Construction.TorusFields.supDist_add_unitStep_le (n := n * R.params.side) x ν
  have e0 := _root_.YangMills.Construction.TorusFields.supDist_self x
  unfold curvature holonomy
  rw [frameField_eq_of_agreeNear hL hn h (z := x) μ (by omega), frameField_eq_of_agreeNear hL hn h (z := x) ν (by omega),
    frameField_eq_of_agreeNear hL hn h (z := x + TorusFields.unitStep (n * R.params.side) μ) ν (by omega),
    frameField_eq_of_agreeNear hL hn h (z := x + TorusFields.unitStep (n * R.params.side) ν) μ (by omega)]
theorem exists_site_near_of_mem_core {θ : GasSupport R n} {u : TorusSite (n * R.params.side)}
    (h : parentBlock R.params.side u ∈ θ.core) :
    ∃ z ∈ θ.sites, _root_.YangMills.Construction.TorusFields.supDist u z ≤ 4 * R.range + R.params.side := by
  exact ClusterExpansionOfAStep.exists_near_of_mem_coreBlocks (A := θ.sites) (r := R.range) h
theorem parentBlock_mem_core (θ : GasSupport R n) {z x : TorusSite (n * R.params.side)} (hz : z ∈ θ.sites)
    (h : _root_.YangMills.Construction.TorusFields.supDist x z ≤ 4 * R.range) : parentBlock R.params.side x ∈ θ.core := parentBlock_mem_coreBlocks_of_near hz h
theorem mem_anchorSites_of_mem_recorded {z : TorusSite (n * R.params.side)} (h : z ∈ G.recordedSites) :
    z ∈ G.anchorSites := Finset.mem_union_right _ h
theorem mem_sites_of_mem_snd (θ : GasSupport R n) {z : TorusSite (n * R.params.side)} (hz : z ∈ θ.2) : z ∈ θ.sites :=
  Finset.mem_union_right _ hz
theorem single_is_family {θ : GasSupport R n} (h : G.IsGasSupport θ) (s : SupportState θ) :
    G.IsGasFamily (GasFamily.single θ s) := by
  refine ⟨fun θ' h' => by rwa [(occupies_single_iff s).mp h'], fun θ₁ θ₂ h₁ h₂ e => ?_⟩
  exact absurd (((occupies_single_iff s).mp h₁).trans ((occupies_single_iff s).mp h₂).symm) e
-- Separation partitions the chains into recorded components and one set per occupied support.
theorem family_component_iff (hf : G.IsGasFamily γ) {X : Finset (TorusSite (n * R.params.side))} :
    X ∈ chainComponents R.range (G.settingOf γ).support ↔
      X ∈ chainComponents R.range G.recordedSites ∨ ∃ θ, γ.Occupies θ ∧ X ∈ chainComponents R.range θ.2 := by
  have near : ∀ u ∈ G.recordedSites, ∀ v ∈ γ.sites, R.range < TorusFields.supDist u v := fun u hu v hv => by
    obtain ⟨θ, hθ, hvθ⟩ := mem_sites_iff.mp hv
    have := (hf.1 θ hθ).far_from_anchor v (mem_sites_of_mem_snd θ hvθ) u (mem_anchorSites_of_mem_recorded hu)
    rw [TorusFields.supDist_comm]; omega
  have recorded : G.recordedSites ⊆ (G.settingOf γ).support := Finset.subset_union_left
  have closed : ∀ u ∈ G.recordedSites, ∀ v ∈ (G.settingOf γ).support, TorusFields.supDist u v ≤ R.range → v ∈
    G.recordedSites := fun u hu v hv hd => (Finset.mem_union.mp hv).resolve_right fun h => (near u hu v h).not_ge hd
  have sites (θ) (h : γ.Occupies θ) : θ.2 ⊆ (G.settingOf γ).support :=
    fun _ hw => Finset.mem_union_right _ (mem_sites_iff.mpr ⟨θ, h, hw⟩)
  have onSupport (θ) (h : γ.Occupies θ) : ∀ u ∈ θ.2, ∀ v ∈ (G.settingOf γ).support,
      TorusFields.supDist u v ≤ R.range → v ∈ θ.2 := fun u hu v hv hd => by
    rcases Finset.mem_union.mp hv with b | b
    · rw [TorusFields.supDist_comm] at hd; exact absurd hd (near v b u (mem_sites_iff.mpr ⟨θ, h, hu⟩)).not_ge
    obtain ⟨θ', h', hvθ⟩ := mem_sites_iff.mp b
    by_cases e : θ = θ'
    · exact e ▸ hvθ
    have := hf.2 θ θ' h h' e u (mem_sites_of_mem_snd θ hu) v (mem_sites_of_mem_snd θ' hvθ); omega
  refine ⟨fun hX => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := nonempty_of_mem_chainComponents hX
    rcases Finset.mem_union.mp (subset_of_mem_chainComponents hX hz) with a | a
    · exact Or.inl (restrict_chainComponents_of_closed recorded closed hX hz a)
    obtain ⟨θ, h, hzθ⟩ := mem_sites_iff.mp a
    exact Or.inr ⟨θ, h, restrict_chainComponents_of_closed (sites θ h) (onSupport θ h) hX hz hzθ⟩
  · rintro (hX | ⟨θ, h, hX⟩)
    · exact mem_chainComponents_of_closed recorded closed hX
    · exact mem_chainComponents_of_closed (sites θ h) (onSupport θ h) hX
theorem single_component_iff {θ : GasSupport R n} (h : G.IsGasSupport θ) (s : SupportState θ) {X : Finset
    (TorusSite (n * R.params.side))} : X ∈ chainComponents R.range (G.settingOf (GasFamily.single θ s)).support ↔
    X ∈ chainComponents R.range G.recordedSites ∨ X ∈ chainComponents R.range θ.2 := by
  rw [family_component_iff (single_is_family h s)]; simp only [occupies_single_iff, exists_eq_left]
theorem nearbyLumps_subset (hfit : R.params.Admissible) (W W' : TorusField (n * R.params.side)) (y : TorusSite n)
    (hyp : ∀ L ∈ torusHotLumps R.params W, ∀ x ∈ L, TorusFields.supDist y (parentBlock R.params.side x) ≤ 2 →
      L ∈ torusHotLumps R.params W') :
    nearbyLumps (stepHotLumps R.params W) (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) ⊆
      nearbyLumps (stepHotLumps R.params W') (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) := by
  intro l hl; obtain ⟨hL, x, hx, hd, _⟩ := exists_site_of_nearbyLump hfit hl
  exact Finset.mem_filter.mpr ⟨(ClusterExpansionOfAStep.CoarseFactors.mem_stepHotLumps_iff R.params W' l).mpr
    (hyp _ hL x hx hd), (Finset.mem_filter.mp hl).2⟩
theorem supDist_le_of_parentBlock_near {L : ℕ} [NeZero L] {x₁ v : TorusSite (n * L)} {c₀ : TorusSite n}
    (hv : parentBlock L v = c₀) (hd : _root_.YangMills.Construction.TorusFields.supDist c₀ (parentBlock L x₁) ≤ 2) : _root_.YangMills.Construction.TorusFields.supDist x₁ v ≤ 4 * L := by
  have h1 := _root_.YangMills.Construction.InBoxTransfer.supDist_le_parentBlock v x₁; rw [hv] at h1
  have h2 : L * (_root_.YangMills.Construction.TorusFields.supDist c₀ (parentBlock L x₁) + 2) ≤ L * 4 := Nat.mul_le_mul_left _ (by omega)
  rw [_root_.YangMills.Construction.TorusFields.supDist_comm]; omega
theorem bases_congr {γ₁ : GasFamily R n} {c₀ : TorusSite n} (h : ∀ θ : GasSupport R n, c₀ ∈ θ.core → γ θ = γ₁ θ) :
    (G.settingOf γ).bases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c₀) =
      (G.settingOf γ₁).bases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c₀) := by
  rw [BoxAgreement.settingOf_bases_torusSiteInFrame, BoxAgreement.settingOf_bases_torusSiteInFrame, baseAt_congr h]
theorem baseLaw_ne_zero_iff {W : TorusField (n * R.params.side)} {b : BaseChoice R.params.side n} :
    baseLaw (R := R) W b ≠ 0 ↔ IsBaseChoice R.params.baseDepth (stepHotLumps R.params W) b := by
  unfold baseLaw; refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn; refine h (if_neg fun hb => ?_)
    have hchoice := (Finset.mem_filter.mp hb).2; exact hn hchoice
  · have hb : b ∈ baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [if_pos hb]; exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hb))
end EvaluationMaps
alias toTorusSite_injective := _root_.YangMills.Construction.ClusterExpansionOfAStep.BlockCosts.eq_of_toTorusSite_eq
variable {n' : ℕ} [NeZero n']
theorem cellOffset_torusFrame {L n : ℕ} [NeZero L] [NeZero n] (t : ℕ) (hodd : Odd L) (A o : Fin 4 → ℤ)
    (ho : o ∈ centredCube L) : cellOffset (F := torusFrame L t n) (torusSiteInFrame
    (torusFrame L t n) (torusFrame L t n).depth (siteOfInt (blockPoint L A o) : TorusSite (n * L))) = o := by
  refine (congrArg (cellOffset (F := torusFrame L t n))
    (TopLevelSites.torusSiteInFrame_siteOfInt (CongruentAdmission.torusFrame_period_depth L t n) _)).trans ?_
  exact BlockOffsets.cellOffset_blockPoint_depth (F := torusFrame L t n) hodd A o ho
/-- Agreement on coarse bonds determines every frame in the smaller box. -/
theorem frame_eq_of_coarse_agree {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n} {Y' : TorusSite n'}
    {k m : ℕ} (hcoarse : FieldsAgreeNear s.coarse s'.coarse Y Y' m) (hfr : FrameLocality.FrameCoordLocal)
    (hfit : R.params.Admissible) (hm₀pos : 0 < R.frameReach) (hkm : k + R.frameReach ≤ m) (hside : 4 * R.frameReach +
    5 < n) (hside' : 4 * R.frameReach + 5 < n') (q : NearBondIndex) (hq : IsNearIndex R.params.side k q) :
    s.frame (nearBond R.params.side Y q) = s'.frame (nearBond R.params.side Y' q) := by
  obtain ⟨h, o, i⟩ := q
  have hodd := hfit.L_odd
  have ho : o ∈ centredCube R.params.side := hq.2
  have hoff₁ := cellOffset_torusFrame (L := R.params.side) (n := n) R.depth hodd (fun i => ((Y i).cast : ℤ) + h i) o ho
  have hoff₂ := cellOffset_torusFrame (L := R.params.side) (n := n') R.depth hodd
    (fun i => ((Y' i).cast : ℤ) + h i) o ho
  refine hfr R.params R.anchorRadius R.depth R.frameReach n n' s.coarse s'.coarse _ _ hfit hm₀pos hside hside'
    rfl (hoff₁.trans hoff₂.symm) ?_
  show FieldsAgreeNear s.coarse s'.coarse (parentBlock R.params.side (fineSite R.params.side Y h o))
    (parentBlock R.params.side (fineSite R.params.side Y' h o)) R.frameReach
  rw [parentBlock_fineSite hodd Y h o ho, parentBlock_fineSite hodd Y' h o ho]; intro b hb
  have hbox : BondOffsetInBox m (h + b.1, b.2) := by
    have hadd (a b : ℤ) (ha : |a| ≤ (k : ℤ)) (hb' : |b| ≤ (R.frameReach : ℤ)) : |a + b| ≤ (m : ℤ) :=
      (abs_add_le a b).trans ((add_le_add ha hb').trans (by exact_mod_cast hkm))
    refine ⟨fun i => hadd _ _ (hq.1 i) (hb.1 i), fun i => ?_⟩
    simpa only [Pi.add_apply, add_assoc] using hadd _ _ (hq.1 i) (hb.2 i)
  have hh := hcoarse (h + b.1, b.2) hbox
  have e1 : ∀ (N : ℕ) [NeZero N] (Z : TorusSite N), (bondFrom (Z + siteOfInt h) b).1 = (bondFrom Z (h + b.1, b.2)).1 := by
    intro N _ Z; simp only [bondFrom]; rw [add_assoc, ← TorusFields.siteOfInt_add]
  show s.coarse (bondFrom (Y + siteOfInt h) b).1 b.2 = s'.coarse (bondFrom (Y' + siteOfInt h) b).1 b.2
  rwa [e1, e1]
variable {G : GasGround R n} {G' : GasGround R n'} {Y : TorusSite n} {Y' : TorusSite n'}
  {N m : ℕ} {θ : GasSupport R n} {θ' : GasSupport R n'} {s : SupportState θ} {s' : SupportState θ'}
theorem offsetInBox_mono {a b : ℕ} {h : Fin 4 → ℤ} (hab : a ≤ b) (hh : OffsetInBox a h) : OffsetInBox b h :=
  fun i => (hh i).trans (by exact_mod_cast hab)
theorem state_single (s : SupportState θ) (h : (GasFamily.single θ s).Occupies θ) :
    (GasFamily.single θ s).state h = s := by
  have e := eq_inr_state h; rw [single_apply_self] at e
  exact (Sum.inr.inj e).symm
theorem coresDisjoint_single (s : SupportState θ) : (GasFamily.single θ s).CoresDisjoint := by
  intro a b ha hb _ _ _; rw [(occupies_single_iff s).1 ha, (occupies_single_iff s).1 hb]
theorem exists_parentBlock_add_unitStep {L : ℕ} [NeZero L] (hodd : Odd L) (h o : Fin 4 → ℤ)
    (ho : o ∈ centredCube L) (i : Fin 4) :
    ∃ h₂ : Fin 4 → ℤ, (∀ l, |h₂ l - h l| ≤ 1) ∧ ∀ (k : ℕ) [NeZero k] (Z : TorusSite k),
      parentBlock L (fineSite L Z h o + TorusFields.unitStep (k * L) i) = Z + siteOfInt h₂ := by
  by_cases hc : o + Pi.single i 1 ∈ centredCube L
  · exact ⟨h, fun l => by simp, fun k _ Z => by
      rw [BlockOffsets.fineSite_add_unitStep, parentBlock_fineSite hodd Z _ _ hc]⟩
  · refine ⟨h + Pi.single i 1, fun l => ?_, fun k _ Z => ?_⟩
    · rw [Pi.add_apply, add_sub_cancel_left]; by_cases hl : l = i
      · subst l; simp
      · simp [Pi.single_eq_of_ne hl]
    · rw [BlockOffsets.fineSite_add_unitStep, BlockOffsets.fineSite_wrap,
        parentBlock_fineSite hodd Z _ _ (BlockOffsets.mem_centredCube_after_crossing hodd ho hc)]
theorem nearBond_mem_iff_of_congruent_cores (hodd : Odd R.params.side) (hn : 2 * N + 1 < n)
    (hn' : 2 * N + 1 < n') (hc : CongruentInBoxes θ.core θ'.core Y Y' N) : ∀ q, IsNearIndex R.params.side N q →
    (nearBond R.params.side Y q ∈ θ.coreBonds ↔ nearBond R.params.side Y' q ∈ θ'.coreBonds) := by
  rintro ⟨h, o, i⟩ ⟨hh, ho⟩; obtain ⟨h₂, hd, hb⟩ := exists_parentBlock_add_unitStep hodd h o ho i
  simp only [GasSupport.coreBonds, Finset.mem_filter, Finset.mem_univ, true_and, nearBond]
  rw [parentBlock_fineSite hodd Y h o ho, parentBlock_fineSite hodd Y' h o ho, hb n Y, hb n' Y']
  exact and_congr (hc.2.2 h hh) (mem_iff_of_nearby_offsets hc hn hn' hh hd)
structure InnerBoxPair (G : GasGround R n) (G' : GasGround R n') (Y : TorusSite n) (Y' : TorusSite n')
    (N m : ℕ) : Prop where
  side_odd : Odd R.params.side
  groundsAgree : GroundsAgreeNear G G' Y Y' N
  gap_le : m + R.frameReach + 3 ≤ N
  range_le : 16 * R.range ≤ R.params.side * R.frameReach
theorem groundsAgreeNear_symm {M : ℕ} (h : GroundsAgreeNear G G' Y Y' M) : GroundsAgreeNear G' G Y' Y M :=
  ⟨h.lt_extent', h.lt_extent, fun b hb => (h.coarse_agree b hb).symm, fun a ha => (h.cut_iff a ha).symm,
    fun a ha => (h.marking_eq a ha).symm⟩
theorem InnerBoxPair.symm (B : InnerBoxPair G G' Y Y' N m) : InnerBoxPair G' G Y' Y N m :=
  ⟨B.side_odd, groundsAgreeNear_symm B.groundsAgree, B.gap_le, B.range_le⟩
theorem InnerBoxPair.refinedRadius_lt (B : InnerBoxPair G G' Y Y' N m) : 2 *
    refinedRadius R.params.side N + 2 < n * R.params.side := refinedRadius_lt_side B.side_odd B.groundsAgree.lt_extent
theorem InnerBoxPair.refinedRadius_add_le (B : InnerBoxPair G G' Y Y' N m) :
    refinedRadius R.params.side m + 16 * R.range ≤ refinedRadius R.params.side N := by
  have h := B.range_le
  have e := Nat.mul_le_mul_left R.params.side B.gap_le; rw [Nat.mul_add, Nat.mul_add] at e
  unfold refinedRadius; omega
theorem InnerBoxPair.two_le (B : InnerBoxPair G G' Y Y' N m) : 2 ≤ n := by
  have := B.groundsAgree.lt_extent; omega
private theorem box_sum {a b : Fin 4 → ℤ} {r s : ℕ} (ha : OffsetInBox r a) (hb : OffsetInBox s b) :
    OffsetInBox (r + s) (a + b) := fun k => by
  rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (ha k) (hb k))
theorem ballsInBox_of_inner (B : InnerBoxPair G G' Y Y' N m) {S : Finset (TorusSite (n * R.params.side))} {ρ : ℕ}
    (hρ : ρ ≤ 16 * R.range) (hS : ∀ z ∈ S, ∃ a, OffsetInBox (refinedRadius R.params.side m) a ∧
      z = blockCentre R.params.side Y + siteOfInt a) :
    BallsInBox (blockCentre R.params.side Y) (refinedRadius R.params.side N) S ρ := fun a ha hz e he => by
  obtain ⟨b, hb, h⟩ := hS _ hz
  have := B.refinedRadius_add_le
  have e₀ := eq_of_add_siteOfInt_eq B.refinedRadius_lt ha (offsetInBox_mono (by omega) hb) h
  subst b; exact offsetInBox_mono (by omega) (box_sum hb (show OffsetInBox ρ e from he))
theorem InnerBoxPair.refinedRadius_mono (B : InnerBoxPair G G' Y Y' N m) :
    refinedRadius R.params.side m ≤ refinedRadius R.params.side N := by
  have := B.refinedRadius_add_le; omega
theorem fineSite_of_core (hodd : Odd R.params.side) (hc : ∀ y ∈ θ.core, ∃ h, OffsetInBox N h ∧ y = Y + siteOfInt h)
    {z : TorusSite (n * R.params.side)} (hz : parentBlock R.params.side z ∈ θ.core) :
    ∃ h o, OffsetInBox N h ∧ o ∈ centredCube R.params.side ∧ z = fineSite R.params.side Y h o := by
  obtain ⟨h, hh, e⟩ := hc _ hz
  obtain ⟨o, ho, he⟩ := exists_fineSite_of_parentBlock hodd _ z e
  exact ⟨h, o, hh, ho, by rw [he, SettingShifts.fineSite_add_siteOfInt, add_zero]⟩
theorem exists_index_of_mem_coreBonds (hodd : Odd R.params.side)
    (hc : ∀ y ∈ θ.core, ∃ h, OffsetInBox N h ∧ y = Y + siteOfInt h) {b : TorusBond (n * R.params.side)}
    (hb : b ∈ θ.coreBonds) : ∃ q, IsNearIndex R.params.side N q ∧ b = nearBond R.params.side Y q := by
  obtain ⟨h, o, hh, ho, he⟩ := fineSite_of_core hodd hc (GasSupport.parentBlock_mem_core_of_mem_coreBonds hb)
  exact ⟨(h, o, b.2), ⟨hh, ho⟩, Prod.ext he rfl⟩
theorem InnerBoxPair.recorded_iff (B : InnerBoxPair G G' Y Y' N m) {a : Fin 4 → ℤ} (ha : OffsetInBox (refinedRadius R.params.side N) a) :
    (blockCentre R.params.side Y + siteOfInt a : TorusSite (n * R.params.side)) ∈ G.recordedSites ↔
      (blockCentre R.params.side Y' + siteOfInt a : TorusSite (n' * R.params.side)) ∈ G'.recordedSites := by
  obtain ⟨h, o, hh, ho, rfl, -⟩ := exists_split_of_offsetInBox B.side_odd ha
  rw [← fineSite_eq_blockCentre_add, ← fineSite_eq_blockCentre_add]
  simp only [GasGround.recordedSites, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [BoxAgreement.labelAt_eq_near B.side_odd B.groundsAgree hh ho]
private theorem vertex_box {μ ν : Fin 4} {d : Fin 4 → ℤ} (hd : d ∈ plaquetteOffsets μ ν) :
    OffsetInBox 2 d := fun k => by simpa using abs_le_two_of_mem_plaquetteOffsets hd k
theorem refinedRadius_succ (L m : ℕ) : refinedRadius L (m + 1) = refinedRadius L m + L := by
  unfold refinedRadius; ring
theorem agreeNear_ground {γ : GasFamily R n} (hΓ : ∀ θ, γ.Occupies θ → G.IsGasSupport θ)
    {v x : TorusSite (n * R.params.side)} {d : ℕ} (hv : v ∈ G.anchorSites)
    (hd : TorusFields.supDist x v + d + R.params.side ≤ 6 * R.range) :
    AgreeNear γ GasFamily.empty x d := fun a u hu hc => by
  show γ a = Sum.inl ()
  cases e : γ a with
  | inl _ => rfl
  | inr state =>
    have occ : γ.Occupies a := by simp [GasFamily.Occupies, e]
    obtain ⟨z', hz', hd'⟩ := exists_site_near_of_mem_core hc; have ap := (hΓ a occ).far_from_anchor z' hz' v hv
    have t1 := TorusFields.supDist_triangle_left z' u v
    have t2 := TorusFields.supDist_triangle_left u x v; omega
theorem agreeNear_single_empty_of_clear (s : SupportState θ) {x : TorusSite (n * R.params.side)} {d : ℕ}
    (h : ¬ ∃ u, _root_.YangMills.Construction.TorusFields.supDist x u ≤ d ∧ parentBlock R.params.side u ∈ θ.core) :
    AgreeNear (GasFamily.single θ s) GasFamily.empty x d := fun θ₁ u hu hc => by
  show GasFamily.single θ s θ₁ = Sum.inl ()
  rcases (open Classical in Decidable.em (θ₁ = θ)) with rfl | e
  · exact absurd ⟨u, hu, hc⟩ h
  · exact single_apply_of_ne s e
theorem mem_support_single {z : TorusSite (n * R.params.side)} :
    z ∈ (G.settingOf (GasFamily.single θ s)).support ↔ z ∈ G.recordedSites ∨ z ∈ θ.2 := by
  show z ∈ G.recordedSites ∪ (GasFamily.single θ s).sites ↔ _; rw [Finset.mem_union, mem_sites_single]
/-- Within a lump, each candidate plaquette and its four edges lie in the same bounded neighbourhood. -/
theorem hot_lump_local (hfit : R.params.Admissible) (hn : 2 ≤ n) {γ γ' : GasFamily R n} {w : TorusSite
    (n * R.params.side)} {l : Finset (TorusSite (n * R.params.side))} (hw : w ∈ l) (hag : AgreeNear γ γ' w
    (2 ^ 15 + 4)) : l ∈ torusHotLumps R.params (G.frameField γ) ↔ l ∈ torusHotLumps R.params (G.frameField γ') := by
  have dvd : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
  rw [mem_torusHotLumps_iff R.params hfit dvd, mem_torusHotLumps_iff R.params hfit dvd]
  refine exists_congr fun x => exists_congr fun μ => exists_congr fun ν =>
    and_congr_right fun _ => and_congr_left fun h => ?_
  obtain ⟨z, hz, rfl⟩ := h
  have hwz : TorusFields.supDist z w < 2 ^ 15 := supDist_lt_of_lumpCorner_eq hfit dvd (Finset.mem_filter.mp hw).2
  have hxz := supDist_le_two_of_mem_plaquetteVertices hz
  have ag : AgreeNear γ γ' x 2 := fun θ u hu => hag θ u (by
    rw [TorusFields.supDist_comm]; rw [TorusFields.supDist_comm] at hu
    have h1 := TorusFields.supDist_triangle u x w; have h2 := TorusFields.supDist_triangle x z w
    omega)
  rw [curvature_eq_of_agreeNear hfit.L_odd hn ag]
section Data
variable {γ : GasFamily R n}
theorem apply_eq_inl_of_not_occupies (h : ¬ γ.Occupies θ) : γ θ = Sum.inl () :=
  Classical.byContradiction fun hne => h ((StateMeasurability.present_iff_isRight (γ θ)).mp hne)
end Data
-- Nearby Lumps
alias isBaseChoice_iff := TorusLumps.isBaseChoice_iff_membership
theorem baseSitesAt_congr {F : BlockFrame} {J₀ : ℕ} {H H' : Finset (Finset (F.Site F.depth))} {y : F.Cell}
    (e : nearbyLumps H y = nearbyLumps H' y) : baseSitesAt J₀ H y = baseSitesAt J₀ H' y := by
  have hcrowd : IsCrowded J₀ H y ↔ IsCrowded J₀ H' y := by simp only [IsCrowded, e]
  have hex : excludedBoxes J₀ H y = excludedBoxes J₀ H' y := if_congr hcrowd rfl (congrArg (Finset.image _) e)
  refine if_congr (or_congr (by rw [e]) hcrowd) rfl ?_
  ext b; simp only [Finset.mem_filter, hex]
theorem isHull_ground (hL : Odd R.params.side) (hn : 2 ≤ n) (hw : G.HasWeightAt GasFamily.empty 0) :
    IsHullState R.params R.range (G.frameField GasFamily.empty) G.recordedSites := by
  have h := hw.isHull
  have e : (G.settingOf GasFamily.empty).support = G.recordedSites := StepGas.groundSetting_support G
  rwa [field_zero_eq_frameField hL hn, e] at h
section Ground
variable {γ : GasFamily R n} (hfit : R.params.Admissible) (hn : 2 ≤ n)
  (hfar : 64 * R.params.side ≤ R.range) (hbig : 2 ^ 16 ≤ R.range) (hΓ : ∀ θ, γ.Occupies θ → G.IsGasSupport θ)
  (hground : G.HasWeightAt GasFamily.empty 0)
include hfit hn hfar hbig hΓ hground
theorem ground_lump_mem {l : Finset (TorusSite (n * R.params.side))}
    (hl : l ∈ torusHotLumps R.params (G.frameField GasFamily.empty)) : l ∈ torusHotLumps R.params (G.frameField γ) := by
  have dvd : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
  obtain ⟨x, μ, ν, hμ, hs, z, hz, hlz⟩ := (mem_torusHotLumps_iff R.params hfit dvd _ _).mp hl
  have hzl : z ∈ l := hlz.symm ▸ mem_torusLumpOf_self z
  have hst : z ∈ G.recordedSites := (isHull_ground hfit.L_odd hn hground).1 ((mem_thickening _ _ _).mpr
    ⟨z, mem_torusHotSites_iff.mpr ⟨l, hl, hzl⟩, by rw [_root_.YangMills.Construction.TorusFields.supDist_self]; omega⟩)
  have ag := agreeNear_ground (x := z) (d := 2 ^ 15 + 4) hΓ (mem_anchorSites_of_mem_recorded hst)
    (by rw [TorusFields.supDist_self]; omega)
  exact (hot_lump_local (G := G) hfit hn hzl ag).mpr hl
-- A hot corner near a cell outside the occupied cores must be recorded.
-- At recorded corners the ground and the family have the same curvature.
theorem nearbyLumps_off_cores (hull : thickening (2 * R.range) (torusHotSites R.params (G.frameField γ)) ⊆
    (G.settingOf γ).support) {y : TorusSite n} (hy : ∀ θ, γ.Occupies θ → y ∉ θ.core) : nearbyLumps
    (stepHotLumps R.params (G.frameField γ)) (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) =
    nearbyLumps (stepHotLumps R.params (G.frameField GasFamily.empty))
    (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) := by
  apply Finset.Subset.antisymm
  · apply nearbyLumps_subset hfit; intro L hL x hx hd
    have hot := mem_torusHotSites_iff.mpr ⟨L, hL, hx⟩
    rcases Finset.mem_union.mp (hull (subset_thickening_self _ _ hot)) with rec | occ
    · exact (hot_lump_local (G := G) hfit hn hx (agreeNear_ground hΓ (mem_anchorSites_of_mem_recorded rec)
        (by rw [TorusFields.supDist_self]; omega))).mp hL
    obtain ⟨θ, h, hxθ⟩ := mem_sites_iff.mp occ
    have hv := parentBlock_blockSite (L := R.params.side) y (fun _ => 0)
    have d := supDist_le_of_parentBlock_near hv hd; rw [TorusFields.supDist_comm] at d
    exfalso; apply hy θ h
    rw [← hv]; exact parentBlock_mem_core θ (mem_sites_of_mem_snd θ hxθ) (by omega)
  · exact nearbyLumps_subset hfit _ _ _ fun _ hl _ _ _ => ground_lump_mem hfit hn hfar hbig hΓ hground hl
/-- Away from the occupied cores the ground already supplies valid bases. -/
theorem isBaseChoice_of_cores (hull : thickening (2 * R.range) (torusHotSites R.params (G.frameField γ)) ⊆
    (G.settingOf γ).support) (hcore : ∀ θ, γ.Occupies θ → ∀ c₀ ∈ θ.core,
    (G.settingOf γ).bases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c₀) ∈ baseSitesAt R.params.baseDepth
    (stepHotLumps R.params (G.frameField γ)) (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c₀)) :
    IsBaseChoice R.params.baseDepth (stepHotLumps R.params (G.frameField γ)) (G.settingOf γ).bases := by
  refine (isBaseChoice_iff (F := stepBlockFrame R.params.side n)).2 fun c => ?_
  obtain ⟨c₀, rfl⟩ := torusSiteInFrame_surjective (stepBlockFrame R.params.side n) 1 stepBlockFrame_period_one c
  by_cases hc : ∃ θ : GasSupport R n, γ.Occupies θ ∧ c₀ ∈ θ.core
  · obtain ⟨θ, h, hy⟩ := hc; exact hcore θ h c₀ hy
  have hy : ∀ θ, γ.Occupies θ → c₀ ∉ θ.core := fun θ h hθ => hc ⟨θ, h, hθ⟩
  have he : ∀ θ : GasSupport R n, c₀ ∈ θ.core → γ θ = GasFamily.empty θ :=
    fun θ hθ => apply_eq_inl_of_not_occupies fun h => hy θ h hθ
  have h0 := hground.baseLaw_ne_zero; rw [field_zero_eq_frameField hfit.L_odd hn] at h0
  rw [bases_congr he, baseSitesAt_congr (nearbyLumps_off_cores hfit hn hfar hbig hΓ hground hull hy)]
  exact isBaseChoice_iff.1 (baseLaw_ne_zero_iff.mp h0) _
end Ground
/-- To match settings, pair only the occupied supports. The same argument
applies both to an isolated spin and to a whole configuration in the box. -/
theorem match_of_pairs {ι : Type} {γ : GasFamily R n} {γ' : GasFamily R n'}
    (hodd : Odd R.params.side) (hag : GroundsAgreeNear G G' Y Y' N) (sep : γ.CoresDisjoint) (sep' : γ'.CoresDisjoint)
    (a : ι → GasSupport R n) (a' : ι → GasSupport R n') (live : ι → Prop)
    (left : ∀ {θ}, γ.Occupies θ → ∃ j, a j = θ ∧ live j) (right : ∀ {θ'}, γ'.Occupies θ' → ∃ j, a' j = θ' ∧ live j)
    (same : ∀ j, SameSupportNear (a j) (a' j) Y Y' N)
    (cs : ∀ j h, OffsetInBox N h → (Y + siteOfInt h ∈ (a j).core ↔ Y' + siteOfInt h ∈ (a' j).core))
    (pair : ∀ j, live j → ∃ (h : γ.Occupies (a j)) (h' : γ'.Occupies (a' j)),
      SameStateNear (a j) (a' j) (γ.state h) (γ'.state h') Y Y' N) : FamiliesMatchNear γ γ' Y Y' N := by
  have bonds (j) := nearBond_mem_iff_of_congruent_cores (θ := a j) (θ' := a' j) hodd
    (by have := hag.lt_extent; omega) (by have := hag.lt_extent'; omega)
    (Y := Y) (Y' := Y') (N := N) ⟨(same j).core_mem, (same j).core_mem', cs j⟩
  refine ⟨fun q hq => ?_, fun h o hh ho => ?_, fun h o hz hz' hh ho => ?_, fun h hh => ?_⟩
  · by_cases hex : ∃ j, live j ∧ nearBond R.params.side Y q ∈ (a j).coreBonds
    · obtain ⟨j, hj, hb⟩ := hex; obtain ⟨h₁, h₂, hss⟩ := pair j hj
      have hb' := (bonds j q hq).1 hb
      rw [fieldAt_eq_of_mem_coreBonds sep h₁ hb, fieldAt_eq_of_mem_coreBonds sep' h₂ hb']
      exact congrArg Sum.inr (hss.field_eq q hb hb' hq)
    · rw [fieldAt_eq_inl_of_forall_not_mem fun θ hθ hb => ?_, fieldAt_eq_inl_of_forall_not_mem fun θ hθ hb => ?_]
      · obtain ⟨j, rfl, hj⟩ := right hθ; exact hex ⟨j, hj, (bonds j q hq).2 hb⟩
      · obtain ⟨j, rfl, hj⟩ := left hθ; exact hex ⟨j, hj, hb⟩
  · rw [InBoxTransfer.mem_sites_iff, InBoxTransfer.mem_sites_iff]
    refine ⟨fun ⟨θ, hθ, hz⟩ => ?_, fun ⟨θ, hθ, hz⟩ => ?_⟩
    · obtain ⟨j, rfl, hj⟩ := left hθ
      exact match pair j hj with | ⟨_, h₂, _⟩ => ⟨_, h₂, ((same j).sites_iff h o hh ho).1 hz⟩
    · obtain ⟨j, rfl, hj⟩ := right hθ
      exact match pair j hj with | ⟨h₁, _, _⟩ => ⟨_, h₁, ((same j).sites_iff h o hh ho).2 hz⟩
  · obtain ⟨θ, hθ, hzθ⟩ := InBoxTransfer.mem_sites_iff.1 hz; obtain ⟨j, rfl, hj⟩ := left hθ
    obtain ⟨h₁, h₂, hss⟩ := pair j hj; have hzθ' := ((same j).sites_iff h o hh ho).1 hzθ
    rw [GasFamily.labelAt_eq_of_mem _ sep hz h₁ hzθ, GasFamily.labelAt_eq_of_mem _ sep' hz' h₂ hzθ']
    exact hss.label_eq h o hzθ hzθ' hh ho
  · by_cases hex : ∃ j, live j ∧ Y + siteOfInt h ∈ (a j).core
    · obtain ⟨j, hj, hy⟩ := hex; obtain ⟨h₁, h₂, hss⟩ := pair j hj
      have hy' := (cs j h hh).1 hy; rw [baseAt_eq_of_mem_core sep h₁ hy, baseAt_eq_of_mem_core sep' h₂ hy']
      exact congrArg Sum.inr (hss.base_eq h hy hy' hh)
    · rw [baseAt_eq_inl_of_forall_not_mem fun θ hθ hb => ?_, baseAt_eq_inl_of_forall_not_mem fun θ hθ hb => ?_]
      · obtain ⟨j, rfl, hj⟩ := right hθ; exact hex ⟨j, hj, (cs j h hh).2 hb⟩
      · obtain ⟨j, rfl, hj⟩ := left hθ; exact hex ⟨j, hj, hb⟩
structure TransferData (G : GasGround R n) (G' : GasGround R n') (Y : TorusSite n) (Y' : TorusSite n') (N m : ℕ)
    (θ : GasSupport R n) (θ' : GasSupport R n') (s : SupportState θ) (s' : SupportState θ') : Prop where
  admissible : R.params.Admissible
  hasExpansions : R.HasExpansions
  box : InnerBoxPair G G' Y Y' N m
  deep : 16 * R.frameReach ≤ N
  frameReach_pos : 1 ≤ R.frameReach
  side_le_range : 64 * R.params.side ≤ R.range
  range_ge : 2 ^ 16 ≤ R.range
  isBlockSide : IsBlockTorusSide R.params (n * R.params.side)
  isBlockSide' : IsBlockTorusSide R.params (n' * R.params.side)
  isSupport : G.IsGasSupport θ
  isSupport' : G'.IsGasSupport θ'
  core_mem_box : ∀ y ∈ θ.core, ∃ h, OffsetInBox m h ∧ y = Y + siteOfInt h
  core_mem_box' : ∀ y ∈ θ'.core, ∃ h, OffsetInBox m h ∧ y = Y' + siteOfInt h
  sameSupport : SameSupportNear θ θ' Y Y' N
  congruent_snd : CongruentInBoxes θ.2 θ'.2 (blockCentre R.params.side Y) (blockCentre R.params.side Y')
    (refinedRadius R.params.side N)
  ballsInBox_snd : BallsInBox (blockCentre R.params.side Y) (refinedRadius R.params.side N) θ.2 (4 * R.range)
  core_iff : ∀ h, OffsetInBox N h → (Y + siteOfInt h ∈ θ.core ↔ Y' + siteOfInt h ∈ θ'.core)
  sameState : SameStateNear θ θ' s s' Y Y' N
  ground_weight' : G'.HasWeightAt GasFamily.empty 0
  frameLocal : FrameLocality.FrameCoordLocal
  kernelLocal : BondKernelLocality
namespace TransferData
variable (P : TransferData G G' Y Y' N m θ θ' s s')
include P
theorem coreBonds_iff : ∀ q, IsNearIndex R.params.side N q →
    (nearBond R.params.side Y q ∈ θ.coreBonds ↔ nearBond R.params.side Y' q ∈ θ'.coreBonds) :=
  nearBond_mem_iff_of_congruent_cores (θ := θ) (θ' := θ') P.box.side_odd
    (by have := P.box.groundsAgree.lt_extent; omega) (by have := P.box.groundsAgree.lt_extent'; omega)
    ⟨P.sameSupport.core_mem, P.sameSupport.core_mem', P.core_iff⟩
theorem familiesMatch : FamiliesMatchNear (GasFamily.single θ s) (GasFamily.single θ' s') Y Y' N := by
  refine match_of_pairs P.box.side_odd P.box.groundsAgree (coresDisjoint_single s) (coresDisjoint_single s')
    (fun _ : Unit => θ) (fun _ => θ') (fun _ => True) (fun h => ⟨(), ((occupies_single_iff s).mp h).symm, trivial⟩)
    (fun h => ⟨(), ((occupies_single_iff s').mp h).symm, trivial⟩) (fun _ => P.sameSupport) (fun _ => P.core_iff)
    (fun _ _ => ⟨(occupies_single_iff s).mpr rfl, (occupies_single_iff s').mpr rfl, ?_⟩)
  rw [state_single, state_single]; exact P.sameState
theorem settingsAgree : SettingsAgreeAwayFromFrames (G.settingOf (GasFamily.single θ s))
    (G'.settingOf (GasFamily.single θ' s')) Y Y' N :=
  settingsAgreeAwayFromFrames_of_match P.box.side_odd P.box.two_le P.box.symm.two_le P.box.groundsAgree P.familiesMatch
theorem add_four_le : m + 4 ≤ N := by
  have := P.box.gap_le
  have := P.frameReach_pos; omega
theorem frame_eq {kk o : Fin 4 → ℤ} (hkk : OffsetInBox (m + 3) kk) (ho : o ∈ centredCube R.params.side) (i : Fin 4) :
    (G.settingOf (GasFamily.single θ s)).frame (nearBond R.params.side Y (kk, o, i)) =
      (G'.settingOf (GasFamily.single θ' s')).frame (nearBond R.params.side Y' (kk, o, i)) := by
  have hgap := P.box.gap_le; have hdeep := P.deep
  have hpos := P.frameReach_pos
  exact frame_eq_of_coarse_agree (s := G.settingOf (GasFamily.single θ s))
    (s' := G'.settingOf (GasFamily.single θ' s')) (k := m + 3) P.box.groundsAgree.coarse_agree
    P.frameLocal P.admissible hpos (by omega) (by have := P.box.groundsAgree.lt_extent; omega)
    (by have := P.box.groundsAgree.lt_extent'; omega) (kk, o, i) ⟨hkk, ho⟩
theorem frameField_eq_box {kk o : Fin 4 → ℤ} (hkk : OffsetInBox (m + 3) kk) (ho : o ∈ centredCube R.params.side)
    (i : Fin 4) : G.frameField (GasFamily.single θ s) (fineSite R.params.side Y kk o) i =
      G'.frameField (GasFamily.single θ' s') (fineSite R.params.side Y' kk o) i := by
  rw [← field_zero_eq_frameField P.box.side_odd P.box.two_le, ← field_zero_eq_frameField P.box.side_odd P.box.symm.two_le]
  have hN := P.add_four_le
  obtain ⟨hin, hstep⟩ := BlockOffsets.offsetInBox_step_of_margin (k := N) (kk := kk) i
    (fun l => by have := hkk l; omega)
  have hag := P.settingsAgree
  refine BlockOffsets.field_fineSite_eq_of_bond_data P.box.side_odd P.box.two_le P.box.symm.two_le
    free_subset_chartBonds hag.coarse_agree hag.free_iff hag.fine_eq le_rfl ?_
    kk o i ho hin (fun _ => P.frame_eq hkk ho i) (fun _ => hstep)
  exact BlockOffsets.CoordsAgreeNear.of_free hag.free_iff fun _ _ _ _ => rfl
theorem frameField_eq_offset {a : Fin 4 → ℤ} (ha : OffsetInBox (refinedRadius R.params.side (m + 1)) a) (i : Fin 4) :
    G.frameField (GasFamily.single θ s) (blockCentre R.params.side Y + siteOfInt a) i =
      G'.frameField (GasFamily.single θ' s') (blockCentre R.params.side Y' + siteOfInt a) i := by
  obtain ⟨h, o, hh, ho, rfl, -⟩ := exists_split_of_offsetInBox P.box.side_odd ha
  rw [← fineSite_eq_blockCentre_add, ← fineSite_eq_blockCentre_add]
  exact P.frameField_eq_box (offsetInBox_mono (by omega) hh) ho i
theorem hot_cases' {l : Finset (TorusSite (n' * R.params.side))}
    (hl : l ∈ torusHotLumps R.params (G'.frameField (GasFamily.single θ' s'))) :
    (∃ b, OffsetInBox (refinedRadius R.params.side m + 4) b ∧
      l = torusLumpOf R.params (blockCentre R.params.side Y' + siteOfInt b) ∧
      torusLumpOf R.params (blockCentre R.params.side Y + siteOfInt b) ∈
        torusHotLumps R.params (G.frameField (GasFamily.single θ s))) ∨
      l ∈ torusHotLumps R.params (G'.frameField GasFamily.empty) := by
  obtain ⟨x, μ, ν, hμ, hs, z, hz, rfl⟩ := (mem_torusHotLumps_iff R.params P.admissible P.isBlockSide'.1 _ _).mp hl
  by_cases hc : ∃ u, _root_.YangMills.Construction.TorusFields.supDist x u ≤ 2 ∧ parentBlock R.params.side u ∈ θ'.core
  · obtain ⟨u, hu, hcu⟩ := hc
    obtain ⟨c, hc', rfl⟩ := exists_refinedOffset_of_parentBlock P.box.side_odd (x := u) (P.core_mem_box' _ hcu)
    obtain ⟨e, he', he⟩ := TorusFields.exists_offset_of_supDist_le _ _ _ hu
    rw [← add_siteOfInt_add] at he; subst x
    obtain ⟨d, hd, rfl⟩ := (mem_plaquetteVertices_iff_offset _ _ _ _).1 hz
    have ha := box_sum hc' he'; have hL := P.admissible.L_ge; have hb := box_sum ha (vertex_box hd)
    refine Or.inl ⟨c + e + d, hb, by rw [add_siteOfInt_add _ (c + e) d], ?_⟩
    have heq := curvature_eq_of_fieldsAgreeOnSet (m := refinedRadius R.params.side (m + 1)) (S := Finset.univ)
      (W := G.frameField (GasFamily.single θ s)) (W' := G'.frameField (GasFamily.single θ' s'))
      (y := blockCentre R.params.side Y) (y' := blockCentre R.params.side Y')
      (fun b h _ _ => P.frameField_eq_offset h.1 b.2) (c + e) μ ν fun f hf =>
        ⟨offsetInBox_mono (by rw [refinedRadius_succ]; omega) (box_sum ha (vertex_box hf)), Finset.mem_univ _⟩
    exact (mem_torusHotLumps_iff R.params P.admissible P.isBlockSide.1 _ _).mpr
      ⟨blockCentre R.params.side Y + siteOfInt (c + e), μ, ν, hμ, heq.symm ▸ hs, _,
        (mem_plaquetteVertices_iff_offset _ _ _ _).2 ⟨d, hd, add_siteOfInt_add _ _ _⟩, rfl⟩
  · refine Or.inr ((mem_torusHotLumps_iff R.params P.admissible P.isBlockSide'.1 _ _).mpr ⟨x, μ, ν, hμ, ?_, z, hz, rfl⟩)
    rwa [← curvature_eq_of_agreeNear P.box.side_odd P.box.symm.two_le (agreeNear_single_empty_of_clear s' hc)]
theorem thickening_subset_support (hA : G.IsAllowed θ s) :
    thickening (2 * R.range) (torusHotSites R.params (G'.frameField (GasFamily.single θ' s'))) ⊆
      (G'.settingOf (GasFamily.single θ' s')).support := fun {u} hu => by
  obtain ⟨x₁, hx₁, hux⟩ := (mem_thickening _ _ _).mp hu
  obtain ⟨l, hl, hxl⟩ := mem_torusHotSites_iff.mp hx₁
  rcases P.hot_cases' hl with ⟨b, hb, rfl, hlump⟩ | hl₀
  · obtain ⟨e, he, rfl⟩ := exists_offset_of_mem_torusLumpOf P.admissible P.isBlockSide'.1 hxl
    have he' (l) : |e l| ≤ 2 ^ 15 := by exact_mod_cast he l
    have hback : blockCentre R.params.side Y + siteOfInt (b + e) ∈
        torusLumpOf R.params (blockCentre R.params.side Y + siteOfInt b) := by
      refine mem_torusLumpOf_transfer P.admissible P.isBlockSide'.1 P.isBlockSide.1
        (lt_of_isBlockTorusSide P.admissible P.isBlockSide') (sameBlockPosition_blockCentre Y' Y) he' ?_
      rwa [add_siteOfInt_add _ b e]
    have hx₂ : blockCentre R.params.side Y + siteOfInt (b + e) ∈ torusHotSites R.params
      (G.frameField (GasFamily.single θ s)) := mem_torusHotSites_iff.mpr ⟨_, hlump, hback⟩
    rw [← add_siteOfInt_add] at hux; obtain ⟨e₂, h₂, he₂⟩ := TorusFields.exists_offset_of_supDist_le _ _ _ hux
    have hbox : OffsetInBox (refinedRadius R.params.side N) (b + e + e₂) := by
      refine offsetInBox_mono ?_ (box_sum (box_sum hb (show OffsetInBox (2 ^ 15) e from he)) h₂)
      have h := P.box.refinedRadius_add_le
      have := P.range_ge; omega
    have hclose : TorusFields.supDist (blockCentre R.params.side Y + siteOfInt (b + e + e₂) : TorusSite (n * R.params.side))
        (blockCentre R.params.side Y + siteOfInt (b + e)) ≤ 2 * R.range := by
      rw [TorusFields.supDist_comm, add_siteOfInt_add _ (b + e)]
      exact TorusFields.supDist_add_le_of_offsetInBox _ h₂
    have hin := hA.1.1 ((mem_thickening _ _ _).mpr ⟨_, hx₂, hclose⟩)
    have e3 : u = blockCentre R.params.side Y' + siteOfInt (b + e + e₂) := he₂.symm ▸ (by simp only [add_siteOfInt_add])
    rw [e3]; rcases mem_support_single.1 hin with c | c
    · exact mem_support_single.2 (Or.inl ((P.box.recorded_iff hbox).1 c))
    · exact mem_support_single.2 (Or.inr ((P.congruent_snd.2.2 _ hbox).1 c))
  · have h1 := (isHull_ground P.box.side_odd P.box.symm.two_le P.ground_weight').1 ((mem_thickening _ _ _).mpr ⟨x₁, mem_torusHotSites_iff.mpr ⟨l, hl₀, hxl⟩, hux⟩)
    exact mem_support_single.2 (Or.inl h1)
theorem fieldsAgreeOnSubset {K : Finset (TorusSite (n * R.params.side))} (hK : K ⊆ θ.2) :
    FieldsAgreeOnSet (G.frameField (GasFamily.single θ s)) (G'.frameField (GasFamily.single θ' s'))
      (blockCentre R.params.side Y) (blockCentre R.params.side Y') (refinedRadius R.params.side N) K := by
  intro b hb h1 _
  obtain ⟨c, hc, e⟩ := exists_refinedOffset_of_parentBlock P.box.side_odd
    (P.core_mem_box _ (GasSupport.parentBlock_mem_core_of_mem_sites (hK h1)))
  have e1 : b.1 = c := eq_of_add_siteOfInt_eq P.box.refinedRadius_lt hb.1
    (offsetInBox_mono P.box.refinedRadius_mono hc) e
  refine P.frameField_eq_offset (a := b.1) ?_ b.2
  rw [e1, refinedRadius_succ]; exact offsetInBox_mono (by omega) hc
theorem exists_hot_meets (hA : G.IsAllowed θ s) :
    ∀ X ∈ chainComponents R.range (G'.settingOf (GasFamily.single θ' s')).support,
      ∃ l ∈ torusHotLumps R.params (G'.frameField (GasFamily.single θ' s')), (l ∩ X).Nonempty := by
  intro X hX; rcases (single_component_iff P.isSupport' s').mp hX with hrec | hθ
  · obtain ⟨l, hl, hw⟩ := (isHull_ground P.box.side_odd P.box.symm.two_le P.ground_weight').2 X hrec
    exact ⟨l, ground_lump_mem P.admissible P.box.symm.two_le P.side_le_range P.range_ge
      (single_is_family P.isSupport' s').1 P.ground_weight' hl, hw⟩
  · have hr : R.range ≤ 4 * R.range := by omega
    obtain ⟨K, hK, hKX⟩ := exists_congruent_component_symm P.box.refinedRadius_lt P.box.symm.refinedRadius_lt P.congruent_snd
      (P.ballsInBox_snd.mono (Finset.Subset.refl _) hr) hθ
    have hs := (single_component_iff P.isSupport s).mpr (Or.inr hK)
    obtain ⟨l, hl, w, hw⟩ := hA.1.2 K hs; obtain ⟨hwl, hwK⟩ := Finset.mem_inter.mp hw
    have hlK := mem_hotLumpsOn_of_mem_chainComponents P.admissible P.isBlockSide.1 P.range_ge hA.1.1 hs hl hwl hwK
    obtain ⟨d, hd, hKd, -, hl'⟩ := exists_hot_lump_transfer P.admissible P.isBlockSide.1 P.isBlockSide'.1
      P.box.refinedRadius_lt P.box.symm.refinedRadius_lt hKX
      (P.fieldsAgreeOnSubset (subset_of_mem_chainComponents hK)) hlK
    exact ⟨_, hotLumpsOn_subset_torusHotLumps P.admissible P.isBlockSide'.1 _ _ hl', _,
      Finset.mem_inter.mpr ⟨mem_torusLumpOf_self _, (hKX.2.2 d hd).mp hKd⟩⟩
theorem clusterFactor_eq {K : Finset (TorusSite (n * R.params.side))} {K' : Finset (TorusSite (n' * R.params.side))}
    (hKK : CongruentInBoxes K K' (blockCentre R.params.side Y) (blockCentre R.params.side Y')
      (refinedRadius R.params.side N)) (hK : K ⊆ θ.2) (hK' : K' ⊆ θ'.2) :
    R.clusterFactor (n * R.params.side) (G.frameField (GasFamily.single θ s)) (G.settingOf (GasFamily.single θ s)).support
        (G.settingOf (GasFamily.single θ s)).labelling K =
      R.clusterFactor (n' * R.params.side) (G'.frameField (GasFamily.single θ' s'))
        (G'.settingOf (GasFamily.single θ' s')).support (G'.settingOf (GasFamily.single θ' s')).labelling K' := by
  refine P.hasExpansions.2.one_rule (n * R.params.side) (n' * R.params.side) P.isBlockSide P.isBlockSide' _ _ _ _ _ _
    K K' _ _ _ P.box.refinedRadius_lt P.box.symm.refinedRadius_lt
    (fun z hz => mem_support_single.2 (Or.inr (hK hz))) (fun z hz => mem_support_single.2 (Or.inr (hK' hz)))
    (sameBlockPosition_blockCentre Y Y') hKK ?_ ?_
  · exact P.fieldsAgreeOnSubset hK
  · intro a ha; obtain ⟨c, o, hc, ho, rfl, -⟩ := exists_split_of_offsetInBox P.box.side_odd ha
    rw [← fineSite_eq_blockCentre_add, ← fineSite_eq_blockCentre_add]
    exact fun hz hz' _ => P.settingsAgree.labelling_eq c o hz hz' hc ho
theorem clusterFactor_ne_zero (hA : G.IsAllowed θ s) : ∀ X ∈ chainComponents R.range θ'.2,
    R.clusterFactor (n' * R.params.side) (G'.frameField (GasFamily.single θ' s'))
      (G'.settingOf (GasFamily.single θ' s')).support (G'.settingOf (GasFamily.single θ' s')).labelling X ≠ 0 := fun X hX => by
  have hr : R.range ≤ 4 * R.range := by omega
  obtain ⟨K, hK, hKX⟩ := exists_congruent_component_symm P.box.refinedRadius_lt P.box.symm.refinedRadius_lt P.congruent_snd
    (P.ballsInBox_snd.mono (Finset.Subset.refl _) hr) hX
  rw [← P.clusterFactor_eq hKX (subset_of_mem_chainComponents hK) (subset_of_mem_chainComponents hX)]
  exact hA.2.1 K hK
theorem chartCoord_eq {kk o : Fin 4 → ℤ} (hkk : OffsetInBox m kk) (ho : o ∈ centredCube R.params.side) (i : Fin 4) :
    chartCoord R.params G.coarse (G.frameField (GasFamily.single θ s)) (fineSite R.params.side Y kk o, i) =
      chartCoord R.params G'.coarse (G'.frameField (GasFamily.single θ' s')) (fineSite R.params.side Y' kk o, i) := by
  have hN := P.add_four_le
  have hin : OffsetInBox (m + 1) (kk + Pi.single i 1) :=
    (BlockOffsets.offsetInBox_step_of_margin (k := m + 1) i
      (fun l => by simpa using add_le_add_right (hkk l) (1 : ℤ))).2
  exact chartCoord_fineSite_congr (R := R) P.box.side_odd P.box.two_le P.box.symm.two_le
    (offsetInBox_mono (by omega) hkk) hin ho
    (fun _ _ hb hv => P.frameField_eq_box (offsetInBox_mono (by omega) hb) hv)
    (P.box.groundsAgree.coarse_agree (kk, i) ⟨offsetInBox_mono (by omega) hkk, offsetInBox_mono (by omega) hin⟩)
theorem offsetInBox_of_mem_coreBonds {q : NearBondIndex} (hq : IsNearIndex R.params.side N q)
    (hb : nearBond R.params.side Y q ∈ θ.coreBonds) : OffsetInBox m q.1 := by
  have hc := GasSupport.parentBlock_mem_core_of_mem_coreBonds hb
  simp only [nearBond, parentBlock_fineSite P.box.side_odd Y q.1 q.2.1 hq.2] at hc
  obtain ⟨h₀, h0, e⟩ := P.core_mem_box _ hc
  have := eq_of_add_siteOfInt_eq P.box.groundsAgree.lt_extent hq.1 (offsetInBox_mono (by have := P.add_four_le; omega) h0) e
  rwa [this]
theorem bondMark_eq {q : NearBondIndex} (hq : IsNearIndex R.params.side N q) (hb : nearBond R.params.side Y q ∈
    θ.coreBonds) : bondMark R G.coarse (G.frameField (GasFamily.single θ s)) (nearBond R.params.side Y q) =
    bondMark R G'.coarse (G'.frameField (GasFamily.single θ' s')) (nearBond R.params.side Y' q) := by
  obtain ⟨h, o, i⟩ := q; have hm := P.offsetInBox_of_mem_coreBonds hq hb
  have ho : o ∈ centredCube R.params.side := hq.2; unfold bondMark
  have e2 : frameCoord R.params R.anchorRadius R.depth R.frameReach G.coarse (nearBond R.params.side Y (h, o, i)) =
      frameCoord R.params R.anchorRadius R.depth R.frameReach G'.coarse (nearBond R.params.side Y' (h, o, i)) :=
    P.frame_eq (offsetInBox_mono (by omega) hm) ho i
  rw [e2]; simp only [nearBond, P.chartCoord_eq (kk := h) hm ho i]
theorem mem_markedBonds_iff {q : NearBondIndex} (hq : IsNearIndex R.params.side N q) :
    nearBond R.params.side Y q ∈ markedBonds R G.cut ↔ nearBond R.params.side Y' q ∈ markedBonds R G'.cut := by
  exact BoxAgreement.markedBonds_iff_near P.box.side_odd P.box.two_le P.box.symm.two_le P.box.groundsAgree hq
theorem supportMarks_eq : G.supportMarks θ (G.frameField (GasFamily.single θ s)) =
    G'.supportMarks θ' (G'.frameField (GasFamily.single θ' s')) := by
  unfold GasGround.supportMarks; refine prod_common_indices (IsNearIndex R.params.side N) (nearBond R.params.side Y) (nearBond R.params.side Y')
    (fun _ _ ha hb e => SettingShifts.eq_of_nearBond_eq (R := R) P.box.side_odd P.box.groundsAgree.lt_extent ha hb e)
    (fun _ _ ha hb e => SettingShifts.eq_of_nearBond_eq (R := R) P.box.side_odd P.box.groundsAgree.lt_extent' ha hb e)
    (fun _ hb => exists_index_of_mem_coreBonds P.box.side_odd P.sameSupport.core_mem (Finset.mem_inter.mp hb).1)
    (fun _ hb => exists_index_of_mem_coreBonds P.box.side_odd P.sameSupport.core_mem' (Finset.mem_inter.mp hb).1)
    (fun q hq => by rw [Finset.mem_inter, Finset.mem_inter, P.coreBonds_iff q hq, P.mem_markedBonds_iff hq]) ?_
  intro q hq hb; have hm := P.bondMark_eq hq (Finset.mem_inter.mp hb).1
  exact if_congr (P.sameSupport.bad_iff q hq) (congrArg (1 - ·) hm) hm
theorem bondMark_ne_zero (hA : G.IsAllowed θ s) : ∀ b ∈ θ'.coreBonds ∩ markedBonds R G'.cut, b ∉ θ'.1 →
    bondMark R G'.coarse (G'.frameField (GasFamily.single θ' s')) b ≠ 0 := fun b hb hn => by
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hb
  obtain ⟨q, hq, rfl⟩ := exists_index_of_mem_coreBonds P.box.side_odd P.sameSupport.core_mem' h1
  have hs := (P.coreBonds_iff q hq).2 h1; rw [← P.bondMark_eq hq hs]
  exact hA.2.2.1 _ (Finset.mem_inter.mpr ⟨hs, (P.mem_markedBonds_iff hq).2 h2⟩)
    fun c => hn ((P.sameSupport.bad_iff q hq).1 c)
-- The three-block buffer covers every field used by the local kernel.
theorem baseUniformWeight_eq {h : Fin 4 → ℤ} (hh : OffsetInBox m h) : baseUniformWeight (G.frameField
    (GasFamily.single θ s)) (G.settingOf (GasFamily.single θ s)).bases (Y + siteOfInt h) = baseUniformWeight
    (G'.frameField (GasFamily.single θ' s')) (G'.settingOf (GasFamily.single θ' s')).bases (Y' + siteOfInt h) := by
  have hN : OffsetInBox N h := offsetInBox_mono (by have := P.add_four_le; omega) hh
  obtain ⟨o, ho, b0, b0'⟩ := P.settingsAgree.bases_match h hN
  have F := ClusterExpansionOfAStep.BlockCosts.fieldsAgreeNear_centre
    (Y := Y) (Y' := Y') (W := G.frameField (GasFamily.single θ s))
    (W' := G'.frameField (GasFamily.single θ' s')) P.box.side_odd hh (fun _ _ i hu ho => P.frameField_eq_box hu ho i)
  have lower : 16 ≤ n ∧ 16 ≤ n' := by
    have := P.deep; have := P.frameReach_pos
    have := P.box.groundsAgree.lt_extent
    have := P.box.groundsAgree.lt_extent'; omega
  obtain ⟨hcard, hmem⟩ := (P.kernelLocal R.params P.admissible n n' lower.1 lower.2 _ _ _ _ F).1
  have hm := hmem o ho
  rw [← ClusterExpansionOfAStep.BlockCosts.siteAtOffset_of_toTorusSite b0,
    ← ClusterExpansionOfAStep.BlockCosts.siteAtOffset_of_toTorusSite b0'] at hm
  exact if_congr hm (congrArg (fun k : ℕ => 1 / (k : ℝ)) hcard) rfl
theorem isAllowed (hA : G.IsAllowed θ s) : G'.IsAllowed θ' s' := by
  refine ⟨⟨P.thickening_subset_support hA, P.exists_hot_meets hA⟩, P.clusterFactor_ne_zero hA, P.bondMark_ne_zero hA,
    fun y hy => ?_⟩
  obtain ⟨h, hh, rfl⟩ := P.core_mem_box' y hy
  have hc₁ := (P.core_iff h (offsetInBox_mono (by have := P.add_four_le; omega) hh)).2 hy
  rw [← P.baseUniformWeight_eq hh]; exact hA.2.2.2 _ hc₁
theorem activity_eq (hA : G.IsAllowed θ s) : G.activity θ s = G'.activity θ' s' := by
  unfold GasGround.activity; rw [P.supportMarks_eq]; congr 1
  · congr 1
    have hd := P.ballsInBox_snd.mono (Finset.Subset.refl _) (show R.range ≤ 4 * R.range from by omega)
    exact prod_congruent_components P.box.refinedRadius_lt P.box.symm.refinedRadius_lt P.congruent_snd hd _ _
      (fun _ hK _ hK' r => P.clusterFactor_eq r hK hK')
  · have hm := P.add_four_le
    have hc : CongruentInBoxes θ.core θ'.core Y Y' m :=
      ⟨P.core_mem_box, P.core_mem_box', fun h hh => P.core_iff h (offsetInBox_mono (by omega) hh)⟩
    refine prod_congruent_sites (by have := P.box.groundsAgree.lt_extent; omega)
      (by have := P.box.groundsAgree.lt_extent'; omega) hc _ _ (fun h hh _ => P.baseUniformWeight_eq hh)
end TransferData
end InBoxTransfer
theorem StepSettings.SettingsAgreeAwayFromFrames.withFrames {R : StepSetup} {n n' k m : ℕ} [NeZero n] [NeZero n']
    {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n} {Y' : TorusSite n'}
    (hoff : SettingsAgreeAwayFromFrames s s' Y Y' m) (hfr : FrameLocality.FrameCoordLocal)
    (hfit : R.params.Admissible) (hm₀pos : 0 < R.frameReach) (hkm : k + R.frameReach ≤ m)
    (hside : 4 * R.frameReach + 5 < n) (hside' : 4 * R.frameReach + 5 < n') : SettingsAgreeNear s s' Y Y' k := by
  have hkm' : k ≤ m := by omega
  have near {q : NearBondIndex} (hq : IsNearIndex R.params.side k q) :=
    ClusterExpansionOfAStep.DeepCutoff.isNearIndex_mono hq hkm'
  refine ⟨⟨by have := hoff.lt_extent; omega, by have := hoff.lt_extent'; omega, ?_,
    fun q hq => hoff.free_iff q (near hq),
    fun q hq => hoff.fine_eq q (near hq),
    fun h o hh => hoff.support_iff h o (InBoxTransfer.offsetInBox_mono hkm' hh),
    fun h o hz hz' hh => hoff.labelling_eq h o hz hz' (InBoxTransfer.offsetInBox_mono hkm' hh),
    fun h hh => hoff.bases_match h (InBoxTransfer.offsetInBox_mono hkm' hh)⟩, ?_⟩
  · exact fun b hb => hoff.coarse_agree b ⟨InBoxTransfer.offsetInBox_mono hkm' hb.1,
      InBoxTransfer.offsetInBox_mono hkm' hb.2⟩
  · exact fun q hq _ => InBoxTransfer.frame_eq_of_coarse_agree (s := s) (s' := s')
      hoff.coarse_agree hfr hfit hm₀pos hkm hside hside' q hq
theorem StepSettings.SettingsAgreeAwayFromFrames.shrunkFrameWindow {R : StepSetup} {n n' m : ℕ} [NeZero n] [NeZero n']
    {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n} {Y' : TorusSite n'}
    (hoff : SettingsAgreeAwayFromFrames s s' Y Y' m) (hfr : FrameLocality.FrameCoordLocal)
    (hfit : R.params.Admissible) (hrlarge : 2 ^ 11 ≤ R.range) (hm : 16 * R.frameReach ≤ m) :
    SettingsAgreeNear s s' Y Y' (m - R.frameReach) ∧
      (R.range : ℝ) / (4 * R.params.side) ≤ ((m - R.frameReach : ℕ) : ℝ) := by
  have hpos : 0 < R.frameReach := Nat.div_pos hrlarge (by norm_num)
  refine ⟨hoff.withFrames hfr hfit hpos (by omega) (by have := hoff.lt_extent; omega)
    (by have := hoff.lt_extent'; omega), ?_⟩
  have hfloor : R.range < 2 ^ 11 * (R.frameReach + 1) := by
    unfold StepSetup.frameReach; simpa using Nat.lt_mul_div_succ R.range (show 0 < 2 ^ 11 by norm_num)
  have hfloor' : (R.range : ℝ) < 2 ^ 11 * ((R.frameReach : ℝ) + 1) := by exact_mod_cast hfloor
  have hone : (1 : ℝ) ≤ R.frameReach := by exact_mod_cast (show 1 ≤ R.frameReach from hpos)
  have hL : (2 : ℝ) ^ 16 ≤ R.params.side := by exact_mod_cast hfit.L_ge
  have hreal : (16 : ℝ) * R.frameReach ≤ m := by exact_mod_cast hm
  have hlen : (R.range : ℝ) / 2 ^ 12 ≤ (m : ℝ) - R.frameReach := by linarith
  rw [Nat.cast_sub (by omega : R.frameReach ≤ m)]
  exact (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ R.range by positivity) (by norm_num : (0 : ℝ) < 2 ^ 12)
    (by linarith : (2 : ℝ) ^ 12 ≤ 4 * R.params.side)).trans hlen
theorem InBoxTransfer.eventually_frame_bounds (T : RenormalizationStepParameters.ParameterAssignment)
    (hT : T.Admissible) : ∃ y₀ : ℝ, ∀ y, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → R.params.Admissible ∧
    2 ^ 20 * (R.params.side + 1) ≤ R.range ∧ 2 ≤ R.frameReach ∧ 16 * R.range ≤ R.params.side * R.frameReach := by
  obtain ⟨y₂, h₂⟩ := StepFloors.eventuallyAbove T hT (2 ^ 20 * ((T.side : ℝ) + 1)) 1 (by positivity) one_pos
  refine ⟨max y₂ T.floorMin, fun y hy R hR => ?_⟩
  obtain ⟨a₂, a₃⟩ := max_le_iff.mp hy; have hfit : R.params.Admissible := hR.params_admissible hT a₃
  have hr : 2 ^ 20 * (R.params.side + 1) ≤ R.range := by
    have := (h₂ R.coupling (a₂.trans hR.le_coupling)).range_ge
    show 2 ^ 20 * (R.params.side + 1) ≤ clusterRange R.coupling; exact hR.side_eq.symm ▸ (by exact_mod_cast this)
  have hL := hfit.L_ge; have hm₀ : R.frameReach = R.range / 2 ^ 11 := rfl
  have hm2 : 2 ≤ R.frameReach := by
    rw [hm₀]
    have : 2 ^ 20 ≤ R.range := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hr; omega
  refine ⟨hfit, hr, hm2, ?_⟩; exact le_trans (b := 2 ^ 16 * R.frameReach) (by omega) (Nat.mul_le_mul_right _ hL)
end YangMills.Construction
