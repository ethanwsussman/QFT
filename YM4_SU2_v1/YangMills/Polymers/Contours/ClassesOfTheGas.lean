import YangMills.Polymers.Contours.AZeroFactorKillsTheState
import YangMills.Polymers.Contours.ChartMarkMeasurability
import YangMills.Polymers.Contours.GroundsAndGas
open scoped Classical
namespace YangMills.Construction
open MeasureTheory TorusFields TorusLumps StepSettings StepCosts
variable {R : StepSetup} {n : ℕ}
namespace StepGas
variable [NeZero n] (G : GasGround R n)
def GasGround.Realizes (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side)))
    (ωt : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) : Prop :=
    coarseStateOf R G.cut W Yt ωt bad b = G.state ∧ IsHullState R.params R.range W Yt ∧ bad ⊆ markedBonds R G.cut ∧
      (open Classical in bad.image Prod.fst ∪ Yt) ⊆ attachedSites R.params.side R.range bad Yt G.cut ∧
      (∀ X ∈ chainComponents R.range Yt, R.clusterFactor (n * R.params.side) W Yt ωt X ≠ 0) ∧
      (∀ c ∈ markedBonds R G.cut, G.IsRecorded c →
        (open Classical in if c ∈ bad then 1 - bondMark R G.coarse W c else bondMark R G.coarse W c) ≠ 0) ∧
      baseLaw W b ≠ 0

-- The frame construction realizes the state with the ground data itself.
structure GasGround.IsCanonicalHot : Prop where
  isBlockSide : IsBlockTorusSide R.params n
  region_eq : G.region = Finset.univ \ thickening LumpContours.lumpRange (torusHotSites R.params G.coarse)
  cut_eq : G.cut = hotCoreSites R G.coarse
  isHull : IsHullState R.params R.nextRange G.coarse G.state.1
  factor_ne_zero : ∀ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X ≠ 0
  realized : G.Realizes G.groundSetting.fine G.groundSetting.support G.groundSetting.labelling
    G.recordedBad G.groundSetting.bases
def GasGround.IsCanonicalGround : Prop := G.IsColdCase ∨ G.IsCanonicalHot
theorem GasGround.IsCanonicalGround.situation {G : GasGround R n} (hG : G.IsCanonicalGround) :
    ∃ t, StepMarks.IsStepSituation R.params R.nextRange G.coarse G.region G.cut t := by
  rcases hG with h | h
  · exact ⟨_, Or.inr ⟨h.n₀_le, h.coarse_cold, h.region_eq, h.cut_eq, rfl⟩⟩
  · exact ⟨_, Or.inl ⟨h.isBlockSide, h.region_eq, h.cut_eq, rfl⟩⟩
theorem GasGround.canonical_side_le {G : GasGround R n} (hG : G.IsCanonicalGround) : R.params.n₀ ≤ n :=
  hG.elim (fun h => h.n₀_le) (fun h => h.isBlockSide.coarse_floor)
def GasGround.IsGasFamily (G : GasGround R n) (γ : GasFamily R n) : Prop :=
  (∀ θ, γ.Occupies θ → G.IsGasSupport θ) ∧ ∀ θ θ', γ.Occupies θ → γ.Occupies θ' → θ ≠ θ' → θ.FarApart θ'
structure GasGround.HasWeightAt (G : GasGround R n) (γ : GasFamily R n)
    (η : FreeCoords (G.settingOf γ).free) : Prop where
  coordNorm_lt : ∀ b, coordNorm (η b) < R.ballRadius
  isHull : IsHullState R.params R.range ((G.settingOf γ).field η) (G.settingOf γ).support
  factor_ne_zero : ∀ X ∈ chainComponents R.range (G.settingOf γ).support,
    R.clusterFactor (n * R.params.side) ((G.settingOf γ).field η) (G.settingOf γ).support
      (G.settingOf γ).labelling X ≠ 0
  baseLaw_ne_zero : baseLaw (R := R) ((G.settingOf γ).field η) (G.settingOf γ).bases ≠ 0
  bondMark_ne_zero : ∀ b ∈ chartBonds R.params.side n, b ∉ (G.settingOf γ).free → b ∉ (G.settingOf γ).bad →
    StepSettings.bondMark R G.coarse ((G.settingOf γ).field η) b ≠ 0

open BlockAverages
variable {n' : ℕ} [NeZero n']
structure SameSupportNear (θ : GasSupport R n) (θ' : GasSupport R n') (Y : TorusSite n) (Y' : TorusSite n')
    (m : ℕ) : Prop where
  core_mem : ∀ y ∈ θ.core, ∃ h, OffsetInBox m h ∧ y = Y + siteOfInt h
  core_mem' : ∀ y ∈ θ'.core, ∃ h, OffsetInBox m h ∧ y = Y' + siteOfInt h
  bad_iff : ∀ q, IsNearIndex R.params.side m q → (nearBond R.params.side Y q ∈ θ.1 ↔ nearBond R.params.side Y' q ∈ θ'.1)
  sites_iff : ∀ h o, OffsetInBox m h → o ∈ centredCube R.params.side →
    (fineSite R.params.side Y h o ∈ θ.2 ↔ fineSite R.params.side Y' h o ∈ θ'.2)
structure SameStateNear (θ : GasSupport R n) (θ' : GasSupport R n') (s : SupportState θ) (s' : SupportState θ')
    (Y : TorusSite n) (Y' : TorusSite n') (m : ℕ) : Prop where
  field_eq : ∀ q (hb : nearBond R.params.side Y q ∈ θ.coreBonds) (hb' : nearBond R.params.side Y' q ∈ θ'.coreBonds),
    IsNearIndex R.params.side m q → s.1 ⟨_, hb⟩ = s'.1 ⟨_, hb'⟩
  label_eq : ∀ h o (hz : fineSite R.params.side Y h o ∈ θ.2) (hz' : fineSite R.params.side Y' h o ∈ θ'.2),
    OffsetInBox m h → o ∈ centredCube R.params.side → s.2.1 ⟨_, hz⟩ = s'.2.1 ⟨_, hz'⟩
  base_eq : ∀ h (hy : Y + siteOfInt h ∈ θ.core) (hy' : Y' + siteOfInt h ∈ θ'.core), OffsetInBox m h →
    s.2.2 ⟨_, hy⟩ = s'.2.2 ⟨_, hy'⟩
end StepGas
open StepGas ColdStepAtMirrorFrames
noncomputable section
open BlockAverages LumpContours Dobrushin
section Families
variable [NeZero n]
section GasFamilies
theorem StepGas.GasSupport.mem_core {θ : GasSupport R n} {y : TorusSite n} :
    y ∈ θ.core ↔ ∃ p : TorusSite (n * R.params.side), parentBlock R.params.side p = y ∧
      ∃ z ∈ θ.sites, supDist p z ≤ 4 * R.range := ClusterExpansionOfAStep.mem_coreBlocks_iff_exists
theorem StepGas.GasSupport.parentBlock_mem_core {θ : GasSupport R n} {z : TorusSite (n * R.params.side)}
    (hz : z ∈ θ.sites) : parentBlock R.params.side z ∈ θ.core :=
  GasSupport.mem_core.mpr ⟨z, rfl, z, hz, by simp [supDist_self]⟩
theorem ClusterExpansionOfAStep.disjoint_coreBlocks {L r : ℕ} [NeZero L]
    {A B : Finset (TorusSite (n * L))} (h : ∀ a ∈ A, ∀ b ∈ B, 10 * r < supDist a b) (hr : L ≤ 2 * r) :
    Disjoint (coreBlocks L r A) (coreBlocks L r B) := Finset.disjoint_left.mpr fun _ hy hy' => by
  obtain ⟨p, hp, z, hz, hpz⟩ := ClusterExpansionOfAStep.mem_coreBlocks_iff_exists.mp hy
  obtain ⟨p', hp', z', hz', hpz'⟩ := ClusterExpansionOfAStep.mem_coreBlocks_iff_exists.mp hy'
  have h1 := h z hz z' hz'
  have h2 := BlockPlaces.sameParent_supDist_le (hp.trans hp'.symm)
  have h3 := supDist_via_pair z p p' z'; omega
theorem StepGas.GasSupport.FarApart.false_of_mem_cores {θ θ' : GasSupport R n} (h : θ.FarApart θ')
    (hr : R.params.side ≤ 2 * R.range) {y : TorusSite n} (hy : y ∈ θ.core) (hy' : y ∈ θ'.core) : False :=
  Finset.disjoint_left.mp (ClusterExpansionOfAStep.disjoint_coreBlocks
    (A := θ.sites) (B := θ'.sites) (r := R.range) h hr) hy hy'
def StepGas.GasFamily.CoresDisjoint (γ : GasFamily R n) : Prop :=
  ∀ θ θ', γ.Occupies θ → γ.Occupies θ' → ∀ y, y ∈ θ.core → y ∈ θ'.core → θ = θ'
def StepGas.GasFamily.insertClass (γ : GasFamily R n) (θ : GasSupport R n) (s : SupportState θ) : GasFamily R n :=
  Function.update γ θ (Sum.inr s)
variable {γ : GasFamily R n} {θ : GasSupport R n} {s : SupportState θ}
theorem StepGas.GasFamily.occupies_insertClass {θ' : GasSupport R n} :
    (γ.insertClass θ s).Occupies θ' ↔ θ' = θ ∨ γ.Occupies θ' := by
  rcases (open Classical in Decidable.em (θ' = θ)) with rfl | h
  · simp [GasFamily.insertClass, GasFamily.Occupies]
  · simp [GasFamily.insertClass, GasFamily.Occupies, h]
theorem StepGas.GasFamily.insertClass_apply_of_ne {θ' : GasSupport R n} (h : θ' ≠ θ) :
    (γ.insertClass θ s) θ' = γ θ' := by simp [GasFamily.insertClass, Function.update_of_ne h]
theorem StepGas.GasFamily.state_insertClass_self (h : (γ.insertClass θ s).Occupies θ) :
    (γ.insertClass θ s).state h = s := by simp [GasFamily.state, GasFamily.insertClass]
theorem StepGas.GasFamily.state_insertClass_of_ne {θ' : GasSupport R n} (hne : θ' ≠ θ)
    (h : (γ.insertClass θ s).Occupies θ') (h' : γ.Occupies θ') : (γ.insertClass θ s).state h = γ.state h' := by
  simp only [GasFamily.state]; congr 1; exact GasFamily.insertClass_apply_of_ne hne
namespace InBoxTransfer
theorem eq_inr_getRight {α : Type} (a : WithNone α) (h : a.isRight = true) : a = Sum.inr (a.getRight h) := by
  cases a with
  | inl u => simp at h
  | inr s => rfl
variable {γ' : GasFamily R n}
theorem eq_inr_state (h : γ.Occupies θ) : γ θ = Sum.inr (γ.state h) := eq_inr_getRight _ h
theorem exists_choose_congr {α : Type*} {p q : α → Prop} (hpq : p = q) (h : ∃ a, p a) (h' : ∃ a, q a) :
    h.choose = h'.choose := by subst hpq; rfl
theorem occupies_congr (e : γ θ = γ' θ) : γ.Occupies θ ↔ γ'.Occupies θ := by unfold GasFamily.Occupies; rw [e]
theorem readState_congr {α : Type} (P : GasSupport R n → Prop)
    (v : ∀ θ, SupportState θ → P θ → α) (h : ∀ θ, P θ → γ θ = γ' θ) : γ.readState P v = γ'.readState P v := by
  have hp : (fun θ => γ.Occupies θ ∧ P θ) = fun θ => γ'.Occupies θ ∧ P θ :=
    funext fun θ => propext (and_congr_left fun m => occupies_congr (h θ m))
  unfold GasFamily.readState; refine dite_congr (congrArg Exists hp) (fun hx' => ?_) (fun _ => rfl)
  have hx : ∃ θ, γ.Occupies θ ∧ P θ := (congrArg Exists hp).mpr hx'
  have key (i j : GasSupport R n) (hi : γ.Occupies i ∧ P i) (hj : γ'.Occupies j ∧ P j) (e : i = j) :
      v i (γ.state hi.1) hi.2 = v j (γ'.state hj.1) hj.2 := by
    subst j; rw [Sum.inr.inj ((eq_inr_state hi.1).symm.trans ((h i hi.2).trans (eq_inr_state hj.1)))]
  exact congrArg Sum.inr (key _ _ hx.choose_spec hx'.choose_spec (exists_choose_congr hp hx hx'))
theorem fieldAt_congr {b : TorusBond (n * R.params.side)}
    (h : ∀ θ : GasSupport R n, b ∈ θ.coreBonds → γ θ = γ' θ) : γ.fieldAt b = γ'.fieldAt b := by
  exact readState_congr (fun θ => b ∈ θ.coreBonds) (fun _ s m => s.1 ⟨b, m⟩) h
theorem baseAt_congr {y : TorusSite n}
    (h : ∀ θ : GasSupport R n, y ∈ θ.core → γ θ = γ' θ) : γ.baseAt y = γ'.baseAt y := by
  exact readState_congr (fun θ => y ∈ θ.core) (fun _ s m => s.2.2 ⟨y, m⟩) h
end InBoxTransfer
/- All three records have a unique source whenever their predicates force
membership in one common core block. -/
private theorem value_unique {α : Type} (hs : γ.CoresDisjoint) (P : GasSupport R n → Prop)
    (v : ∀ t, SupportState t → P t → α) (y : TorusSite n) (hy : ∀ t, P t → y ∈ t.core) (h : γ.Occupies θ) (hp : P θ)
    (hex : ∃ t, γ.Occupies t ∧ P t) : v _ (γ.state hex.choose_spec.1) hex.choose_spec.2 = v θ (γ.state h) hp := by
  have e := hs _ _ hex.choose_spec.1 h y (hy _ hex.choose_spec.2) (hy _ hp)
  subst θ; rfl
theorem StepGas.GasSupport.parentBlock_mem_core_of_mem_coreBonds {θ' : GasSupport R n}
    {b : TorusBond (n * R.params.side)} (hb : b ∈ θ'.coreBonds) :
    parentBlock R.params.side b.1 ∈ θ'.core := (Finset.mem_filter.mp hb).2.1
theorem StepGas.GasSupport.parentBlock_mem_core_of_mem_sites {θ' : GasSupport R n}
    {z : TorusSite (n * R.params.side)} (hz : z ∈ θ'.2) : parentBlock R.params.side z ∈ θ'.core :=
  GasSupport.parentBlock_mem_core (Finset.mem_union_right _ hz)
theorem StepGas.GasFamily.CoresDisjoint.insertClass (hs : γ.CoresDisjoint)
    (hc : ∀ θ', γ.Occupies θ' → ∀ y, y ∈ θ.core → y ∈ θ'.core → False) :
    (γ.insertClass θ s).CoresDisjoint := fun θ₁ θ₂ h₁ h₂ y hy₁ hy₂ => by
  rcases GasFamily.occupies_insertClass.mp h₁ with e₁ | g₁
  · rcases GasFamily.occupies_insertClass.mp h₂ with e₂ | g₂
    · rw [e₁, e₂]
    · exact (hc _ g₂ y (e₁ ▸ hy₁) hy₂).elim
  · rcases GasFamily.occupies_insertClass.mp h₂ with e₂ | g₂
    · exact (hc _ g₁ y (e₂ ▸ hy₂) hy₁).elim
    · exact hs _ _ g₁ g₂ y hy₁ hy₂
namespace BoxAgreement
theorem fieldAt_eq_of_mem_coreBonds {γ : GasFamily R n} (hs : γ.CoresDisjoint) {θ : GasSupport R n} (h : γ.Occupies θ)
    {b : TorusBond (n * R.params.side)} (hb : b ∈ θ.coreBonds) : γ.fieldAt b = Sum.inr ((γ.state h).1 ⟨b, hb⟩) := by
  have hex : ∃ θ, γ.Occupies θ ∧ b ∈ θ.coreBonds := ⟨θ, h, hb⟩
  unfold GasFamily.fieldAt GasFamily.readState; rw [dite_eq_left hex]
  exact congrArg Sum.inr (value_unique hs (fun t => b ∈ t.coreBonds) (fun _ a m => a.1 ⟨b, m⟩)
    _ (fun _ hb => GasSupport.parentBlock_mem_core_of_mem_coreBonds hb) h hb hex)
theorem fieldAt_eq_inl_iff {γ : GasFamily R n} {b : TorusBond (n * R.params.side)} :
    γ.fieldAt b = Sum.inl () ↔ ¬ ∃ θ, γ.Occupies θ ∧ b ∈ θ.coreBonds := by
  unfold GasFamily.fieldAt GasFamily.readState
  split <;> rename_i h <;> simp [h]
theorem fieldAt_eq_inl_of_forall_not_mem {γ : GasFamily R n} {b : TorusBond (n * R.params.side)} (h : ∀ θ,
    γ.Occupies θ → b ∉ θ.coreBonds) : γ.fieldAt b = Sum.inl () := fieldAt_eq_inl_iff.mpr fun ⟨θ, h1, h2⟩ => h θ h1 h2
theorem baseAt_eq_of_mem_core {γ : GasFamily R n} (hs : γ.CoresDisjoint) {θ : GasSupport R n}
    (h : γ.Occupies θ) {y : TorusSite n} (hy : y ∈ θ.core) : γ.baseAt y = Sum.inr ((γ.state h).2.2 ⟨y, hy⟩) := by
  have hex : ∃ θ, γ.Occupies θ ∧ y ∈ θ.core := ⟨θ, h, hy⟩
  unfold GasFamily.baseAt GasFamily.readState; rw [dif_pos hex]
  exact congrArg Sum.inr (value_unique hs (fun t => y ∈ t.core) (fun _ a m => a.2.2 ⟨y, m⟩) y (fun _ h => h) h hy hex)
theorem baseAt_eq_inl_of_forall_not_mem {γ : GasFamily R n} {y : TorusSite n}
    (h : ∀ θ, γ.Occupies θ → y ∉ θ.core) : γ.baseAt y = Sum.inl () := by
  unfold GasFamily.baseAt GasFamily.readState; rw [dif_neg]
  exact fun ⟨θ, h1, h2⟩ => h θ h1 h2
end BoxAgreement
theorem InBoxTransfer.not_occupies_empty : ¬ (GasFamily.empty : GasFamily R n).Occupies θ := by
  simp [GasFamily.Occupies, GasFamily.empty]
namespace ClusterExpansionOfAStep.BlockActivityMeasurability
theorem fieldAt_empty (b : TorusBond (n * R.params.side)) : (GasFamily.empty : GasFamily R n).fieldAt b = Sum.inl () :=
  BoxAgreement.fieldAt_eq_inl_of_forall_not_mem fun _ h => (InBoxTransfer.not_occupies_empty h).elim
theorem baseAt_empty (y : TorusSite n) : (GasFamily.empty : GasFamily R n).baseAt y = Sum.inl () :=
  BoxAgreement.baseAt_eq_inl_of_forall_not_mem fun _ h => (InBoxTransfer.not_occupies_empty h).elim
end ClusterExpansionOfAStep.BlockActivityMeasurability

theorem StepGas.GasFamily.fieldAt_insertClass (hs : γ.CoresDisjoint)
    (hc : ∀ θ', γ.Occupies θ' → ∀ y, y ∈ θ.core → y ∈ θ'.core → False) (b : TorusBond (n * R.params.side)) :
    (γ.insertClass θ s).fieldAt b =
      if h : b ∈ θ.coreBonds then Sum.inr (s.1 ⟨b, h⟩) else γ.fieldAt b :=
  by
    split_ifs with h
    · have ho : (γ.insertClass θ s).Occupies θ := GasFamily.occupies_insertClass.mpr (Or.inl rfl)
      rw [BoxAgreement.fieldAt_eq_of_mem_coreBonds (hs.insertClass hc) ho h, GasFamily.state_insertClass_self]
    exact InBoxTransfer.fieldAt_congr fun t ht => GasFamily.insertClass_apply_of_ne fun e => h (e ▸ ht)
theorem StepGas.GasFamily.sites_insertClass : (γ.insertClass θ s).sites = γ.sites ∪ θ.2 := by
  ext z; simp [GasFamily.sites, GasFamily.occupies_insertClass, or_and_right, exists_or, or_comm]
theorem StepGas.GasFamily.labelAt_eq_of_mem (γ' : GasFamily R n) (hs : γ'.CoresDisjoint)
    {z : TorusSite (n * R.params.side)} (h : z ∈ γ'.sites)
    {θ' : GasSupport R n} (hθ : γ'.Occupies θ') (hz : z ∈ θ'.2) : γ'.labelAt h = (γ'.state hθ).2.1 ⟨z, hz⟩ := by
  exact value_unique hs (fun t => z ∈ t.2) (fun _ a m => a.2.1 ⟨z, m⟩)
    _ (fun _ hz => GasSupport.parentBlock_mem_core_of_mem_sites hz) hθ hz (GasFamily.exists_of_mem_sites h)
theorem StepGas.GasFamily.baseAt_insertClass (hs : γ.CoresDisjoint)
    (hc : ∀ θ', γ.Occupies θ' → ∀ y, y ∈ θ.core → y ∈ θ'.core → False) (y : TorusSite n) :
    (γ.insertClass θ s).baseAt y = if h : y ∈ θ.core then Sum.inr (s.2.2 ⟨y, h⟩) else γ.baseAt y :=
  by
    split_ifs with h
    · have ho : (γ.insertClass θ s).Occupies θ := GasFamily.occupies_insertClass.mpr (Or.inl rfl)
      rw [BoxAgreement.baseAt_eq_of_mem_core (hs.insertClass hc) ho h, GasFamily.state_insertClass_self]
    exact InBoxTransfer.baseAt_congr fun t ht => GasFamily.insertClass_apply_of_ne fun e => h (e ▸ ht)
end GasFamilies
section FrameField
def StepSettings.frameField (R : StepSetup) (free : Finset (TorusBond (n * R.params.side)))
    (V : TorusField n) (B : TorusField (n * R.params.side)) : TorusField (n * R.params.side) :=
  open Classical in fun x i =>
    if (x, i) ∈ free then
      (gaugeAt (R := R) B x)⁻¹ * (if IsCrossingBond (F := stepBlockFrame R.params.side n)
            (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i)
          then expUnit (frameCoord R.params R.anchorRadius R.depth R.frameReach V (x, i) + toImaginary 0) *
            V (parentBlock R.params.side x) i
          else expUnit (frameCoord R.params R.anchorRadius R.depth R.frameReach V (x, i) + toImaginary 0)) *
        gaugeAt (R := R) B (x + TorusFields.unitStep (n * R.params.side) i)
    else B x i
omit [NeZero n]
theorem StepSettings.ChartSetting.field_zero (c : ChartSetting R n) :
    c.field 0 = frameField R c.free c.coarse c.fine := by
  funext x i; unfold ChartSetting.field frameField
  if h : (x, i) ∈ c.free then ?pos else simp only [dif_neg h, if_neg h]
  · simp only [dif_pos h, if_pos h]; rfl
theorem StepSettings.continuous_gaugeAt (x : TorusSite (n * R.params.side)) : Continuous fun B : TorusField
    (n * R.params.side) => gaugeAt (R := R) B x := BlockAverages.pathHolonomy_continuous_of_links
    (readAtLevel (stepBlockFrame R.params.side n) 0) (fun _ _ => continuous_apply_apply _ _) _ _
theorem StepSettings.continuous_frameField (free : Finset (TorusBond (n * R.params.side))) (V : TorusField n) :
    Continuous (frameField R free V) := continuous_pi fun x => continuous_pi fun i => by
  unfold frameField; by_cases h : (x, i) ∈ free
  · simp only [if_pos h]; exact ((continuous_gaugeAt x).inv.mul continuous_const).mul (continuous_gaugeAt _)
  · simp only [if_neg h]; exact continuous_apply_apply x i
end FrameField
section FamilySettings
variable (G : GasGround R n) {γ : GasFamily R n} {θ : GasSupport R n}
def StepGas.GasGround.baseWithClass (G : GasGround R n) (γ : GasFamily R n) (θ : GasSupport R n)
    (a : θ.coreBonds → UnitQuaternion) : TorusField (n * R.params.side) :=
  fun x i => if h : (x, i) ∈ θ.coreBonds then a ⟨(x, i), h⟩ else (G.settingWithFamily γ).fine x i
theorem StepGas.continuous_baseWithClass : Continuous (G.baseWithClass γ θ) := by
  refine continuous_pi fun x => continuous_pi fun i => ?_
  unfold GasGround.baseWithClass; split_ifs
  · exact continuous_apply _
  · exact continuous_const
variable (s : SupportState θ)
variable (hs : γ.CoresDisjoint) (hc : ∀ θ', γ.Occupies θ' → ∀ y, y ∈ θ.core → y ∈ θ'.core → False)
include hs hc
theorem StepGas.GasGround.settingWithFamily_fine_insertClass :
    (G.settingWithFamily (γ.insertClass θ s)).fine = G.baseWithClass γ θ s.1 := by
  funext x i
  simp only [GasGround.baseWithClass, GasGround.settingWithFamily, GasFamily.fieldAt_insertClass (s := s) hs hc]
  split_ifs <;> rfl
theorem StepGas.GasGround.settingWithFamily_free_insertClass : (G.settingWithFamily (γ.insertClass θ s)).free =
      (G.settingWithFamily γ).free.filter fun b => b ∉ θ.coreBonds := by
  ext b
  show b ∈ G.freeBonds.filter (fun b => (γ.insertClass θ s).fieldAt b = Sum.inl ()) ↔
    b ∈ (G.freeBonds.filter fun b => γ.fieldAt b = Sum.inl ()).filter fun b => b ∉ θ.coreBonds
  simp only [Finset.mem_filter, GasFamily.fieldAt_insertClass (s := s) hs hc b]
  by_cases hb : b ∈ θ.coreBonds <;> simp [hb]
end FamilySettings
-- Neighbourhoods
def StepSettings.ChartSetting.densityNear (c : ChartSetting R n) (X : Finset (TorusSite (n * R.params.side))) : ℝ :=
  ∑ y ∈ TorusLumps.nearSites R.range X, R.siteDensity (n * R.params.side) y (c.field 0) c.support c.labelling
def TorusLumps.hotLumpsWithin (ℓ : StepParameters) (W : TorusField (n * ℓ.side)) (X : Finset
    (TorusSite (n * ℓ.side))) : Finset (Finset (TorusSite (n * ℓ.side))) := (torusHotLumps ℓ W).filter (· ⊆ X)
variable (G : GasGround R n)
theorem StepGas.GasGround.familyOf_update (σ : G.Config) (i : G.GasSpin) (v : G.SpinState i) :
    G.familyOf (Function.update σ i (Sum.inr v)) = (G.familyOf σ).insertClass i.1 v.1 := funext fun θ => by
  open Classical in rcases Decidable.em (θ = i.1) with rfl | h
  · have : (⟨i.1, i.2⟩ : G.GasSpin) = i := rfl
    simp [GasGround.familyOf, GasFamily.insertClass, i.2]
  · rw [GasFamily.insertClass_apply_of_ne (γ := G.familyOf σ) (s := v.1) h]
    unfold GasGround.familyOf
    if hθ : G.IsGasSupport θ then ?pos else simp only [dif_neg hθ]
    · have hi : (⟨θ, hθ⟩ : G.GasSpin) ≠ i := fun e => h (congrArg Subtype.val e)
      simp only [dif_pos hθ, Function.update_of_ne hi]
theorem StepGas.GasGround.occupiedSpinState {σ : G.Config} {θ : GasSupport R n} (h : (G.familyOf σ).Occupies θ) :
    ∃ (hs : G.IsGasSupport θ) (s : G.SpinState ⟨θ, hs⟩), σ ⟨θ, hs⟩ = Sum.inr s ∧ G.familyOf σ θ = Sum.inr s.1 := by
  unfold GasFamily.Occupies GasGround.familyOf at h; by_cases hs : G.IsGasSupport θ
  · rw [dif_pos hs] at h
    cases hv : σ ⟨θ, hs⟩ with
    | inl u => simp [hv] at h
    | inr s => exact ⟨hs, s, hv, by simp [GasGround.familyOf, hs, hv]⟩
  · simp [hs] at h
theorem StepGas.GasGround.exists_spin_of_occupies {σ : G.Config} {θ : GasSupport R n}
    (h : (G.familyOf σ).Occupies θ) : ∃ j : G.GasSpin, j.1 = θ ∧ σ j ≠ Sum.inl () := by
  obtain ⟨hs, s, hσ, -⟩ := G.occupiedSpinState h; exact ⟨⟨θ, hs⟩, rfl, by simp [hσ]⟩
theorem StepGas.GasGround.exists_spinLabel_eq_labelAt {σ : G.Config} {y : TorusSite (n * R.params.side)}
    (hy : y ∈ (G.familyOf σ).sites) : ∃ (i : G.GasSpin) (s : G.SpinState i) (hi : y ∈ i.1.2),
      σ i = Sum.inr s ∧ (G.familyOf σ).labelAt hy = s.1.2.1 ⟨y, hi⟩ := by
  let θ := (GasFamily.exists_of_mem_sites hy).choose
  obtain ⟨ho, hθ⟩ := (GasFamily.exists_of_mem_sites hy).choose_spec; change (G.familyOf σ).Occupies θ at ho
  obtain ⟨hs, s, e, eq⟩ := G.occupiedSpinState ho
  have state_eq : (G.familyOf σ).state ho = s.1 := by simp [GasFamily.state, eq]
  refine ⟨⟨θ, hs⟩, s, hθ, e, ?_⟩
  change ((G.familyOf σ).state ho).2.1 ⟨y, hθ⟩ = _; rw [state_eq]
theorem ClusterExpansionOfAStep.SharedGasSettings.isGasFamily_familyOf {p : ℕ} [NeZero p] {H : GasGround R p} {σ : H.Config}
    (hadm : H.pairConstraint.IsAdmissible σ) : H.IsGasFamily (H.familyOf σ) := by
  refine ⟨fun θ h => ?_, fun θ θ' h h' hne => ?_⟩
  · obtain ⟨j, rfl, _⟩ := H.exists_spin_of_occupies h; exact j.2
  · obtain ⟨j, rfl, hj⟩ := H.exists_spin_of_occupies h; obtain ⟨j', rfl, hj'⟩ := H.exists_spin_of_occupies h'
    rcases hadm j j' (show j ≠ j' from fun e => hne (congrArg Subtype.val e)) with e | e | e
    · exact absurd e hj
    · exact absurd e hj'
    · exact e
theorem StepGas.GasGround.coresDisjoint_familyOf {σ : G.Config} (hadm : G.pairConstraint.IsAdmissible σ)
    (hr : R.params.side ≤ 2 * R.range) : (G.familyOf σ).CoresDisjoint := fun θ θ' h h' y hy hy' => by
  by_contra hne
  exact ((ClusterExpansionOfAStep.SharedGasSettings.isGasFamily_familyOf (H := G) hadm).2 θ θ' h h' hne).false_of_mem_cores hr hy hy'
end Families
variable {n' : ℕ} [NeZero n] [NeZero n']
namespace StepGas
structure GasGround.IsInnerSpin (G : GasGround R n) (Y : TorusSite n) (m : ℕ) (A : Finset (TorusSite n))
    (i : G.GasSpin) : Prop where
  not_touches : ¬ i.1.Touches A
  core_near : ∀ y ∈ i.1.core, ∃ h, OffsetInBox m h ∧ y = Y + siteOfInt h
abbrev GasGround.InnerSpin (G : GasGround R n) (Y : TorusSite n) (m : ℕ) (A : Finset (TorusSite n)) : Type :=
  {i : G.GasSpin // G.IsInnerSpin Y m A i}
def GasGround.occupied (G : GasGround R n) (i : G.GasSpin) (s : G.SpinState i) : G.SpinValue i := Sum.inr s
set_option genSizeOf false in
set_option genInjectivity false in
structure SharedInnerGas (G : GasGround R n) (G' : GasGround R n') (Y : TorusSite n) (Y' : TorusSite n') (N m : ℕ)
    (A : Finset (TorusSite n)) (A' : Finset (TorusSite n')) where
  spinEquiv : G.InnerSpin Y m A ≃ G'.InnerSpin Y' m A'
  valueEquiv : ∀ j : G.InnerSpin Y m A, G.SpinValue j.1 ≃ᵐ G'.SpinValue (spinEquiv j).1
  sameSupport : ∀ j : G.InnerSpin Y m A, SameSupportNear j.1.1 (spinEquiv j).1.1 Y Y' N
  core_iff : ∀ (j : G.InnerSpin Y m A) h, OffsetInBox N h →
    (Y + siteOfInt h ∈ j.1.1.core ↔ Y' + siteOfInt h ∈ (spinEquiv j).1.1.core)
  meets_iff : ∀ j : G.InnerSpin Y m A, j.1.1.Meets Y ↔ (spinEquiv j).1.1.Meets Y'
  unitCount_eq : ∀ j : G.InnerSpin Y m A,
    supportUnitCount R.params.side R.range j.1.1 = supportUnitCount R.params.side R.range (spinEquiv j).1.1
  map_vacant : ∀ j : G.InnerSpin Y m A,
    valueEquiv j (Sum.inl () : G.SpinValue j.1) = (Sum.inl () : G'.SpinValue (spinEquiv j).1)
  map_occupied : ∀ (j : G.InnerSpin Y m A) (s : G.SpinState j.1), ∃ s' : G'.SpinState (spinEquiv j).1,
    valueEquiv j (G.occupied j.1 s) = G'.occupied (spinEquiv j).1 s' ∧
      SameStateNear j.1.1 (spinEquiv j).1.1 s.1 s'.1 Y Y' N
  farApart_iff : ∀ j j' : G.InnerSpin Y m A, j ≠ j' →
    (j.1.1.FarApart j'.1.1 ↔ (spinEquiv j).1.1.FarApart (spinEquiv j').1.1)
  measurePreserving : ∀ j : G.InnerSpin Y m A,
    MeasurePreserving (valueEquiv j) (withNoneMeasure (G.spinStateMeasure j.1))
      (withNoneMeasure (G'.spinStateMeasure (spinEquiv j).1))
variable {G : GasGround R n} {G' : GasGround R n'} {Y : TorusSite n} {Y' : TorusSite n'} {N m : ℕ}
  {A : Finset (TorusSite n)} {A' : Finset (TorusSite n')}
abbrev SharedInnerGas.Config (_ : SharedInnerGas G G' Y Y' N m A A') : Type := ∀ j : G.InnerSpin Y m A, G.SpinValue j.1
def SharedInnerGas.extendFirst (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) : G.Config :=
  G.pairConstraint.embedConfig Subtype.val (fun _ s => s) τ
def SharedInnerGas.extendSecond (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) : G'.Config :=
  G'.pairConstraint.embedConfig (fun j => (g.spinEquiv j).1) (fun j => g.valueEquiv j) τ
def GasGround.coreOffsets (G : GasGround R n) (Y : TorusSite n) (m : ℕ) (i : G.GasSpin) : Finset (Fin 4 → ℤ) :=
  open Classical in
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(m : ℤ)) (m : ℤ)).filter fun h => Y + siteOfInt h ∈ i.1.core
end StepGas
namespace ClusterExpansionOfAStep.SharedGasSettings
variable {G : GasGround R n} {G' : GasGround R n'} {Y : TorusSite n} {Y' : TorusSite n'} {N m : ℕ}
  {A : Finset (TorusSite n)} {A' : Finset (TorusSite n')}
theorem extendSecond_index_injective (g : SharedInnerGas G G' Y Y' N m A A') :
    Function.Injective fun j => (g.spinEquiv j).1 := Subtype.val_injective.comp g.spinEquiv.injective
theorem extendFirst_apply (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) (j : G.InnerSpin Y m A) :
    g.extendFirst τ j.1 = τ j :=
  Dobrushin.PairConstraint.embedConfig_apply G.pairConstraint (fun _ s => s) Subtype.val_injective τ j
theorem extendSecond_apply (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) (j : G.InnerSpin Y m A) :
    g.extendSecond τ (g.spinEquiv j).1 = g.valueEquiv j (τ j) :=
  Dobrushin.PairConstraint.embedConfig_apply G'.pairConstraint (e := fun j => (g.spinEquiv j).1) (fun j => g.valueEquiv j)
    (extendSecond_index_injective g) τ j
theorem extendFirst_of_not_inner (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) {i : G.GasSpin}
    (h : ¬ G.IsInnerSpin Y m A i) : g.extendFirst τ i = Sum.inl () :=
  Dobrushin.PairConstraint.embedConfig_of_not_mem_range G.pairConstraint (fun _ s => s) τ fun j hj => h (hj ▸ j.2)
theorem extendSecond_of_forall_ne (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) {i : G'.GasSpin}
    (h : ∀ j : G.InnerSpin Y m A, (g.spinEquiv j).1 ≠ i) : g.extendSecond τ i = Sum.inl () :=
  Dobrushin.PairConstraint.embedConfig_of_not_mem_range G'.pairConstraint (e := fun j => (g.spinEquiv j).1) (fun j => g.valueEquiv j) τ h
theorem extendFirst_eq_allVacant (g : SharedInnerGas G G' Y Y' N m A A') {τ : g.Config}
    (h : ∀ j, τ j = Sum.inl ()) : g.extendFirst τ = G.allVacant :=
  PairConstraint.embedConfig_eq_vacant G.pairConstraint (fun _ s => s) Subtype.val_injective τ h
theorem extendSecond_eq_allVacant (g : SharedInnerGas G G' Y Y' N m A A') {τ : g.Config}
    (h : ∀ j, τ j = Sum.inl ()) : g.extendSecond τ = G'.allVacant :=
  PairConstraint.embedConfig_eq_vacant G'.pairConstraint (fun j => g.valueEquiv j)
    (extendSecond_index_injective g) τ (fun j => (congrArg (g.valueEquiv j) (h j)).trans (g.map_vacant j))
theorem valueEquiv_eq_inl_iff (g : SharedInnerGas G G' Y Y' N m A A') (j : G.InnerSpin Y m A)
    {s : G.SpinValue j.1} : g.valueEquiv j s = Sum.inl () ↔ s = Sum.inl () := by
  rw [← g.map_vacant j, (g.valueEquiv j).injective.eq_iff]
def innerConstraint (G : GasGround R n) (Y : TorusSite n) (m : ℕ) (A : Finset (TorusSite n)) :
    PairConstraint (fun j : G.InnerSpin Y m A => G.SpinValue j.1) where
  vacant _ := Sum.inl ()
  compatible i j s t := s = Sum.inl () ∨ t = Sum.inl () ∨ i.1.1.FarApart j.1.1
  compatible_symm i j := G.pairConstraint.compatible_symm i.1 j.1
  vacant_compatible i j := G.pairConstraint.vacant_compatible i.1 j.1
def IsCompatible (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) : Prop :=
  ∀ j j' : G.InnerSpin Y m A, j ≠ j' → τ j = Sum.inl () ∨ τ j' = Sum.inl () ∨ j.1.1.FarApart j'.1.1
private theorem admissible_extendFirst_iff_isCompatible (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) :
    G.pairConstraint.IsAdmissible (g.extendFirst τ) ↔ IsCompatible g τ :=
  PairConstraint.isAdmissible_embedConfig_iff G.pairConstraint (innerConstraint G Y m A)
    (fun _ s => s) Subtype.val_injective (fun _ _ _ _ _ => Iff.rfl) τ
theorem isCompatible_of_admissible (g : SharedInnerGas G G' Y Y' N m A A') {τ : g.Config}
    (h : G.pairConstraint.IsAdmissible (g.extendFirst τ)) : IsCompatible g τ :=
  (admissible_extendFirst_iff_isCompatible g τ).mp h
theorem admissible_extendFirst (g : SharedInnerGas G G' Y Y' N m A A') {τ : g.Config} (hτ : IsCompatible g τ) :
    G.pairConstraint.IsAdmissible (g.extendFirst τ) := (admissible_extendFirst_iff_isCompatible g τ).mpr hτ
theorem admissible_extendSecond (g : SharedInnerGas G G' Y Y' N m A A') {τ : g.Config} (hτ : IsCompatible g τ) :
    G'.pairConstraint.IsAdmissible (g.extendSecond τ) :=
  (PairConstraint.isAdmissible_embedConfig_iff G'.pairConstraint (innerConstraint G Y m A)
    (fun j => g.valueEquiv j) (extendSecond_index_injective g)
    (fun j j' _ _ h => or_congr (valueEquiv_eq_inl_iff g j).symm
      (or_congr (valueEquiv_eq_inl_iff g j').symm (g.farApart_iff j j' h))) τ).mpr hτ
end ClusterExpansionOfAStep.SharedGasSettings
end
namespace StepGas
def ActivityIsMeasurable : Prop := ∀ (R : StepSetup), R.params.Admissible → R.HasExpansions →
    IsCutoff R.ballRadius R.barrierFn → ∀ (n : ℕ) [NeZero n] (G : GasGround R n) (i : G.GasSpin),
    G.IsCanonicalGround → Measurable fun v : G.SpinState i => G.activity i.1 v.1
noncomputable section
open BlockAverages
variable [NeZero n] (G : GasGround R n)
section Insertion
variable (γ : GasFamily R n) (θ : GasSupport R n)
def GasGround.freeInsert : Finset (TorusBond (n * R.params.side)) :=
  (G.settingWithFamily γ).free.filter fun b => b ∉ θ.coreBonds
def GasGround.frameWithClass (a : θ.coreBonds → UnitQuaternion) : TorusField (n * R.params.side) :=
  StepSettings.frameField R (G.freeInsert γ θ) G.coarse (G.baseWithClass γ θ a)
def GasGround.sitesInsert : Finset (TorusSite (n * R.params.side)) := G.recordedSites ∪ (γ.sites ∪ θ.2)
theorem GasGround.mem_support_of_mem_sitesInsert {z : TorusSite (n * R.params.side)}
    (hz : z ∈ G.sitesInsert γ θ) (h : z ∉ θ.2) : z ∈ (G.settingWithFamily γ).support := by
  show z ∈ G.recordedSites ∪ γ.sites
  simp only [GasGround.sitesInsert, Finset.mem_union] at hz ⊢; tauto
def GasGround.labelsInsert (ν : θ.2 → R.labels.Ω) (z : G.sitesInsert γ θ) : R.labels.Ω :=
  if h : z.1 ∈ θ.2 then ν ⟨z.1, h⟩
  else (G.settingWithFamily γ).labelling ⟨z.1, G.mem_support_of_mem_sitesInsert γ θ z.2 h⟩
theorem GasGround.measurable_labelsInsert : Measurable (G.labelsInsert γ θ) := by
  refine measurable_pi_iff.mpr fun z => ?_; unfold GasGround.labelsInsert; split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const
variable {γ θ}
variable (s : SupportState θ)
theorem GasGround.frameWithClass_of_mem {a : θ.coreBonds → UnitQuaternion}
    {b : TorusBond (n * R.params.side)} (h : b ∈ θ.coreBonds) : G.frameWithClass γ θ a b.1 b.2 = a ⟨b, h⟩ := by
  have hb : b ∉ G.freeInsert γ θ := fun e => (Finset.mem_filter.mp e).2 h
  simp only [GasGround.frameWithClass, StepSettings.frameField, GasGround.baseWithClass, if_neg hb, dif_pos h]
theorem GasGround.frameField_insertClass (hs : γ.CoresDisjoint) (hc : ∀ θ', γ.Occupies θ' → ∀ y,
    y ∈ θ.core → y ∈ θ'.core → False) : G.frameField (γ.insertClass θ s) = G.frameWithClass γ θ s.1 := by
  show (G.settingWithFamily (γ.insertClass θ s)).field 0 = _
  rw [ChartSetting.field_zero, G.settingWithFamily_free_insertClass s hs hc, G.settingWithFamily_fine_insertClass s hs hc]
  rfl
theorem GasGround.support_settingOf_insertClass : (G.settingOf (γ.insertClass θ s)).support = G.sitesInsert γ θ := by
  show G.recordedSites ∪ (γ.insertClass θ s).sites = _; rw [GasFamily.sites_insertClass]; rfl
theorem GasGround.labelling_settingOf_insertClass (hs : γ.CoresDisjoint)
    (hc : ∀ θ', γ.Occupies θ' → ∀ y, y ∈ θ.core → y ∈ θ'.core → False) (z : TorusSite (n * R.params.side))
    (hz : z ∈ (G.settingOf (γ.insertClass θ s)).support) (hz' : z ∈ G.sitesInsert γ θ) :
    (G.settingOf (γ.insertClass θ s)).labelling ⟨z, hz⟩ = G.labelsInsert γ θ s.2.1 ⟨z, hz'⟩ := by
  have hs' : (γ.insertClass θ s).CoresDisjoint := hs.insertClass hc
  have hself : (γ.insertClass θ s).Occupies θ := GasFamily.occupies_insertClass.mpr (Or.inl rfl)
  show (if h : z ∈ (γ.insertClass θ s).sites then (γ.insertClass θ s).labelAt h else
    G.recordedLabel ⟨z, (Finset.mem_union.mp hz).resolve_right h⟩) = _
  unfold GasGround.labelsInsert; by_cases hθ : z ∈ θ.2
  · have hzs : z ∈ (γ.insertClass θ s).sites := by
      rw [GasFamily.sites_insertClass]; exact Finset.mem_union_right _ hθ
    rw [dif_pos hzs, GasFamily.labelAt_eq_of_mem _ hs' hzs hself hθ, GasFamily.state_insertClass_self]
    simp only [dif_pos hθ]
  · simp only [dif_neg hθ]
    show _ = (if h : z ∈ γ.sites then γ.labelAt h else
      G.recordedLabel ⟨z, (Finset.mem_union.mp (G.mem_support_of_mem_sitesInsert γ θ hz' hθ)).resolve_right h⟩)
    by_cases hzγ : z ∈ γ.sites
    · have hzs : z ∈ (γ.insertClass θ s).sites := by
        rw [GasFamily.sites_insertClass]; exact Finset.mem_union_left _ hzγ
      rw [dif_pos hzs, dif_pos hzγ]
      obtain ⟨θ', hh, hzθ⟩ := GasFamily.exists_of_mem_sites hzγ; have hne : θ' ≠ θ := fun e => hθ (e ▸ hzθ)
      have hh' : (γ.insertClass θ s).Occupies θ' := GasFamily.occupies_insertClass.mpr (Or.inr hh)
      rw [GasFamily.labelAt_eq_of_mem _ hs' hzs hh' hzθ, GasFamily.labelAt_eq_of_mem _ hs hzγ hh hzθ,
        GasFamily.state_insertClass_of_ne hne hh' hh]
    · have hzs : z ∉ (γ.insertClass θ s).sites := by simp [GasFamily.sites_insertClass, hzγ, hθ]
      rw [dif_neg hzs, dif_neg hzγ]
end Insertion
variable (θ : GasSupport R n)
def GasGround.fieldSingle (a : θ.coreBonds → UnitQuaternion) : TorusField (n * R.params.side) :=
  G.frameWithClass GasFamily.empty θ a
theorem GasGround.continuous_fieldSingle : Continuous (G.fieldSingle θ) :=
  (continuous_frameField _ _).comp (continuous_baseWithClass G)
def GasGround.basesSingle (o : θ.core → BlockOffset R.params.side) : BaseChoice R.params.side n := fun c =>
  if h : toTorusSite (F := stepBlockFrame R.params.side n) (j := 1) n c ∈ θ.core then
    frameBlockSite R.params.side n (toTorusSite (F := stepBlockFrame R.params.side n) (j := 1) n c) (o ⟨_, h⟩)
  else G.groundBases c
namespace ActivityMeasurable
theorem coresDisjoint_empty : (GasFamily.empty : GasFamily R n).CoresDisjoint :=
  fun _ _ h => (InBoxTransfer.not_occupies_empty h).elim
theorem empty_no_overlap : ∀ θ' : GasSupport R n, (GasFamily.empty : GasFamily R n).Occupies θ' →
    ∀ y, y ∈ θ.core → y ∈ θ'.core → False := fun _ h => (InBoxTransfer.not_occupies_empty h).elim
variable {θ}
variable (s : SupportState θ)
theorem frameField_single : G.frameField (GasFamily.single θ s) = G.fieldSingle θ s.1 := by
  exact G.frameField_insertClass s coresDisjoint_empty (empty_no_overlap θ)
theorem bases_single : (G.settingOf (GasFamily.single θ s)).bases = G.basesSingle θ s.2.2 := by
  have hsingle : GasFamily.single θ s = (GasFamily.empty : GasFamily R n).insertClass θ s := rfl
  funext c
  simp only [GasGround.settingOf, GasGround.settingWithFamily, hsingle,
    GasFamily.baseAt_insertClass coresDisjoint_empty (empty_no_overlap θ),
    ClusterExpansionOfAStep.BlockActivityMeasurability.baseAt_empty, GasGround.basesSingle]
  split_ifs <;> rfl
theorem dependent_congr {T Ω α : Type} (f : ∀ Y : Finset T, (Y → Ω) → α) {Y Y' : Finset T} (h : Y = Y')
    (ω : Y → Ω) (ω' : Y' → Ω) (hω : ∀ z (hz : z ∈ Y) (hz' : z ∈ Y'), ω ⟨z, hz⟩ = ω' ⟨z, hz'⟩) : f Y ω = f Y' ω' := by
  subst h; congr 1; exact funext fun z => hω z.1 z.2 z.2
theorem clusterFactor_insertClass {γ : GasFamily R n} (hs : γ.CoresDisjoint)
    (hc : ∀ θ', γ.Occupies θ' → ∀ y, y ∈ θ.core → y ∈ θ'.core → False) (X : Finset (TorusSite (n * R.params.side))) :
    R.clusterFactor (n * R.params.side) (G.frameField (γ.insertClass θ s))
    (G.settingOf (γ.insertClass θ s)).support (G.settingOf (γ.insertClass θ s)).labelling X = R.clusterFactor
    (n * R.params.side) (G.frameWithClass γ θ s.1) (G.sitesInsert γ θ) (G.labelsInsert γ θ s.2.1) X := by
  rw [G.frameField_insertClass s hs hc]
  exact dependent_congr (fun Y ω => R.clusterFactor (n * R.params.side) (G.frameWithClass γ θ s.1) Y ω X)
    (G.support_settingOf_insertClass s) _ _ (G.labelling_settingOf_insertClass s hs hc)
theorem measurable_frame_single (θ : GasSupport R n) :
    Measurable fun s : SupportState θ => G.frameField (GasFamily.single θ s) := by
  simp only [frameField_single]; exact (G.continuous_fieldSingle θ).measurable.comp measurable_fst

theorem measurable_cluster_single (hrow : R.HasExpansions) (hside : IsBlockTorusSide R.params (n * R.params.side))
    (θ : GasSupport R n) (X : Finset (TorusSite (n * R.params.side))) : Measurable fun s : SupportState θ =>
    R.clusterFactor (n * R.params.side) (G.frameField (GasFamily.single θ s))
    (G.settingOf (GasFamily.single θ s)).support (G.settingOf (GasFamily.single θ s)).labelling X := by
  obtain ⟨-, hΦ, -⟩ := hrow.2.borel (n * R.params.side) hside (G.sitesInsert GasFamily.empty θ)
  have hl : Measurable fun s : SupportState θ => G.labelsInsert GasFamily.empty θ s.2.1 :=
    (G.measurable_labelsInsert GasFamily.empty θ).comp (measurable_fst.comp measurable_snd)
  convert (hΦ X).comp (((G.continuous_fieldSingle θ).measurable.comp measurable_fst).prodMk hl) using 1
  exact funext fun s => clusterFactor_insertClass G s coresDisjoint_empty (empty_no_overlap θ) X
theorem measurable_baseUniformWeight (hK : BondKernelBorel) (b : BaseChoice R.params.side n) (y : TorusSite n) :
    Measurable fun W : TorusField (n * R.params.side) => baseUniformWeight W b y := by
  refine MeasurableFibres.measurable_of_eqOn_fibres (stepHotLumps R.params) (hK.lumps R.params n) fun W₀ => ?_
  refine ⟨fun _ => baseUniformWeight W₀ b y, measurable_const, fun W hw => ?_⟩
  unfold baseUniformWeight; rw [hw]

theorem measurable_base_single (hK : BondKernelBorel) (θ : GasSupport R n) (y : TorusSite n) :
    Measurable fun s : SupportState θ =>
      baseUniformWeight (G.frameField (GasFamily.single θ s)) (G.settingOf (GasFamily.single θ s)).bases y := by
  have hm : Measurable fun q : TorusField (n * R.params.side) × (θ.core → BlockOffset R.params.side) =>
      baseUniformWeight q.1 (G.basesSingle θ q.2) y :=
    measurable_from_prod_countable_left fun o => measurable_baseUniformWeight (R := R) hK (G.basesSingle θ o) y
  have ho : Measurable fun s : SupportState θ => s.2.2 := measurable_snd.comp measurable_snd
  convert hm.comp ((measurable_frame_single G θ).prodMk ho) using 1
  funext s
  exact congrArg (fun b => baseUniformWeight (G.frameField (GasFamily.single θ s)) b y) (bases_single G s)

theorem measurable_activity (hC : ChartCoordMeasurable) (hK : BondKernelBorel) (hrow : R.HasExpansions)
    (hp : IsCutoff R.ballRadius R.barrierFn) (hside : IsBlockTorusSide R.params (n * R.params.side))
    (θ : GasSupport R n) : Measurable fun s : SupportState θ => G.activity θ s := by
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · exact (ChartMarkMeasurability.measurable_product_marks hp hC G.coarse
      (θ.coreBonds ∩ markedBonds R G.cut) θ.1).comp (measurable_frame_single G θ)
  · exact Finset.measurable_prod _ fun X _ => measurable_cluster_single G hrow hside θ X
  · exact Finset.measurable_prod _ fun y _ => measurable_base_single G hK θ y
end ActivityMeasurable
theorem activityIsMeasurable_proof (hC : ChartCoordMeasurable) (hK : BondKernelBorel) : ActivityIsMeasurable := by
  intro R _ hrow hp n _ G i hG
  have hside : IsBlockTorusSide R.params (n * R.params.side) :=
    IsBlockTorusSide.of_coarse_floor (StepGas.GasGround.canonical_side_le hG)
  exact (ActivityMeasurable.measurable_activity G hC hK hrow hp hside i.1).comp measurable_subtype_coe
end
end StepGas
def ClusterExpansionOfAStep.AllowedStatesMeasurable : Prop :=
  ∀ (R : StepSetup), R.params.Admissible → R.HasExpansions → IsCutoff R.ballRadius R.barrierFn →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n) (i : G.GasSpin), G.IsCanonicalGround →
    MeasurableSet {s : SupportState i.1 | G.IsAllowed i.1 s}
namespace StepGas
def ColdCaseGroundActivityEq : Prop :=
  ∀ (S : StepSetup) (n : ℕ) [NeZero n] (V : TorusField n) (lam : ℝ) (Y : TorusSite n), Odd S.params.side → 2 ≤ n →
    (coldCaseGround S V).groundSetting.blockActivity lam Y = (coldChartSetting S V).blockActivity lam Y
end StepGas
end YangMills.Construction
