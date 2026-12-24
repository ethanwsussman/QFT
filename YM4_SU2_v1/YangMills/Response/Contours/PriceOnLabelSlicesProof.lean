import YangMills.Response.Contours.FreeBondsInCoordinatesProof
import YangMills.Polymers.Contours.ColdGroundIsTheColdSettingProof
import YangMills.Response.Contours.SizeOfAClassProof
namespace YangMills.Construction.ClusterExpansionOfAStep
open scoped Quaternion Classical
open TorusFields TorusLumps StepSettings StepGas StepCosts StepMarks BlockTrees BlockPlaces BlockZones KeptRegion
  TopLevelSites BlockAverages ColdStepAtMirrorFrames RenormalizationStepParameters
noncomputable def _root_.YangMills.Construction.StepGas.GasGround.settingCore {R : StepSetup} {n : ℕ} [NeZero n]
    (G : GasGround R n) : SettingCore R n := ⟨G.cut, G.recordedBad⟩
theorem coreOf_groundSetting {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n}
    (hG : G.IsCanonicalGround) : G.groundSetting.IsCoreOf G.settingCore := by
  have he : G.familyCore GasFamily.empty = G.settingCore := by
    have h : (Finset.univ.filter fun θ => (GasFamily.empty : GasFamily R n).Occupies θ) = ∅ :=
      Finset.filter_false_of_mem fun _ _ => InBoxTransfer.not_occupies_empty
    unfold GasGround.familyCore GasGround.settingCore; rw [h, Finset.biUnion_empty, Finset.union_empty]
  rw [← he]
  exact isCoreOf_familyCore hG GroundWeight.isGasFamily_empty (fun θ h => (InBoxTransfer.not_occupies_empty h).elim)
theorem trivialFieldColdGround {R : StepSetup} {n : ℕ} [NeZero n] (hfit : R.params.Admissible) (hn : R.params.n₀ ≤
    n) : (coldCaseGround R (trivialField n)).IsColdCase ∧ (coldCaseGround R (trivialField n)).groundSetting.IsCoreOf
    ⟨∅, ∅⟩ ∧ (coldCaseGround R (trivialField n)).groundSetting.support = ∅ := by
  have hcold : TorusFields.IsCold (9 / 8 * R.params.threshold) (trivialField n) :=
    isCold_trivialField_of_pos (by have := hfit.σ_pos; positivity) n
  have hYt : (coldCaseGround R (trivialField n)).groundSetting.support = ∅ := by
    rw [groundSetting_support, ColdGasIdentity.recordedSites_coldCase]
  have hc : (coldCaseGround R (trivialField n)).IsColdCase := ⟨hn, hcold, rfl, rfl, rfl⟩
  have hcore := coreOf_groundSetting (G := coldCaseGround R (trivialField n)) (Or.inl hc)
  suffices he : (coldCaseGround R (trivialField n)).settingCore = ⟨∅, ∅⟩ from ⟨hc, he ▸ hcore, hYt⟩
  unfold GasGround.settingCore; rw [ColdGasIdentity.recordedBad_coldCase]; rfl
theorem bad_far_of_canonicalHot {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n} (hf : R.IsWellPosed)
    (hot : G.IsCanonicalHot) (c) (hc : c ∈ G.recordedBad) : c ∈ chartBonds R.params.side n ∧ 5 * R.ballRadius / 8 ≤
    ‖((frameDeviation R.params R.anchorRadius R.depth R.frameReach G.groundSetting.coarse G.groundSetting.fine c :
      imaginaryQuaternions) : Quaternion ℝ)‖ := by
  obtain ⟨-, -, hbsub, -, -, hmk, -⟩ := hot.realized
  have hρ := R.ballRadius_pos_of_threshold hf.admissible.σ_pos
  have hmk' := hbsub hc; refine ⟨(Finset.mem_filter.mp hmk').1, ?_⟩
  have ha : c.1 ∈ G.anchorSites := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
  have hst : G.IsRecorded c := by
    refine ((G.recordsCore (Or.inr hot)).bond_iff c).mpr
      ⟨parentBlock_mem_coreBlocks_of_near ha (by rw [TorusFields.supDist_self]; omega),
        parentBlock_mem_coreBlocks_of_near ha ?_⟩
    rw [TorusFields.supDist_comm]
    exact (TorusFields.supDist_add_unitStep_le _ _).trans (by have := hf.range_ge_base; omega)
  have hm := hmk c hmk' hst; rw [if_pos hc] at hm
  exact GasStep.deviation_ge_of_mark_ne G.coarse hρ hf.isCutoff hm rfl
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction
open BlockAverages TorusFields TorusLumps StepGas StepSettings StepCosts
theorem StepSettings.settingsAgreeOfGroundsAgree_holds : StepSettings.SettingsAgreeOfGroundsAgree := by
  classical
  intro R n n' _ _ G G' Y Y' m hodd hn hn' hag
  apply BoxAgreement.settingsAgreeAwayFromFrames_of_match hodd hn hn' hag
  refine ⟨fun q _ => ?_, fun h o _ _ => ?_, fun h o hz _ _ _ => ?_, fun h _ => ?_⟩
  · rw [ClusterExpansionOfAStep.BlockActivityMeasurability.fieldAt_empty,
      ClusterExpansionOfAStep.BlockActivityMeasurability.fieldAt_empty]
  · simp [ClusterExpansionOfAStep.BlockActivityMeasurability.sites_empty]
  · simp [ClusterExpansionOfAStep.BlockActivityMeasurability.sites_empty] at hz
  · rw [ClusterExpansionOfAStep.BlockActivityMeasurability.baseAt_empty,
      ClusterExpansionOfAStep.BlockActivityMeasurability.baseAt_empty]
end YangMills.Construction
open scoped Classical
noncomputable section
open MeasureTheory
namespace YangMills.Construction.ClusterExpansionOfAStep.ComponentPrice
open TorusFields TorusLumps StepSettings StepGas RenormalizationStepParameters ImageDensities SliceStates StepCosts
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem sum_blockActivity_near_le (s : ChartSetting R n) (N : Finset (TorusSite n)) (hρ : 0 < R.ballRadius)
    (hp : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn) (hint : LocalIntegralLeBallVolume)
    (S Bi Bp Be Sφ A Lk : ℝ) (hpos : 0 < s.localIntegral N) (hI : S ≤ Real.log (s.localIntegral N) + Bi)
    (hP : ∀ η : FreeCoords s.free, s.InBalls η →
      -(s.localPotential N fun b => η b.1) ≤ -(R.coupling * s.energyNear N η) + Sφ + Bp)
    (hE : ∀ η : FreeCoords s.free, s.InBalls η → R.coupling * A - Be ≤ R.coupling * (s.energyNear N η + Lk)) :
    S ≤ Bi + ((s.freeNear N).card : ℝ) * |Real.log (liePointBallVolume R.ballRadius)| + Sφ + Bp + Be -
      R.coupling * A + R.coupling * Lk := by
  set m : ℝ := -(R.coupling * A) + Be + R.coupling * Lk + Sφ + Bp with hm
  have hlog := GasStep.log_localIntegral_le hint hρ hp s N hpos m fun η hη => by
    rw [hm]; linarith only [hP η hη, hE η hη]
  have habs : ((s.freeNear N).card : ℝ) * Real.log (liePointBallVolume R.ballRadius) ≤
      ((s.freeNear N).card : ℝ) * |Real.log (liePointBallVolume R.ballRadius)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  rw [hm] at hlog; linarith
theorem sum_near_le_of_bounds {ι : Type} [DecidableEq ι] (Near N : Finset ι) (hsub : N ⊆ Near)
    (ζ g a ζ₁ g₁ : ι → ℝ) (x x' Bm A c : ℝ) (hx' : |x' - x| ≤ Bm)
    (hg : ∀ z, g z ≤ 1) (hg₁ : ∀ z, 0 ≤ g₁ z) (hz₁ : ∀ z, |ζ₁ z| ≤ c)
    (ha : ∀ z, 0 ≤ a z ∧ a z ≤ A) (hoff : ∀ z ∈ Near \ N, |ζ z + x * a z| ≤ c) :
    ∑ z ∈ Near, (ζ z + g z + x' * a z - (ζ₁ z + g₁ z)) ≤
      ∑ z ∈ N, ζ z + x * ∑ z ∈ N, a z + (Near.card : ℝ) * (1 + Bm * A + 2 * c) := by
  have hbm : 0 ≤ Bm := (abs_nonneg _).trans hx'
  have hpoint (z) (hz : z ∈ Near) :
      ζ z + g z + x' * a z - (ζ₁ z + g₁ z) ≤ (if z ∈ N then ζ z + x * a z else 0) + (1 + Bm * A + 2 * c) := by
    obtain ⟨h0, h1⟩ := ha z
    have hmove := mul_le_mul (abs_le.mp hx').2 h1 h0 hbm; rw [sub_mul] at hmove
    have hc := (abs_le.mp (hz₁ z)).1
    split_ifs with h
    · linarith only [hmove, hg z, hg₁ z, hc, (abs_nonneg _).trans (hz₁ z)]
    · linarith only [hmove, hg z, hg₁ z, hc, (abs_le.mp (hoff z (Finset.mem_sdiff.mpr ⟨hz, h⟩))).2]
  refine (Finset.sum_le_sum hpoint).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
/-- The energy correction for the marked part, before applying the price bound. -/
def nearCorrection (R : StepSetup) (cE ClassCost : ℝ) (V : TorusField n) (P : Finset (Finset (TorusSite n)))
    (W : TorusField (n * R.params.side)) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) : ℝ :=
  let k := hotLumpsInAttached R.params R.range W bad Yt (hotCoreSites R V) (P.biUnion id)
  (-(R.coupling * (6 * R.params.κ * R.params.threshold ^ 2 *
      ((open Classical in (torusHotLumps R.params V).filter (· ⊆ P.biUnion id)).card : ℝ) +
    R.params.κ / 4 * R.params.threshold ^ 2 * (k : ℝ) +
    cE * (badBlocksInAttached R.params R.range bad Yt (hotCoreSites R V) (P.biUnion id) : ℝ)))) +
  R.coupling * (R.params.κ * R.params.threshold ^ 2 * (k : ℝ)) +
  ClassCost * ((nearSites R.nextRange (P.biUnion id)).card : ℝ)
def NearDensityBound (R : StepSetup) (lam cE ClassCost : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n → ∀ (V : TorusField n) (q : CoarseState R n)
    (P : Finset (Finset (TorusSite n))),
    IsHullState R.params R.nextRange V q.1 → (∀ X ∈ chainComponents R.nextRange q.1, coarseFactor V q X ≠ 0) →
    P ⊆ chainComponents R.nextRange q.1 →
    let G := hotCaseGround R V q
    G.IsCanonicalHot ∧ KeptRegion.KeptPartData R.params.side R.range R.nextRange G.recordedBad G.groundSetting.support
      (hotCoreSites R V) P ∧
    ∑ z ∈ nearSites R.nextRange (P.biUnion id), groundDensity R G lam z ≤
      ∑ w ∈ nearSites R.range (componentsWithin R.params.side R.range G.groundSetting.support
          (attachedInBlocks R.params.side R.range G.recordedBad G.groundSetting.support
            (hotCoreSites R V) (P.biUnion id))),
        R.siteDensity (n * R.params.side) w G.groundSetting.fine G.groundSetting.support G.groundSetting.labelling +
      nearCorrection R cE ClassCost V P G.groundSetting.fine G.recordedBad G.groundSetting.support
theorem nearDensityBound_of {T : ParameterAssignment} {y : ℝ} {R : StepSetup} (hR : R.OnParameters T y)
    (hwell : R.IsWellPosed) (hmv : |R.nextCoupling - R.coupling| ≤ 2 * T.B) (hlog : 0 ≤ Real.log R.coupling)
    (hint : LocalIntegralLeBallVolume) {Cd Cp Ca A : ℝ} (hCd : 0 ≤ Cd) (hCp : 0 ≤ Cp) (hCa : 0 ≤ Ca) (hA : 0 ≤ A)
    (hdens : DensitySumNearComponentsBoundAt T R Cd) (hpot : NearPotentialLeEnergyAt T R Cp)
    (hEn : StepEnergy.EnergyNearPieceAt R T.cE)
    (hof : ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n → ∀ (V : TorusField n) (q : CoarseState R n),
      IsHullState R.params R.nextRange V q.1 →
      (∀ X ∈ chainComponents R.nextRange q.1, coarseFactor V q X ≠ 0) → (hotCaseGround R V q).IsCanonicalHot)
    (hset : ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → G.groundSetting.IsAdmissible)
    (hgas : ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → ∀ Y : TorusSite n,
      0 ≤ G.blockDensity Y ∧ G.blockDensity Y ≤ 1)
    (hsh : ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting R n, s.IsAdmissible → ∀ Y : TorusSite n,
      0 ≤ levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse ∧
        levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse ≤ A)
    (hoff : ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting R n, s.IsAdmissible →
      ∀ (c : SettingCore R n) (Y : TorusSite n), s.IsCoreOf c → s.AwayFromCore c Y →
        |s.blockActivity T.lam Y + R.coupling * levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y
          s.coarse| ≤ Ca * Real.log R.coupling)
    (hcold : ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → (coldCaseGround R (trivialField n)).IsCanonicalGround ∧
      ∀ Y : TorusSite n, |(coldCaseGround R (trivialField n)).groundSetting.blockActivity T.lam Y| ≤
        Ca * Real.log R.coupling) :
    NearDensityBound R T.lam T.cE ((Cd + Cp) * (R.range : ℝ) ^ 4 * Real.log R.coupling +
      4 * (R.params.side : ℝ) ^ 4 * |Real.log (liePointBallVolume R.ballRadius)| + 2 + 2 * T.B * A +
      2 * (Ca * Real.log R.coupling)) := by
  intro n _ hn V q P hhull hΦ hP G
  have hfit := hwell.admissible; have hn₀' := hn.coarse_floor
  have hn₀ : T.n₀ ≤ n := hR.n₀_eq ▸ hn₀'; have hρ := R.ballRadius_pos_of_threshold hfit.σ_pos
  have hG := hof n hn V q hhull hΦ; have hs : G.groundSetting.IsAdmissible := hset n G (Or.inr hG)
  have hcore := coreOf_groundSetting (G := G) (Or.inr hG)
  obtain ⟨hstate, -, -, hall, -⟩ := hG.realized
  have hd : KeptRegion.KeptPartData R.params.side R.range R.nextRange G.recordedBad G.groundSetting.support
      (hotCoreSites R V) P :=
    { attached_eq := Finset.Subset.antisymm (attachedSites_subset _ _ _ _)
        (Finset.union_subset hall (sitesInBlocks_subset_attachedSites _ _ _ _))
      subset_components := by
        have h1 : coarseHull R.params.side R.range R.nextRange G.recordedBad G.groundSetting.support
          (hotCoreSites R V) = q.1 := congrArg Sigma.fst hstate
        simpa only [h1] using hP
      side_ge := hfit.L_ge
      range_ge := by have := hwell.range_ge_side; omega
      range_floor := by have := hwell.range_ge_base; omega
      range_le := hwell.range_le }
  refine ⟨hG, hd, ?_⟩
  set K := attachedInBlocks R.params.side R.range G.recordedBad G.groundSetting.support (hotCoreSites R V)
    (P.biUnion id) with hKdef
  obtain ⟨K', hK'sub, hK'⟩ := KeptRegion.exists_clusters_eq_attachedInBlocks hd
  have hpiece : G.groundSetting.IsPiece G.settingCore K := by
    refine ⟨⟨K', hK'sub, hK'⟩, fun u hu _ v hv huv => ?_⟩
    have hvU : v ∈ ClusterExpansionOfAStep.clusterSites G.recordedBad G.groundSetting.support
        (hotCoreSites R V) := Finset.mem_union_right _ (by simpa [sitesInBlocks] using! hv)
    refine (KeptRegion.mem_attachedInBlocks_iff hd).mpr ⟨hvU, ?_⟩
    exact KeptRegion.mem_biUnion_of_supDist_le hd ((KeptRegion.mem_attachedInBlocks_iff hd).mp hu).2
      (KeptRegion.storedBlocks_subset_coarseHull hd (KeptRegion.parentBlock_mem_storedBlocks hd hvU)) huv
  set N := blocksNear R.params.side R.range K with hNdef
  set Yk := componentsWithin R.params.side R.range G.groundSetting.support K with hYkdef
  set Near := nearSites R.nextRange (P.biUnion id) with hNeardef
  have hNsub : N ⊆ Near := fun Y hY => KeptRegion.mem_nearSites_of_mem_blocksNear hd hY
  have eD := hdens n hn₀ G.groundSetting G.settingCore hs hcore K' hK'sub; rw [hK'] at eD
  obtain ⟨hIpos, hID⟩ := eD; have hdens' := sub_le_iff_le_add'.mp (abs_le.mp hID).2
  have hpot' := hpot n hn₀ G.groundSetting G.settingCore hs hcore K' hK'sub Yk
    (KeptRegion.componentsWithin_subset_support hd) (by rw [hK']; exact KeptRegion.componentsWithin_subset)
    (fun z hz w hw => by
      rw [hK'] at hw
      exact KeptRegion.quarter_le_supDist hd (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2 hw)
  have hn2 : 2 ≤ n := (by norm_num : 2 ≤ 4096).trans (hfit.n₀_ge.trans hn₀')
  have hfz : G.groundSetting.field 0 = G.groundSetting.fine :=
    (InBoxTransfer.fine_eq_field_zero (G := G) (γ := GasFamily.empty) hfit.L_odd hn2).symm
  rw [hK', hfz] at hpot'
  have hE' (η) (hη : G.groundSetting.InBalls η) :=
    hEn n G.groundSetting G.settingCore K η hn₀' hs hcore hpiece hη (fun b hb _ => bad_far_of_canonicalHot hwell hG b hb)
  have e0 := sum_blockActivity_near_le G.groundSetting N hρ hwell.isCutoff hint _ _ _ _ _ _ _ hIpos hdens' hpot' hE'
  obtain ⟨hG₁, hz₁⟩ := hcold n hn₀
  have hnear := sum_near_le_of_bounds Near N hNsub (fun z => G.groundSetting.blockActivity T.lam z)
    (fun z => G.blockDensity z) (fun z => levelShare R.params.coupling R.params.side (R.depth + 1) G.region z G.coarse)
    (fun z => (coldCaseGround R (trivialField n)).groundSetting.blockActivity T.lam z)
    (fun z => (coldCaseGround R (trivialField n)).blockDensity z)
    R.coupling R.nextCoupling (2 * T.B) A (Ca * Real.log R.coupling) hmv
    (fun z => (hgas n G (Or.inr hG) z).2) (fun z => (hgas n _ hG₁ z).1) hz₁ (fun z => hsh n hn₀ G.groundSetting hs z)
    (fun z hz => by
      obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
      refine hoff n hn₀ G.groundSetting hs G.settingCore z hcore (@fun Z hZ => ?_)
      have hZ' : Z ∈ storedBlocks R.params.side R.range G.recordedBad G.groundSetting.support (hotCoreSites R V) := by
        have h1 : (G.groundSetting.storedComponents G.settingCore).biUnion id =
            attachedSites R.params.side R.range G.recordedBad G.groundSetting.support (hotCoreSites R V) := by
          rw [hd.attached_eq]; exact biUnion_chainComponents
        unfold ChartSetting.storedBlockSet at hZ; rwa [h1] at hZ
      exact KeptRegion.eighth_lt_supDist hd hz1 hz2 hZ')
  simp only [groundDensity, GasGround.totalDensity]; have hx0 := hwell.coupling_pos.le
  have hκ := hfit.κ_pos; have hσ := hfit.σ_pos
  have hNR : (N.card : ℝ) ≤ (Near.card : ℝ) := by exact_mod_cast Finset.card_le_card hNsub
  have htop : (((open Classical in (torusHotLumps R.params V).filter (· ⊆ P.biUnion id)).card : ℕ) : ℝ) ≤
      ((G.groundSetting.coarseLumpsInPiece G.settingCore K).card : ℝ) := by
    suffices ((torusHotLumps R.params V).filter (· ⊆ P.biUnion id)) ⊆
        G.groundSetting.coarseLumpsInPiece G.settingCore K by exact_mod_cast Finset.card_le_card this
    · intro l hl; obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
      have hlC : l ⊆ hotCoreSites R V := fun z hz =>
        subset_thickening_self _ _ (TorusLumps.mem_torusHotSites_iff.mpr ⟨l, hl1, hz⟩)
      refine Finset.mem_filter.mpr ⟨hl1, hlC, fun u hu => ?_⟩
      have hb : parentBlock R.params.side u ∈ l := by simpa [sitesInBlocks] using hu
      refine (KeptRegion.mem_attachedInBlocks_iff hd).mpr ⟨?_, hl2 hb⟩
      exact Finset.mem_union_right _ (ClusterExpansionOfAStep.mem_sitesInBlocks.mpr (hlC hb))
  have hnf : ((G.groundSetting.freeNear N).card : ℝ) ≤ 4 * (R.params.side : ℝ) ^ 4 * (N.card : ℝ) := by
    exact_mod_cast GasStep.card_freeNear_le G.groundSetting N
  have hnfD : ((G.groundSetting.freeNear N).card : ℝ) * |Real.log (liePointBallVolume R.ballRadius)| ≤
      4 * (R.params.side : ℝ) ^ 4 * |Real.log (liePointBallVolume R.ballRadius)| * (Near.card : ℝ) := by
    rw [mul_right_comm (4 * _)]
    exact mul_le_mul_of_nonneg_right (hnf.trans (mul_le_mul_of_nonneg_left hNR (by positivity))) (abs_nonneg _)
  have hbd := mul_le_mul_of_nonneg_left hNR (show 0 ≤ Cd * (R.range : ℝ) ^ 4 * Real.log R.coupling by positivity)
  have hbp := mul_le_mul_of_nonneg_left hNR (show 0 ≤ Cp * (R.range : ℝ) ^ 4 * Real.log R.coupling by positivity)
  have hcoef : 0 ≤ 6 * R.params.κ * R.params.threshold ^ 2 := by positivity
  have h6x := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htop hcoef) hx0
  have hsum : R.coupling * ∑ Y ∈ N, levelShare R.params.coupling R.params.side (R.depth + 1) G.region Y G.coarse =
      R.coupling * ∑ Y ∈ N, levelShare R.params.coupling R.params.side (R.depth + 1) G.groundSetting.region Y
        G.groundSetting.coarse := rfl
  simp only [nearCorrection, hotLumpsInAttached, badBlocksInAttached, attachedPart, ← hKdef, ← hNdef,
    ChartSetting.lumpsInPiece, GasGround.settingCore, show G.cut = hotCoreSites R V from rfl] at e0 h6x ⊢
  linarith only [hnear, e0, hsum, hnfD, hbd, hbp, h6x, hNR]
theorem surplus_le {Cd Cp D Bb Ca l r lg : ℝ} (hCd : 0 ≤ Cd) (hCp : 0 ≤ Cp) (hD : 0 ≤ D) (hBb : 0 ≤ Bb)
    (hCa : 0 ≤ Ca) (hr : 1 ≤ r) (hlg : 1 ≤ lg) : ((Cd + Cp) * r ^ 4 * lg + D + 2 + Bb + 2 * (Ca * lg)) + l ≤
      (Cd + Cp + D + 2 + Bb + 2 * Ca + |l|) * r ^ 8 * lg := by
  have hb : lg ≤ r ^ 8 * lg := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hr)
  have hb1 := hlg.trans hb
  have hb4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (show 4 ≤ 8 by decide)) (show 0 ≤ lg by linarith)
  rw [mul_assoc (Cd + Cp), mul_assoc (_ + |l|)]; simp only [add_mul, mul_assoc (2 : ℝ)]
  linarith only [mul_le_mul_of_nonneg_left hb4 hCd, mul_le_mul_of_nonneg_left hb4 hCp,
    le_mul_of_one_le_right hD hb1, le_mul_of_one_le_right hBb hb1, hb1,
    mul_le_mul_of_nonneg_left hb hCa, (le_abs_self l).trans (le_mul_of_one_le_right (abs_nonneg l) hb1)]
theorem exponent_le_sub {a ClassCost l CE' nR M : ℝ} (hn : 0 ≤ nR) (hb : ClassCost + l ≤ CE') (h : a + CE' * nR ≤ M) :
    a + ClassCost * nR ≤ M - l * nR := by nlinarith [mul_le_mul_of_nonneg_right hb hn]
theorem natPow_mul_ofReal_exp_le {lc k : ℕ} (hlc : 1 ≤ lc) {nR M : ℝ} (hk : (k : ℝ) ≤ nR) : ((lc ^ k : ℕ) : ENNReal) *
    ENNReal.ofReal (Real.exp (M - Real.log (lc : ℝ) * nR)) ≤ ENNReal.ofReal (Real.exp M) := by
  have hlcR : (1 : ℝ) ≤ (lc : ℝ) := by exact_mod_cast hlc
  have hlog0 : 0 ≤ Real.log (lc : ℝ) := Real.log_nonneg hlcR
  rw [← ENNReal.ofReal_natCast]; push_cast; rw [← ENNReal.ofReal_mul (by positivity)]
  conv_lhs => arg 1; lhs; rw [← Real.exp_log (zero_lt_one.trans_le hlcR), ← Real.exp_mul_natCast]
  rw [← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hk hlog0]))
theorem coarseFactor_congr {V : TorusField n} {q q' : CoarseState R n} {X : Finset (TorusSite n)}
    (h : q.restrict X = q'.restrict X) : coarseFactor V q X = coarseFactor V q' X := by
  simp only [coarseFactor, admissibilityIndicator, clusterFactorProduct, markFactorProduct, baseFactorProduct]
  generalize q.restrict X = p at h ⊢
  subst h; rfl
open CoarseFactorLocality (coarseFactorExpansion_eq)
theorem restrict_glueState_of_disjoint {Y YP X : Finset (TorusSite n)}
    (ω : Y → CoarseLabel R.labels.Ω R.params.side) (ν : YP → CoarseLabel R.labels.Ω R.params.side)
    (hX : Disjoint X YP) : (glueState ω ν).restrict X = CoarseState.restrict (⟨Y, ω⟩ : CoarseState R n) X := by
  unfold CoarseState.restrict glueState; refine FamilyZones.sigma_labelling_ext rfl fun z h₁ h₂ => ?_
  simp only [glueLabel, (Finset.disjoint_left.mp hX ((Finset.mem_inter.mp h₁).2) : z ∉ YP), dif_neg, not_false_eq_true]
/-- A vanishing factor already forces the weighted product to vanish. -/
theorem guarded_product {ι : Type} (P : Finset ι) (f : ι → ℝ) (a b : ℝ) [Decidable (∃ X ∈ P, f X = 0)] :
    (if ∃ X ∈ P, f X = 0 then 0 else ENNReal.ofReal ((∏ X ∈ P, f X) * a * Real.exp b)) =
      ENNReal.ofReal ((∏ X ∈ P, f X) * a) * ENNReal.ofReal (Real.exp b) := by
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le]; split
  · next h =>
      obtain ⟨X, hX, h0⟩ := h; rw [Finset.prod_eq_zero hX h0, zero_mul, zero_mul, ENNReal.ofReal_zero]
  · rfl
def priceIntegrand (R : StepSetup) (lam : ℝ) (n : ℕ) [NeZero n] (V : TorusField n) (Y : Finset (TorusSite n))
    (ω : Y → CoarseLabel R.labels.Ω R.params.side) (P : Finset (Finset (TorusSite n))) (ν : ↥(P.biUnion id) →
    CoarseLabel R.labels.Ω R.params.side) : ENNReal := ENNReal.ofReal ((∏ X ∈ P, coarseFactor V (glueState ω ν) X) *
    Real.exp (∑ z ∈ nearSites R.nextRange (P.biUnion id), groundDensity R (hotCaseGround R V (glueState ω ν)) lam z))
theorem coarseFactor_ne_zero_of_priceIntegrand_ne_zero {lam : ℝ} {V : TorusField n} {Y : Finset (TorusSite n)}
    {ω : Y → CoarseLabel R.labels.Ω R.params.side}
    {P : Finset (Finset (TorusSite n))} (hP : P ⊆ chainComponents R.nextRange Y)
    (hoth : ∀ X ∈ chainComponents R.nextRange Y \ P, coarseFactorExpansion R n V Y ω X ≠ 0)
    {ν : ↥(P.biUnion id) → CoarseLabel R.labels.Ω R.params.side} (hν : priceIntegrand R lam n V Y ω P ν ≠ 0) :
    ∀ X ∈ chainComponents R.nextRange (glueState ω ν).1, coarseFactor V (glueState ω ν) X ≠ 0 := by
  intro X hX; by_cases hXP : X ∈ P
  · intro h0; apply hν
    unfold priceIntegrand; rw [Finset.prod_eq_zero hXP h0, zero_mul, ENNReal.ofReal_zero]
  · have hd : Disjoint X (P.biUnion id) := by
      rw [Finset.disjoint_left]; intro z hz hz'
      obtain ⟨X', hX', hzX'⟩ := Finset.mem_biUnion.mp hz'
      exact hXP ((eq_of_chainConnected_of_mem_chainComponents hX (hP hX') hz hzX' Relation.ReflTransGen.refl) ▸ hX')
    rw [coarseFactor_congr (restrict_glueState_of_disjoint ω ν hd), ← coarseFactorExpansion_eq]
    exact hoth X (Finset.mem_sdiff.mpr ⟨hX, hXP⟩)
-- Slice
variable {lam cE ClassCost : ℝ}
def sliceWeightedIntegrand (R : StepSetup) (lam : ℝ) (qScore : CoarseLabel R.labels.Ω R.params.side → ℝ) (n : ℕ)
    [NeZero n] (V : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → CoarseLabel R.labels.Ω R.params.side)
    (P : Finset (Finset (TorusSite n))) (ν : ↥(P.biUnion id) → CoarseLabel R.labels.Ω R.params.side) :
    ENNReal := priceIntegrand R lam n V Y ω P ν * ENNReal.ofReal (Real.exp (∑ y : ↥(P.biUnion id), qScore (ν y)))

open BlockAverages LumpContours ColdStepAtMirrorFrames KeptRegion StepEnergy StepFactors StepFloors BlockPlaces BlockOffsets in
theorem lintegral_slice_weighted_le (s₁ : ℝ) (s : R.labels.Ω → ℝ) (qScore : CoarseLabel R.labels.Ω R.params.side → ℝ)
    (hprice : WeightedResponses.PriceBoundsScore R.params R.coupling R.labels R.clusterFactor R.siteDensity s)
    (hwell : R.IsWellPosed) (hnb : NearDensityBound R lam cE ClassCost)
    (hfac : StepFactors.AttachedUnionFactorBoundAt R) (hn : IsBlockTorusSide R.params n) (V : TorusField n)
    (Y : Finset (TorusSite n)) (ω : Y → CoarseLabel R.labels.Ω R.params.side) (P : Finset (Finset (TorusSite n)))
    (hhull : IsHullState R.params R.nextRange V Y) (hP : P ⊆ chainComponents R.nextRange Y)
    (hoth : ∀ X ∈ chainComponents R.nextRange Y \ P, coarseFactorExpansion R n V Y ω X ≠ 0) (Mc : ℝ)
    (hM : ∀ (ν : ↥(P.biUnion id) → CoarseLabel R.labels.Ω R.params.side) (W : TorusField (n * R.params.side))
      (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
      (bad : Finset (TorusBond (n * R.params.side)))
      (b : BaseChoice R.params.side n), IsHullState R.params R.range W Yt →
      coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = ⟨Y, glueLabel Y (P.biUnion id) ω ν⟩ →
      componentPenalty R cE V P W bad Yt + ClassCost * ((nearSites R.nextRange (P.biUnion id)).card : ℝ) ≤ Mc)
    (σ : ↥(P.biUnion id) → Option (BlockShape R.params.side)) (g : ShapeLinkData σ)
    (hscore : ∀ u : ShapeLabelData R.labels.Ω σ, (∑ y : ↥(P.biUnion id), qScore (labelsOfShapes σ (u, g) y)) =
        s₁ * (Fintype.card ↥(P.biUnion id) : ℝ) + ∑ p : (Σ y, storedOffsets (σ y)), s (u p)) :
    ∫⁻ u : ShapeLabelData R.labels.Ω σ, sliceWeightedIntegrand R lam qScore n V Y ω P (labelsOfShapes σ (u, g))
        ∂(Measure.pi fun _ => R.labels.μ) ≤
      ENNReal.ofReal (Real.exp (Mc + s₁ * (Fintype.card ↥(P.biUnion id) : ℝ))) := by
  have hYP : P.biUnion id ⊆ Y := Finset.biUnion_subset.mpr fun _ hX => subset_of_mem_chainComponents (hP hX)
  by_cases hzero : ∀ u, priceIntegrand R lam n V Y ω P (labelsOfShapes σ (u, g)) = 0
  · simp [sliceWeightedIntegrand, hzero]
  push Not at hzero
  obtain ⟨u₀, hu₀⟩ := hzero; set q₀ : CoarseState R n := sliceState ω σ g u₀ with hq₀
  set G₀ := hotCaseGround R V q₀ with hG₀def
  obtain ⟨hG₀, hd, -⟩ := hnb n hn V q₀ P hhull (coarseFactor_ne_zero_of_priceIntegrand_ne_zero hP hoth hu₀) hP
  obtain ⟨hstate₀, hhull₀, -, -, hne₀, -⟩ := hG₀.realized; have hbn := hn.mul_side
  set W₀ := G₀.groundSetting.fine with hW₀; set Yt₀ := G₀.groundSetting.support with hYt₀
  set ωt₀ := G₀.groundSetting.labelling with hωt₀; set bad₀ := G₀.recordedBad with hbad₀
  set K₀ := attachedInBlocks R.params.side R.range bad₀ Yt₀ (hotCoreSites R V) (P.biUnion id) with hK₀
  set Pk := (chainComponents R.range Yt₀).filter (· ⊆ K₀) with hPk
  set Yk := componentsWithin R.params.side R.range Yt₀ K₀ with hYk
  have hinY : ∀ z ∈ Yk, parentBlock R.params.side z ∈ P.biUnion id := fun z hz =>
    ((mem_attachedInBlocks_iff hd).mp (componentsWithin_subset hz)).2
  have hl₀ : ∀ z (hz : z ∈ Yt₀), q₀.labelAt z = Sum.inr (ωt₀ ⟨z, hz⟩) := fun z hz =>
    labelAt_of_mem_groundSetting_support G₀ z hz
  have hsites : Yk = shapeLabelSites (R := R) (P.biUnion id) σ := by
    have hlabel : q₀.labelSet = Yt₀ := (BlockZones.labelSet_state_eq (G := G₀)).trans (groundSetting_support G₀).symm
    rw [← labelSet_shapeState (R := R) _ σ (u₀, g)]; ext z
    have recorded : z ∈ Yt₀ ↔ q₀.labelAt z ≠ Sum.inl () := by rw [← hlabel, mem_labelSet]
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · rw [mem_labelSet, ← labelAt_glueState_of_mem ω _ hYP (hinY z hz)]
      exact recorded.mp (componentsWithin_subset_support hd hz)
    · have hy : parentBlock R.params.side z ∈ P.biUnion id := by
        by_contra hm; exact mem_labelSet.mp hz (labelAt_of_decorationAt_none (markAt_of_not_mem hm))
      rw [mem_labelSet, ← labelAt_glueState_of_mem ω _ hYP hy] at hz
      exact mem_componentsWithin hd (recorded.mpr hz) hy
  let e : ↥Yk ≃ (Σ y, storedOffsets (σ y)) :=
    (Equiv.subtypeEquivRight (p := fun z => z ∈ Yk)
      (q := fun z => z ∈ shapeLabelSites (R := R) (P.biUnion id) σ) (fun z => by rw [hsites])).trans
      (shapeLabelEquiv (R := R) (P.biUnion id) σ).symm
  set Hs : (Σ Y' : Finset (TorusSite (n * R.params.side)), (Y' → R.labels.Ω)) → ENNReal := fun st =>
    ENNReal.ofReal ((∏ X ∈ Pk, R.clusterFactor (n * R.params.side) W₀ st.1 st.2 X) *
        Real.exp (∑ w ∈ nearSites R.range Yk, R.siteDensity (n * R.params.side) w W₀ st.1 st.2)) with hHs
  let E := nearCorrection R cE ClassCost V P W₀ bad₀ Yt₀
  have hpt (u : ShapeLabelData R.labels.Ω σ) : priceIntegrand R lam n V Y ω P (labelsOfShapes σ (u, g)) ≤
      ENNReal.ofReal (Real.exp E) * Hs ⟨Yt₀, glueLabel Yt₀ Yk ωt₀ fun z => u (e z)⟩ := by
    by_cases hF : priceIntegrand R lam n V Y ω P (labelsOfShapes σ (u, g)) = 0
    · rw [hF]; exact zero_le
    set q : CoarseState R n := sliceState ω σ g u with hq
    have hall := coarseFactor_ne_zero_of_priceIntegrand_ne_zero hP hoth hF
    obtain ⟨hG, hd', hb⟩ := hnb n hn V q P hhull hall hP
    set G := hotCaseGround R V q with hGdef
    have hsame : StateMeasurability.ShapeEquivalent G.state G₀.state := shapeEquivalent_sliceState ω σ g u u₀
    have hbase : G.groundSetting.fine = W₀ := by
      change (G.settingWithFamily GasFamily.empty).field 0 = (G₀.settingWithFamily GasFamily.empty).field 0
      have hfree : (G.settingWithFamily GasFamily.empty).free = (G₀.settingWithFamily GasFamily.empty).free :=
        (BlockActivityMeasurability.groundSetting_free G).trans
          ((BlockActivityMeasurability.freeBonds_eq (G := G) (G' := G₀) rfl hsame).trans
            (BlockActivityMeasurability.groundSetting_free G₀).symm)
      have hstored : G.state.storedField = G₀.state.storedField := storedField_sliceState ω σ g hYP u u₀
      rw [ChartSetting.field_zero, ChartSetting.field_zero, hfree,
        BlockActivityMeasurability.settingWithFamily_empty_fine,
        BlockActivityMeasurability.settingWithFamily_empty_fine, hstored] <;> rfl
    have hYt : G.groundSetting.support = Yt₀ := by
      rw [hYt₀, groundSetting_support, groundSetting_support]
      exact BlockActivityMeasurability.recordedSites_eq hsame
    have hbad : G.recordedBad = bad₀ := StateMeasurability.storedBadBonds_eq hsame
    have hsig : (⟨G.groundSetting.support, G.groundSetting.labelling⟩ : Σ Y' : Finset
      (TorusSite (n * R.params.side)), (Y' → R.labels.Ω)) = ⟨Yt₀, glueLabel Yt₀ Yk ωt₀ fun z => u (e z)⟩ := by
      refine FamilyZones.sigma_labelling_ext hYt fun z h₁ h₂ => ?_
      have hql := labelAt_of_mem_groundSetting_support G z h₁
      by_cases hzk : z ∈ Yk
      · have hz : z ∈ shapeLabelSites (R := R) (P.biUnion id) σ := hsites ▸ hzk
        have hz' : z ∈ (shapeState (R := R) (P.biUnion id) σ (u, g)).labelSet := by rwa [labelSet_shapeState]
        have hl := labelAt_eq_inr_labeling (shapeState (R := R) (P.biUnion id) σ (u, g)) ⟨z, hz'⟩
        rw [labeling_shapeState (R := R) _ σ (u, g) z hz' hz] at hl
        have hqz := (labelAt_glueState_of_mem ω (labelsOfShapes σ (u, g)) hYP (hinY z hzk)).trans hl
        simp only [glueLabel, dif_pos hzk]; exact Sum.inr.inj (hql.symm.trans hqz)
      · have hb : parentBlock R.params.side z ∉ P.biUnion id := fun hb => hzk (mem_componentsWithin hd h₂ hb)
        have h3 : q.labelAt z = q₀.labelAt z := by
          unfold q q₀ sliceState CoarseState.labelAt
          rw [markAt_glueState_of_not_mem _ _ hb, markAt_glueState_of_not_mem _ _ hb]
        simp only [glueLabel, hzk, dif_neg, not_false_eq_true]
        exact Sum.inr.inj (hql.symm.trans (h3.trans (hl₀ z h₂)))
    have hYkEq : componentsWithin R.params.side R.range G.groundSetting.support
        (attachedInBlocks R.params.side R.range G.recordedBad G.groundSetting.support (hotCoreSites R V)
          (P.biUnion id)) = Yk := by rw [hYt, hbad]
    have hcorr : nearCorrection R cE ClassCost V P G.groundSetting.fine G.recordedBad G.groundSetting.support =
        E := by rw [hbase, hYt, hbad]
    rw [hYkEq, hcorr, hbase] at hb
    have hfu := hfac n hn V q G.groundSetting.fine G.groundSetting.support G.groundSetting.labelling G.recordedBad
      G.groundSetting.bases P hhull hG.realized.2.1 hG.realized.1 hd'.attached_eq hP hall
    have hPkEq : (chainComponents R.range G.groundSetting.support).filter
        (· ⊆ attachedInBlocks R.params.side R.range G.recordedBad G.groundSetting.support (hotCoreSites R V)
          (P.biUnion id)) = Pk := by rw [hYt, hbad]
    rw [hPkEq, hbase] at hfu; rw [← hsig]; simp only [hHs]
    unfold priceIntegrand; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hPiNN : 0 ≤ ∏ X ∈ Pk, R.clusterFactor (n * R.params.side) W₀ G.groundSetting.support
        G.groundSetting.labelling X :=
      Finset.prod_nonneg fun X _ => hwell.hasExpansions.2.factor_nonneg (n * R.params.side) hbn _ _ _ _
    refine ((mul_le_mul_of_nonneg_right hfu (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hPiNN)).trans_eq ?_
    rw [Real.exp_add]; ring
  have hprice := hprice.price (n * R.params.side) hbn W₀ Yt₀ ωt₀ Pk hhull₀ (Finset.filter_subset _ _)
    (fun X hX => hne₀ X (Finset.mem_sdiff.mp hX).1)
  have hhot : ((torusHotLumps R.params W₀).filter (· ⊆ Pk.biUnion id)) =
      ((torusHotLumps R.params W₀).filter (· ⊆ K₀)) := by
    ext l; simp only [Finset.mem_filter]
    refine and_congr_right fun hl => ⟨fun h => h.trans (componentsWithin_subset), fun h z hz => ?_⟩
    have hzh : z ∈ torusHotSites R.params W₀ := Finset.mem_biUnion.mpr ⟨l, hl, hz⟩
    have hzY : z ∈ Yt₀ := hhull₀.1 ((mem_thickening _ _ _).mpr ⟨z, hzh, by simp [supDist_self]⟩)
    exact mem_componentsWithin hd hzY ((mem_attachedInBlocks_iff hd).mp (h hz)).2
  have hfin : E + (-(R.coupling * R.params.κ * R.params.threshold ^ 2 *
        (((torusHotLumps R.params W₀).filter (· ⊆ Pk.biUnion id)).card : ℝ)) -
      R.params.κ₁ * R.coupling * R.params.threshold ^ 2 *
        (excessLength R.params (clusterRange R.coupling) (Pk.biUnion id) W₀ : ℝ)) ≤ Mc := by
    have hm := hM (labelsOfShapes σ (u₀, g)) W₀ Yt₀ ωt₀ bad₀ G₀.groundSetting.bases hhull₀ hstate₀
    have e1 : ((((torusHotLumps R.params W₀).filter (· ⊆ K₀)).card : ℕ) : ℝ) =
        (hotLumpsInAttached R.params R.range W₀ bad₀ Yt₀ (hotCoreSites R V) (P.biUnion id) : ℝ) := rfl
    have e2 : (excessLength R.params (clusterRange R.coupling) (Pk.biUnion id) W₀ : ℝ) =
        (lengthInAttached R.params R.range W₀ bad₀ Yt₀ (hotCoreSites R V) (P.biUnion id) : ℝ) := rfl
    rw [hhot, e1, e2]; refine le_trans (le_of_eq ?_) hm
    dsimp only [E, nearCorrection, componentPenalty]
    ring
  set c₁ : ℝ := s₁ * (Fintype.card ↥(P.biUnion id) : ℝ) with hc₁
  set Hv : (Yk → R.labels.Ω) → ENNReal := fun v =>
    Hs ⟨Yt₀, glueLabel Yt₀ Yk ωt₀ v⟩ * ENNReal.ofReal (Real.exp (∑ y : Yk, s (v y))) with hHv
  have hst (u : ShapeLabelData R.labels.Ω σ) : sliceWeightedIntegrand R lam qScore n V Y ω P (labelsOfShapes σ (u, g)) ≤
      ENNReal.ofReal (Real.exp (E + c₁)) * Hv fun z => u (e z) := by
    have hsum : ∑ y : ↥(P.biUnion id), qScore (labelsOfShapes σ (u, g) y) =
        c₁ + ∑ y : Yk, s (u (e y)) := by rw [hscore, Equiv.sum_comp e fun p => s (u p)]
    unfold sliceWeightedIntegrand; rw [hsum, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [hHv]; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right (hpt u) zero_le).trans_eq (mul_mul_mul_comm _ _ _ _)
  simp only [guarded_product] at hprice; refine (lintegral_mono hst).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, TranslationInvariance.lintegral_pi_comp_equiv R.labels.μ e Hv]
  refine (mul_le_mul_of_nonneg_left hprice zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

end YangMills.Construction.ClusterExpansionOfAStep.ComponentPrice
end
