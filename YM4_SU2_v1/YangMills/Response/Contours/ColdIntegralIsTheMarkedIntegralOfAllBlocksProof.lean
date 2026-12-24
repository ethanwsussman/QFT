import YangMills.Polymers.Contours.ChartCoordinateIsBorelProof
import YangMills.Polymers.Contours.WeightOfTheGasIsBorelProof
import YangMills.Polymers.Frames.SecondOrderOfADensityAtConstantCurvatureProof
import YangMills.Response.Coupling.DensityOfTheStepAtParametersProof
import YangMills.Polymers.Contours.ShareOfAChainSplitsProof
open scoped Classical
namespace YangMills.Construction
open MeasureTheory
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps StepSettings StepCosts StepMarks
  GaugeFixing
namespace MarkedIntegrals
namespace ChartRepresentation
variable {H : BlockFrame}
theorem contourMean_empty (hL : Odd H.blockSide) (J₀ : ℕ) (W : H.GaugeField H.depth) (c : H.Cell × Fin 4) :
    contourMean J₀ (∅ : Finset (Finset (H.Site H.depth))) (fun y => cellCentre H.depth y) W c =
      _root_.YangMills.Construction.BlockAverages.contourAverage (j := H.depth) W c :=
  TorusLumps.AwayFromLumps.contourMean_eq_contourAverage (F := H) (J₀ := J₀)
    (h := ∅) (b := fun y => cellCentre H.depth y) (y := c.1) (i := c.2) hL.pos hL W
    (by simp [nearbyLumps]) (by simp [nearbyLumps]) rfl rfl
-- Hot
variable {n : ℕ}
theorem plaquetteDefect_readAtLevel_torus {H : BlockFrame} {j m : ℕ} (hm : ∀ i, H.period j i = m)
    (W : TorusField m) (p : H.Site j × Fin 4 × Fin 4) : plaquetteDefect (readAtLevel H j W) p = curvature W
    (toTorusSite m p.1) p.2.1 p.2.2 := FrameTorusAction.plaquetteDefect_readAtLevel_eq hm W p.1 p.2.1 p.2.2
section
variable (ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters)
  (W : TorusField (n * ℓ.side)) (hW : IsCold ℓ.threshold W)
include hW
theorem stepHotLumps_eq_empty : stepHotLumps ℓ W = ∅ := by
  have hm := TopLevelSites.period_depth_of_extent (F := stepBlockFrame ℓ.side n) (n := n) fun _ => rfl
  refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
  unfold stepHotLumps hotLumps at hl; obtain ⟨p, hp, -⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨hcut, hhot⟩ := Finset.mem_filter.mp hp; erw [plaquetteDefect_readAtLevel_torus hm] at hhot
  exact hhot.not_gt (hW _ _ _ (Finset.mem_filter.mp hcut).2.1)
theorem torusHotLumps_eq_empty : torusHotLumps ℓ W = ∅ := by
  rw [← ClusterExpansionOfAStep.CoarseFactors.image_stepHotLumps, stepHotLumps_eq_empty ℓ W hW, Finset.image_empty]
theorem torusHotSites_eq_empty : torusHotSites ℓ W = ∅ := by simp [torusHotSites, torusHotLumps_eq_empty ℓ W hW]
end
private theorem isBaseChoice_empty_iff (j : ℕ) (b : H.Cell → H.Site H.depth) :
    IsBaseChoice j ∅ b ↔ b = fun y => cellCentre H.depth y := by simp [IsBaseChoice, nearbyLumps, funext_iff]
end ChartRepresentation
namespace MarkedIntegralIdentity
variable {n : ℕ} [NeZero n]
theorem sitesInBlocks_univ (L : ℕ) [NeZero L] :
    sitesInBlocks L (Finset.univ : Finset (TorusSite n)) = Finset.univ := by ext x; simp [sitesInBlocks]
open ChartRepresentation
theorem baseChoices_eq_singleton (ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters) (W : TorusField (n * ℓ.side)) (hW : IsCold ℓ.threshold W) :
    baseChoices ℓ (readAtLevel (stepBlockFrame ℓ.side n) 0 W) = {fun y => cellCentre 0 y} := by
  have h0 : hotLumps ℓ.grid ℓ.threshold (levelSites (stepBlockFrame ℓ.side n) 0)
    (readAtLevel (stepBlockFrame ℓ.side n) 0 W) = ∅ := stepHotLumps_eq_empty ℓ W hW
  ext b; simp only [baseChoices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  erw [h0]; exact isBaseChoice_empty_iff ℓ.baseDepth b
end MarkedIntegralIdentity
end MarkedIntegrals
end YangMills.Construction

namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps StepSettings RenormalizationStepParameters StepCosts
namespace ColdChart
variable {n : ℕ}
theorem thickening_empty [NeZero n] (m : ℕ) : thickening m (∅ : Finset (TorusSite n)) = ∅ := by simp [thickening]
theorem isHullState_empty {R : StepSetup} [NeZero n] (W : TorusField (n * R.params.side)) (hW : IsCold R.params.threshold W) (r : ℕ) :
    IsHullState R.params r W ∅ := by
  refine ⟨?_, fun X hX => by simp [chainComponents] at hX⟩
  simp [MarkedIntegrals.ChartRepresentation.torusHotSites_eq_empty R.params W hW, thickening_empty]
end ColdChart
open ColdChart MarkedIntegrals.ChartRepresentation in
theorem coldChartSettingIsAdmissible_holds (hcold : ColdChartSettingIsCold)
    (hmean : ContourMeanAtColdField) : ColdChartSettingIsAdmissible := fun T hT => by
  obtain ⟨y₁, h₁⟩ := hcold T hT; obtain ⟨y₂, h₂⟩ := hmean T hT
  refine ⟨max y₁ y₂, fun y hy R hR n _ hn V hV => ?_⟩
  obtain ⟨hy1, hy2⟩ := max_le_iff.mp hy
  have hσ0 : 0 < R.params.threshold := by rw [hR.threshold_eq]; exact hT.σ_pos
  have hc4 := h₁ y hy1 R hR n hn V hV
  have hc : ∀ η, (coldChartSetting R V).InBalls η →
      IsCold R.params.threshold ((coldChartSetting R V).field η) := fun η hη x μ ν hμ => by
    rw [hR.threshold_eq]; linarith only [hc4 η hη x μ ν hμ, hT.σ_pos]
  have hflat : IsCold R.params.threshold (trivialField (n * R.params.side)) := SharedProofs.trivialField_isCold hσ0 _
  exact
    { subset_chart := Finset.Subset.refl _
      isHull := fun η hη => isHullState_empty _ (hc η hη) _
      hotLumps_eq := fun η hη => Eq.trans (torusHotLumps_eq_empty _ _ (hc η hη)) (torusHotLumps_eq_empty _ _ hflat).symm
      factor_ne_zero := by simp [coldChartSetting, chainComponents]
      far_from_support := by simp [coldChartSetting, torusHotSites_eq_empty _ _ hflat]
      curvature_lt := fun η hη b _ x μ ν hμ _ => hR.threshold_eq.symm ▸ hc4 η hη x μ ν hμ
      region_spec := Or.inl ⟨rfl, by rw [hR.threshold_eq]; exact hV⟩
      near_frame := fun b _ b' hb' hb'' _ => absurd hb' hb''
      isBaseChoice := by
        simp only [coldChartSetting, stepHotLumps_eq_empty _ _ hflat]; exact (isBaseChoice_empty_iff _ _).mpr rfl
      cutoff_ne_zero := fun b hb hb' _ => absurd hb hb'
      half_le_meanNorm := fun η hη b _ c _ => h₂ y hy2 R hR n hn V hV η hη c }
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.ImageDensities
open TorusFields TorusLumps StepGas StepSettings StepCosts ShareFamilies HoledShares RenormalizationStepParameters StepMarks
theorem eq_mul_exp_of_logs {ι : Type} [Fintype ι] {D₁ P c ξ c₁ ξ₁ x' A Dq Dp : ℝ} {ζ g ζ₁ g₁ a : ι → ℝ} (hc : 0 < c)
    (hξ : 0 < ξ) (hc₁ : 0 < c₁) (hξ₁ : 0 < ξ₁) (hq : Dq = D₁ * P * c * ξ) (h₁ : Dp = D₁ * c₁ * ξ₁) (lc : Real.log c =
    ∑ i, ζ i) (lξ : Real.log ξ = ∑ i, g i) (lc₁ : Real.log c₁ = ∑ i, ζ₁ i) (lξ₁ : Real.log ξ₁ = ∑ i, g₁ i)
    (hA : ∑ i, a i = A) : Dq = Dp * Real.exp (-x' * A + ∑ i, (ζ i + g i + x' * a i - (ζ₁ i + g₁ i))) * P := by
  have hsum : -x' * A + ∑ i, (ζ i + g i + x' * a i - (ζ₁ i + g₁ i)) =
      Real.log c + Real.log ξ - (Real.log c₁ + Real.log ξ₁) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hA, lc, lξ, lc₁, lξ₁]; ring
  rw [hsum, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hc, Real.exp_log hξ, Real.exp_log hc₁,
    Real.exp_log hξ₁, hq, h₁]
  field_simp
theorem abs_sub_le_of_parts {e₁ e₂ e₃ E zV zV' z₁ z₁' gV gV' g₁ g₁' aV aV' x' : ℝ}
    (h₁ : |zV - zV'| ≤ e₁) (h₂ : |z₁ - z₁'| ≤ e₁) (h₃ : |gV - gV'| ≤ e₂) (h₄ : |g₁ - g₁'| ≤ e₂)
    (h₅ : |x' * aV - x' * aV'| ≤ e₃) (hE : 4 * e₁ + 3 * e₂ + e₃ ≤ E) :
    |(zV + gV + x' * aV - (z₁ + g₁)) - (zV' + gV' + x' * aV' - (z₁' + g₁'))| ≤ E := by
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, h₅.1, h₅.2]
variable {n : ℕ} [NeZero n]
theorem torusHotSites_eq_empty {ℓ : StepParameters} {r : ℕ} {V : TorusField n} (h : IsHullState ℓ r V ∅) :
    torusHotSites ℓ V = ∅ := Finset.Subset.antisymm ((subset_thickening_self _ _).trans h.1) (Finset.empty_subset _)
theorem hotCaseGround_empty {R : StepSetup} {V : TorusField n} (h : IsHullState R.params R.nextRange V ∅)
    (ω : (∅ : Finset (TorusSite n)) → CoarseLabel R.labels.Ω R.params.side) :
    hotCaseGround R V ⟨∅, ω⟩ = coldCaseGround R V := by
  unfold hotCaseGround coldCaseGround coldRegion hotCoreSites emptyCoarseState
  simp only [torusHotSites_eq_empty h, ClusterExpansionOfAStep.ColdChart.thickening_empty]
  simp only [Finset.sdiff_empty, GasGround.mk.injEq, true_and]; congr 1
  exact funext fun z => absurd z.2 (Finset.notMem_empty _)
theorem noHotLumpNear_of_isHullState {ℓ : StepParameters} {r : ℕ} {V : TorusField n} {Y : Finset (TorusSite n)}
    {y : TorusSite n} {m : ℕ}
    (hY : IsHullState ℓ r V Y) (hno : ¬ ∃ h, OffsetInBox m h ∧ y + siteOfInt h ∈ Y) : NoHotLumpNear ℓ V y m := by
  intro z hz; by_contra! hc
  obtain ⟨e, hb, he⟩ := exists_offset_of_supDist_le z y m (by rwa [supDist_comm])
  exact hno ⟨e, hb, he ▸ (hY.1 (subset_thickening_self _ _ hz))⟩
theorem groundsAgreeNear_trivialField {R : StepSetup} {n n' m : ℕ} [NeZero n] [NeZero n'] (hs : 2 * m + 2 < n)
    (hs' : 2 * m + 2 < n') (y : TorusSite n) (y' : TorusSite n') :
    GroundsAgreeNear (coldCaseGround R (trivialField n)) (coldCaseGround R (trivialField n')) y y' m := by
  refine ⟨hs, hs', fun b _ => rfl, fun h _ => ?_, fun h _ => ?_⟩
  · show y + siteOfInt h ∈ (∅ : Finset (TorusSite n)) ↔ y' + siteOfInt h ∈ (∅ : Finset (TorusSite n')); simp
  · show (emptyCoarseState R : CoarseState R n).markAt _ = (emptyCoarseState R : CoarseState R n').markAt _
    rw [ClusterExpansionOfAStep.ColdGasIdentity.markAt_empty, ClusterExpansionOfAStep.ColdGasIdentity.markAt_empty]
theorem frame_bounds_of_range {R : StepSetup} (hF : R.IsWellPosed) {m : ℕ} (hm : (clusterRange R.nextCoupling : ℝ) / 64 ≤ m) :
    16 * R.frameReach ≤ m ∧ 2 ^ 17 ≤ m ∧ (clusterRange R.coupling : ℝ) - 1 ≤ 64 * m := by
  change (R.nextRange : ℝ) / 64 ≤ m at hm
  rw [div_le_iff₀' (by norm_num)] at hm; have hnext : R.nextRange ≤ 64 * m := by exact_mod_cast hm
  have hrange := hF.range_le; have hside := hF.range_ge_side
  have hpos := NeZero.pos R.params.side; refine ⟨?_, by omega, ?_⟩
  · unfold StepSetup.frameReach; omega
  · rw [sub_le_iff_le_add]; exact_mod_cast (show R.range ≤ 64 * m + 1 by omega)
open CoarseFactorLocality (coarseFactorExpansion_eq) in
open ClusterExpansionOfAStep.ComponentPrice (stateDensity_eq) in
theorem imageHasHullExpansion_holds (hGas : StepSettings.coarseStateGasStatement)
    (hSum : ClusterExpansionOfAStep.LogIntegralEqSumActivity)
    (hGs : StepGas.LogPartitionEqSumDensities) (hFg : ClusterExpansionOfAStep.GasDensityForgets)
    (hMk : StepGas.MarkedIntegralEqPartitionOfCouplingLe) (hLoc : StepLocality.DensityLocality)
    (hCI : StepSettings.ColdImageFactorsThroughColdStep)
    (hSC : StepSettings.coldFieldStateStatement) (hHG : StepGas.HullStateIsHotCase)
    (hZ : ClusterExpansionOfAStep.CoarseWeightZeroOfFactorZero)
    (hSg : StepSettings.SettingsAgreeOfGroundsAgree) (hSh : StepCosts.SharesSumToAction)
    (hHo : HoledShares.SharesOfHoledFieldsForget) (hFlat : BlockAverages.flatTopVanishingStatement)
    (hCG : StepGas.ColdCaseGroundActivityEq) : ImageHasHullExpansion := by
  obtain ⟨r, hr, bounds⟩ := AtSmallStepRate.and hGas (AtSmallStepRate.and hSum
    (AtSmallStepRate.and hGs (AtSmallStepRate.and hFg (AtSmallStepRate.and hMk (AtSmallStepRate.and hLoc hCI)))))
  refine ⟨r, hr, fun T hD hCS hrt => ?_⟩
  obtain ⟨⟨y1, g1⟩, ⟨y2, g2⟩, ⟨y3, g3⟩, ⟨y4, g4⟩, ⟨y5, g5⟩, ⟨y6, g6⟩, cold⟩ := bounds T hD hrt
  obtain ⟨y8, g8⟩ := cold hCS; obtain ⟨y9, g9⟩ := hHG T hD
  obtain ⟨y10, g10⟩ := StepFloors.eventuallyAbove T hD 1 1 one_pos one_pos
  refine ⟨max y1 (max y2 (max y3 (max y4 (max y5 (max y6 (max y8 (max y9 y10))))))),
    fun floor hy R hR hF hnext hnear h => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨u1, u2, u3, u4, u5, u6, u8, u9, u10⟩ := hy
  have fl := g10 R.coupling (u10.trans hR.le_coupling)
  have hB : R.params.B = T.B := by rw [hR.params_eq]; rfl
  obtain ⟨b1, b2, _, _⟩ := fl.stable_nearby.2 R.nextCoupling (by rw [← hB]; exact hnear)
  have gasForm := g1 floor u1 R hR b2; have partition := g3 floor u3 R hR b2
  have hotCase := g9 floor u9 R hR hF; have chain := hR.chainConstants hD
  have hσ : R.params.threshold ≤ T.σA := by rw [hR.threshold_eq]; linarith only [hD.σ_le, hD.σ_pos]
  have hσp : 0 < 9 / 8 * T.threshold := mul_pos (by norm_num) hD.σ_pos

  -- Normalize the weight against the trivial ground.
  have n₀_le_of_isBlockTorusSide (n : ℕ) (h : IsBlockTorusSide R.params n) : T.n₀ ≤ n := hR.n₀_eq ▸ h.coarse_floor
  have two_le_of_n₀_le (n : ℕ) (h : T.n₀ ≤ n) : 2 ≤ n := (by decide : 2 ≤ 4096).trans (hD.n₀_ge.trans h)
  have coldCaseGround_isAdmissible {n : ℕ} [NeZero n] (hn : T.n₀ ≤ n) {V : TorusField n}
      (hV : IsCold (9 / 8 * T.threshold) V) : (coldCaseGround R V).IsCanonicalGround :=
    Or.inl ⟨by rw [hR.n₀_eq]; exact hn, by rw [hR.threshold_eq]; exact hV, rfl, rfl, rfl⟩
  have coldCaseGround_trivialField_isAdmissible {n : ℕ} [NeZero n] (hn : T.n₀ ≤ n) :
      (coldCaseGround R (trivialField n)).IsCanonicalGround :=
    coldCaseGround_isAdmissible hn (TorusFields.isCold_trivialField_of_pos hσp _)
  have log_coldWeight {n : ℕ} [NeZero n] (hn : T.n₀ ≤ n) {G : GasGround R n} (hG : G.IsCanonicalGround) :
      Real.log G.coldWeight = ∑ Y : TorusSite n, G.groundSetting.blockActivity T.lam Y := by
    obtain ⟨hs, _, he, _⟩ := gasForm n G hG; exact he.symm ▸ g2 floor u2 R hR n hn _ hs
  have kernelImage_trivialField {n : ℕ} [NeZero n] (hn : T.n₀ ≤ n) : kernelImage R.params R.coupling R.functional n
    (trivialField n) = R.functional (n * R.params.side) (trivialField (n * R.params.side)) *
    (coldCaseGround R (trivialField n)).coldWeight * (coldCaseGround R (trivialField n)).xi ∅ := by
    obtain ⟨_, _, _, _, h⟩ := gasForm n _ (coldCaseGround_trivialField_isAdmissible hn)
    have hc : chainComponents R.nextRange (coldCaseGround R (trivialField n)).state.1 = ∅ := by
      show chainComponents R.nextRange (∅ : Finset (TorusSite n)) = ∅; simp [chainComponents]
    rw [hc, Finset.prod_empty, mul_one] at h
    rwa [← (hSC R hF n (hR.n₀_eq.trans_le hn)).1 (trivialField n) (emptyCoarseState R).2]
  have coarseStateWeight_hotCoreSites {n : ℕ} [NeZero n] (hside : IsBlockTorusSide R.params n)
      {V : TorusField n} {q : CoarseState R n} (hG : (hotCaseGround R V q).IsCanonicalGround) :
      coarseStateWeight R (hotCoreSites R V) V q = kernelImage R.params R.coupling R.functional n (trivialField n) *
        Real.exp (-R.nextCoupling * actionAtLevel R.params.coupling R.params.side (R.depth + 1)
          (Finset.univ \ thickening LumpContours.lumpRange (torusHotSites R.params V)) V +
          ∑ y, groundDensity R (hotCaseGround R V q) T.lam y) *
        ∏ X ∈ chainComponents R.nextRange q.1, coarseFactor V q X := by
    have hn := n₀_le_of_isBlockTorusSide n hside
    have h₁ := coldCaseGround_trivialField_isAdmissible hn
    obtain ⟨_, hc, _, _, hq⟩ := gasForm n _ hG
    obtain ⟨_, hc₁, _, _⟩ := gasForm n _ h₁
    have hA := hSh R.params.coupling R.params.side R.depth n (coldRegion R.params V) V (hR.coupling_nonneg hD)
      (Nat.pos_of_ne_zero (NeZero.ne _)) (two_le_of_n₀_le n hn)
    obtain ⟨hξ, hlog⟩ := (partition n _ hG).1
    obtain ⟨hξ₁, hlog₁⟩ := (partition n _ h₁).1
    exact eq_mul_exp_of_logs hc hξ hc₁ hξ₁ hq (kernelImage_trivialField hn)
      (log_coldWeight hn hG) hlog (log_coldWeight hn h₁) hlog₁ hA

  -- Match the centered density to the cold ground.
  have levelShare_trivialField {n : ℕ} [NeZero n] (Y : TorusSite n) :
      levelShare R.params.coupling R.params.side (R.depth + 1) Finset.univ Y (trivialField n) = 0 := by
    have top := hFlat (torusFrame R.params.side R.depth n) R.params.coupling
      (cellsOfSites (torusFrame R.params.side R.depth n) (Finset.univ : Finset (TorusSite n)))
      (hR.coupling_nonneg hD) hF.admissible.L_odd
    exact top.2.2 _
  have centered_renormalizedDensity {n : ℕ} [NeZero n] (hn : T.n₀ ≤ n) {V : TorusField n}
      (hV : IsCold (9 / 8 * T.threshold) V) (y : TorusSite n) :
      centered (R.renormalizedDensity T.lam) n y V = groundDensity R (coldCaseGround R V) T.lam y := by
    have hf : IsCold (9 / 8 * T.threshold) (trivialField n) := TorusFields.isCold_trivialField_of_pos hσp _
    have s1 := (g8 floor u8 R hR n hn V hV).2 y
    have s2 := (g8 floor u8 R hR n hn (trivialField n) hf).2 y
    have m1 := (g5 floor u5 R hR b2 n hn V hV).2 y
    have m2 := (g5 floor u5 R hR b2 n hn (trivialField n) hf).2 y
    have z1 := hCG R n V T.lam y hF.admissible.L_odd (two_le_of_n₀_le n hn)
    have z2 := hCG R n (trivialField n) T.lam y hF.admissible.L_odd (two_le_of_n₀_le n hn)
    have a1 := levelShare_trivialField y
    have hs (W : TorusField n) : levelShareFamily R.params.coupling R.params.side (R.depth + 1) n y W =
        levelShare R.params.coupling R.params.side (R.depth + 1) Finset.univ y W := dif_neg (NeZero.ne n)
    simp only [centered, StepSetup.renormalizedDensity, densitiesLessMultiple, sumOfFour, hs, groundDensity,
      GasGround.totalDensity, hnext, StepSetup.shiftedCoupling, show (coldCaseGround R V).region = Finset.univ from rfl,
      show (coldCaseGround R V).coarse = V from rfl]
    linear_combination s2 - s1 - m1 + m2 - z1 + z2 + (R.couplingShift T.lam - R.coupling) * a1

  -- Compare the two ground densities, including the contribution from the trivial field.
  have groundDensity_forget {n n' : ℕ} [NeZero n] [NeZero n'] {G : GasGround R n} {G' : GasGround R n'}
      {y : TorusSite n} {y' : TorusSite n'} {m : ℕ} (hn : T.n₀ ≤ n) (hn' : T.n₀ ≤ n')
      (hG : G.IsCanonicalGround) (hG' : G'.IsCanonicalGround)
      (hag : GroundsAgreeNear G G' y y' m) (hm : (clusterRange R.nextCoupling : ℝ) / 64 ≤ m)
      (ha : |levelShare R.params.coupling R.params.side (R.depth + 1) G.region y G.coarse -
          levelShare R.params.coupling R.params.side (R.depth + 1) G'.region y' G'.coarse| ≤
        R.params.threshold ^ 2 * T.N 0 * Real.exp (-T.δ₁ * ((m - 2 ^ 16 : ℕ) : ℝ))) :
      |groundDensity R G T.lam y - groundDensity R G' T.lam y'| ≤ Real.exp (-R.params.decayRate * m) := by
    obtain ⟨h16, h17, h64⟩ := frame_bounds_of_range hF hm
    have hodd := hF.admissible.L_odd
    obtain ⟨hδ, _, _, _, _, _, _, hNpos, _⟩ := chain
    have hN := hNpos 0
    have hf := coldCaseGround_trivialField_isAdmissible hn
    have hf' := coldCaseGround_trivialField_isAdmissible hn'
    have hfa := groundsAgreeNear_trivialField (R := R) hag.lt_extent hag.lt_extent' y y'
    have localEstimate := g6 floor u6 R hR n n' hn hn'
    have z1 := (localEstimate _ _ y y' m (gasForm n G hG).1 (gasForm n' G' hG').1).2 h16
      (hSg R n n' G G' y y' m hodd (two_le_of_n₀_le n hn) (two_le_of_n₀_le n' hn') hag)
    have z2 := (localEstimate _ _ y y' m (gasForm n _ hf).1 (gasForm n' _ hf').1).2 h16
      (hSg R n n' _ _ y y' m hodd (two_le_of_n₀_le n hn) (two_le_of_n₀_le n' hn') hfa)
    have decay1 := g4 floor u4 R hR b2 n n' G G' y y' m hG hG' h16 hag
    have decay2 := g4 floor u4 R hR b2 n n' _ _ y y' m hf hf' h16 hfa
    have hxpos := hF.coupling_pos
    have hx'pos : 0 < R.nextCoupling := by linarith only [hxpos, b1]
    have hshare : |R.nextCoupling * levelShare R.params.coupling R.params.side (R.depth + 1) G.region y G.coarse -
        R.nextCoupling * levelShare R.params.coupling R.params.side (R.depth + 1) G'.region y' G'.coarse| ≤
        2 * R.coupling * T.N 0 * Real.exp (-(T.δ₁ * m / 2)) := by
      rw [← mul_sub, abs_mul, abs_of_pos hx'pos, mul_assoc (2 * R.coupling)]
      have h2x : R.nextCoupling ≤ 2 * R.coupling := by linarith only [b2, hxpos]
      refine mul_le_mul h2x (ha.trans ?_) (abs_nonneg _) (by positivity)
      have hσ1 : R.params.threshold ^ 2 ≤ 1 := pow_le_one₀ hF.admissible.σ_pos.le (hR.threshold_eq.trans_le hD.σ_one)
      refine mul_le_mul (mul_le_of_le_one_left hN.le hσ1) ?_ (Real.exp_pos _).le hN.le
      rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ hδ.le
      rw [Nat.cast_sub (by omega)]; push_cast
      linarith only [show (2 : ℝ) ^ 17 ≤ m by exact_mod_cast h17]
    rw [StepParameters.decayRate, hR.rt_eq, neg_mul]
    exact abs_sub_le_of_parts (z1.1.trans z1.2) (z2.1.trans z2.2) decay1 decay2 hshare (fl.chain_tail m h64)
  have isCold_of_threshold {n : ℕ} {V : TorusField n} (hV : IsCold R.params.threshold V) :
      IsCold (9 / 8 * T.threshold) V := fun x μ ν hlt => by
    have h1 := hV x μ ν hlt; have h2 := hF.admissible.σ_pos
    rw [hR.threshold_eq] at h1 h2; linarith only [h1, h2]

  -- The hull formula, its empty-state specialization and the two locality estimates.
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ hside V Y ω hq
    simp only [coarseWeightExpansion, dif_neg (NeZero.ne n), coarseFactorExpansion, StepSetup.stateDensity]
    by_cases hz : ∃ X ∈ chainComponents R.nextRange Y, coarseFactor V ⟨Y, ω⟩ X = 0
    · rw [hZ R hF n hside V ⟨Y, ω⟩ hq hz]; obtain ⟨X, hX, h0⟩ := hz
      erw [(show ∏ X ∈ chainComponents (clusterRange R.nextCoupling) Y, coarseFactor V ⟨Y, ω⟩ X = 0 from
        Finset.prod_eq_zero hX h0), mul_zero]
    · push Not at hz; exact coarseStateWeight_hotCoreSites hside (Or.inr (hotCase n hside V ⟨Y, ω⟩ hq hz))
  · intro n _ hside V ω y hq; erw [stateDensity_eq, hotCaseGround_empty hq ω]
    exact (centered_renormalizedDensity (n₀_le_of_isBlockTorusSide n hside)
      (isCold_of_threshold (TorusLumps.isCold_of_isHullState_empty hF.admissible hside.1 hq)) y).symm
  · intro n n' _ _ hs hs' W W' Y Y' ω ω' y y' m hq hq' hΦ hΦ' hm hag
    simp only [coarseFactorExpansion, dif_neg (NeZero.ne n), dif_neg (NeZero.ne n')] at hΦ hΦ'
    erw [stateDensity_eq, stateDensity_eq]
    obtain ⟨_, h17, _⟩ := frame_bounds_of_range hF hm
    have hG : (hotCaseGround R W ⟨Y, ω⟩).IsCanonicalGround := Or.inr (hotCase n hs W ⟨Y, ω⟩ hq hΦ)
    have hG' : (hotCaseGround R W' ⟨Y', ω'⟩).IsCanonicalGround := Or.inr (hotCase n' hs' W' ⟨Y', ω'⟩ hq' hΦ')
    refine groundDensity_forget (n₀_le_of_isBlockTorusSide n hs) (n₀_le_of_isBlockTorusSide n' hs')
      hG hG' (hG.agreeNear hG' hag) hm ?_
    refine (hHo T.δ₁ T.lam R.anchorRadius T.σA T.cg T.N R.params chain
      hF.admissible hσ R.depth n n' W W' y y' m hs.1
      (by omega) hag.1 hag.2.1 hag.2.2.1).1 hs'.1 ?_
    if hex : ∃ h, OffsetInBox m h ∧ y + siteOfInt h ∈ Y then exact Or.inl (hag.2.2.2.2.2 hex) else ?neg
    · refine Or.inr ⟨noHotLumpNear_of_isHullState hq hex, noHotLumpNear_of_isHullState hq' ?_⟩
      exact fun ⟨h, hh, hy⟩ => hex ⟨h, hh, (hag.2.2.2.1 h hh).mpr hy⟩
  · intro n n' _ _ hs hn' W W' Y ω ω' y y' m hq hcold hΦ hm hag
    simp only [coarseFactorExpansion, dif_neg (NeZero.ne n)] at hΦ
    have hn'' : T.n₀ ≤ n' := by rw [← hR.n₀_eq]; exact hn'
    have hW9 := isCold_of_threshold hcold; erw [stateDensity_eq, centered_renormalizedDensity hn'' hW9 y']
    obtain ⟨_, h17, _⟩ := frame_bounds_of_range hF hm
    have hG : (hotCaseGround R W ⟨Y, ω⟩).IsCanonicalGround := Or.inr (hotCase n hs W ⟨Y, ω⟩ hq hΦ)
    have hG' := coldCaseGround_isAdmissible hn'' hW9
    rw [show ω' = (emptyCoarseState R : CoarseState R n').2 from
      funext fun z => absurd z.2 (Finset.notMem_empty _)] at hag
    refine groundDensity_forget (n₀_le_of_isBlockTorusSide n hs) hn'' hG hG' (hG.agreeNear hG' hag) hm ?_
    have hno : NoHotLumpNear R.params W y m := noHotLumpNear_of_isHullState hq
      (fun ⟨h, hh, hy⟩ => absurd ((hag.2.2.2.1 h hh).mp hy) (Finset.notMem_empty _))
    exact (hHo T.δ₁ T.lam R.anchorRadius T.σA T.cg T.N R.params chain
      hF.admissible hσ R.depth n n' W W' y y' m hs.1
      (by omega) hag.1 hag.2.1 hag.2.2.1).2 hcold hno
end YangMills.Construction.ImageDensities

namespace YangMills.Construction.StepSettings
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps StepCosts
open BlockPlaces in
theorem chartBondCountPerBlock_holds : ChartBondCountPerBlock := by
  intro L n _ _ hL hn Y
  have hfree (x : TorusSite (n * L)) (i : Fin 4) :
      (x, i) ∈ chartBonds L n ↔ ¬ ChartBondCount.isTree L (siteOffset x, i) := by
    rw [CongruentAdmission.mem_chartBonds_iff hL hn]
    simp only [ChartBondCount.isTree, TopLevelSites.IsTreeOffset, TopLevelSites.halfWidth,
      CongruentBoxes.refinedOffset, Pi.zero_apply, mul_zero, zero_add]
  unfold chartBondCount
  apply Finset.card_nbij' (fun b => (siteOffset b.1, b.2)) (fun b => (blockSite Y b.1, b.2))
  · rintro ⟨x, i⟩ hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfree x i).mp (Finset.mem_filter.mp hb).1⟩
  · rintro ⟨o, i⟩ he; refine Finset.mem_filter.mpr ⟨(hfree _ _).mpr ?_, parentBlock_blockSite Y o⟩
    rw [siteOffset_blockSite]; exact (Finset.mem_filter.mp he).2
  · rintro ⟨x, i⟩ hx; have h : parentBlock L x = Y := (Finset.mem_filter.mp hx).2
    exact Prod.ext (h ▸ blockSite_parentBlock_siteOffset x) rfl
  · rintro ⟨o, i⟩ _; exact Prod.ext (siteOffset_blockSite Y o) rfl
end YangMills.Construction.StepSettings

namespace YangMills.Construction.ShareEvaluation
open BlockAverages ColdStepAtMirrorFrames RenormalizationStepParameters StepCosts
open TorusFields (TorusSite TorusField readAtLevel torusFrame cellsOfSites)
open ClusterExpansionOfAStep.LevelShare
def LevelShareEqMinimalSiteShare : Prop := ∀ T : ParameterAssignment, T.Admissible → ∀ (t n : ℕ) [NeZero n],
    T.n₀ ≤ n → ∀ W : TorusField (n * T.side), TorusFields.IsCold T.threshold W → ∀ y : TorusSite (n * T.side),
    levelShare T.coupling T.side t Finset.univ y W = minimalSiteShare (F := torusFrame T.side t n) T.coupling
    (torusSiteInFrame (torusFrame T.side t n) (torusFrame T.side t n).depth y)
    (readAtLevel (torusFrame T.side t n) (torusFrame T.side t n).depth W)

theorem levelShareEqMinimalSiteShare_holds : LevelShareEqMinimalSiteShare := by
  intro T hT t n _ hn W hW y
  have hL := hT.L_odd; have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hs : 64 ≤ n * T.side := by nlinarith [(hT.n₀_ge : 4096 ≤ T.n₀), (hL.pos : 1 ≤ T.side)]
  have hcells : cellsOfSites (torusFrame T.side t n) (Finset.univ : Finset (TorusSite n)) =
      finiteCells (torusFrame T.side t n) := TopLevelSites.cellsOfSites_univ fun _ => rfl
  have hex := CellShares.exists_minimizing_chain_below T.coupling (finiteCells (torusFrame T.side t n))
    (readAtLevel (torusFrame T.side t n) t W)
  change levelShare T.coupling T.side t Finset.univ y W =
    minimalSiteShare T.coupling (torusSiteInFrame (torusFrame T.side t n) t y) (readAtLevel (torusFrame T.side t n) t W)
  unfold minimalSiteShare; rw [dif_pos hex]
  cases t with
  | zero =>
    simpa only [MarkedIntegrals.MarkedIntegralIdentity.sitesInBlocks_univ, hcells] using
      (levelShare_zero hL (by omega) T.coupling Finset.univ W hex.choose hex.choose_spec.1 y)
  | succ k =>
    have hS : cellsOfSites (upperFrame T.side k n) (Finset.univ : Finset (TorusSite (n * T.side))) =
        finiteCells (upperFrame T.side k n) := TopLevelSites.cellsOfSites_univ fun _ => rfl
    have hm := sitesCorrespond_of_sharePeriods (L := T.side) (k := k) (side := fun _ => n)
      (sharePeriods_lowerFrame (L := T.side) (j := k) (ext := fun _ => n) hL (fun _ => hn0))
    have hmin : IsMinimalChain T.coupling (finiteCells (upperFrame T.side k n))
        (readAtLevel (upperFrame T.side k n) (k + 1) W) (liftChain hex.choose) := by
      refine ⟨?_, fun Z hZ => ?_⟩
      · funext s i; show hex.choose (k + 1) (toLower (k + 1) s) i = _
        exact (congrFun (congrFun hex.choose_spec.1 _) _).trans (readAtLevel_toLower W s i)
      · refine (chainAction_liftChain hm T.coupling hex.choose).le.trans
          ((hex.choose_spec.2 (lowerChain Z) ?_).trans_eq (chainActionBelow_lowerChain hm T.coupling Z))
        funext s i; have htop : Z (k + 1) = readAtLevel (upperFrame T.side k n) (k + 1) W := hZ
        show Z (k + 1) (toUpper (k + 1) s) i = _; rw [htop, ← readAtLevel_toLower]
        exact congrArg (fun u => readAtLevel (lowerFrame T.side k n) (k + 1) W u i)
          (toLower_toUpper (j := k + 1) le_rfl s)
    have hreg := TopLevelSites.isOrthantRegular_finiteCells (F := upperFrame T.side k n)
      (fun _ => Nat.mul_pos hn0 hL.pos) 1024
    have hσ : T.threshold ≤ T.σA := by linarith only [hT.σ_le, hT.σ_pos]
    have hchain := hT.chain.2.2.2.2.2.2.2.2 (upperFrame T.side k n) 1024 _ rfl (Or.inr fun _ =>
      hs) le_rfl hreg T.threshold _ hT.σ_pos hσ (TopLevelSites.isCold_readAtLevel (n := n * T.side) (fun _ => rfl) hW)
    change minimalCellShare T.coupling (cellsOfSites (upperFrame T.side k n) Finset.univ)
      (torusSiteInFrame (upperFrame T.side k n) (k + 1) y) (readAtLevel (upperFrame T.side k n) (k + 1) W) = _
    rw [hS, torusSiteInFrame_upper]
    exact (hchain.2.2.1.2.2.1 _ hmin _).symm.trans (cellShare_liftChain hm T.coupling _ _)
end YangMills.Construction.ShareEvaluation
