import YangMills.Polymers.Defects.SitesOfBlocksAndCells
import YangMills.Polymers.Contours.SumOfTheDensities
import YangMills.Polymers.Contours.ChartOnTheTorus
import YangMills.Polymers.Contours.ContoursOnTheTorus
noncomputable section
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames TopLevelSites TorusFields TorusLumps TorusBlocks TorusFrame
  StepSettings StepCosts StepMarks LevelAction
variable {R : StepSetup} {n : ℕ} [NeZero n]
def StepSettings.ChartSetting.sitesUnderRegion (s : ChartSetting R n) : Finset (TorusSite (n * R.params.side)) :=
  sitesInBlocks R.params.side s.region
def StepSettings.ChartSetting.IsNearFree (s : ChartSetting R n) (b : TorusBond (n * R.params.side)) : Prop :=
  ∃ b₀ ∈ s.free, supDist b₀.1 b.1 ≤ 2 * R.range + 2
structure StepSettings.StepSetup.IsLargeRange (R : StepSetup) : Prop where
  range_large : 64 * R.params.side + 2 ^ 16 ≤ R.range
  range_le_succ : R.range ≤ R.nextRange + 1
namespace FreeBonds
theorem mem_coolRegion_of_near_free {s : ChartSetting R n} (hs : s.IsAdmissible) (hR : R.IsLargeRange)
    {b₀ : TorusBond (n * R.params.side)} (hb : b₀ ∈ s.free)
    {y : TorusSite (n * R.params.side)} (hy : supDist b₀.1 y ≤ 3 * R.range) : y ∈ s.coolRegion := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
  obtain ⟨z, hz, hd⟩ := (mem_thickening _ _ _).mp h
  have h1 := hs.far_from_support b₀ hb z (Finset.mem_union_right _ hz)
  have h2 := supDist_triangle b₀.1 y z; have h3 := hR.range_large
  have h4 : lumpRange = 2 ^ 12 := rfl; omega
theorem parentBlock_mem_region_of_near_free {s : ChartSetting R n} (hs : s.IsAdmissible) (hR : R.IsLargeRange)
    {b₀ : TorusBond (n * R.params.side)} (hb : b₀ ∈ s.free) {y : TorusSite (n * R.params.side)}
    (hy : supDist b₀.1 y ≤ 3 * R.range) : parentBlock R.params.side y ∈ s.region := by
  rcases hs.region_spec with ⟨h1, -⟩ | ⟨-, h1, h2⟩
  · exact h1.symm ▸ Finset.mem_univ _
  · refine h1.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    obtain ⟨z, hz, hd⟩ := (mem_thickening _ _ _).mp h
    have h3 : parentBlock R.params.side y ∈ thickening (2 * R.nextRange) (torusHotSites R.params s.coarse) := by
      refine (mem_thickening _ _ _).mpr ⟨z, hz, ?_⟩
      have h4 := hR.range_large; have h5 := hR.range_le_succ
      have h6 : lumpRange = 2 ^ 12 := rfl; omega
    have h4 := h2 b₀ hb y h3
    have h5 := hR.range_large; omega
end FreeBonds
theorem StepSettings.ChartSetting.exists_stepSituation {s : ChartSetting R n}
    (hs : s.IsAdmissible) (hn : R.params.n₀ ≤ n) : ∃ (C : Finset (TorusSite n)) (σ' : ℝ),
    IsStepSituation R.params R.nextRange s.coarse s.region C σ' ∧ ∀ b ∈ s.free, ∀ z : TorusSite
    (n * R.params.side), parentBlock R.params.side z ∈ C → 4 * R.range ≤ supDist b.1 z + R.params.side + 1 := by
  rcases hs.region_spec with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact ⟨∅, 9 / 8 * R.params.threshold, Or.inr ⟨hn, h2, h1, rfl, rfl⟩, fun _ _ _ hz => absurd hz (by simp)⟩
  · exact ⟨minimalHull R.params R.nextRange s.coarse, R.params.threshold, Or.inl ⟨h1, h2, rfl, rfl⟩, h3⟩
namespace FreeBonds
open ClusterExpansionOfAStep.SettingRegionFacts
theorem isRegularRegion_coolRegion (hc : ComplementOfThickenedLumpsRegular) (hfit : R.params.Admissible)
    (s : ChartSetting R n) : IsRegularRegion s.coolRegion 1024 :=
  isLocallyOrthantClosed_mono (by norm_num : 1024 ≤ 2047)
    (isLocallyOrthantClosed_of_cells (m := n * R.params.side) (F := torusFrame R.params.side 0 (n * R.params.side)) (fun _ => rfl)
      (isOrthantRegular_cellsOfSites_compl_thickening hc hfit (Dvd.intro_left n rfl) (fun _ => rfl) s.fine))
theorem isRegularRegion_sitesUnderRegion (hfit : R.params.Admissible) (s : ChartSetting R n) {F : BlockFrame}
    (hnF : ∀ i, F.extent i = n) (h : IsOrthantRegular (cellsOfSites F s.region) 2047) :
    IsRegularRegion s.sitesUnderRegion 1024 :=
  isLocallyOrthantClosed_sitesInBlocks (L := R.params.side) (by norm_num : 2 ≤ 1024)
    (by have := hfit.L_ge; omega)
    (isLocallyOrthantClosed_mono (by norm_num : 1024 ≤ 2047) (isLocallyOrthantClosed_of_cells hnF h))
theorem isColdOn_coolRegion (hfit : R.params.Admissible) {σA : ℝ} (hσ : R.params.threshold ≤ σA)
    (s : ChartSetting R n) {W : TorusField (n * R.params.side)}
    (hW : torusHotSites R.params W = torusHotSites R.params s.fine) : IsColdOn σA s.coolRegion W := fun p hp => by
  obtain ⟨hlt, hc⟩ := mem_plaquettesIn.mp hp
  refine (TopLevelSites.cold_off_hotSites hfit (Dvd.intro_left n rfl) ?_ hlt).trans_le hσ
  rw [hW]; exact hc p.1 (base_mem_plaquetteVertices p.1 p.2.1 p.2.2)
-- Sum
theorem sum_bond_ends (g : TorusBond n → ℝ) :
    ∑ Y : TorusSite n, ∑ i : Fin 4, (g (Y, i) + g (Y - TorusFields.unitStep n i, i)) = 2 * ∑ c : TorusBond n, g c := by
  simp only [Finset.sum_add_distrib]; rw [Fintype.sum_prod_type]
  have h : ∑ Y : TorusSite n, ∑ i : Fin 4, g (Y - TorusFields.unitStep n i, i) = ∑ Y : TorusSite n, ∑ i : Fin 4, g (Y, i) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fintype.sum_equiv (Equiv.subRight (TorusFields.unitStep n i)) _ _ fun Y => rfl
  exact h.symm ▸ (by ring)
end FreeBonds
theorem StepSettings.ChartSetting.costSum_eq (hS : SharesSumToAction) (hfit : R.params.Admissible)
    (h2 : 2 ≤ n) (s : ChartSetting R n) (η : FreeCoords s.free) (hη : torusHotSites R.params (s.field η) =
    torusHotSites R.params s.fine) : s.costSum η = actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion
    (s.field η) + R.params.coupling * ∑ c : TorusBond n, bondFit R.params (s.field η) s.coarse s.bases c := by
  have hm : 2 ≤ n * R.params.side := h2.trans (Nat.le_mul_of_pos_right n hfit.L_odd.pos)
  have ha : 0 ≤ R.params.coupling := by linarith [hfit.a_ge]
  unfold StepSettings.ChartSetting.costSum blockCost
  rw [Finset.sum_add_distrib, TorusLumps.sum_sitesInBlocks_univ, ← Finset.mul_sum, FreeBonds.sum_bond_ends, hη]
  have e := StepCosts.sum_levelShare_all_levels hS ha hfit.L_odd.pos hm R.depth s.coolRegion (s.field η)
  unfold StepSettings.ChartSetting.coolRegion at e ⊢; rw [e]; ring
end YangMills.Construction
namespace YangMills.Construction.SettingFits
open YangMills.Construction YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TopLevelSites YangMills.Construction.TorusContours YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.TorusBlocks YangMills.Construction.TorusPaths YangMills.Construction.StepCosts YangMills.Construction.StepSettings YangMills.Construction.PlainAlignment YangMills.Construction.HoleSites YangMills.Construction.BlockSites
section Boxes
variable {F : BlockFrame}
theorem readAtLevel_gaugeTransform {j m : ℕ} [NeZero m] (hp : ∀ i, F.period j i = m) (g : TorusSite m → UnitQuaternion)
    (W : TorusField m) : readAtLevel F j (TorusFields.gaugeTransform g W) =
      BlockAverages.gaugeTransform (fun y => g (toTorusSite m y)) (readAtLevel F j W) := funext fun y => funext fun i => by
  show g (toTorusSite m y) * W (toTorusSite m y) i * (g (toTorusSite m y + TorusFields.unitStep m i))⁻¹ =
    g (toTorusSite m y) * W (toTorusSite m y) i * (g (toTorusSite m (y + BlockAverages.unitStep j i)))⁻¹
  rw [FrameTorusAction.toTorusSite_add hp, FrameTorusAction.toTorusSite_unitStep hp]
variable {n : ℕ} [NeZero n]
theorem torusSiteInFrame_add_unitStep (hn : ∀ i, F.extent i = n) (Y : TorusSite n) (i : Fin 4) :
    torusSiteInFrame F F.top (Y + TorusFields.unitStep n i) =
      torusSiteInFrame F F.top Y + BlockAverages.unitStep F.top i := by
  exact torusSiteInFrame_step (period_top_of_extent hn) Y i
theorem toTorusSite_cell (y : TorusSite n) (L : ℕ) : toTorusSite n
    (torusSiteInFrame (stepBlockFrame L n) (stepBlockFrame L n).top y) = y := toTorusSite_torusSiteInFrame
    (F := stepBlockFrame L n) (j := (stepBlockFrame L n).top) (period_top_of_extent (fun _ => rfl)) y
theorem toTorusSite_cell_add (y : TorusSite n) (L : ℕ) (i : Fin 4) :
    toTorusSite n (torusSiteInFrame (stepBlockFrame L n) (stepBlockFrame L n).top y +
      BlockAverages.unitStep (stepBlockFrame L n).top i : (stepBlockFrame L n).Cell) = y + TorusFields.unitStep n i := by
  rw [← torusSiteInFrame_add_unitStep (F := stepBlockFrame L n) (fun _ => rfl), toTorusSite_cell]
-- Translating the two-block locality principle to torus fields also allows
-- the two sets of lumps and their base choices to differ outside the blocks.
theorem contourMean_eq_on_blocks {R : StepSetup} (hread : ContourMeanReadsTwoBlocks)
    (hodd : Odd R.params.side) (hn : 2 ≤ n) (s : ChartSetting R n) {J : ℕ}
    {H h h' : Finset (Finset ((stepBlockFrame R.params.side n).Site 0))}
    (hb : IsBaseChoice J H s.bases) (e : TorusBond n) {b' : BaseChoice R.params.side n}
    {W W' : TorusField (n * R.params.side)} (he : ∀ y : (stepBlockFrame R.params.side n).Cell,
      toTorusSite n y = e.1 ∨ toTorusSite n y = e.1 + TorusFields.unitStep n e.2 →
      nearbyLumps h y = nearbyLumps h' y ∧ s.bases y = b' y)
    (hW : ∀ x i, parentBlock R.params.side x = e.1 ∨ parentBlock R.params.side x = e.1 + TorusFields.unitStep n e.2 →
      W x i = W' x i) :
    contourMean R.params.baseDepth h s.bases (readAtLevel (stepBlockFrame R.params.side n) 0 W)
      (torusSiteInFrame (stepBlockFrame R.params.side n) 1 e.1, e.2) =
    contourMean R.params.baseDepth h' b' (readAtLevel (stepBlockFrame R.params.side n) 0 W')
      (torusSiteInFrame (stepBlockFrame R.params.side n) 1 e.1, e.2) := by
  let F := stepBlockFrame R.params.side n
  let y : (stepBlockFrame R.params.side n).Site 1 := torusSiteInFrame F 1 e.1
  have p := toTorusSite_cell e.1 R.params.side
  have q := toTorusSite_cell_add e.1 R.params.side e.2
  have l := he y (.inl p)
  have r := he (y + BlockAverages.unitStep 1 e.2) (.inr q)
  have mem := TorusContours.mem_sitesBelow_of_isBaseChoice (F := F) hodd.pos hb
  refine hread R.params.side n R.params.baseDepth hodd hn h h' s.bases b' _ _ y e.2 l.1 r.1 l.2 (mem _) r.2 (mem _) ?_
  refine @fun z i hz _ => hW (toTorusSite (n * R.params.side) z) i ?_
  have block (u : F.Cell) (hu : z ∈ sitesBelow 0 u) :
      parentBlock R.params.side (toTorusSite (n * R.params.side) z) = toTorusSite n u := by
    obtain ⟨w, hw, e⟩ := (TorusContours.mem_sitesBelow_iff u z).mp hu
    exact e.symm ▸ parentBlock_siteAtOffset u hw
  exact hz.elim (fun t => .inl ((block _ t).trans p)) (fun t => .inr ((block _ t).trans q))
theorem contourMean_eq_plainContourAverage_axialGauge [∀ j i, NeZero (F.period j i)] (hn : ∀ i, F.extent i = n)
    (hL : Odd F.blockSide) (h2 : 2 ≤ n) [NeZero (n * F.blockSide)] (J₀ : ℕ)
    {H : Finset (Finset (F.Site F.depth))} {b : F.Cell → F.Site F.depth} (W₀ W : TorusField (n * F.blockSide))
    (Y : TorusSite n) (i : Fin 4) (h1 : nearbyLumps H (torusSiteInFrame F F.top Y) = ∅)
    (h3 : nearbyLumps H (torusSiteInFrame F F.top (Y + TorusFields.unitStep n i)) = ∅)
    (hb1 : b (torusSiteInFrame F F.top Y) = cellCentre F.depth (torusSiteInFrame F F.top Y))
    (hb2 : b (torusSiteInFrame F F.top (Y + TorusFields.unitStep n i)) =
      cellCentre F.depth (torusSiteInFrame F F.top (Y + TorusFields.unitStep n i))) :
    contourMean J₀ H b (readAtLevel F F.depth W) (torusSiteInFrame F F.top Y, i) =
      plainContourAverage F.blockSide Y i (TorusFields.gaugeTransform
        (fun x => axialGauge 1 (readAtLevel F F.depth W₀) (torusSiteInFrame F F.depth x)) W) := by
  have hP := period_depth_of_extent hn
  rw [torusSiteInFrame_add_unitStep hn Y i] at h3 hb2
  set γ : TorusSite (n * F.blockSide) → UnitQuaternion :=
    fun x => axialGauge 1 (readAtLevel F F.depth W₀) (torusSiteInFrame F F.depth x) with hγ
  have hread := readAtLevel_gaugeTransform hP γ W
  have hγc (z : F.Cell) : γ (toTorusSite (n * F.blockSide) (cellCentre F.depth z)) = 1 := by
    simp only [hγ]; rw [torusSiteInFrame_toTorusSite hP]
    exact GaugeFixing.axialGauge_cellCentre (F := F) (fun i => by rw [hn]; exact NeZero.pos n) hL 1 _ z
  have g := contourMean_gaugeTransform J₀ H (fun y => γ (toTorusSite (n * F.blockSide) y)) b
    (readAtLevel F F.depth W) (torusSiteInFrame F F.top Y, i)
  rw [← hread, TorusLumps.AwayFromLumps.contourMean_eq_contourAverage hL.pos hL
    (readAtLevel F F.depth (TorusFields.gaugeTransform γ W)) h1 h3 hb1 hb2,
    TorusContours.contourAverage_readAtLevel hn] at g
  dsimp only at g; rw [hb1, hb2, hγc, hγc] at g; simpa using g.symm
end Boxes
section Setting
variable {R : StepSetup} {n : ℕ} [NeZero n]
def _root_.YangMills.Construction.StepSettings.ChartSetting.nearBonds (s : ChartSetting R n) : Finset (TorusBond n) :=
  open Classical in Finset.univ.filter fun c => ∃ b ∈ s.free, supDist (parentBlock R.params.side b.1) c.1 ≤ 16
theorem stepBlockFrame_extent (R : StepSetup) (n : ℕ) : ∀ i, (stepBlockFrame R.params.side n).extent i = n :=
  fun _ => rfl
theorem nearbyLumps_stepHotLumps_eq_empty (hfit : R.params.Admissible) {s : ChartSetting R n}
    (hs : s.IsAdmissible) (hR : R.IsLargeRange) {W : TorusField (n * R.params.side)} (hW : torusHotSites R.params W =
    torusHotSites R.params s.fine) {b₀ : TorusBond (n * R.params.side)} (hb : b₀ ∈ s.free) {Y : TorusSite n}
    (hY : supDist (parentBlock R.params.side b₀.1) Y ≤ 17) : nearbyLumps (stepHotLumps R.params W)
    (torusSiteInFrame (stepBlockFrame R.params.side n) (stepBlockFrame R.params.side n).top Y) = ∅ := by
  refine InBoxTransfer.nearbyLumps_eq_empty_of_no_hot_site hfit W Y fun z hz hd => ?_
  have h6 := hs.far_from_support b₀ hb z (Finset.mem_union_right _ (hW ▸ hz))
  have h7 := supDist_le_mul_supDist_parentBlock_add_one hfit.L_odd b₀.1 z
  have h8 := supDist_triangle (parentBlock R.params.side b₀.1) Y (parentBlock R.params.side z)
  have h9 := hR.range_large
  have h10 : supDist (parentBlock R.params.side b₀.1) (parentBlock R.params.side z) + 1 ≤ 20 := by omega
  have := Nat.mul_le_mul_left R.params.side h10; omega
end Setting
end YangMills.Construction.SettingFits
end
