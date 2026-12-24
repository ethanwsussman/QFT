import YangMills.Polymers.Contours.OffsetsOfAContour
import YangMills.Polymers.Contours.FitsOfASetting
namespace YangMills.Construction.NearFields
open scoped Quaternion
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusLumps YangMills.Construction.TorusFrame YangMills.Construction.TorusContours YangMills.Construction.ContourOffsets
variable {F : BlockFrame} [∀ j i, NeZero (F.period j i)]
theorem siteAtOffset_mem_sitesBelow_of_inSlab {y : F.Cell} {i : Fin 4} {u : Fin 4 → ℤ}
    (hu : InSlab F.blockSide i u) (hL : Odd F.blockSide) : (siteAtOffset y u : F.Site F.depth) ∈ sitesBelow F.depth y ∨
      (siteAtOffset y u : F.Site F.depth) ∈ sitesBelow F.depth (y + unitStep F.top i) := by
  obtain ⟨s, hs⟩ := hL
  have ht : ((F.blockSide : ℤ) - 1) / 2 = s := by omega
  by_cases hc : u i ≤ s
  · refine Or.inl ((TorusContours.mem_sitesBelow_iff y _).mpr
      ⟨u, TorusContours.mem_centredCube_iff.mpr fun k => ?_, rfl⟩)
    have := hu k
    by_cases hk : k = i <;> simp [slabLower, slabUpper, ht, hk] at this ⊢ <;> omega
  · refine Or.inr ((TorusContours.mem_sitesBelow_iff _ _).mpr
      ⟨u - Pi.single i (F.blockSide : ℤ), TorusContours.mem_centredCube_iff.mpr fun k => ?_, ?_⟩)
    · have := hu k
      by_cases hk : k = i <;> simp [slabLower, slabUpper, ht, hk] at this ⊢ <;> omega
    · rw [BlockLocality.siteAtOffset_add_unitStep, sub_add_cancel]
end YangMills.Construction.NearFields

open scoped Quaternion
namespace YangMills.Construction.ContourMean
open BlockAverages LumpContours TorusLumps TorusContours ContourOffsets
open scoped Classical
variable {F : BlockFrame} [∀ j i, NeZero (F.period j i)]
theorem contourPath_congr {b b' : F.Cell → F.Site F.depth} {y : F.Cell} {i : Fin 4} (hy : b y = b' y)
    (hy' : b (y + unitStep F.top i) = b' (y + unitStep F.top i)) (ξ : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) :
    contourPath b (y, i) ξ π = contourPath b' (y, i) ξ π := by simp only [contourPath, hy, hy']
theorem usedContours_congr {J₀ : ℕ} {h h' : Finset (Finset (F.Site F.depth))} {b b' : F.Cell → F.Site F.depth}
    {y : F.Cell} {i : Fin 4} (hl : nearbyLumps h y = nearbyLumps h' y) (hl' : nearbyLumps h (y + unitStep F.top i) =
    nearbyLumps h' (y + unitStep F.top i)) (hy : b y = b' y) (hy' : b (y + unitStep F.top i) =
    b' (y + unitStep F.top i)) : usedContours J₀ h b (y, i) = usedContours J₀ h' b' (y, i) := by
  have hnear {a : F.Cell} (e : nearbyLumps h a = nearbyLumps h' a) : excludedBoxes J₀ h a = excludedBoxes J₀ h' a :=
    if_congr (by simp only [IsCrowded, e]) rfl (congrArg (Finset.image _) e)
  have hgood : ((allContours F).filter fun e => IsGoodContour J₀ h b (y, i) e.1 e.2) =
      ((allContours F).filter fun e => IsGoodContour J₀ h' b' (y, i) e.1 e.2) := by
    refine Finset.filter_congr fun e _ => ?_
    simp only [IsGoodContour, contourPath_congr hy hy', hy, hnear hl, hnear hl']
  exact if_congr (by simp only [IsCrowded, hl, hl', hgood]) rfl hgood
theorem siteAtOffset_add_unitStep {y : F.Cell} (i k : Fin 4) (u : Fin 4 → ℤ) :
    (siteAtOffset y u : F.Site F.depth) + unitStep F.depth k = siteAtOffset y (u + Pi.single k 1) := by
  simp only [siteAtOffset, unitStep, _root_.YangMills.Construction.TorusContours.siteOfCoords_add, add_assoc]
end YangMills.Construction.ContourMean
namespace YangMills.Construction.TorusLumps
open BlockAverages LumpContours TorusContours ContourOffsets ContourMean
theorem contourMeanReadsTwoBlocks_holds : ContourMeanReadsTwoBlocks := by
  intro L n J₀ _ _ hodd hn h h' b b' W W' y i l₀ l₁ e₀ m₀ e₁ m₁ hW
  classical
  obtain ⟨z₀, h₀, hz₀⟩ := (_root_.YangMills.Construction.TorusContours.mem_sitesBelow_iff (F := stepBlockFrame L n) y _).mp m₀
  obtain ⟨z₁, h₁, hz₁⟩ := (_root_.YangMills.Construction.TorusContours.mem_sitesBelow_iff (F := stepBlockFrame L n) _ _).mp m₁
  have hbig : ∀ i, 2 ≤ (stepBlockFrame L n).extent i := fun _ => hn
  unfold contourMean; rw [usedContours_congr (F := stepBlockFrame L n) (h' := h') (b' := b') l₀ l₁ e₀ e₁]
  refine congrArg _ (Finset.sum_congr rfl fun e he => ?_)
  have hξ : e.1 ∈ centredCube L :=
    (Finset.mem_product.mp (TorusContours.usedContours_subset_allContours (F := stepBlockFrame L n) J₀ h' b' (y, i) he)).1
  have hs := contourPath_eq_contourSteps (F := stepBlockFrame L n) hbig (b := b) (y := y) (i := i) h₀ h₁ hξ hz₀ hz₁ e.2
  simp only []; rw [← contourPath_congr e₀ e₁, hs, ← e₀, hz₀]
  refine congrArg Subtype.val (BlockLocality.pathHolonomy_congr (F := stepBlockFrame L n) (F' := stepBlockFrame L n)
    (InSlab L i) W W' y y ?_ _ z₀ (contourSteps_inSlab h₀ h₁ hξ e.2 i))
  intro u k hu hu'
  have h3 := NearFields.siteAtOffset_mem_sitesBelow_of_inSlab (F := stepBlockFrame L n) (y := y) hu' hodd
  rw [← siteAtOffset_add_unitStep (F := stepBlockFrame L n) (y := y) i k u] at h3
  exact hW _ k (NearFields.siteAtOffset_mem_sitesBelow_of_inSlab (F := stepBlockFrame L n) hu hodd) h3
end YangMills.Construction.TorusLumps
open scoped Classical
noncomputable section
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps StepSettings StepCosts
variable {R : StepSetup} {n : ℕ} [NeZero n] {s : ChartSetting R n} {δ lam σA cg : ℝ} {N : ℕ → ℝ}
section Frame
open TopLevelSites StepMarks TorusCharts FreeBonds RenormalizationStepParameters ColdChain QuaternionLogarithm StepFrames
abbrev WideCharts.topFrame (R : StepSetup) (n : ℕ) : BlockFrame := torusFrame R.params.side R.depth n
open WideCharts
abbrev WideCharts.FrameCoords (R : StepSetup) (n : ℕ) :=
  (topFrame R n).Site (topFrame R n).depth → Fin 4 → imaginaryQuaternions
theorem WideCharts.topFrame_extent (R : StepSetup) (n : ℕ) : ∀ i, (topFrame R n).extent i = n := fun _ => rfl
theorem WideCharts.topFrame_period (R : StepSetup) (n : ℕ) [NeZero n] : ∀ i,
    (topFrame R n).period (topFrame R n).depth i = n * R.params.side := period_depth_of_extent (topFrame_extent R n)
abbrev StepSettings.ChartSetting.topGaugeField (s : ChartSetting R n) :
    (topFrame R n).GaugeField (topFrame R n).top := readAtLevel (topFrame R n) (topFrame R n).top s.coarse
abbrev StepSettings.ChartSetting.regionCells (s : ChartSetting R n) : Finset (topFrame R n).Cell :=
  cellsOfSites (topFrame R n) s.region
abbrev WideCharts.topSite (R : StepSetup) (n : ℕ) (x : TorusSite (n * R.params.side)) :
    (topFrame R n).Site (topFrame R n).depth := torusSiteInFrame (topFrame R n) (topFrame R n).depth x
theorem WideCharts.toTorusSite_topSite (R : StepSetup) (n : ℕ) [NeZero n] (y : TorusSite (n * R.params.side)) :
    toTorusSite (n * R.params.side) (topSite R n y) = y := toTorusSite_torusSiteInFrame (topFrame_period R n) y
theorem WideCharts.topSite_toTorusSite (R : StepSetup) (n : ℕ) [NeZero n] (x : (topFrame R n).Site (topFrame R n).depth) :
    topSite R n (toTorusSite (n * R.params.side) x) = x := torusSiteInFrame_toTorusSite (topFrame_period R n) x
structure StepSettings.ChartSetting.ChainContext (s : ChartSetting R n) (δ lam σA cg : ℝ) (N : ℕ → ℝ) : Prop where
  admissible : s.IsAdmissible
  params_admissible : R.params.Admissible
  large_range : R.IsLargeRange
  n₀_le : R.params.n₀ ≤ n
  chain : ColdChainConstants R.params.coupling δ R.params.side lam R.anchorRadius σA cg N
  threshold_le : 2 * R.params.threshold ≤ σA
  anchor_ge : 2 * N 0 * R.params.threshold + 2 * R.ballRadius ≤ R.anchorRadius
  ballRadius_ge : N 0 * (2 * R.params.threshold) * Real.exp (-(δ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) ≤ R.ballRadius
  complement_regular : ComplementOfThickenedLumpsRegular
  frame_near : FrameNearMinimizer
theorem StepSettings.ChartSetting.ChainContext.rangesAdmissible (c : s.ChainContext δ lam σA cg N) :
    RangesAdmissible R.range R.nextRange := by
  have h1 := c.large_range.range_large
  have h2 := c.large_range.range_le_succ
  have h3 := c.params_admissible.L_ge
  exact ⟨h2, by omega, by omega⟩
theorem StepSettings.ChartSetting.ChainContext.two_le (c : s.ChainContext δ lam σA cg N) : 2 ≤ n := by
  have := c.params_admissible.n₀_ge
  have := c.n₀_le; omega
structure StepSettings.ChartSetting.MinimizerData (s : ChartSetting R n) (lam σA : ℝ) (N0 σ' : ℝ)
    (w : WideCharts.FrameCoords R n) : Prop where
  isMinimizing : IsMinimizingChart R.params.coupling s.regionCells s.topGaugeField (min R.anchorRadius (N0 * σ')) w
  cold : IsCold s.regionCells (topFrame R n).depth (σ' / 8) (chartedField w s.topGaugeField)
  hessian : HasCoerciveHessian R.params.coupling lam R.anchorRadius σA s.regionCells s.topGaugeField
  le_two_mul : σ' ≤ 2 * R.params.threshold
  regular : IsOrthantRegular s.regionCells 2047
  frame_near : ∀ b ∈ StepCosts.chartBonds R.params.side n, (∃ b₀ ∈ s.free, supDist b₀.1 b.1 ≤ 3 * R.range) →
    ‖((s.frame b : imaginaryQuaternions) : ℍ[ℝ]) - ((w (topSite R n b.1) b.2 : imaginaryQuaternions) : ℍ[ℝ])‖ ≤
      R.ballRadius
theorem StepSettings.ChartSetting.ChainContext.exists_minimizerData_frame_close (c : s.ChainContext δ lam σA cg N) :
    ∃ σ' w, s.MinimizerData lam σA (N 0) σ' w ∧ ∀ b ∈ s.free,
      ‖((s.frame b : imaginaryQuaternions) : ℍ[ℝ]) - ((w (topSite R n b.1) b.2 : imaginaryQuaternions) : ℍ[ℝ])‖ ≤
        N 0 * (2 * R.params.threshold) * Real.exp (-(δ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) := by
  obtain ⟨C, σ', hsit, hoff⟩ := ChartSetting.exists_stepSituation c.admissible c.n₀_le
  obtain ⟨-, hσ2, -, hF⟩ := TopLevelSites.stepSituation_regular_and_cold c.complement_regular c.params_admissible hsit
  have hreg := (hF (topFrame R n) (topFrame_extent R n)).1
  let w := minimizingCoordinates R.params.coupling s.regionCells s.topGaugeField R.anchorRadius
  obtain ⟨hw, hwc, H2⟩ := minimizer_at_step c.params_admissible c.chain c.threshold_le c.complement_regular R.depth hsit
  rw [ClusterExpansionOfAStep.SettingRegionFacts.readAtLevel_minimizingField] at hwc
  have key : ∀ b ∈ StepCosts.chartBonds R.params.side n, (∃ b₀ ∈ s.free, _root_.YangMills.Construction.TorusFields.supDist b₀.1 b.1 ≤ 3 * R.range) →
      ‖((s.frame b : imaginaryQuaternions) : ℍ[ℝ]) - ((w (topSite R n b.1) b.2 : imaginaryQuaternions) : ℍ[ℝ])‖ ≤
        N 0 * σ' * Real.exp (-(δ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) := by
    rintro b hb ⟨b₀, hb₀, hd⟩
    have hout : parentBlock R.params.side b.1 ∉ C := fun h => by
      have hfar := hoff b₀ hb₀ b.1 h
      have := c.large_range.range_large; omega
    exact ((c.frame_near R.params δ lam R.anchorRadius σA cg N c.params_admissible c.chain c.threshold_le)
      R.depth R.range R.nextRange n s.coarse s.region C σ' c.rangesAdmissible hsit b hb hout).2
  have hN0 := c.chain.2.2.2.2.2.2.2.1 0
  have h3 : N 0 * σ' * Real.exp (-(δ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) ≤
      N 0 * (2 * R.params.threshold) * Real.exp (-(δ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) := by gcongr
  exact ⟨σ', w, ⟨hw, hwc, H2, hσ2, hreg, fun b hb hnear => ((key b hb hnear).trans h3).trans c.ballRadius_ge⟩,
    fun b hb => (key b (c.admissible.subset_chart hb) ⟨b, hb, by rw [_root_.YangMills.Construction.TorusFields.supDist_self]; omega⟩).trans h3⟩
def WideCharts.minimizerOnTorus (R : StepSetup) (n : ℕ) (w : WideCharts.FrameCoords R n)
    (b : TorusBond (n * R.params.side)) : imaginaryQuaternions := w (topSite R n b.1) b.2
def StepSettings.ChartSetting.wideCoords (s : ChartSetting R n) (w : WideCharts.FrameCoords R n)
    (η : FreeCoords s.free) (b : TorusBond (n * R.params.side)) : imaginaryQuaternions :=
  if topSite R n b.1 ∈ sitesOfCells s.regionCells (topFrame R n).depth ∧
      (topSite R n b.1, b.2) ∈ chordBonds s.regionCells ∧ s.IsNearFree b
  then s.coordinates η b else minimizerOnTorus R n w b
theorem WideCharts.isBlockTreeBond_iff_top (c : s.ChainContext δ lam σA cg N) (x : TorusSite (n * R.params.side))
    (i : Fin 4) : IsBlockTreeBond R.params.side x i ↔ IsAxialTreeBond (topSite R n x, i) :=
  (isAxialTreeBond_torusSiteInFrame_iff (F := topFrame R n) (topFrame_extent R n) c.params_admissible.L_odd
    c.two_le x i).symm
theorem WideCharts.mem_chartBonds_iff (c : s.ChainContext δ lam σA cg N) (b : TorusBond (n * R.params.side)) :
    b ∈ StepCosts.chartBonds R.params.side n ↔ ¬ IsBlockTreeBond R.params.side b.1 b.2 := by
  simp only [StepCosts.chartBonds, Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (isAxialTreeBond_torusSiteInFrame_iff (F := stepBlockFrame R.params.side n)
    (fun _ => rfl) c.params_admissible.L_odd c.two_le b.1 b.2)
theorem WideCharts.mem_chordBonds_of_isNearFree (c : s.ChainContext δ lam σA cg N) {b : TorusBond (n * R.params.side)}
    (hb : s.IsNearFree b) (hnt : ¬ IsBlockTreeBond R.params.side b.1 b.2) : topSite R n b.1 ∈
    sitesOfCells s.regionCells (topFrame R n).depth ∧ (topSite R n b.1, b.2) ∈ chordBonds s.regionCells := by
  obtain ⟨b₀, hb₀, hd⟩ := hb
  have hbig := c.large_range.range_large
  have h1 : parentBlock R.params.side b.1 ∈ s.region :=
    parentBlock_mem_region_of_near_free c.admissible c.large_range hb₀ (by omega)
  have h3 : parentBlock R.params.side (b.1 + TorusFields.unitStep (n * R.params.side) b.2) ∈ s.region := by
    refine parentBlock_mem_region_of_near_free c.admissible c.large_range hb₀ ?_
    have e1 := supDist_add_unitStep_le b.1 b.2
    have e2 := supDist_triangle b₀.1 b.1 (b.1 + TorusFields.unitStep (n * R.params.side) b.2); omega
  have hnt' : ¬ IsAxialTreeBond (topSite R n b.1, b.2) := fun h => hnt ((isBlockTreeBond_iff_top c _ _).mpr h)
  exact ⟨torusSiteInFrame_mem_sitesOfCells (topFrame_extent R n) c.params_admissible.L_odd c.two_le _ h1,
    mem_chordBonds_of_parentBlock (topFrame_extent R n) c.params_admissible.L_odd c.two_le _ _ hnt' h1 h3⟩
theorem WideCharts.norm_toImaginary (v : ImaginaryCoord) :
    ‖((toImaginary v : imaginaryQuaternions) : ℍ[ℝ])‖ = ‖v‖ := by apply BlockTrees.norm_toImaginary
theorem WideCharts.wideCoords_close (c : s.ChainContext δ lam σA cg N) {σ' : ℝ} {w : WideCharts.FrameCoords R n}
    (d : s.MinimizerData lam σA (N 0) σ' w) {η : FreeCoords s.free} (hη : s.InBalls η)
    (b : TorusBond (n * R.params.side)) : ‖((s.wideCoords w η b : imaginaryQuaternions) : ℍ[ℝ]) -
      ((minimizerOnTorus R n w b : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ 2 * R.ballRadius := by
  have hρ : 0 ≤ R.ballRadius := div_nonneg c.params_admissible.σ_pos.le (by norm_num)
  unfold ChartSetting.wideCoords; split_ifs with h
  · obtain ⟨-, hc, hnear⟩ := h
    have hnt : ¬ IsBlockTreeBond R.params.side b.1 b.2 := fun ht =>
      (Finset.mem_filter.mp hc).2 ((isBlockTreeBond_iff_top c _ _).mp ht)
    have hcb : b ∈ StepCosts.chartBonds R.params.side n := (mem_chartBonds_iff c b).mpr hnt
    obtain ⟨b₀, hb₀, hd⟩ := hnear
    have hbig := c.large_range.range_large; have hd3 : supDist b₀.1 b.1 ≤ 3 * R.range := by omega
    rw [← sub_add_sub_cancel _ ((s.frame b : imaginaryQuaternions) : ℍ[ℝ]), two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (d.frame_near b hcb ⟨b₀, hb₀, hd3⟩))
    unfold ChartSetting.coordinates; split_ifs with hf
    · push_cast; rw [add_sub_cancel_left]; exact hη ⟨b, hf⟩
    · exact c.admissible.near_frame b₀ hb₀ b hcb hf hd3
  · rw [sub_self, norm_zero]; linarith
theorem WideCharts.norm_wideCoords_le_anchor (c : s.ChainContext δ lam σA cg N) {σ' : ℝ}
    {w : WideCharts.FrameCoords R n} (d : s.MinimizerData lam σA (N 0) σ' w) {η : FreeCoords s.free} (hη : s.InBalls η)
    (b : TorusBond (n * R.params.side)) (hb : (topSite R n b.1, b.2) ∈ chordBonds s.regionCells) :
    ‖((s.wideCoords w η b : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ R.anchorRadius := by
  have h1 := wideCoords_close c d hη b
  have h2 : ‖((minimizerOnTorus R n w b : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ min R.anchorRadius (N 0 * σ') := by
    rw [Submodule.norm_coe]; exact d.isMinimizing.2.1 (topSite R n b.1, b.2) hb
  have h3 := norm_sub_norm_le ((s.wideCoords w η b : imaginaryQuaternions) : ℍ[ℝ])
    ((minimizerOnTorus R n w b : imaginaryQuaternions) : ℍ[ℝ])
  have h4 : N 0 * σ' ≤ 2 * N 0 * R.params.threshold := by
    rw [mul_comm 2, mul_assoc]; exact mul_le_mul_of_nonneg_left d.le_two_mul (c.chain.2.2.2.2.2.2.2.1 0).le
  have h5 := h2.trans ((min_le_right _ _).trans h4)
  exact (sub_le_iff_le_add'.mp (h3.trans h1)).trans ((add_le_add h5 le_rfl).trans c.anchor_ge)
theorem WideCharts.torusChart_wideCoords (c : s.ChainContext δ lam σA cg N) (w : WideCharts.FrameCoords R n)
    (η : FreeCoords s.free) {x : TorusSite (n * R.params.side)} {i : Fin 4} (hb : s.IsNearFree (x, i)) :
    torusChart R.params.side (s.wideCoords w η) s.coarse x i = torusChart R.params.side (s.coordinates η) s.coarse x i := by
  by_cases ht : IsBlockTreeBond R.params.side x i
  · have hc : ¬ IsBlockEndBond R.params.side x i := fun h => ht.1 h
    unfold torusChart; rw [if_neg hc, if_neg hc, if_pos ht, if_pos ht]
  · refine torusChart_congr s.coarse ?_
    obtain ⟨h1, h2⟩ := mem_chordBonds_of_isNearFree c hb ht
    unfold ChartSetting.wideCoords; rw [if_pos ⟨h1, h2, hb⟩]
end Frame
open scoped Topology
namespace FreeBondCharts
variable {L : ℕ}
noncomputable def shiftedCoords (I : Finset (TorusFields.TorusBond (n * L)))
    (w : TorusFields.TorusBond (n * L) → BlockAverages.imaginaryQuaternions)
    (ζ : I → QuaternionLogarithm.ImaginaryCoord) (b : TorusFields.TorusBond (n * L)) :
    BlockAverages.imaginaryQuaternions :=
  if h : b ∈ I then w b + ColdStepAtMirrorFrames.toImaginary (ζ ⟨b, h⟩) else w b
theorem torusChart_shiftedCoords_eventually (I : Finset (TorusFields.TorusBond (n * L))) (hI : ∀ b ∈ I,
    ¬ TorusCharts.IsBlockTreeBond L b.1 b.2) (w : TorusFields.TorusBond (n * L) → BlockAverages.imaginaryQuaternions)
    (V : TorusFields.TorusField n) (p : I → QuaternionLogarithm.ImaginaryCoord) : ∀ᶠ η in 𝓝 p,
    TorusCharts.torusChart L (shiftedCoords I w fun b => η b - p b) V = FreeBondMoves.leftMovesAt I
    (leftMoveCoords I (fun b => w b.1) (fun _ => 1) p η) (TorusCharts.torusChart L w V) := by
  have hall (b : I) : ∀ᶠ η in 𝓝 p, BlockAverages.expUnit (w b.1 + ColdStepAtMirrorFrames.toImaginary (η b - p b)) =
      BlockAverages.expUnit (BondCoordinates.bondLogMove (w b.1) 1 (η b - p b)) * BlockAverages.expUnit (w b.1) := by
    have hc : Filter.Tendsto (fun η : I → QuaternionLogarithm.ImaginaryCoord => η b - p b) (𝓝 p) (𝓝 0) := by
      simpa using (show Continuous fun η : I → QuaternionLogarithm.ImaginaryCoord => η b - p b by fun_prop).tendsto p
    exact hc.eventually (QuaternionLogarithm.eventually_expUnit_add_eq (w b.1))
  filter_upwards [Filter.eventually_all.mpr hall] with η hη
  funext x i; unfold FreeBondMoves.leftMovesAt
  by_cases hx : (x, i) ∈ I
  · have hnt := hI _ hx; have he := hη ⟨(x, i), hx⟩
    simp only [TorusCharts.torusChart, shiftedCoords, dif_pos hx, leftMoveCoords]
    by_cases hc : TorusCharts.IsBlockEndBond L x i
    · rw [if_pos hc, if_pos hc, he, mul_assoc]
    · rw [if_neg hc, if_neg hc, if_neg hnt, if_neg hnt, he]
  · rw [dif_neg hx]; refine TorusCharts.torusChart_congr V ?_
    unfold shiftedCoords; rw [dif_neg hx]
end FreeBondCharts

open TorusContours TorusBlocks PlainAlignment SettingFits
def StepSettings.ChartSetting.nearFitSum (s : ChartSetting R n) (W : TorusField (n * R.params.side)) : ℝ :=
  R.params.coupling * ∑ c ∈ s.nearBonds, plainAlignmentDefect R.params.side c.1 c.2 (s.coarse c.1 c.2) W
namespace NearFits
theorem mem_nearBonds {c : TorusBond n} :
    c ∈ s.nearBonds ↔ ∃ b ∈ s.free, _root_.YangMills.Construction.TorusFields.supDist (parentBlock R.params.side b.1) c.1 ≤ 16 := by
  unfold ChartSetting.nearBonds; simp
theorem supDist_parentBlock_le_of_near (c : s.ChainContext δ lam σA cg N) {Y : TorusSite n}
    {x : TorusSite (n * R.params.side)} (hx : TorusFields.supDist (blockCentreSite R.params.side Y) x ≤
    5 * R.params.side) : TorusFields.supDist (parentBlock R.params.side x) Y ≤ 6 := by
  have hL := c.params_admissible.L_odd
  have h := mul_supDist_parentBlock_le hL x (blockCentreSite R.params.side Y)
  rw [parentBlock_blockCentreSite hL, TorusFields.supDist_comm x] at h
  exact Nat.le_of_mul_le_mul_left (by omega) hL.pos
theorem supDist_le_of_mem_contourWord (c : s.ChainContext δ lam σA cg N) {Y : TorusSite n} {i : Fin 4}
    {e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)} (he : e ∈ contourIndex R.params.side)
    {x : TorusBond (n * R.params.side) × Bool} (hx : x ∈ contourWord R.params.side Y i e) :
    _root_.YangMills.Construction.TorusFields.supDist (blockCentreSite R.params.side Y) x.1.1 ≤ 5 * R.params.side := by
  have h1 := _root_.YangMills.Construction.TorusContours.supDist_le_length_of_mem_pathToWord _ _ hx
  exact h1.trans (length_bondContour_le c.params_admissible.L_odd (Finset.mem_product.mp he).1 _ _)
end NearFits
namespace StepCostLocality
open HoleSavings FrameTransfer TorusCharts QuaternionLogarithm FreeBonds NearFits WideCharts FreeBondCharts
  TorusFrame LevelAction RenormalizationStepParameters TopLevelSites ColdChain
theorem actionAtLevel_gaugeTransform (hS : SharesSumToAction) {a δ lam ρ σA cg : ℝ} {L : ℕ} {N : ℕ → ℝ} (ha : 0 < a)
    (hL : Odd L) (hc : ColdChainConstants a δ L lam ρ σA cg N) (t : ℕ) {m : ℕ} [NeZero m] (hm : 64 ≤ m)
    {X : Finset (TorusSite m)} {W : TorusField m} (hreg : IsRegularRegion X 1024) (hcold : IsColdOn σA X W)
    (g : TorusSite m → UnitQuaternion) : actionAtLevel a L t X (gaugeTransform g W) = actionAtLevel a L t X W := by
  cases t with
  | zero => exact wilsonAction_gaugeTransform X g W
  | succ t =>
    obtain ⟨hδ, hδ8, hlam, hρ, hρ1, hσ, hcg, hN, hch⟩ := hc
    have hp (i) : (torusFrame L t m).period (torusFrame L t m).top i = m := period_torusFrame i
    have hreg' := TorusChain.isOrthantRegular_of_isRegularRegion hp hreg
    have hcold' := TorusChain.isCold_of_isColdOn (F := torusFrame L t m) hp hcold
    obtain ⟨-, -, H3, -⟩ := hch (torusFrame L t m) 1024 _ rfl (Or.inr fun _ => hm) le_rfl hreg' σA _ hσ le_rfl hcold'
    obtain ⟨-, -, -, hG, -⟩ := H3
    rw [← sum_levelShare_all_levels hS ha.le hL.pos (by omega) (t + 1) X (gaugeTransform g W),
      ← sum_levelShare_all_levels hS ha.le hL.pos (by omega) (t + 1) X W]
    refine Finset.sum_congr rfl fun y _ => ?_
    show minimalCellShare a (cellsOfSites (torusFrame L t m) X) (torusSiteInFrame (torusFrame L t m)
      (torusFrame L t m).top y) (readAtLevel (torusFrame L t m) (torusFrame L t m).top (gaugeTransform g W)) =
      minimalCellShare a (cellsOfSites (torusFrame L t m) X) (torusSiteInFrame
      (torusFrame L t m) (torusFrame L t m).top y) (readAtLevel (torusFrame L t m) (torusFrame L t m).top W)
    rw [readAtLevel_gaugeTransform hp]; exact hG _ _
theorem eventually_hot_iff_near (hs : s.IsAdmissible) (hσ : 0 < R.params.threshold) (hr : 1 ≤ R.range)
    {η₀ : FreeCoords s.free} (hη₀ : s.InBalls η₀) : ∀ᶠ η in 𝓝 η₀, ∀ p : TorusPlaquette (n * R.params.side),
    p.2.1 < p.2.2 → (R.params.threshold ≤ curvature (s.field η) p.1 p.2.1 p.2.2 ↔
    R.params.threshold ≤ curvature (s.field η₀) p.1 p.2.1 p.2.2) := by
  refine Filter.eventually_all.mpr fun p => ?_
  if hlt : p.2.1 < p.2.2 then ?pos else exact Filter.Eventually.of_forall fun _ h => absurd h hlt
  · open Classical in rcases Decidable.em (∃ b ∈ s.free, supDist p.1 b.1 ≤ 3 * R.range) with ⟨b, hb, hd⟩ | ht
    · have h0 : curvature (s.field η₀) p.1 p.2.1 p.2.2 < R.params.threshold :=
        (hs.curvature_lt η₀ hη₀ b hb p.1 p.2.1 p.2.2 hlt hd).trans (by linarith)
      have hc := (continuous_curvature p.1 p.2.1 p.2.2).comp s.continuous_field
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with η hη _
      exact iff_of_false (not_le.mpr hη) (not_le.mpr h0)
    · refine Filter.Eventually.of_forall fun η _ => ?_
      have hsame : curvature (s.field η) p.1 p.2.1 p.2.2 = curvature (s.field η₀) p.1 p.2.1 p.2.2 := by
        refine TorusFields.curvature_eq_on_vertices (P := fun y => supDist p.1 y ≤ 2) ?_
          (fun _ hz => TorusLumps.supDist_plaquette_origin hz)
        intro y i hy _; have hf : (y, i) ∉ s.free := fun h => ht ⟨(y, i), h, hy.trans (by omega)⟩
        simp only [ChartSetting.field, dif_neg hf]
      rw [hsame]
theorem stepHotLumps_eventually_eq (hs : s.IsAdmissible)
    (hσ : 0 < R.params.threshold) (hr : 1 ≤ R.range) {p : FreeCoords s.free} (hp : s.InBalls p) :
    ∀ᶠ η in 𝓝 p, stepHotLumps R.params (s.field η) = stepHotLumps R.params (s.field p) := by
  filter_upwards [eventually_hot_iff_near hs hσ hr hp] with η hη
  have hP := BlockTrees.stepBlockFrame_period_zero (L := R.params.side) (n := n)
  unfold stepHotLumps hotLumps
  apply congrArg (fun a => Finset.biUnion a (fun q => (plaquetteCorners q).image (lumpOf R.params.grid)))
  · refine Finset.filter_congr fun q hq => ?_
    obtain ⟨x, μ, ν⟩ := q; have hlt : μ < ν := (Finset.mem_filter.mp hq).2.1
    rw [TopLevelSites.plaquetteDefect_readAtLevel_eq (F := stepBlockFrame R.params.side n) (j := 0) hP,
      TopLevelSites.plaquetteDefect_readAtLevel_eq (F := stepBlockFrame R.params.side n) (j := 0) hP]
    exact hη (toTorusSite (n * R.params.side) x, μ, ν) hlt
theorem contourMean_near (c : s.ChainContext δ lam σA cg N) {η : FreeCoords s.free}
    (hsites : torusHotSites R.params (s.field η) = torusHotSites R.params s.fine) {d : TorusBond n}
    (hd : d ∈ s.nearBonds) : contourMean R.params.baseDepth (stepHotLumps R.params (s.field η)) s.bases (readAtLevel
    (stepBlockFrame R.params.side n) 0 (s.field η)) (torusSiteInFrame (stepBlockFrame R.params.side n) 1 d.1, d.2) =
    plainContourAverage R.params.side d.1 d.2 (torusChart R.params.side (s.coordinates η) s.coarse) := by
  have hfit := c.params_admissible
  have hL := hfit.L_odd; have h2 := c.two_le
  have hbases : IsBaseChoice R.params.baseDepth (stepHotLumps R.params s.fine) s.bases := c.admissible.isBaseChoice
  obtain ⟨b₀, hb₀, hbd⟩ := mem_nearBonds.mp hd
  have hd2 : supDist (parentBlock R.params.side b₀.1) (d.1 + TorusFields.unitStep n d.2) ≤ 17 := by
    have e1 := supDist_add_unitStep_le d.1 d.2
    have e2 := supDist_triangle (parentBlock R.params.side b₀.1) d.1 (d.1 + TorusFields.unitStep n d.2); omega
  have hd1 : supDist (parentBlock R.params.side b₀.1) d.1 ≤ 17 := by omega
  have l1 := nearbyLumps_stepHotLumps_eq_empty hfit c.admissible c.large_range hsites hb₀ hd1
  have l3 := nearbyLumps_stepHotLumps_eq_empty hfit c.admissible c.large_range hsites hb₀ hd2
  have k1 := nearbyLumps_stepHotLumps_eq_empty hfit c.admissible c.large_range rfl hb₀ hd1
  have k3 := nearbyLumps_stepHotLumps_eq_empty hfit c.admissible c.large_range rfl hb₀ hd2
  have hb1 := (hbases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 d.1)).1 (Or.inl k1)
  have hb2 := (hbases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 (d.1 + TorusFields.unitStep n d.2))).1 (Or.inl k3)
  rw [← ChartSetting.gaugeTransform_field_eq_torusChart hL h2 s c.admissible.subset_chart η]
  exact contourMean_eq_plainContourAverage_axialGauge (F := stepBlockFrame R.params.side n)
    (SettingFits.stepBlockFrame_extent R n) hL h2 R.params.baseDepth s.fine (s.field η) d.1 d.2 l1 l3 hb1 hb2
theorem costSum_eventuallyEq_near (hS : SharesSumToAction) (c : s.ChainContext δ lam σA cg N)
    {η₀ : FreeCoords s.free} (hη₀ : s.InBalls η₀) :
    ∃ K : ℝ, s.costSum =ᶠ[𝓝 η₀] fun η => K + (actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion
      (torusChart R.params.side (s.coordinates η) s.coarse) +
      s.nearFitSum (torusChart R.params.side (s.coordinates η) s.coarse)) := by
  have hfit := c.params_admissible
  have hL := hfit.L_odd; have h2 := c.two_le
  have ha : 0 < R.params.coupling := by linarith [hfit.a_ge]
  have h64 : 64 ≤ n * R.params.side := by nlinarith [hfit.n₀_ge, c.n₀_le, hL.pos]
  refine ⟨R.params.coupling * ∑ d ∈ Finset.univ \ s.nearBonds, bondFit R.params (s.field η₀) s.coarse s.bases d, ?_⟩
  have hr : 1 ≤ R.range := by have := c.large_range.range_large; omega
  filter_upwards [stepHotLumps_eventually_eq c.admissible hfit.σ_pos hr hη₀] with η hstep
  have hsites : torusHotSites R.params (s.field η) = torusHotSites R.params s.fine := by
    unfold torusHotSites
    rw [← ClusterExpansionOfAStep.CoarseFactors.image_stepHotLumps, hstep,
      ClusterExpansionOfAStep.CoarseFactors.image_stepHotLumps, c.admissible.hotLumps_eq η₀ hη₀]
  rw [ChartSetting.costSum_eq hS hfit h2 s η hsites]
  have hcold : IsColdOn σA s.coolRegion (s.field η) :=
    isColdOn_coolRegion hfit (by linarith [hfit.σ_pos, c.threshold_le]) s hsites
  have hreg := isRegularRegion_coolRegion c.complement_regular hfit s
  have e1 : actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion (s.field η) =
      actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion
        (torusChart R.params.side (s.coordinates η) s.coarse) := by
    rw [← ChartSetting.gaugeTransform_field_eq_torusChart hL h2 s c.admissible.subset_chart η]
    exact (actionAtLevel_gaugeTransform hS ha hL c.chain R.depth h64 hreg hcold _).symm
  have hsplit := Finset.sum_sdiff (s₁ := s.nearBonds) (s₂ := Finset.univ)
    (f := fun d => bondFit R.params (s.field η) s.coarse s.bases d) (Finset.subset_univ _)
  have hfar : ∑ d ∈ Finset.univ \ s.nearBonds, bondFit R.params (s.field η) s.coarse s.bases d =
      ∑ d ∈ Finset.univ \ s.nearBonds, bondFit R.params (s.field η₀) s.coarse s.bases d := by
    refine Finset.sum_congr rfl fun d hd => ?_; unfold bondFit contourFit
    rw [hstep, contourMean_eq_on_blocks contourMeanReadsTwoBlocks_holds hL h2 s c.admissible.isBaseChoice d
      (b' := s.bases) (W' := s.field η₀) (h := stepHotLumps R.params (s.field η₀))
      (h' := stepHotLumps R.params (s.field η₀)) (fun _ _ => ⟨rfl, rfl⟩)]
    intro x i hx
    have hf : (x, i) ∉ s.free := fun h => (Finset.mem_sdiff.mp hd).2 (mem_nearBonds.mpr ⟨(x, i), h, by
      rcases hx with hx | hx
      · rw [hx, TorusFields.supDist_self]; decide
      · rw [hx, TorusFields.supDist_comm]
        exact (supDist_add_unitStep_le _ _).trans (by decide)⟩)
    simp only [ChartSetting.field, dif_neg hf]
  have hnear : ∑ d ∈ s.nearBonds, bondFit R.params (s.field η) s.coarse s.bases d =
      ∑ d ∈ s.nearBonds, plainAlignmentDefect R.params.side d.1 d.2 (s.coarse d.1 d.2)
        (torusChart R.params.side (s.coordinates η) s.coarse) := Finset.sum_congr rfl fun d hd => by
    have hv : readAtLevel (stepBlockFrame R.params.side n) 1 s.coarse (torusSiteInFrame
      (stepBlockFrame R.params.side n) 1 d.1) d.2 = s.coarse d.1 d.2 := TopLevelSites.readAtLevel_torusSiteInFrame
      (period_top_of_extent (SettingFits.stepBlockFrame_extent R n)) s.coarse d.1 d.2
    unfold bondFit contourFit plainAlignmentDefect TorusPaths.alignmentDefect
    simp only [contourMean_near c hsites hd, hv]
  rw [e1, ← hsplit, hnear, hfar]; unfold ChartSetting.nearFitSum; ring
def _root_.YangMills.Construction.StepSettings.ChartSetting.wideField (s : ChartSetting R n)
    (w : WideCharts.FrameCoords R n) (η₀ ζ : FreeCoords s.free) : TorusField (n * R.params.side) :=
  torusChart R.params.side (shiftedCoords s.free (s.wideCoords w η₀) ζ) s.coarse
def _root_.YangMills.Construction.StepSettings.ChartSetting.wideFrameCoords (s : ChartSetting R n)
    (w : WideCharts.FrameCoords R n) (η₀ ζ : FreeCoords s.free)
    (x : (topFrame R n).Site (topFrame R n).depth) (i : Fin 4) : imaginaryQuaternions :=
  shiftedCoords s.free (s.wideCoords w η₀) ζ (toTorusSite (n * R.params.side) x, i)
theorem chartedField_wideFrameCoords (c : s.ChainContext δ lam σA cg N) (w : WideCharts.FrameCoords R n)
    (η₀ ζ : FreeCoords s.free) : chartedField (s.wideFrameCoords w η₀ ζ) s.topGaugeField =
    readAtLevel (topFrame R n) (topFrame R n).depth (s.wideField w η₀ ζ) := by
  have hn := topFrame_extent R n
  funext x i
  have h : chartedField (s.wideFrameCoords w η₀ ζ) s.topGaugeField (topSite R n
    (toTorusSite (n * R.params.side) x)) i = torusChart R.params.side (fun b : TorusBond (n * R.params.side) =>
    s.wideFrameCoords w η₀ ζ (topSite R n b.1) b.2) s.coarse (toTorusSite (n * R.params.side) x) i :=
    chartedField_readAtLevel (F := topFrame R n) hn c.params_admissible.L_odd c.two_le
    (s.wideFrameCoords w η₀ ζ) s.coarse (toTorusSite (n * R.params.side) x) i
  rw [topSite_toTorusSite] at h; rw [h]
  have e : (fun b : TorusBond (n * R.params.side) => s.wideFrameCoords w η₀ ζ (topSite R n b.1) b.2) =
      shiftedCoords s.free (s.wideCoords w η₀) ζ := funext fun b => by
    unfold ChartSetting.wideFrameCoords; rw [toTorusSite_topSite]
  rw [e]; rfl
theorem sitesOfCells_regionCells (c : s.ChainContext δ lam σA cg N) : sitesOfCells s.regionCells (topFrame R n).depth =
      sitesOfTorus (topFrame R n) (topFrame R n).depth s.sitesUnderRegion := by
  have hn := topFrame_extent R n; have hP := topFrame_period R n
  have hL : Odd (topFrame R n).blockSide := c.params_admissible.L_odd
  have hinj : Function.Injective (topSite R n) := (TopLevelSites.torusSiteEquiv hP).injective
  ext x; obtain ⟨y, rfl⟩ := (TopLevelSites.torusSiteEquiv hP).surjective x
  change torusSiteInFrame (topFrame R n) (topFrame R n).depth y ∈ sitesOfCells (cellsOfSites (topFrame R n) s.region)
    (topFrame R n).depth ↔ topSite R n y ∈ (sitesInBlocks R.params.side s.region).image (topSite R n)
  erw [BlockLines.sitesOfCells_iff_enclosingCell_mem hL, enclosingCell_torusSiteInFrame hn y,
    torusSiteInFrame_mem_cellsOfSites_iff hn, hinj.mem_finset_image]
  exact (CongruentBoxes.mem_sitesInBlocks (L := R.params.side) (x := y)).symm
def _root_.YangMills.Construction.ClusterExpansionOfAStep.FrameSlope.regionBonds (s : ChartSetting R n) : Finset (TorusBond n) := open Classical in
  Finset.univ.filter fun e => e.1 ∈ s.region ∧ e.1 + TorusFields.unitStep n e.2 ∈ s.region
open ClusterExpansionOfAStep.FrameSlope
theorem _root_.YangMills.Construction.ClusterExpansionOfAStep.FrameSlope.nearBonds_subset_regionBonds (c : s.ChainContext δ lam σA cg N) : s.nearBonds ⊆ regionBonds s := by
  intro e he; obtain ⟨b, hb, hd⟩ := NearFits.mem_nearBonds.mp he
  have inside (Y : TorusSite n) (hY : TorusFields.supDist (parentBlock R.params.side b.1) Y ≤ 18) : Y ∈ s.region := by
    rw [← TorusBlocks.parentBlock_blockCentreSite c.params_admissible.L_odd Y]
    refine FreeBonds.parentBlock_mem_region_of_near_free c.admissible c.large_range hb ?_
    have h := supDist_le_mul_supDist_parentBlock_add_one c.params_admissible.L_odd b.1 (blockCentreSite R.params.side Y)
    rw [parentBlock_blockCentreSite c.params_admissible.L_odd] at h
    refine (h.trans (Nat.mul_le_mul_left R.params.side (Nat.succ_le_succ hY))).trans ?_
    have := c.large_range.range_large; omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, inside _ (by omega), inside _ ?_⟩
  exact (TorusFields.supDist_triangle _ e.1 _).trans
    ((Nat.add_le_add hd (TorusFields.supDist_add_unitStep_le _ _)).trans (by decide))
theorem _root_.YangMills.Construction.ClusterExpansionOfAStep.FrameSlope.blockEnergy_eq_action_add_alignment (hC : LumpContours.WholeCellCostEqualsMinimalAction)
    (hA : LumpContours.ActionAtLevelIsCutAction) (c : s.ChainContext δ lam σA cg N)
    (W : TorusField (n * R.params.side)) : blockEnergy R.params.coupling s.regionCells (topFrame R n).depth
        (readAtLevel (topFrame R n) (topFrame R n).depth W) s.topGaugeField =
      actionAtLevel R.params.coupling R.params.side R.depth s.sitesUnderRegion W +
        R.params.coupling * ∑ e ∈ regionBonds s,
          PlainAlignment.plainAlignmentDefect R.params.side e.1 e.2 (s.coarse e.1 e.2) W := by
  have hfit := c.params_admissible
  have hL : Odd (topFrame R n).blockSide := hfit.L_odd
  have ha : 0 ≤ R.params.coupling := by linarith [hfit.a_ge]
  have hn := topFrame_extent R n
  obtain ⟨h1, -, h3⟩ := hC (topFrame R n) R.params.coupling s.regionCells hL ha
  rw [← h3]; unfold LumpContours.plainBlockEnergy
  rw [h1 (topFrame R n).depth (by simp [BlockFrame.top]), StepCostLocality.sitesOfCells_regionCells c]
  rw [(hA R.params.coupling ha R.params.side hL n (topFrame R n) rfl hn).2 s.sitesUnderRegion W]
  congr 2; symm; have hp := TopLevelSites.period_top_of_extent hn
  refine Finset.sum_equiv ((TopLevelSites.torusSiteEquiv hp).prodCongr (Equiv.refl _)) ?_ ?_
  · rintro ⟨Y, i⟩
    change (Y, i) ∈ regionBonds s ↔
      (torusSiteInFrame (topFrame R n) (topFrame R n).top Y, i) ∈ cutBonds (cellsOfSites (topFrame R n) s.region)
    simp only [regionBonds, Finset.mem_filter, Finset.mem_univ, true_and, mem_cutBonds,
      ← TopLevelSites.torusSiteInFrame_step hp, TopLevelSites.torusSiteInFrame_mem_cellsOfSites_iff hn]
  · exact fun e _ => (blockFit_readAtLevel hn W s.coarse e.1 e.2).symm
open FreeBondMoves in
/-- Only contours crossing the support of a move can change their alignment.
This local description applies both to a chart of the whole free set and to a
single variation at the minimizer. -/
theorem blockEnergy_moves (hC : WholeCellCostEqualsMinimalAction) (hA : ActionAtLevelIsCutAction)
    (c : s.ChainContext δ lam σA cg N) (W F : TorusField (n * R.params.side)) :
    ∃ K : ℝ, ∀ a : s.free → imaginaryQuaternions,
      (∀ b, a b ≠ 0 → ∀ x i, TorusFields.supDist x b.1.1 ≤ 10 * R.params.side → F x i = W x i) →
      blockEnergy R.params.coupling s.regionCells (topFrame R n).depth
          (readAtLevel (topFrame R n) (topFrame R n).depth (leftMovesAt s.free a W)) s.topGaugeField =
        K + (actionAtLevel R.params.coupling R.params.side R.depth s.sitesUnderRegion (leftMovesAt s.free a W) +
          s.nearFitSum (leftMovesAt s.free a F)) := by
  let D (e : TorusBond n) (U : TorusField (n * R.params.side)) :=
    plainAlignmentDefect R.params.side e.1 e.2 (s.coarse e.1 e.2) U
  refine ⟨R.params.coupling * ∑ e ∈ regionBonds s, D e W - s.nearFitSum F, fun a hbox => ?_⟩
  let change (e) (U) := D e (leftMovesAt s.free a U) - D e U
  have hterm (e : TorusBond n) : change e W = if e ∈ s.nearBonds then change e F else 0 := by
    by_cases ht : ∃ b : s.free, a b ≠ 0 ∧
        TorusFields.supDist (blockCentreSite R.params.side e.1) b.1.1 ≤ 5 * R.params.side
    · obtain ⟨b, hb, hd⟩ := ht
      have hn := mem_nearBonds.mpr ⟨b.1, b.2, (supDist_parentBlock_le_of_near c hd).trans (by decide)⟩
      have agree (U V : TorusField (n * R.params.side)) (h : ∀ x i, F x i = W x i → U x i = V x i) : D e U = D e V := by
        unfold D plainAlignmentDefect
        refine congrArg _ (plainContourAverage_congr fun f hf x hx => h _ _ (hbox b hb _ _ ?_))
        have := supDist_le_of_mem_contourWord c hf hx
        have := TorusFields.supDist_triangle x.1.1 (blockCentreSite R.params.side e.1) b.1.1
        have := TorusFields.supDist_comm x.1.1 (blockCentreSite R.params.side e.1); omega
      rw [ite_eq_left hn]
      exact congrArg₂ (· - ·) (agree _ _ fun _ _ h => by simp only [leftMovesAt, h]) (agree _ _ fun _ _ h => h.symm)
    · have hoff (V) : change e V = 0 := by
        unfold change D plainAlignmentDefect; apply sub_eq_zero.mpr
        refine congrArg _ (plainContourAverage_congr fun f hf x hx => ?_)
        unfold leftMovesAt; split_ifs with hb
        · suffices hz : a ⟨x.1, hb⟩ = 0 by rw [hz, expUnit_zero, one_mul]
          by_contra hu; exact ht ⟨⟨x.1, hb⟩, hu, supDist_le_of_mem_contourWord c hf hx⟩
        · rfl
      simp only [hoff, ite_self]
  have hsum : ∑ e ∈ regionBonds s, change e W = ∑ e ∈ s.nearBonds, change e F := by
    simp only [hterm, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (nearBonds_subset_regionBonds c)]
  rw [blockEnergy_eq_action_add_alignment hC hA c]; simp only [change, Finset.sum_sub_distrib, D] at hsum
  unfold ChartSetting.nearFitSum D; linarith only [congrArg (R.params.coupling * ·) hsum]
end StepCostLocality
end YangMills.Construction
end
