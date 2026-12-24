import YangMills.Polymers.Contours.ColdGroundIsTheColdSettingProof
import YangMills.Polymers.Defects.BasesAtTwoFramesProof
import YangMills.Response.Contours.ColdIntegralIsTheMarkedIntegralOfAllBlocksProof
import YangMills.Response.Frames.WeylFormulaOfTheGroup
import YangMills.Response.Frames.ColdExpansionIsAnExpansionBelow
import YangMills.Flow.Coupling.LeastChainsAndExcessAction
import YangMills.Expansion.Bounds.ObservablesInTheLawsBetweenProof
open scoped Classical
noncomputable section
open MeasureTheory
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps StepSettings StepCosts RenormalizationStepParameters
namespace ColdImage.EvaluationMaps
open MarkedIntegrals.ChartRepresentation (stepHotLumps_eq_empty torusHotSites_eq_empty)
section ColdField
variable {R : StepSetup} {n : ℕ} [NeZero n]
abbrev stepTorusFrame (R : StepSetup) (n : ℕ) : BlockFrame := torusFrame R.params.side R.depth n
abbrev twoLevelFrame (R : StepSetup) (n : ℕ) : BlockFrame := stepBlockFrame R.params.side n
omit [NeZero n] in
theorem gaugeAt_trivialField (x : TorusSite (n * R.params.side)) : gaugeAt (R := R)
    (trivialField (n * R.params.side)) x = 1 := SharedProofs.pathHolonomy_one _ _
private theorem chartBond_at_depth (b : TorusBond (n * R.params.side)) :
    let H := stepTorusFrame R n
    (IsCrossingBond (F := twoLevelFrame R n) (torusSiteInFrame (twoLevelFrame R n) 0 b.1, b.2) ↔
      IsCrossingBond (F := H) (torusSiteInFrame H H.depth b.1, b.2)) ∧
    (b ∈ chartBonds R.params.side n ↔ ¬ IsAxialTreeBond (F := H) (torusSiteInFrame H H.depth b.1, b.2)) := by
  intro H; have hs : FrameTransfer.SameScale H (twoLevelFrame R n) := ⟨rfl, rfl⟩
  have ht : FrameTransfer.transferSite (twoLevelFrame R n) (twoLevelFrame R n).depth
      (torusSiteInFrame H H.depth b.1) = torusSiteInFrame (twoLevelFrame R n) 0 b.1 :=
    FrameTorusAction.transferSite_siteOfCoords hs.period_depth (fun i => ((b.1 i).cast : ℤ))
  have hcr := FrameTransfer.isCrossingBond_transferBond_iff hs (torusSiteInFrame H H.depth b.1, b.2)
  have hc := FrameTransfer.cellOffset_transferSite hs (torusSiteInFrame H H.depth b.1)
  simp only [FrameTransfer.transferBond, ht] at hcr hc; refine ⟨hcr, ?_⟩
  unfold chartBonds; erw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, IsAxialTreeBond]; erw [hcr, hc]
theorem mem_finiteCells (z : (stepTorusFrame R n).Cell) : z ∈ finiteCells (stepTorusFrame R n) := by
  exact mem_finiteCells_of_pos_extent (fun _ => Nat.pos_of_ne_zero (NeZero.ne n)) z
theorem chordBonds_mem_iff (hodd : Odd R.params.side) (b : TorusBond (n * R.params.side)) :
    (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).depth b.1, b.2) ∈
    chordBonds (finiteCells (stepTorusFrame R n)) ↔ b ∈ chartBonds R.params.side n := by
  rw [blocksCoverLowerLevel.mem_chordBonds_iff (F := stepTorusFrame R n) hodd (fun _ => NeZero.pos n)]
  exact (chartBond_at_depth (R := R) b).2.symm
def freeBondsEquivChord (hodd : Odd R.params.side) (V : TorusField n) :
    ↥(coldChartSetting R V).free ≃ ↥(chordBonds (finiteCells (stepTorusFrame R n))) :=
  let hp := TopLevelSites.period_depth_of_extent (F := stepTorusFrame R n) (n := n) (fun _ => rfl)
  Equiv.subtypeEquiv (p := fun b => b ∈ (coldChartSetting R V).free)
    (q := fun b => b ∈ chordBonds (finiteCells (stepTorusFrame R n)))
    ((TopLevelSites.torusSiteEquiv hp).prodCongr (Equiv.refl (Fin 4)))
    fun b => (chordBonds_mem_iff hodd b).symm
def toStepVariable (hodd : Odd R.params.side) (V : TorusField n) (η : FreeCoords (coldChartSetting R V).free) :
    StepVariable (finiteCells (stepTorusFrame R n)) := fun k => η ((freeBondsEquivChord hodd V).symm k)
theorem toStepVariable_apply (hodd : Odd R.params.side)
    (V : TorusField n) (η : FreeCoords (coldChartSetting R V).free) (b : ↥(coldChartSetting R V).free) :
    toStepVariable hodd V η (freeBondsEquivChord hodd V b) = η b := by simp [toStepVariable]
theorem stepCoordinates_toStepVariable (hodd : Odd R.params.side) (V : TorusField n)
    (η : FreeCoords (coldChartSetting R V).free) (x : TorusSite (n * R.params.side))
    (i : Fin 4) (h : (x, i) ∈ (coldChartSetting R V).free) : stepCoordinates (toStepVariable hodd V η)
    (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).depth x) i = toImaginary (η ⟨(x, i), h⟩) := by
  rw [stepCoordinates, dif_pos ((chordBonds_mem_iff hodd (x, i)).2 h)]
  exact congrArg toImaginary (toStepVariable_apply hodd V η ⟨(x, i), h⟩)
abbrev topField (V : TorusField n) : (stepTorusFrame R n).GaugeField (stepTorusFrame R n).top :=
  readAtLevel (stepTorusFrame R n) (stepTorusFrame R n).top V
theorem readAtLevel_field (hodd : Odd R.params.side) (V : TorusField n) (η : FreeCoords (coldChartSetting R V).free) :
    readAtLevel (stepTorusFrame R n) (stepTorusFrame R n).depth ((coldChartSetting R V).field η) =
    fieldAboveFrame false R.params.coupling R.anchorRadius R.frameReach (topField V) (toStepVariable hodd V η) := by
  let H := stepTorusFrame R n
  have hs : ∀ i, H.extent i = n := fun _ => rfl
  have hlow : ∀ i, H.period H.depth i = n * R.params.side := TopLevelSites.period_depth_of_extent hs
  funext y i; obtain ⟨x, rfl⟩ := BlockTrees.torusSiteInFrame_surjective H H.depth hlow y
  refine (FrameTorusAction.readAtLevel_siteOfTorusSite hlow ((coldChartSetting R V).field η) x i).trans ?_
  obtain ⟨hcr, hfree⟩ := chartBond_at_depth (R := R) (x, i)
  unfold fieldAboveFrame chartedField; by_cases hb : (x, i) ∈ (coldChartSetting R V).free
  · have htree := hfree.1 hb
    have hg : gaugeAt (R := R) (coldChartSetting R V).fine = fun _ => 1 := funext fun z => gaugeAt_trivialField z
    simp only [ChartSetting.field, dif_pos hb, chartLink, hg, inv_one, one_mul, mul_one, coordsAboveFrame]
    erw [stepCoordinates_toStepVariable hodd V η x i hb, if_neg htree]
    by_cases hc : IsCrossingBond (F := H) (torusSiteInFrame H H.depth x, i)
    · have hcell : topField (R := R) V (enclosingCell (torusSiteInFrame H H.depth x)) i =
          V (parentBlock R.params.side x) i := by
        erw [TopLevelSites.enclosingCell_torusSiteInFrame hs]
        exact FrameTorusAction.readAtLevel_siteOfTorusSite (TopLevelSites.period_top_of_extent hs) V _ i
      rw [if_pos (hcr.2 hc), if_pos hc, hcell]; rfl
    · rw [if_neg (fun h => hc (hcr.1 h)), if_neg hc]; rfl
  · have htree : IsAxialTreeBond (F := H) (torusSiteInFrame H H.depth x, i) :=
      Classical.byContradiction fun h => hb (hfree.2 h)
    simp only [ChartSetting.field, dif_neg hb, if_neg htree.1, if_pos htree]; rfl
theorem bondFit_of_isCold (ℓ : TorusLumps.StepParameters) (hodd : Odd ℓ.side) (W : TorusField (n * ℓ.side))
    (hW : IsCold ℓ.threshold W) (V : TorusField n) (c : TorusBond n) : bondFit ℓ W V (fun y => cellCentre 0 y) c =
    TorusPaths.alignmentDefect (V c.1 c.2) (TorusContours.plainContourAverage ℓ.side c.1 c.2 W) := by
  unfold bondFit contourFit; rw [stepHotLumps_eq_empty ℓ W hW]
  erw [MarkedIntegrals.ChartRepresentation.contourMean_empty (H := stepBlockFrame ℓ.side n) hodd]
  exact TorusContours.blockFit_readAtLevel (F := stepBlockFrame ℓ.side n) (n := n) (fun _ => rfl) W V c.1 c.2
theorem meanNorm_of_isCold (ℓ : TorusLumps.StepParameters) (hodd : Odd ℓ.side)
    (W : TorusField (n * ℓ.side)) (hW : IsCold ℓ.threshold W) (c : TorusBond n) :
    meanNorm ℓ W (fun y => cellCentre 0 y) c = ‖TorusContours.plainContourAverage ℓ.side c.1 c.2 W‖ := by
  rw [meanNorm, stepHotLumps_eq_empty ℓ W hW]
  have h := MarkedIntegrals.ChartRepresentation.contourMean_empty (H := stepBlockFrame ℓ.side n) hodd ℓ.baseDepth (readAtLevel (stepBlockFrame ℓ.side n) 0 W)
    (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2)
  exact (congrArg norm h).trans
    (congrArg _ (TorusContours.contourAverage_readAtLevel (F := stepBlockFrame ℓ.side n) (n := n) (fun _ => rfl) W c.1 c.2))
theorem sum_sites_in_cell (hodd : Odd R.params.side) (g : (stepTorusFrame R n).Site (stepTorusFrame R n).depth → ℝ)
    (Y : TorusSite n) : ∑ y ∈ (sitesOfCells (finiteCells (stepTorusFrame R n)) (stepTorusFrame R n).depth).filter
    (fun y => enclosingCell y = torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y), g y = ∑ x ∈
    sitesInBlocks R.params.side {Y}, g (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).depth x) := by
  let F := stepTorusFrame R n
  have hlow := TopLevelSites.period_depth_of_extent (F := F) (n := n) (fun _ => rfl)
  have htop := TopLevelSites.period_top_of_extent (F := F) (n := n) (fun _ => rfl)
  have hcell := TopLevelSites.enclosingCell_torusSiteInFrame (F := F) (n := n) (fun _ => rfl)
  have hinj := BlockTrees.torusSiteInFrame_injective F F.top htop
  symm; refine Finset.sum_equiv (TopLevelSites.torusSiteEquiv hlow) (fun x => ?_) (fun _ _ => rfl)
  simp only [sitesInBlocks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  erw [and_iff_right (blocksCoverLowerLevel F hodd (fun _ => NeZero.pos n) _)]
  change parentBlock R.params.side x = Y ↔ enclosingCell (torusSiteInFrame F F.depth x) = torusSiteInFrame F F.top Y
  erw [hcell, hinj.eq_iff] <;> rfl
omit [NeZero n] in
theorem torusSiteInFrame_sub_unitStep (Y : TorusSite n) (i : Fin 4) : torusSiteInFrame
    (stepTorusFrame R n) (stepTorusFrame R n).top Y - BlockAverages.unitStep (stepTorusFrame R n).top i =
    torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top (Y - TorusFields.unitStep n i) := by
  have hm := TopLevelSites.period_top_of_extent (F := stepTorusFrame R n) (n := n) fun _ => rfl
  symm
  exact (FrameTorusAction.siteOfTorusSite_sub hm Y (TorusFields.unitStep n i)).trans
    (congrArg (_ - ·) (FrameTorusAction.siteOfTorusSite_unitStep hm i))
theorem blockCost_eq_cellEnergyShare (hodd : Odd R.params.side)
    (hn : 2 ≤ n) (W : TorusField (n * R.params.side)) (hW : IsCold R.params.threshold W)
    (hsh : ∀ y, levelShare R.params.coupling R.params.side R.depth Finset.univ y W =
      minimalSiteShare (F := stepTorusFrame R n) R.params.coupling
        (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).depth y)
        (readAtLevel (stepTorusFrame R n) (stepTorusFrame R n).depth W))
    (V : TorusField n) (w : (stepTorusFrame R n).Site (stepTorusFrame R n).depth → Fin 4 → imaginaryQuaternions)
    (hX : chartedField w (topField (R := R) V) = readAtLevel (stepTorusFrame R n) (stepTorusFrame R n).depth W)
    (Y : TorusSite n) : blockCost R.params R.depth W V (fun y => cellCentre 0 y) Y = cellEnergyShare R.params.coupling
        (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) w (topField V) := by
  unfold blockCost cellEnergyShare
  rw [torusHotSites_eq_empty R.params W hW, ClusterExpansionOfAStep.ColdChart.thickening_empty, Finset.sdiff_empty, hX]
  congr 1
  · rw [sum_sites_in_cell hodd]; exact Finset.sum_congr rfl fun y _ => hsh y
  · congr 1; rw [BlockOffsets.sum_bonds_touching (F := stepTorusFrame R n) (fun _ => hn)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := TorusContours.blockFit_readAtLevel (F := stepTorusFrame R n) (n := n) (fun _ => rfl) W V Y i
    have e2 := TorusContours.blockFit_readAtLevel (F := stepTorusFrame R n) (n := n) (fun _ => rfl) W V
      (Y - TorusFields.unitStep n i) i
    rw [torusSiteInFrame_sub_unitStep, bondFit_of_isCold R.params hodd W hW, bondFit_of_isCold R.params hodd W hW]
    exact congrArg₂ (· + ·) e1.symm e2.symm
alias restrictToTorus_readAtLevel := FrameTorusAction.restrictToTorus_readAtLevel
omit [NeZero n] in
theorem localFamilyOfDensity_readAtLevel (g : LocalDensity) (x : TorusSite (n * R.params.side))
    (W : TorusField (n * R.params.side)) : localFamilyOfDensity g (stepTorusFrame R n)
    (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).depth x)
    (readAtLevel (stepTorusFrame R n) (stepTorusFrame R n).depth W) = g (n * R.params.side) x W := by
  have hlow : ∀ i, (stepTorusFrame R n).period (stepTorusFrame R n).depth i = n * R.params.side :=
    TopLevelSites.period_depth_of_extent (F := stepTorusFrame R n) (n := n) fun _ => rfl
  unfold localFamilyOfDensity
  erw [hlow 0, FrameTorusAction.toTorusSite_siteOfTorusSite hlow, restrictToTorus_readAtLevel hlow]
omit [NeZero n] in
theorem subtractTrivial_readAtLevel (g : LocalDensity) (x : TorusSite (n * R.params.side))
    (W : TorusField (n * R.params.side)) : ColdStepAtMirrorFrames.subtractTrivial (localFamilyOfDensity g)
    (stepTorusFrame R n) (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).depth x)
    (readAtLevel (stepTorusFrame R n) (stepTorusFrame R n).depth W) = centered g (n * R.params.side) x W := by
  unfold ColdStepAtMirrorFrames.subtractTrivial centered
  rw [localFamilyOfDensity_readAtLevel, ← (localFamilyOfDensity_readAtLevel (R := R) (n := n) g x (trivialField _))]
  rfl
theorem blockDensityAt_eq_cellCentredExpansion (hodd : Odd R.params.side)
    (hrow : R.HasExpansions) (hn₀ : R.params.n₀ ≤ n) (V : TorusField n) (η : FreeCoords (coldChartSetting R V).free)
    (hW : IsCold R.params.threshold ((coldChartSetting R V).field η)) (Y : TorusSite n) :
    (coldChartSetting R V).blockDensityAt Y η =
      cellCentredExpansion false R.params.coupling R.anchorRadius R.frameReach (localFamilyOfDensity R.density)
        (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y)
        (toStepVariable hodd V η) (topField V) := by
  rw [cellCentredExpansion, sum_sites_in_cell hodd]; refine Finset.sum_congr rfl fun x _ => ?_
  have hb : IsBlockTorusSide R.params (n * R.params.side) :=
    ⟨Nat.dvd_mul_left _ _, by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left _ hn₀⟩
  refine (hrow.2.empty (n * R.params.side) hb ((coldChartSetting R V).field η)
    (coldChartSetting R V).labelling x (ClusterExpansionOfAStep.ColdChart.isHullState_empty _ hW _) :).trans ?_
  unfold centredExpansion
  rw [← readAtLevel_field hodd V η]; exact (subtractTrivial_readAtLevel R.density x _).symm
end ColdField
end ColdImage.EvaluationMaps
namespace ColdCoordinateLaw
open ColdImage.EvaluationMaps in
structure ColdCoordinateData (R : StepSetup) (n : ℕ) [NeZero n] (lam : ℝ) (V : TorusField n) : Prop where
  odd_side : Odd R.params.side
  two_le : 2 ≤ n
  coupling_nonneg : 0 ≤ R.params.coupling
  n₀_le : R.params.n₀ ≤ n
  radius_pos : 0 < R.ballRadius
  expansions : R.HasExpansions
  weyl : WeylIntegrationFormula
  cold : ∀ η : FreeCoords (coldChartSetting R V).free, (∀ b, ‖η b‖ < R.ballRadius) →
    IsCold R.params.threshold ((coldChartSetting R V).field η)
  share : ∀ η : FreeCoords (coldChartSetting R V).free, (∀ b, ‖η b‖ < R.ballRadius) → ∀ y,
    levelShare R.params.coupling R.params.side R.depth Finset.univ y ((coldChartSetting R V).field η) =
      minimalSiteShare (F := stepTorusFrame R n) R.params.coupling
        (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).depth y)
        (readAtLevel (stepTorusFrame R n) (stepTorusFrame R n).depth ((coldChartSetting R V).field η))
  frames : ∀ b ∈ chordBonds (finiteCells (stepTorusFrame R n)),
    ‖ColdStepAtMirrorFrames.stepFrame false R.params.coupling R.anchorRadius R.frameReach b
      (topField (R := R) V)‖ + R.ballRadius < Real.pi
  regular : ∃ M, IsRegularStep R.params.coupling R.anchorRadius R.ballRadius lam R.coupling M R.frameReach
    R.barrierFn (localFamilyOfDensity R.density) (topField (R := R) V)
theorem ColdCoordinateData.count {R : StepSetup} {n : ℕ} [NeZero n] {V : TorusField n} {lam : ℝ}
    (c : ColdCoordinateData R n lam V) (Y : TorusSite n) :
    ((coldChartSetting R V).freeBondsOf Y).card = chartBondCount R.params.side := by
  rw [← chartBondCountPerBlock_holds R.params.side n c.odd_side c.two_le Y]; unfold ChartSetting.freeBondsOf
  simpa only [Finset.sum_boole, Nat.cast_id] using! Finset.sum_coe_sort (coldChartSetting R V).free
    (fun b => if bondBlock (R := R) b = Y then (1 : ℕ) else 0)
end ColdCoordinateLaw
namespace ColdImage
namespace EvaluationMaps
open ColdCoordinateLaw
section Integration
open Filter Topology
variable {R : StepSetup} {n : ℕ} [NeZero n] {lam : ℝ} {V : TorusField n}
open Interpolation.ExponentBoundSteps (norm_toImaginary)
theorem coordNorm_eq (v : EuclideanSpace ℝ (Fin 3)) : coordNorm v = ‖v‖ := norm_toImaginary v
theorem haarRadialDensity_pos {u : ℝ} (h0 : 0 ≤ u) (h1 : u < Real.pi) : 0 < haarRadialDensity u := by
  rw [haarRadialDensity, if_pos h1]
  have hs := Matrices.ComplexMatrix2.sinc_pos_of_lt_pi h0 h1; positivity
abbrev frameCoords (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free) :
    (stepTorusFrame R n).Site (stepTorusFrame R n).depth → Fin 4 → imaginaryQuaternions :=
  coordsAboveFrame false R.params.coupling R.anchorRadius R.frameReach (topField V) (toStepVariable c.odd_side V η)
theorem enclosingCell_freeBond_iff (c : ColdCoordinateData R n lam V) (b : ↥(coldChartSetting R V).free)
    (Y : TorusSite n) : enclosingCell (freeBondsEquivChord c.odd_side V b).1.1 =
    torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y ↔ bondBlock (R := R) b.1 = Y := by
  let F := stepTorusFrame R n
  have hs : ∀ i, F.extent i = n := fun _ => rfl
  change enclosingCell (torusSiteInFrame F F.depth b.1.1) = torusSiteInFrame F F.top Y ↔
    parentBlock R.params.side b.1.1 = Y
  erw [TopLevelSites.enclosingCell_torusSiteInFrame hs,
    (BlockTrees.torusSiteInFrame_injective F F.top (TopLevelSites.period_top_of_extent hs)).eq_iff] <;> rfl
theorem blockCostAt_eq (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free)
    (hη : ∀ b, ‖η b‖ < R.ballRadius) (Y : TorusSite n) : (coldChartSetting R V).blockCostAt Y η =
    cellEnergyShare R.params.coupling (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y)
    (frameCoords c η) (topField V) := blockCost_eq_cellEnergyShare c.odd_side c.two_le _
    (c.cold η hη) (c.share η hη) V (frameCoords c η) (readAtLevel_field c.odd_side V η).symm Y
theorem totalCost_eq (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free)
    (hη : ∀ b, ‖η b‖ < R.ballRadius) :
    (coldChartSetting R V).totalCost η = chartedEnergy R.params.coupling (frameCoords c η) (topField V) := by
  have h := (sumCellSharesEqAction_holds (stepTorusFrame R n) R.params.coupling (frameCoords c η) (topField V)
    c.coupling_nonneg c.odd_side (fun _ => c.two_le)).2
  rw [← h, TorusChain.sum_finiteCells_eq_sum_sites]
  exact Finset.sum_congr rfl fun Y _ => blockCostAt_eq c η hη Y
theorem blockGaussian_eq (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free)
    (Y : TorusSite n) : (coldChartSetting R V).blockGaussian lam Y η = cellQuadratic lam R.coupling
    (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) (toStepVariable c.odd_side V η) := by
  unfold ChartSetting.blockGaussian cellQuadratic ChartSetting.freeBondsOf
  rw [← Equiv.sum_comp (freeBondsEquivChord c.odd_side V), Finset.mul_sum, Finset.sum_filter]
  simp only [enclosingCell_freeBond_iff c, toStepVariable_apply]
theorem cutoffProduct_eq (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free) :
    (coldChartSetting R V).cutoffProduct η = cutoffWeight R.ballRadius R.barrierFn (toStepVariable c.odd_side V η) := by
  unfold ChartSetting.cutoffProduct cutoffWeight
  rw [← Equiv.prod_comp (freeBondsEquivChord c.odd_side V)]; simp only [toStepVariable_apply, coordNorm_eq]
-- Exponent
def blockConstant (R : StepSetup) : ℝ := 4 * logPartitionGap (R.params.coupling * R.coupling) +
    (chartBondCount R.params.side : ℝ) * Real.log (haarRadialDensity 0)
theorem logPartitionGap_meanNorm (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free)
    (hη : ∀ b, ‖η b‖ < R.ballRadius) (Y : TorusSite n) (i : Fin 4) : logPartitionGap (R.params.coupling * R.coupling *
        meanNorm R.params ((coldChartSetting R V).field η) (coldChartSetting R V).bases (Y, i)) =
      haarGapExcess R.params.coupling R.coupling
          (fieldAboveFrame false R.params.coupling R.anchorRadius R.frameReach (topField V)
            (toStepVariable c.odd_side V η))
          (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y, i) +
        logPartitionGap (R.params.coupling * R.coupling) := by
  have h1 : meanNorm R.params ((coldChartSetting R V).field η) (coldChartSetting R V).bases (Y, i) =
      ‖TorusContours.plainContourAverage R.params.side Y i ((coldChartSetting R V).field η)‖ :=
    meanNorm_of_isCold R.params c.odd_side _ (c.cold η hη) (Y, i)
  erw [haarGapExcess, h1, ← readAtLevel_field c.odd_side V η, TorusContours.contourAverage_readAtLevel
    (F := stepTorusFrame R n) (n := n) (fun _ => rfl), c.weyl.2.2, c.weyl.2.2]
  ring
  rfl
theorem log_haarLogDensity_eq (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free)
    (hη : ∀ b, ‖η b‖ < R.ballRadius) (b : ↥(coldChartSetting R V).free) :
    Real.log (haarLogDensity (toCoords ((coldChartSetting R V).frame b.1) + η b)) =
      haarLogRatio (frameCoords c η (freeBondsEquivChord c.odd_side V b).1.1 (freeBondsEquivChord c.odd_side V b).1.2) +
        Real.log (haarRadialDensity 0) := by
  let e := freeBondsEquivChord c.odd_side V
  have h1 : frameCoords c η (e b).1.1 (e b).1.2 = toImaginary (toCoords ((coldChartSetting R V).frame b.1) + η b) := by
    rw [Interpolation.TopVariation.toImaginary_add, BlockTrees.toImaginary_toCoords]
    exact congrArg (fun u => (coldChartSetting R V).frame b.1 + u)
      (stepCoordinates_toStepVariable c.odd_side V η b.1.1 b.1.2 b.2)
  have h2 : ‖toCoords ((coldChartSetting R V).frame b.1) + η b‖ < Real.pi := by
    refine (norm_add_le _ _).trans_lt ?_; rw [← norm_toImaginary, BlockTrees.toImaginary_toCoords]
    exact (add_lt_add_of_le_of_lt le_rfl (hη b)).trans (c.frames _ (e b).2)
  have hp := haarRadialDensity_pos (norm_nonneg _) h2
  have h0 := haarRadialDensity_pos le_rfl Real.pi_pos; unfold haarLogRatio
  rw [h1, norm_toImaginary, Real.log_div hp.ne' h0.ne']; exact (sub_add_cancel _ _).symm
theorem logJacobianAt_eq (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free)
    (hη : ∀ b, ‖η b‖ < R.ballRadius) (Y : TorusSite n) : (coldChartSetting R V).logJacobianAt Y η = blockConstant R +
      (∑ e ∈ (innerBonds (finiteCells (stepTorusFrame R n)) (stepTorusFrame R n).top).filter
          (fun e => e.1 = torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y),
        haarGapExcess R.params.coupling R.coupling
          (fieldAboveFrame false R.params.coupling R.anchorRadius R.frameReach (topField V)
            (toStepVariable c.odd_side V η)) e) +
      ∑ k : ↥(chordBonds (finiteCells (stepTorusFrame R n))),
        if enclosingCell k.1.1 = torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y then
          haarLogRatio (frameCoords c η k.1.1 k.1.2) else 0 := by
  unfold ChartSetting.logJacobianAt ChartSetting.logJacobian
  rw [BlockOffsets.sum_bonds_at (F := stepTorusFrame R n) (fun _ => NeZero.pos n) _
    (fun _ => torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y),
    ← Equiv.sum_comp (freeBondsEquivChord c.odd_side V)]
  simp only [logPartitionGap_meanNorm c η hη Y]; rw [Finset.sum_add_distrib]
  have h3 : ∑ b : ↥(coldChartSetting R V).free,
      (if bondBlock (R := R) b.1 = Y then Real.log (haarRadialDensity 0) else 0) =
      (chartBondCount R.params.side : ℝ) * Real.log (haarRadialDensity 0) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact congrArg (fun k : ℕ => (k : ℝ) * Real.log (haarRadialDensity 0)) (c.count Y)
  simp only [log_haarLogDensity_eq c η hη, enclosingCell_freeBond_iff c, ite_add_zero]
  rw [Finset.sum_add_distrib, h3]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold blockConstant; push_cast; ring
-- Slope
theorem deriv_totalCost_eq (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free)
    (hη : ∀ b, ‖η b‖ < R.ballRadius) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) (b : ↥(coldChartSetting R V).free) :
    deriv (fun τ : ℝ =>
        (coldChartSetting R V).totalCost (v • η + τ • (coldChartSetting R V).restrictToBond b η)) 0 =
      chartedSlope R.params.coupling (coordsAboveFrame false R.params.coupling R.anchorRadius R.frameReach (topField V)
          (v • toStepVariable c.odd_side V η)) (topField V)
        (freeBondsEquivChord c.odd_side V b).1
        (toImaginary (toStepVariable c.odd_side V η (freeBondsEquivChord c.odd_side V b))) := by
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous fun τ : ℝ => ‖v • η + τ • (coldChartSetting R V).restrictToBond b η‖ := by fun_prop
  have h0 : ‖v • η + (0 : ℝ) • (coldChartSetting R V).restrictToBond b η‖ < R.ballRadius := by
    rw [zero_smul, add_zero, norm_smul, Real.norm_of_nonneg hv.1]
    exact (mul_le_of_le_one_left (norm_nonneg η) hv.2).trans_lt ((pi_norm_lt_iff c.radius_pos).mpr hη)
  filter_upwards [(hc.tendsto 0).eventually_lt_const h0] with τ hτ
  rw [totalCost_eq c _ ((pi_norm_lt_iff c.radius_pos).mp hτ)]; congr 1
  let E := freeBondsEquivChord c.odd_side V
  have hsingle : toStepVariable c.odd_side V (v • η + τ • (coldChartSetting R V).restrictToBond b η) =
      v • toStepVariable c.odd_side V η + τ • bondVariation (E b) (η b) := funext fun k => by
    obtain ⟨a, rfl⟩ := E.surjective k
    simp only [E, Pi.add_apply, Pi.smul_apply, toStepVariable_apply, ChartSetting.restrictToBond,
      bondVariation, Pi.single_apply, Equiv.apply_eq_iff_eq]
  rw [toStepVariable_apply]; refine Eq.trans ?_ (ExponentConvexity.add_stepCoordinates_eq_update _ (E b) (η b) τ)
  funext z i; unfold frameCoords coordsAboveFrame
  rw [hsingle, add_assoc]; congr 1
  exact (stepCoordinateMap (finiteCells (stepTorusFrame R n)) z i).map_add
    (v • toStepVariable c.odd_side V η) (τ • bondVariation (E b) (η b))
-- Means
theorem cellExponent_eq (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free)
    (hη : ∀ b, ‖η b‖ < R.ballRadius) (Y : TorusSite n) :
    cellExponent false R.params.coupling R.anchorRadius R.coupling R.frameReach
    (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) (topField V) (toStepVariable c.odd_side V η) =
    (coldChartSetting R V).blockInteraction Y η - (coldChartSetting R V).logJacobianAt Y 0 + blockConstant R := by
  have cancel (x a b d e : ℝ) : x - (a + b + d) + e - e + a = x - b - d := by ring
  unfold cellExponent ChartSetting.blockInteraction; rw [logJacobianAt_eq c η hη Y, cancel]
  congr 3; unfold ChartSetting.freeBondsOf
  rw [← Equiv.sum_comp (freeBondsEquivChord c.odd_side V), Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => if_congr (enclosingCell_freeBond_iff c b Y) ?_ rfl
  refine intervalIntegral.integral_congr fun ⦃v⦄ hv => ?_
  rw [Set.uIcc_of_le zero_le_one] at hv; exact (deriv_totalCost_eq c η hη v hv b).symm
abbrev stepBalls (R : StepSetup) (n : ℕ) : Set (StepVariable (finiteCells (stepTorusFrame R n))) :=
  openBallProduct (stepTorusFrame R n) R.ballRadius
theorem toStepVariable_mem_iff (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free) :
    toStepVariable c.odd_side V η ∈ stepBalls R n ↔ ∀ b, ‖η b‖ < R.ballRadius :=
  ((freeBondsEquivChord c.odd_side V).symm.surjective.forall (p := fun b => ‖η b‖ < R.ballRadius)).symm
theorem integral_toStepVariable (c : ColdCoordinateData R n lam V)
    (h : StepVariable (finiteCells (stepTorusFrame R n)) → ℝ) :
    ∫ η : FreeCoords (coldChartSetting R V).free, h (toStepVariable c.odd_side V η) = ∫ k, h k := by
  have mp := volume_measurePreserving_piCongrLeft (fun _ : ↥(coldChartSetting R V).free => EuclideanSpace ℝ (Fin 3))
    (freeBondsEquivChord c.odd_side V).symm
  exact mp.symm.integral_comp' h
private theorem integral_eq_mul_of_toStepVariable (c : ColdCoordinateData R n lam V) (a : ℝ)
    {f : FreeCoords (coldChartSetting R V).free → ℝ} {g : StepVariable (finiteCells (stepTorusFrame R n)) → ℝ}
    (h : ∀ η, f η = a * g (toStepVariable c.odd_side V η)) : ∫ η, f η = a * ∫ k, g k := by
  rw [funext h, integral_const_mul, integral_toStepVariable c]
section Regular
variable {M : ℝ}
  (hreg : IsRegularStep R.params.coupling R.anchorRadius R.ballRadius lam R.coupling M R.frameReach
    R.barrierFn (localFamilyOfDensity R.density) (topField (R := R) V))
include hreg
theorem cutoffWeight_toStepVariable_eq_zero (c : ColdCoordinateData R n lam V)
    (η : FreeCoords (coldChartSetting R V).free) (h : ¬ ∀ b, ‖η b‖ < R.ballRadius) :
    cutoffWeight R.ballRadius R.barrierFn (toStepVariable c.odd_side V η) = 0 :=
  hreg.cutoffWeight_eq_zero_of_not_mem _ fun h2 => h ((toStepVariable_mem_iff c η).mp h2)
theorem weightedMean_eq_cutoffMean (c : ColdCoordinateData R n lam V) {Ψ H : StepVariable
    (finiteCells (stepTorusFrame R n)) → ℝ} (shift : ℝ) (D G : FreeCoords (coldChartSetting R V).free → ℝ)
    (hD : ∀ η, (∀ b, ‖η b‖ < R.ballRadius) → D η = -shift + -Ψ (toStepVariable c.odd_side V η))
    (hG : ∀ η, (∀ b, ‖η b‖ < R.ballRadius) → G η = H (toStepVariable c.odd_side V η)) : weightedMean (fun η =>
    (coldChartSetting R V).cutoffProduct η * Real.exp (D η)) G = cutoffMean R.ballRadius R.barrierFn Ψ H := by
  let a := Real.exp (-shift)
  let d := fun η => (coldChartSetting R V).cutoffProduct η * Real.exp (D η)
  let w (k : StepVariable (finiteCells (stepTorusFrame R n))) :=
    cutoffWeight R.ballRadius R.barrierFn k * Real.exp (- Ψ k)
  have hd (η) : d η = a * w (toStepVariable c.odd_side V η) := by
    unfold d w a; rw [cutoffProduct_eq c]
    by_cases hη : ∀ b, ‖η b‖ < R.ballRadius
    · rw [hD η hη, Real.exp_add, mul_left_comm]
    · simp [cutoffWeight_toStepVariable_eq_zero hreg c η hη]
  have h1 : ∫ η, G η * d η = a * ∫ k, H k * w k := by
    refine integral_eq_mul_of_toStepVariable c a (f := fun η => G η * d η) (g := fun k => H k * w k) fun η => ?_
    by_cases hη : ∀ b, ‖η b‖ < R.ballRadius
    · rw [hG η hη, hd η, mul_left_comm]
    · simp [w, hd η, cutoffWeight_toStepVariable_eq_zero hreg c η hη]
  have h2 : ∫ η, d η = a * ∫ k, w k := integral_eq_mul_of_toStepVariable c a hd
  change (∫ η, G η * d η) / (∫ η, d η) = (∫ k, H k * w k) / (∫ k, w k)
  rw [h1, h2]; exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
omit hreg
abbrev exponentAt (R : StepSetup) (n : ℕ) (ν : ℝ) (V : TorusField n) : StepVariable (finiteCells
    (stepTorusFrame R n)) → ℝ := stepExponent false R.params.coupling R.anchorRadius R.coupling R.frameReach
    (localFamilyOfDensity R.density) ν (topField V)
def exponentShift (R : StepSetup) (V : TorusField n) : ℝ :=
  ∑ Y : TorusSite n, ((coldChartSetting R V).logJacobianAt Y 0 - blockConstant R)
theorem exponentAt_eq (ν : ℝ) (k : StepVariable (finiteCells (stepTorusFrame R n))) :
    exponentAt R n ν V k = exponentAt R n 0 V k -
      ν * ∑ y ∈ sitesOfCells (finiteCells (stepTorusFrame R n)) (stepTorusFrame R n).depth,
        centredExpansion false R.params.coupling R.anchorRadius R.frameReach (localFamilyOfDensity R.density)
          y k (topField V) := by unfold exponentAt stepExponent; ring
theorem sum_cellCentredExpansion (c : ColdCoordinateData R n lam V) (k : StepVariable (finiteCells (stepTorusFrame R n))) :
    ∑ Z ∈ finiteCells (stepTorusFrame R n), cellCentredExpansion false R.params.coupling R.anchorRadius R.frameReach
          (localFamilyOfDensity R.density) Z k (topField V) =
      ∑ y ∈ sitesOfCells (finiteCells (stepTorusFrame R n)) (stepTorusFrame R n).depth,
        centredExpansion false R.params.coupling R.anchorRadius R.frameReach
          (localFamilyOfDensity R.density) y k (topField V) :=
  Finset.sum_fiberwise_of_maps_to (fun y _ => _root_.YangMills.Construction.ColdImage.EvaluationMaps.mem_finiteCells _) _
include hreg
theorem totalInteraction_eq (c : ColdCoordinateData R n lam V) (η : FreeCoords (coldChartSetting R V).free)
    (hη : ∀ b, ‖η b‖ < R.ballRadius) : (coldChartSetting R V).totalInteraction η =
      exponentAt R n 0 V (toStepVariable c.odd_side V η) + exponentShift R V := by
  unfold exponentAt
  rw [hreg.stepExponent_eq_sum _ ((toStepVariable_mem_iff c η).mpr hη), TorusChain.sum_finiteCells_eq_sum_sites]
  unfold ChartSetting.totalInteraction exponentShift; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_; rw [cellExponent_eq c η hη Y]; ring
omit hreg in
private theorem sum_blockDensityAt_eq (c : ColdCoordinateData R n lam V)
    (η : FreeCoords (coldChartSetting R V).free) (hη : ∀ b, ‖η b‖ < R.ballRadius) : ∑ Y : TorusSite n,
    (coldChartSetting R V).blockDensityAt Y η = ∑ y ∈ sitesOfCells (finiteCells (stepTorusFrame R n))
    (stepTorusFrame R n).depth, centredExpansion false R.params.coupling R.anchorRadius R.frameReach
    (localFamilyOfDensity R.density) y (toStepVariable c.odd_side V η) (topField V) := by
  rw [← sum_cellCentredExpansion c, TorusChain.sum_finiteCells_eq_sum_sites]
  exact Finset.sum_congr rfl fun Y _ =>
    blockDensityAt_eq_cellCentredExpansion c.odd_side c.expansions c.n₀_le V η (c.cold η hη) Y
theorem weightedMean_perturbed (c : ColdCoordinateData R n lam V) (ν : ℝ) (Y : TorusSite n) :
    weightedMean ((coldChartSetting R V).perturbedDensity ν) ((coldChartSetting R V).blockDensityAt Y) =
    cutoffMean R.ballRadius R.barrierFn (exponentAt R n ν V) (fun k =>
    cellCentredExpansion false R.params.coupling R.anchorRadius R.frameReach (localFamilyOfDensity R.density)
    (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) k (topField V)) := by
  refine weightedMean_eq_cutoffMean hreg c (exponentShift R V) _ _ (fun η hη => ?_) (fun η hη => ?_)
  · rw [totalInteraction_eq hreg c η hη, sum_blockDensityAt_eq c η hη, exponentAt_eq ν]; ring
  · exact blockDensityAt_eq_cellCentredExpansion c.odd_side c.expansions c.n₀_le V η (c.cold η hη) Y
end Regular
theorem levelShare_top (Y : TorusSite n) : levelShare R.params.coupling R.params.side (R.depth + 1) Finset.univ Y V =
      minimalCellShare R.params.coupling (finiteCells (stepTorusFrame R n))
        (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) (topField (R := R) V) := by
  show minimalCellShare R.params.coupling (cellsOfSites (stepTorusFrame R n) Finset.univ) _ _ = _
  rw [TopLevelSites.cellsOfSites_univ (F := stepTorusFrame R n) (n := n) (fun _ => rfl)]; rfl
theorem coordsAboveFrame_zero : coordsAboveFrame false R.params.coupling R.anchorRadius R.frameReach (topField
    (R := R) V) 0 = fun z i => ColdStepAtMirrorFrames.stepFrame false R.params.coupling R.anchorRadius R.frameReach
    (z, i) (topField (R := R) V) := funext fun z => funext fun i =>
    (congrArg (_ + ·) (stepCoordinateMap (finiteCells (stepTorusFrame R n)) z i).map_zero).trans (add_zero _)
theorem toStepVariable_zero (c : ColdCoordinateData R n lam V) : toStepVariable c.odd_side V 0 = 0 := rfl
open ClusterExpansionOfAStep in
theorem coldLocalDensity_eq (c : ColdCoordinateData R n lam V) (hp : IsCutoff R.ballRadius R.barrierFn)
    (hs : (coldChartSetting R V).densitySplit.IsRegular) (Y : TorusSite n) :
    (coldChartSetting R V).blockActivity lam Y +
        R.coupling * levelShare R.params.coupling R.params.side (R.depth + 1) Finset.univ Y V -
        R.coldBlockConstant lam =
      interactionDensity false R.params.coupling R.anchorRadius R.ballRadius lam R.coupling R.frameReach
          R.barrierFn (localFamilyOfDensity R.density)
          (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) (topField V) +
        expansionDensity false R.params.coupling R.anchorRadius R.ballRadius R.coupling R.frameReach R.barrierFn
          (localFamilyOfDensity R.density)
          (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) (topField V) +
        frameDensity false R.params.coupling R.anchorRadius R.coupling R.frameReach
          (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) (topField V) := by
  obtain ⟨M, hreg⟩ := c.regular
  have h0 (b : ↥(coldChartSetting R V).free) : ‖(0 : FreeCoords (coldChartSetting R V).free) b‖ < R.ballRadius := by
    simpa using c.radius_pos
  -- Work in chart coordinates until the shift is removed. The regular split
  -- already supplies continuity and integrability along this entire segment.
  let e := (coldChartSetting R V).logJacobianAt Y 0 - blockConstant R
  let G := fun η => (coldChartSetting R V).blockInteraction Y η - (coldChartSetting R V).blockGaussian lam Y η
  have seg := interpolated_segment c.radius_pos hp hs lam
  have hb := (aeBounded_interaction hs Y).sub
    (aeBounded_gaussianPart (R := R) (free := (coldChartSetting R V).free) lam Y)
  have hc : Continuous fun τ => weightedMean ((coldChartSetting R V).interpolatedDensity lam τ) G :=
    seg.continuous_mean hb
  have hi (τ : ℝ) : cutoffMean R.ballRadius R.barrierFn
        (fun k => τ * stepExponent false R.params.coupling R.anchorRadius R.coupling R.frameReach
          (localFamilyOfDensity R.density) 0 (topField (R := R) V) k + (1 - τ) * totalQuadratic lam R.coupling k)
        (fun k => cellExponent false R.params.coupling R.anchorRadius R.coupling R.frameReach
          (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) (topField V) k -
          cellQuadratic lam R.coupling (torusSiteInFrame (stepTorusFrame R n) (stepTorusFrame R n).top Y) k) =
        weightedMean ((coldChartSetting R V).interpolatedDensity lam τ) G - e := by
    refine Eq.trans ?_ (WeightedMean.sub_const (G := G) e (seg.mass τ).1 (seg.pos τ).ne' (seg.integral_mul hb τ).1)
    symm; unfold ChartSetting.interpolatedDensity
    refine weightedMean_eq_cutoffMean hreg c (τ * exponentShift R V) _ _ (fun η hη => ?_) (fun η hη => ?_)
    · have h1 : ∑ Y : TorusSite n, (coldChartSetting R V).blockGaussian lam Y η =
          totalQuadratic lam R.coupling (toStepVariable c.odd_side V η) := by
        rw [← sum_cellQuadratic_eq_total (F := stepTorusFrame R n)
          (fun z => ColdImage.EvaluationMaps.mem_finiteCells z), TorusChain.sum_finiteCells_eq_sum_sites]
        exact Finset.sum_congr rfl fun Y _ => blockGaussian_eq c η Y
      rw [totalInteraction_eq hreg c η hη, h1]; unfold exponentAt; ring
    · unfold G e; rw [cellExponent_eq c η hη Y, blockGaussian_eq c η Y]; ring
  unfold ChartSetting.blockActivity frameDensity StepSetup.coldBlockConstant interactionDensity expansionDensity
  rw [blockCostAt_eq c 0 h0 Y, levelShare_top, c.count Y]
  unfold frameCoords; rw [toStepVariable_zero c, coordsAboveFrame_zero]
  simp only [hi, weightedMean_perturbed hreg c, exponentAt]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul]
  unfold G e blockConstant; ring
theorem sum_by_cell {ι : Type} (s : Finset ι) (cell : ι → (stepTorusFrame R n).Cell) (g : ι → ℝ) :
    ∑ Y : TorusSite n, ∑ e ∈ s.filter (fun e => cell e = torusSiteInFrame (stepTorusFrame R n)
    (stepTorusFrame R n).top Y), g e = ∑ e ∈ s, g e := by
  rw [← TorusChain.sum_finiteCells_eq_sum_sites (L := R.params.side) (t := R.depth) (n := n)
    (fun Z => ∑ e ∈ s.filter (fun e => cell e = Z), g e)]
  exact Finset.sum_fiberwise_of_maps_to (fun e _ => ColdImage.EvaluationMaps.mem_finiteCells (cell e)) g
/-- Only the shift in the potential enters the change of density. It cancels in the mean. -/
theorem weightedMean_chart (c : ColdCoordinateData R n lam V)
    (H : StepVariable (finiteCells (stepTorusFrame R n)) → ℝ) : weightedMean
    (fun η => (coldChartSetting R V).cutoffProduct η * Real.exp (-(coldChartSetting R V).potential η))
    (fun η => H (toStepVariable c.odd_side V η)) = cutoffMean R.ballRadius R.barrierFn (exponentAt R n 1 V) H := by
  obtain ⟨M, hreg⟩ := c.regular
  let shift := R.coupling * chartedEnergy R.params.coupling
    (coordsAboveFrame false R.params.coupling R.anchorRadius R.frameReach (topField (R := R) V) 0)
    (topField (R := R) V) - ∑ _Y : TorusSite n, blockConstant R
  refine weightedMean_eq_cutoffMean hreg c shift _ _ (fun η hη => ?_) (fun _ _ => rfl)
  unfold ChartSetting.potential shift; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change -(R.coupling * (coldChartSetting R V).totalCost η - (∑ Y, (coldChartSetting R V).blockDensityAt Y η) -
    (∑ Y, (coldChartSetting R V).logJacobianAt Y η)) = _
  rw [totalCost_eq c η hη, sum_blockDensityAt_eq c η hη]; simp_rw [logJacobianAt_eq c η hη]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp_rw [← Finset.sum_filter]
  rw [sum_by_cell (R := R) (n := n), sum_by_cell (R := R) (n := n)]
  unfold exponentAt stepExponent; ring
end Integration
end EvaluationMaps
open EvaluationMaps in
theorem coldCoordinates_at_parameters (hcold : ColdChartSettingIsCold)
    (hrow : ColdExpansionRegular) (hweyl : WeylIntegrationFormula) :
    ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds →
      ∃ y₀ : ℝ, ∀ y, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
        ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ V : TorusField n, IsCold (9 / 8 * T.threshold) V →
          ColdCoordinateLaw.ColdCoordinateData R n T.lam V := fun T hT hC => by
  obtain ⟨y₁, hy₁⟩ := hcold T hT; refine ⟨max y₁ (max T.yC T.floorMin), fun y hy R hR n _ hn V hV => ?_⟩
  obtain ⟨hy1, ⟨hyC, hy0⟩⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp
  have hσ0 : 0 < T.threshold := hT.σ_pos
  have hcoldR : ∀ η : FreeCoords (coldChartSetting R V).free, (∀ b, ‖η b‖ < R.ballRadius) →
      IsCold T.threshold ((coldChartSetting R V).field η) := fun η hη x μ ν hμ => by
    have h1 := hy₁ y hy1 R hR n hn V hV η (fun b => (by simpa [coordNorm_eq] using (hη b).le)) x μ ν hμ; linarith
  obtain ⟨cn, nss, ⟨-, e_lam, e_ρ, -, -, -, -, -⟩, hall⟩ := hC
  obtain ⟨t, x, x', D, f, Λ, Dq, Φ, φ, rfl⟩ := hR.exists_fixed_setup
  have hstep := hR.isStep; have hbelow := hrow (T.stepParameters y) t x D f (hT.fits y hy0) rfl hstep.1.1
  have hden := hall y hyC t x hR.le_coupling (localFamilyOfDensity f) hbelow
  set R : StepSetup := ⟨T.stepParameters y, t, x, x', D, f, Λ, Dq, Φ, φ, T.ρA, T.cutoff⟩ with hRdef
  have hL4 : 4096 ≤ T.n₀ := hT.n₀_ge; have hn2 : 2 ≤ n := by omega
  have hcoldV : IsSmallCurvature (9 / 8 * T.threshold) (topField (R := R) V) := by
    intro q hq
    rw [MarkedIntegrals.ChartRepresentation.plaquetteDefect_readAtLevel_torus
      (TopLevelSites.period_top_of_extent (F := stepTorusFrame R n) (n := n) fun _ => rfl)]
    exact hV _ _ _ hq
  have htop : IsCubicTopTorus T.side t T.n₀ (stepTorusFrame R n) := ⟨rfl, rfl, n, fun _ => rfl, hn⟩
  obtain ⟨hfr, M, hreg⟩ := hden.regular (stepTorusFrame R n) htop (topField (R := R) V) hcoldV
  rw [show (T.stepParamsAt cn nss y).chainParams = cn from rfl] at hfr hreg
  rw [e_ρ] at hfr hreg; rw [e_lam] at hreg
  exact
    { odd_side := hT.L_odd
      two_le := hn2
      coupling_nonneg := zero_le_one.trans hT.a_ge
      n₀_le := hn
      radius_pos := div_pos hT.σ_pos (by norm_num)
      expansions := hstep.1
      weyl := hweyl
      cold := hcoldR
      share := fun η hη => ShareEvaluation.levelShareEqMinimalSiteShare_holds T hT t n hn _ (hcoldR η hη)
      frames := hfr
      regular := ⟨M, hreg⟩ }
open EvaluationMaps in
theorem coldImage_factors_through_coldStep (hcold : ColdChartSettingIsCold)
    (hrow : ColdExpansionRegular) (hweyl : WeylIntegrationFormula) (hadm : ColdChartSettingIsAdmissible)
    (hreg : ClusterExpansionOfAStep.DensitySplitRegular) : ColdImageFactorsThroughColdStep := by
  obtain ⟨r, hr, hsplit⟩ := hreg; refine ⟨r, hr, fun T hT hrt hC => ?_⟩
  obtain ⟨y₀, hy⟩ := coldCoordinates_at_parameters hcold hrow hweyl T hT hC
  obtain ⟨y₁, ha⟩ := hadm T hT; obtain ⟨y₂, hs⟩ := hsplit T hT hrt
  refine ⟨max y₀ (max y₁ y₂), fun y h R hR n _ hn V hV => ?_⟩
  simp only [max_le_iff] at h; have adm := ha y h.2.1 R hR n hn V hV
  exact ⟨adm, coldLocalDensity_eq (hy y h.1 R hR n hn V hV) (hR.cutoff_at_ball hT) (hs y h.2.2 R hR n hn _ adm)⟩
end ColdImage
end YangMills.Construction
end
namespace YangMills.Construction.ColdChartFields
open TorusFields TorusLumps RenormalizationStepParameters StepSettings StepCosts StepGas
  ClusterExpansionOfAStep

/-- At the empty family every block contains a free bond. The local chart
estimates there give the cold and contour bounds everywhere. -/
theorem coldChartBounds (hgas : FamilyAdmissionAtParameters)
    : ColdChartSettingIsCold ∧ ContourMeanAtColdField := by
  rw [ColdChartSettingIsCold, ContourMeanAtColdField, ← forall_and]; intro T; rw [← imp_and]
  intro hT; obtain ⟨y₀, hg⟩ := hgas T hT
  have both (y : ℝ) (hy : y₀ ≤ y) (R : StepSetup) (hR : R.OnParameters T y) (n : ℕ) [NeZero n]
      (hn : T.n₀ ≤ n) (V : TorusField n) (hV : IsCold (9 / 8 * T.threshold) V) (η)
      (hη : (coldChartSetting R V).InBalls η) : IsCold (T.threshold / 4) ((coldChartSetting R V).field η) ∧
      ∀ c : TorusBond n, 1 / 2 ≤ meanNorm R.params ((coldChartSetting R V).field η) (coldChartSetting R V).bases c := by
    have hG : (coldCaseGround R V).IsCanonicalGround :=
      Or.inl ⟨by rw [hR.n₀_eq]; exact hn, by rw [hR.threshold_eq]; exact hV, rfl, rfl, rfl⟩
    have hd := hg y hy R hR n _ hG
    have ha : (coldCaseGround R V).groundSetting.IsAdmissible := hd.of_weight _ _ hd.weight_empty
    rw [ColdCaseGround.groundSetting_coldCaseGround] at ha
    have hodd := hd.admissible.L_odd; have hn2 := (by norm_num : 2 ≤ 4096).trans (hT.n₀_ge.trans hn)
    have field := ColdCaseGround.field_fine_field_zero (coldChartSetting R V) hodd hn2 (Finset.Subset.refl _) η
    have free (Y : TorusSite n) : ∃ b ∈ chartBonds R.params.side n, parentBlock R.params.side b.1 = Y := by
      apply Finset.filter_nonempty_iff.mp
      rw [← Finset.card_pos, chartBondCountPerBlock_holds _ n hodd hn2]; exact chartBondCount_pos hodd
    refine ⟨@fun x μ ν hμ => ?_, fun c => ?_⟩
    · obtain ⟨b, hb, he⟩ := free (parentBlock R.params.side x); have hr := hd.range_ge
      have h := ha.curvature_lt η hη b hb x μ ν hμ ((BlockPlaces.sameParent_supDist_le he.symm).trans (by omega))
      rwa [field, hR.threshold_eq] at h
    · obtain ⟨b, hb, he⟩ := free c.1
      simpa only [field] using ha.half_le_meanNorm η hη b hb c (by rw [he, TorusFields.supDist_self]; decide)
  exact ⟨⟨y₀, fun y hy R hR n _ hn V hV η hη => (both y hy R hR n hn V hV η hη).1⟩,
    ⟨y₀, fun y hy R hR n _ hn V hV η hη => (both y hy R hR n hn V hV η hη).2⟩⟩
end YangMills.Construction.ColdChartFields
