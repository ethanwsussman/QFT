import YangMills.Response.Frames.OneLeastChart
import YangMills.Polymers.Defects.EnergyInTheChart
import YangMills.Polymers.Frames.LogarithmOfAMovedExponentialProof
import YangMills.Polymers.Frames.MeansOverContoursOfAFormForm
open scoped Classical
namespace YangMills.Construction
open scoped Quaternion
namespace ColdStepAtMirrorFrames.MinimalChart
open BlockAverages
theorem expUnit_adjointMap (g : UnitQuaternion) (v : imaginaryQuaternions) :
    expUnit (adjointMap g v) = g * expUnit v * g⁻¹ := YangMills.Construction.BlockAverages.expUnit_conjugation rfl
end ColdStepAtMirrorFrames.MinimalChart
namespace ChartSymmetries
open BlockAverages TopLevelSites ColdStepAtMirrorFrames
open TorusFields hiding wilsonAction gaugeTransform unitStep
section Energy
variable {F : BlockFrame} {a : ℝ} {S : Finset F.Cell}
theorem blockEnergy_gaugeTransform (hcov : gaugeCovarianceStatement) (hL : Odd F.blockSide)
    (γ : F.Cell → UnitQuaternion) (W : F.GaugeField F.depth) (V : F.GaugeField F.top) : blockEnergy a S F.depth
    (gaugeTransform (fun x => γ (enclosingCell x)) W) (gaugeTransform γ V) = blockEnergy a S F.depth W V := by
  unfold blockEnergy; rw [GaugeFixing.minimalAction_gaugeTransform hcov hL.pos a S _ (by simp [BlockFrame.top])]
  refine congrArg (fun u => minimalAction a S F.depth W + a * u) (Finset.sum_congr rfl fun c _ => ?_)
  exact (hcov F F.depth (by simp [BlockFrame.top]) hL.pos).2.2.2 _ γ W V c
    (by simp only [SiteCellDistance.enclosingCell_refineSite hL]) (by simp only [SiteCellDistance.enclosingCell_refineSite hL])
theorem gaugeTransform_chartedField (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    (γ : F.Cell → UnitQuaternion) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (x : F.Site F.depth) (i : Fin 4) : gaugeTransform (fun x => γ (enclosingCell x)) (chartedField w V) x i =
    chartedField (fun x i => adjointMap (γ (enclosingCell x)) (w x i)) (gaugeTransform γ V) x i := by
  unfold chartedField gaugeTransform
  beta_reduce
  by_cases hc : IsCrossingBond (x, i)
  · rw [if_pos hc, if_pos hc, enclosingCell_add_unitStep hL hs x i hc, MinimalChart.expUnit_adjointMap]; group
  · have e : enclosingCell (x + unitStep F.depth i) = enclosingCell x := Decidable.byContradiction fun hne => hc hne
    rw [if_neg hc, if_neg hc, e]
    if ht : IsAxialTreeBond (x, i) then ?pos else rw [if_neg ht, if_neg ht, MinimalChart.expUnit_adjointMap]
    · rw [if_pos ht, if_pos ht]; group
end Energy
-- Shift
variable {F : BlockFrame} (u : Fin 4 → ℤ)
theorem latticeTranslation_neg (j : ℕ) :
    (latticeTranslation (-u) j : F.Site j) = - latticeTranslation u j := funext fun i => by
  simp [latticeTranslation, siteOfCoords]
theorem translateBy_translateBy_neg {j : ℕ} (X : F.GaugeField j) :
    translateBy u (translateBy (-u) X) = X := funext fun x => funext fun i => by
  simp only [translateBy, latticeTranslation_neg]; rw [add_neg_cancel_right]
theorem refineSite_add_latticeTranslation {j : ℕ} (hj : j + 1 ≤ F.top) (y : F.Site (j + 1)) :
    refineSite (y + latticeTranslation u (j + 1)) = refineSite y + latticeTranslation u j := by
  unfold latticeTranslation; rw [refineSite_add j hj]
  congr 2; funext i
  rw [(show F.top - j = F.top - (j + 1) + 1 from by omega), pow_succ]; ring
theorem contourAverage_translateBy {j : ℕ} (hj : j + 1 ≤ F.top) (X : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) :
    BlockAverages.contourAverage (translateBy u X) c = BlockAverages.contourAverage X (c.1 + latticeTranslation u (j + 1), c.2) := by
  simp only [BlockAverages.contourAverage, pathHolonomy_translateBy, refineSite_add_latticeTranslation u hj]
theorem blockFit_translateBy {j : ℕ} (hj : j + 1 ≤ F.top) (W : F.GaugeField j) (V : F.GaugeField (j + 1))
    (c : F.Site (j + 1) × Fin 4) :
    blockFit (translateBy u W) (translateBy u V) c = blockFit W V (c.1 + latticeTranslation u (j + 1), c.2) := by
  unfold blockFit
  rw [contourAverage_translateBy u hj W c] <;> rfl
theorem blockEnergy_translateBy (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {a : ℝ} (W : F.GaugeField F.depth)
    (V : F.GaugeField F.top) : blockEnergy a (finiteCells F) F.depth (translateBy u W) (translateBy u V) =
      blockEnergy a (finiteCells F) F.depth W V := by
  have h : SharePeriods F F F.top := ⟨rfl, hL, hs, hs, le_rfl, le_rfl, fun _ _ _ => rfl⟩
  have e := preservesEnergies_of_reindex a h (fun j x => x + latticeTranslation u j)
    (fun _ => translateBy u) (fun j _ => (Equiv.addRight (latticeTranslation u j : F.Site j)).bijective)
    (fun _ _ X => ⟨translateBy (-u) X, translateBy_translateBy_neg u X⟩)
    (fun X p => pathHolonomy_translateBy u X p.1 _) (fun _ hj => blockFit_translateBy u hj)
  exact (e.2 F.depth W V (Nat.lt_succ_self _)).symm
theorem chartedField_translateBy (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) :
    chartedField (fun x i => w (x + latticeTranslation u F.depth) i) (translateBy u V) =
      translateBy u (chartedField w V) := funext fun x => funext fun i => by
  simp only [translateBy, chartedField, isCrossingBond_add_latticeTranslation u hL hs,
    isAxialTreeBond_add_latticeTranslation u hL hs, enclosingCell_add_latticeTranslation u hL hs, latticeTranslation_top]
theorem add_latticeTranslation_mem_chordBonds_iff (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    (b : F.Site F.depth × Fin 4) :
    (b.1 + latticeTranslation u F.depth, b.2) ∈ chordBonds (finiteCells F) ↔ b ∈ chordBonds (finiteCells F) := by
  have hs0 : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  rw [blocksCoverLowerLevel.mem_chordBonds_iff hL hs0, blocksCoverLowerLevel.mem_chordBonds_iff hL hs0]
  exact not_congr (isAxialTreeBond_add_latticeTranslation u hL hs b.1 b.2)
theorem isMinimizingChart_translateBy (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) {a ρ : ℝ}
    {V : F.GaugeField F.top} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (h : IsMinimizingChart a (finiteCells F) V ρ w) :
    IsMinimizingChart a (finiteCells F) (translateBy u V) ρ (fun x i => w (x + latticeTranslation u F.depth) i) := by
  have hs0 : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun W' => ?_⟩
  · exact h.1 (b.1 + latticeTranslation u F.depth, b.2) fun h' => hb ((add_latticeTranslation_mem_chordBonds_iff u hL hs b).mp h')
  · exact h.2.1 (b.1 + latticeTranslation u F.depth, b.2) ((add_latticeTranslation_mem_chordBonds_iff u hL hs b).mpr hb)
  · rw [chartedField_translateBy u hL hs, blockEnergy_translateBy u hL hs0]
    rw [(translateBy_translateBy_neg u W').symm, blockEnergy_translateBy u hL hs0]; exact h.2.2 _
end ChartSymmetries
namespace ColdStepAtMirrorFrames
open BlockAverages TopLevelSites ChartSymmetries
open TorusFields hiding wilsonAction gaugeTransform unitStep
variable {F : BlockFrame}
private theorem latticeTranslation_siteCoords (h : F.Cell) (j : ℕ) :
    (latticeTranslation (F := F) (siteCoords h) j : F.Site j) = cellCentre j h := rfl
private theorem latticeTranslation_neg_siteCoords (h : F.Cell) (j : ℕ) :
    (latticeTranslation (F := F) (-siteCoords h) j : F.Site j) = - cellCentre j h := by
  rw [latticeTranslation_neg, latticeTranslation_siteCoords]
private theorem translateBy_neg_eq (h : F.Cell) {j : ℕ} (X : F.GaugeField j) :
    translateBy (-siteCoords h) X = translateField (cellCentre j h) X := funext fun x => funext fun i => by
  simp only [translateBy, translateField, latticeTranslation_neg_siteCoords, sub_eq_add_neg]
private theorem translateBy_neg_top (h : F.Cell) (V : F.GaugeField F.top) :
    translateBy (-siteCoords h) V = translateField h V := by rw [translateBy_neg_eq, cellCentre_top]
theorem chartEquivarianceStatement_holds (hcov : gaugeCovarianceStatement) :
    chartEquivarianceStatement := fun F a hL hs => by
  have hs0 : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  have hall := mem_sitesOfCells_finiteCells hL hs0 F.depth_le_top
  refine ⟨blockEnergy_gaugeTransform hcov hL, fun γ w V => ?_, fun γ W c => ?_, fun h W V => ?_, fun h w V => ?_,
    fun h W c => ?_, fun h b => ?_, fun h x => ?_, hall, FrameTorusAction.mem_innerBonds_of_all_sites
    (mem_sitesOfCells_finiteCells hL hs0 le_rfl), fun b => (blocksCoverLowerLevel.mem_chordBonds_iff hL hs0 b).mpr⟩
  · funext x i; exact (gaugeTransform_chartedField hL hs γ w V x i).symm
  · have := (hcov F F.depth (by simp [BlockFrame.top]) hL.pos).2.1 (blockConstantGauge γ) W c
    rw [this, norm_mul, norm_mul, norm_unitQuaternion, norm_unitQuaternion, one_mul, mul_one]
  · have e := blockEnergy_translateBy (-siteCoords h) hL hs0 (a := a) W V
    rwa [translateBy_neg_eq, translateBy_neg_top] at e
  · have e := chartedField_translateBy (-siteCoords h) hL hs w V
    rw [translateBy_neg_top, translateBy_neg_eq] at e
    simpa only [latticeTranslation_neg_siteCoords, sub_eq_add_neg] using e
  · have e := contourAverage_translateBy (-siteCoords h) (j := F.depth) le_rfl W c; rw [translateBy_neg_eq] at e
    rw [e]
    have : (latticeTranslation (F := F) (-siteCoords h) (F.depth + 1) : F.Site (F.depth + 1)) = - h :=
      Eq.trans (latticeTranslation_neg_siteCoords _ _) (congrArg Neg.neg (cellCentre_top h))
    simp only [this, sub_eq_add_neg]
  · exact add_latticeTranslation_mem_chordBonds_iff (siteCoords h) hL hs b
  · have e := enclosingCell_add_latticeTranslation (siteCoords h) hL hs x
    rwa [latticeTranslation_siteCoords, siteOfCoords_siteCoords] at e
theorem translationOfMinimizingChart_holds : TranslationOfMinimizingChart := by
  refine ⟨@fun F h x hL hs => ?_, ?_⟩
  · have he := enclosingCell_add_latticeTranslation (siteCoords h) hL hs x
    rw [siteOfCoords_siteCoords] at he; exact ⟨he, cellOffset_add_latticeTranslation (siteCoords h) hL hs x⟩
  · intro F a ρ V w h hL hs hw
    have ht := isMinimizingChart_translateBy (-siteCoords h) hL hs hw; rw [translateBy_neg_top] at ht
    simpa only [latticeTranslation_neg_siteCoords, sub_eq_add_neg] using ht

theorem MinimalChart.norm_adjointMap (g : UnitQuaternion) (v : imaginaryQuaternions) :
    ‖adjointMap g v‖ = ‖v‖ := BlockLines.norm_adjointAction g (v : ℍ[ℝ])
theorem ChartEquivariance.gauge_minimizer {a ρ : ℝ} {V : F.GaugeField F.top}
    {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} (h : ChartEquivariance F a)
    (γ : F.Cell → UnitQuaternion) (hw : IsMinimizingChart a (finiteCells F) V ρ w) :
    IsMinimizingChart a (finiteCells F) (gaugeTransform γ V) ρ fun x i => adjointMap (γ (enclosingCell x)) (w x i) := by
  refine ⟨fun b hb => by simp only [hw.1 b hb, map_zero], fun b hb => ?_, fun W => ?_⟩
  · simpa only [MinimalChart.norm_adjointMap] using hw.2.1 b hb
  · obtain ⟨U, rfl⟩ := GaugeFixing.gaugeTransform_surjective (blockConstantGauge γ) W
    have he : chartedField (fun x i => adjointMap (γ (enclosingCell x)) (w x i)) (gaugeTransform γ V) =
        gaugeTransform (blockConstantGauge γ) (chartedField w V) := h.chartedField_gaugeTransform γ w V
    simpa only [he, h.energy_gaugeTransform, h.energy_gaugeTransform] using hw.2.2 U
theorem minimizingChartGaugeCovariant_holds : MinimizingChartGaugeCovariant := fun F a _ _ _ γ hL hs hw =>
    (chartEquivarianceStatement_holds BlockAverages.gaugeCovarianceStatement_holds F a hL hs).gauge_minimizer γ hw
theorem reflectedField_leftTranslate (m : ℕ) (y : F.Cell) (V : F.GaugeField F.top) {k : ℕ}
    (c : Fin k → F.Cell × Fin 4) (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) :
    reflectedField m y (leftTranslate (bondSpread c X τ) V) =
      leftTranslate (fun z i => ∑ l, τ l • reflectedDirection m y V (c l) (X l) z i) (reflectedField m y V) := by
  funext z i; let p := y + siteOfCoords F.top (sourceOffset m z i)
  simp only [reflectedField_apply, leftTranslate]
  have hsrc : sourceBond m y z i = (p, i) := rfl
  by_cases hf : IsForwardOriented m z i
  · simp only [if_pos hf]; congr 2
    simp only [bondSpread, reflectedDirection, hsrc, if_pos hf]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hc : c l = (p, i)
    · rw [if_pos hc, if_pos hc.symm]
    · rw [if_neg hc, if_neg (Ne.symm hc), smul_zero]
  · have hsum : (∑ l, τ l • reflectedDirection m y V (c l) (X l) z i) =
        - adjointMap (V p i)⁻¹ (bondSpread c X τ p i) := by
      simp only [bondSpread, map_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
      simp only [reflectedDirection, hsrc, if_neg hf]; by_cases hc : c l = (p, i)
      · simp [hc]
      · simp [hc, Ne.symm hc]
    rw [if_neg hf, if_neg hf, hsum, BlockAverages.expUnit_line_neg, MinimalChart.expUnit_adjointMap]
    dsimp only [p]; group
end ColdStepAtMirrorFrames
end YangMills.Construction
