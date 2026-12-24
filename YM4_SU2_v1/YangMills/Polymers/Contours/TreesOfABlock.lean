import YangMills.Polymers.Contours.OffsetsOfABlock
import YangMills.Polymers.Observables.SizeOfTheMeanOfABond
open scoped Quaternion
namespace YangMills.Construction.BlockTrees
open MeasureTheory BlockAverages LumpContours TorusFields TorusLumps StepSettings StepCosts
open ColdStepAtMirrorFrames hiding StepParameters
section Cells
variable {F : BlockFrame}
alias enclosingCell_cellCentre_add := _root_.YangMills.Construction.BlockLines.enclosingCell_cellCentre_add
theorem axialGauge_congr (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (W W' : F.GaugeField F.depth) (x : F.Site F.depth)
    (h : ∀ z i, enclosingCell z = enclosingCell x → IsAxialTreeBond (z, i) → W z i = W' z i) :
    axialGauge 1 W x = axialGauge 1 W' x :=
  by
    unfold axialGauge
    refine BlockOffsets.axisHolonomy_congr W W' _ _ ?_ _ (GaugeFixing.cellOffset_mem_and_eq hs hL x).1
    exact @fun v i hv hv' ht => h _ i (GaugeFixing.enclosingCell_cellCentre_add hs hL (enclosingCell x) v hv)
      (RunningCouplingSlope.isAxialTreeBond_cellCentre_add hL (enclosingCell x) v i hv hv' ht)
end Cells
theorem minimalLog_expUnit {w : imaginaryQuaternions} (hw : ‖(w : ℍ[ℝ])‖ < Real.pi) : minimalLog (expUnit w) = w := by apply GaugeFixing.minimalLog_expUnit <;> assumption
-- Points
theorem norm_toImaginary (v : EuclideanSpace ℝ (Fin 3)) : ‖(toImaginary v : ℍ[ℝ])‖ = ‖v‖ :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.norm_map v
theorem toImaginary_toCoords (w : imaginaryQuaternions) : toImaginary (toCoords w) = w :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.apply_symm_apply w
theorem toImaginary_sub (a b : EuclideanSpace ℝ (Fin 3)) :
    (toImaginary (a - b) : ℍ[ℝ]) = (toImaginary a : ℍ[ℝ]) - (toImaginary b : ℍ[ℝ]) :=
  congrArg (fun w : imaginaryQuaternions => (w : ℍ[ℝ])) (map_sub ColdStepAtMirrorFrames.bondImaginaryIsometry a b)
section Transfer
variable {L n : ℕ}
theorem stepBlockFrame_period_zero (i : Fin 4) : (stepBlockFrame L n).period 0 i = n * L := by apply BlockOffsets.period_zero
theorem stepBlockFrame_period_one (i : Fin 4) : (stepBlockFrame L n).period 1 i = n := by apply BlockOffsets.period_one
theorem readAtLevel_torusSiteInFrame {m : ℕ} [NeZero m] (F : BlockFrame) (j : ℕ) (hper : ∀ i, F.period j i = m) (W : TorusField m)
    (x : TorusSite m) (i : Fin 4) : readAtLevel F j W (torusSiteInFrame F j x) i = W x i :=
  FrameTorusAction.readAtLevel_siteOfTorusSite hper W x i
theorem torusSiteInFrame_surjective {m : ℕ} [NeZero m] (F : BlockFrame) (j : ℕ) (hper : ∀ i, F.period j i = m) (z : F.Site j) :
    ∃ x : TorusSite m, torusSiteInFrame F j x = z := (TopLevelSites.torusSiteEquiv hper).surjective z
theorem torusSiteInFrame_injective {m : ℕ} [NeZero m] (F : BlockFrame) (j : ℕ) (hper : ∀ i, F.period j i = m) :
    Function.Injective (torusSiteInFrame (n := m) F j) := (TopLevelSites.torusSiteEquiv hper).injective
variable [NeZero L] [NeZero n]
theorem torusSiteInFrame_add (x y : TorusSite (n * L)) : torusSiteInFrame (stepBlockFrame L n) 0 (x + y) =
      torusSiteInFrame (stepBlockFrame L n) 0 x + torusSiteInFrame (stepBlockFrame L n) 0 y :=
  FrameTorusAction.siteOfTorusSite_add stepBlockFrame_period_zero x y
theorem torusSiteInFrame_unitStep (i : Fin 4) :
    torusSiteInFrame (stepBlockFrame L n) 0 (TorusFields.unitStep (n * L) i) = BlockAverages.unitStep (F := stepBlockFrame L n) 0 i :=
  FrameTorusAction.siteOfTorusSite_unitStep stepBlockFrame_period_zero i
theorem enclosingCell_torusSiteInFrame (x : TorusSite (n * L)) :
    enclosingCell (torusSiteInFrame (stepBlockFrame L n) 0 x) = torusSiteInFrame (stepBlockFrame L n) 1 (parentBlock L x) :=
  TopLevelSites.enclosingCell_torusSiteInFrame (F := stepBlockFrame L n) (n := n) (fun _ => rfl) x
theorem readAtLevel_enclosingCell (V : TorusField n) (x : TorusSite (n * L)) (i : Fin 4) :
    readAtLevel (stepBlockFrame L n) 1 V (enclosingCell (torusSiteInFrame (stepBlockFrame L n) 0 x)) i = V (parentBlock L x) i := by
  rw [enclosingCell_torusSiteInFrame]; exact readAtLevel_torusSiteInFrame _ 1 stepBlockFrame_period_one V _ i
noncomputable def blockGauge (L : ℕ) {n : ℕ} (W : TorusField (n * L)) (x : TorusSite (n * L)) : UnitQuaternion :=
  axialGauge 1 (readAtLevel (stepBlockFrame L n) 0 W) (torusSiteInFrame (stepBlockFrame L n) 0 x)
theorem blockGauge_add_unitStep (hL : Odd L) (hn : 2 ≤ n) (W : TorusField (n * L)) (x : TorusSite (n * L)) (i : Fin 4)
    (ht : IsAxialTreeBond (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 x, i)) :
    blockGauge L W (x + TorusFields.unitStep (n * L) i) = blockGauge L W x * W x i := by
  have h := GaugeFixing.axialGauge_step (F := stepBlockFrame L n) (fun _ => hn) hL (readAtLevel (stepBlockFrame L n) 0 W)
    (torusSiteInFrame (stepBlockFrame L n) 0 x) i ht
  unfold blockGauge; rw [torusSiteInFrame_add, torusSiteInFrame_unitStep]
  rwa [readAtLevel_torusSiteInFrame (stepBlockFrame L n) 0 stepBlockFrame_period_zero W x i] at h
theorem blockGauge_congr (hL : Odd L) (hn : 2 ≤ n) (W W' : TorusField (n * L)) (x : TorusSite (n * L))
    (h : ∀ z i, parentBlock L z = parentBlock L x → IsAxialTreeBond (F := stepBlockFrame L n)
    (torusSiteInFrame (stepBlockFrame L n) 0 z, i) → W z i = W' z i) : blockGauge L W x = blockGauge L W' x := by
  unfold blockGauge
  apply axialGauge_congr (F := stepBlockFrame L n) hL (fun _ => lt_of_lt_of_le (by decide : 0 < 2) hn)
  intro z i hc ht
  obtain ⟨y, rfl⟩ := torusSiteInFrame_surjective (stepBlockFrame L n) 0 stepBlockFrame_period_zero z
  rw [readAtLevel_torusSiteInFrame (stepBlockFrame L n) 0 stepBlockFrame_period_zero W y i,
    readAtLevel_torusSiteInFrame (stepBlockFrame L n) 0 stepBlockFrame_period_zero W' y i]
  apply h y i _ ht
  exact torusSiteInFrame_injective (stepBlockFrame L n) 1 stepBlockFrame_period_one
    ((enclosingCell_torusSiteInFrame y).symm.trans (hc.trans (enclosingCell_torusSiteInFrame x)))
omit [NeZero L] [NeZero n] in
theorem blockGauge_of_cellOffset_eq_zero (W : TorusField (n * L)) (x : TorusSite (n * L))
    (h : cellOffset (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 x) = 0) : blockGauge L W x = 1 := by
  unfold blockGauge axialGauge; rw [h, GaugeFixing.axisPath_zero]; rfl
theorem measurable_link {α : Type} (x : α) (i : Fin 4) : Measurable fun X : α → Fin 4 → UnitQuaternion => X x i :=
  (measurable_pi_apply i).comp (measurable_pi_apply x)
theorem measurable_pathHolonomy {F : BlockFrame} {j : ℕ} (l : List PathStep) :
    ∀ x : F.Site j, Measurable fun X : F.GaugeField j => pathHolonomy X x l := by
  have : ∀ i, Countable (ZMod (F.period j i)) := fun _ => ZMod.intCast_surjective.countable
  exact fun x => (MinimalChain.continuous_pathHolonomy (F := F) (j := j) l x).measurable
omit [NeZero L] [NeZero n] in
theorem measurable_blockGauge (x : TorusSite (n * L)) : Measurable fun W : TorusField (n * L) => blockGauge L W x := by
  unfold blockGauge axialGauge
  have h := measurable_pathHolonomy (F := stepBlockFrame L n) (j := 0)
    (axisPath (cellOffset (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 x)) 1)
    (cellCentre (stepBlockFrame L n).depth (enclosingCell (torusSiteInFrame (stepBlockFrame L n) 0 x)))
  exact h.comp (Measurable.of_eval fun z => Measurable.of_eval fun i => measurable_link _ _)
open Classical in
theorem chartCoord_eq (ℓ : StepParameters) (V : TorusField n) (W' : TorusField (n * ℓ.side)) (b : TorusBond (n * ℓ.side)) :
    chartCoord ℓ V W' b = minimalLog
      (if IsCrossingBond (F := stepBlockFrame ℓ.side n) (torusSiteInFrame (stepBlockFrame ℓ.side n) 0 b.1, b.2)
        then blockGauge ℓ.side W' b.1 * W' b.1 b.2 * (blockGauge ℓ.side W' (b.1 + TorusFields.unitStep (n * ℓ.side) b.2))⁻¹ * (V (parentBlock ℓ.side b.1) b.2)⁻¹
        else blockGauge ℓ.side W' b.1 * W' b.1 b.2 * (blockGauge ℓ.side W' (b.1 + TorusFields.unitStep (n * ℓ.side) b.2))⁻¹) := by
  have hg : gaugeTransform (axialGauge 1 (readAtLevel (stepBlockFrame ℓ.side n) 0 W')) (readAtLevel (stepBlockFrame ℓ.side n) 0 W')
      (torusSiteInFrame (stepBlockFrame ℓ.side n) 0 b.1) b.2 =
      blockGauge ℓ.side W' b.1 * W' b.1 b.2 * (blockGauge ℓ.side W' (b.1 + TorusFields.unitStep (n * ℓ.side) b.2))⁻¹ := by
    unfold BlockAverages.gaugeTransform blockGauge
    rw [readAtLevel_torusSiteInFrame (stepBlockFrame ℓ.side n) 0 stepBlockFrame_period_zero W' b.1 b.2,
      torusSiteInFrame_add, torusSiteInFrame_unitStep]; rfl
  unfold chartCoord bondCoordinate
  by_cases hc : IsCrossingBond (F := stepBlockFrame ℓ.side n) (torusSiteInFrame (stepBlockFrame ℓ.side n) 0 b.1, b.2)
  · rw [if_pos hc, if_pos hc]; simp only; erw [hg, readAtLevel_enclosingCell]
  · rw [if_neg hc, if_neg hc]; simp only; erw [hg]
theorem chartCoord_eq_minimalLog (ℓ : StepParameters) (V : TorusField n) (W' : TorusField (n * ℓ.side)) (b : TorusBond (n * ℓ.side)) (u : UnitQuaternion)
    (hW : open Classical in W' b.1 b.2 = (blockGauge ℓ.side W' b.1)⁻¹ *
      (if IsCrossingBond (F := stepBlockFrame ℓ.side n) (torusSiteInFrame (stepBlockFrame ℓ.side n) 0 b.1, b.2)
        then u * V (parentBlock ℓ.side b.1) b.2 else u) * blockGauge ℓ.side W' (b.1 + TorusFields.unitStep (n * ℓ.side) b.2)) :
    chartCoord ℓ V W' b = minimalLog u := by
  classical
  rw [chartCoord_eq, hW]; apply congrArg minimalLog
  split_ifs <;> group
theorem parentBlock_add_unitStep_of_not_crossing {x : TorusSite (n * L)} {i : Fin 4}
    (ht : ¬ IsCrossingBond (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 x, i)) :
    parentBlock L (x + TorusFields.unitStep (n * L) i) = parentBlock L x := by
  have h1 : enclosingCell (torusSiteInFrame (stepBlockFrame L n) 0 x + BlockAverages.unitStep
    (F := stepBlockFrame L n) 0 i) = enclosingCell (torusSiteInFrame (stepBlockFrame L n) 0 x) := not_not.mp ht
  rw [← torusSiteInFrame_unitStep, ← torusSiteInFrame_add] at h1
  exact torusSiteInFrame_injective (stepBlockFrame L n) 1 stepBlockFrame_period_one
    ((enclosingCell_torusSiteInFrame _).symm.trans (h1.trans (enclosingCell_torusSiteInFrame x)))
theorem blockGauge_eq_of_block_edges (hodd : Odd L) {W W' : TorusField (n * L)} (x : TorusSite (n * L))
    (hW : ∀ c : TorusBond (n * L), parentBlock L c.1 = parentBlock L x →
      parentBlock L (c.1 + TorusFields.unitStep (n * L) c.2) = parentBlock L x → W c.1 c.2 = W' c.1 c.2) :
    blockGauge L W x = blockGauge L W' x := by
  by_cases hn : 2 ≤ n
  · exact blockGauge_congr hodd hn W W' x fun z i hz ht =>
      hW (z, i) hz ((parentBlock_add_unitStep_of_not_crossing ht.1).trans hz)
  · have hnpos := NeZero.pos n; have hn1 : n = 1 := by omega
    subst n
    suffices hw : W = W' by rw [hw]
    funext z i; exact hW (z, i) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
theorem chartCoord_eq_of_bond_data (ℓ : StepParameters) (V : TorusField n) {W W' : TorusField (n * ℓ.side)}
    (b : TorusBond (n * ℓ.side)) (h₁ : blockGauge ℓ.side W b.1 = blockGauge ℓ.side W' b.1)
    (h₂ : blockGauge ℓ.side W (b.1 + TorusFields.unitStep _ b.2) = blockGauge ℓ.side W'
    (b.1 + TorusFields.unitStep _ b.2)) (hb : W b.1 b.2 = W' b.1 b.2) : chartCoord ℓ V W b = chartCoord ℓ V W' b := by
  rw [chartCoord_eq, chartCoord_eq, h₁, h₂, hb]
theorem chartCoord_eq_on_blocks (ℓ : StepParameters) (hodd : Odd ℓ.side) (P : TorusSite n → Prop)
    (V : TorusField n) {W W' : TorusField (n * ℓ.side)}
    (h : ∀ x i, P (parentBlock ℓ.side x) → P (parentBlock ℓ.side (x + TorusFields.unitStep _ i)) → W x i = W' x i)
    (b : TorusBond (n * ℓ.side)) (hl : P (parentBlock ℓ.side b.1))
    (hr : P (parentBlock ℓ.side (b.1 + TorusFields.unitStep _ b.2))) : chartCoord ℓ V W b = chartCoord ℓ V W' b := by
  have hg (x : TorusSite (n * ℓ.side)) (hx : P (parentBlock ℓ.side x)) :
      blockGauge ℓ.side W x = blockGauge ℓ.side W' x :=
    blockGauge_eq_of_block_edges hodd x fun c hs ht => h c.1 c.2 (hs.symm ▸ hx) (ht.symm ▸ hx)
  exact chartCoord_eq_of_bond_data ℓ V b (hg _ hl) (hg _ hr) (h _ _ hl hr)
end Transfer
end YangMills.Construction.BlockTrees
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames
namespace TopLevelSites
-- Exp
alias exp_imaginary := _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.exp_imaginary_eq
theorem norm_expUnit_sub_le (w w' : imaginaryQuaternions) :
    ‖((expUnit w : UnitQuaternion) : ℍ[ℝ]) - ((expUnit w' : UnitQuaternion) : ℍ[ℝ])‖ ≤
      ‖(w : ℍ[ℝ]) - (w' : ℍ[ℝ])‖ := QuaternionExp.expUnitLipschitzInjective_holds.1 w w'
theorem norm_mul_sub_mul_le (g g' h h' : UnitQuaternion) :
    ‖((g * h : UnitQuaternion) : ℍ[ℝ]) - ((g' * h' : UnitQuaternion) : ℍ[ℝ])‖ ≤
      ‖(g : ℍ[ℝ]) - g'‖ + ‖(h : ℍ[ℝ]) - h'‖ := by apply _root_.YangMills.Construction.BlockAverages.ChartOverTop.coe_mul_sub_mul_le
alias norm_inv_sub_inv := _root_.YangMills.Construction.LumpContours.BlockLevels.norm_sub_inv_inv
-- Tree
variable {F : BlockFrame} {j : ℕ}
theorem axialGauge_eq_chartedField (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (V : F.GaugeField F.top)
    (W : F.GaugeField F.depth) (x : F.Site F.depth) (i : Fin 4) :
    gaugeTransform (axialGauge 1 W) W x i = chartedField (fun x i => bondCoordinate 1 V W (x, i)) V x i := by
  unfold chartedField; split_ifs with h1 h2
  · simp only [bondCoordinate, if_pos h1, GaugeFixing.expUnit_minimalLog]; group
  · exact GaugeFixing.gaugeTransform_axialGauge_of_isAxialTreeBond hs hL W x i h2
  · simp only [bondCoordinate, if_neg h1, GaugeFixing.expUnit_minimalLog]
theorem minimizingCoordinates_unique {a ρ N0 s : ℝ} (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    (hπ : ρ < Real.pi) {S : Finset F.Cell} {V : F.GaugeField F.top} (hone : HasColdMinimizer a ρ N0 s S V) :
    IsMinimizingChart a S V ρ (minimizingCoordinates a S V ρ) ∧
      ∀ w, IsMinimizingChart a S V ρ w → w = minimizingCoordinates a S V ρ := by
  obtain ⟨hw, -, hu⟩ := minimizingCoordinates_cold hL hπ le_rfl hone
  exact ⟨⟨hw.1, fun b hb => (hw.2.1 b hb).trans (min_le_left _ _), hw.2.2⟩, hu⟩
end TopLevelSites
end YangMills.Construction
