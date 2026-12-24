import YangMills.Polymers.Defects.CurvatureBelowTheElementsAtItsCornersProof
import YangMills.Polymers.Contours.TreesOfABlock
import YangMills.Minimizers.Chains.ChordTransport
open scoped Quaternion
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.GaugeFixing
open BlockAverages LumpContours
open scoped Classical
theorem gaugeTransform_surjective {j : ℕ} (γ : F.Site j → UnitQuaternion) :
    Function.Surjective (gaugeTransform γ : F.GaugeField j → F.GaugeField j) :=
  fun X => ⟨gaugeTransform (fun x => (γ x)⁻¹) X,
    funext fun x => funext fun i => by simp [gaugeTransform, mul_assoc]⟩
theorem minimalAction_gaugeTransform (hG : gaugeCovarianceStatement) (hL : 0 < F.blockSide) (a : ℝ)
    (S : Finset F.Cell) (j : ℕ) (hj : j ≤ F.top) : ∀ (γ : F.Site j → UnitQuaternion) (W : F.GaugeField j),
      minimalAction a S j (gaugeTransform γ W) = minimalAction a S j W := by
  induction j with
  | zero => exact @fun γ W => GaugeMotions.wilsonAction_gaugeTransform γ W
  | succ j ih =>
    intro γ V; obtain ⟨hinj, -, -, hfit⟩ := hG F j (hj : j < F.top) hL
    let γ' : F.Site j → UnitQuaternion := Function.extend (refineSite (F := F) (j := j)) γ 1
    have hdown (y) : γ' (refineSite y) = γ y := hinj.extend_apply _ _ _
    show (⨅ W : F.GaugeField j, (minimalAction a S j W +
        a * ∑ c ∈ innerBonds S (j + 1), blockFit W (gaugeTransform γ V) c)) =
      ⨅ W : F.GaugeField j, (minimalAction a S j W + a * ∑ c ∈ innerBonds S (j + 1), blockFit W V c)
    rw [← (gaugeTransform_surjective γ').iInf_comp]; refine iInf_congr fun W => ?_
    rw [ih (Nat.le_of_succ_le hj) γ' W]; refine congrArg (fun t : ℝ => minimalAction a S j W + a * t) ?_
    exact Finset.sum_congr rfl fun c _ => hfit γ' γ W V c (hdown _) (hdown _)
theorem cellCentre_add_mem_sitesBelow (hL : Odd F.blockSide) (y : F.Cell) (o : Fin 4 → ℤ)
    (ho : o ∈ centredCube F.blockSide) : cellCentre F.depth y + siteOfCoords F.depth o ∈ sitesBelow F.depth y := by
  exact (sitesBelow_depth y).symm ▸ Finset.mem_image.2 ⟨o, ho, rfl⟩
theorem pathWithin_bondContour (hL : Odd F.blockSide) (y : F.Cell) (h : Fin 4 → ℤ)
    (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) (i : Fin 4) : PathWithin (sitesBelow F.depth y ∪
    sitesBelow F.depth (y + unitStep F.top i)) (cellCentre F.depth y) (bondContour F.blockSide h π i) := by
  rw [← refineSite_eq_cellCentre]
  exact BlockLevels.gaugePathWithin_bondContour F.depth (Nat.lt_succ_self _) hL (y, i) h
    (BlockLevels.withinBlock_of_mem_centredCube hh) π
theorem contourAverage_congr (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (S : Finset F.Cell)
    (W W' : F.GaugeField F.depth) (h : ∀ b ∈ innerBonds S F.depth, W b.1 b.2 = W' b.1 b.2) (c : F.Cell × Fin 4)
    (hc : c ∈ innerBonds S F.top) : contourAverage W c = contourAverage W' c := by
  exact ChartCoordinates.contourAverage_congr (X := W) (X' := W') hL le_rfl
    (fun x i hx hy => h (x, i) (ChartCoordinates.mem_innerBonds hx hy)) hc
theorem blockEnergy_congr (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (a : ℝ) (S : Finset F.Cell)
    (W W' : F.GaugeField F.depth) (V : F.GaugeField F.top) (h : ∀ b ∈ innerBonds S F.depth, W b.1 b.2 = W' b.1 b.2) :
    blockEnergy a S F.depth W V = blockEnergy a S F.depth W' V := by
  unfold blockEnergy; rw [ChartOverTop.minimalAction_congr a S F.depth W W' h]
  refine congrArg (fun t : ℝ => minimalAction a S F.depth W' + a * t) ?_
  refine Finset.sum_congr rfl fun c hc => ?_; simp only [blockFit, contourAverage_congr hs hL S W W' h c hc]
theorem blockEnergy_gaugeTransform (hG : gaugeCovarianceStatement) (hL : 0 < F.blockSide) (a : ℝ) (S : Finset F.Cell)
    (γ : F.Site F.depth → UnitQuaternion) (hγ : ∀ z, γ (cellCentre F.depth z) = 1) (W : F.GaugeField F.depth)
    (V : F.GaugeField F.top) : blockEnergy a S F.depth (gaugeTransform γ W) V = blockEnergy a S F.depth W V := by
  unfold blockEnergy; rw [minimalAction_gaugeTransform hG hL a S F.depth (Nat.le_succ _) γ W]
  refine congrArg (fun t : ℝ => minimalAction a S F.depth W + a * t) ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨-, -, -, hfit⟩ := hG F F.depth (Nat.lt_succ_self _) hL
  have h1 := hfit γ (fun _ => 1) W V c (by rw [refineSite_eq_cellCentre, hγ]) (by rw [refineSite_eq_cellCentre, hγ])
  rwa [GaugedCriticality.gaugeTransform_one] at h1
def lexicographicChart (S : Finset F.Cell) (V : F.GaugeField F.top) (W : F.GaugeField F.depth) :
    F.Site F.depth → Fin 4 → imaginaryQuaternions :=
  fun x i => if (x, i) ∈ chordBonds S then bondCoordinate 1 V W (x, i) else 0
theorem chartedField_lexicographicChart_eq (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (S : Finset F.Cell)
    (V : F.GaugeField F.top) (W : F.GaugeField F.depth) (b : F.Site F.depth × Fin 4) (hb : b ∈ innerBonds S F.depth) :
    chartedField (lexicographicChart S V W) V b.1 b.2 = gaugeTransform (axialGauge 1 W) W b.1 b.2 := by
  obtain ⟨x, i⟩ := b; rw [TopLevelSites.axialGauge_eq_chartedField hL hs V W]
  by_cases ht : IsAxialTreeBond (x, i)
  · simp [chartedField, ht, ht.1]
  · have hc : (x, i) ∈ chordBonds S := Finset.mem_filter.mpr ⟨hb, ht⟩
    simp [chartedField, lexicographicChart, hc]
theorem bondCoordinate_of_agreeOnBonds (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (S : Finset F.Cell)
    (V : F.GaugeField F.top) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (γ : F.Site F.depth → UnitQuaternion) (Wl : F.GaugeField F.depth) (hγ : ∀ z, γ (cellCentre F.depth z) = 1)
    (hsame : AgreeOnBonds S F.depth Wl (gaugeTransform γ (chartedField w V))) (b : F.Site F.depth × Fin 4)
    (hb : b ∈ chordBonds S) (hw : ‖(w b.1 b.2 : ℍ[ℝ])‖ < Real.pi) : bondCoordinate 1 V Wl b = w b.1 b.2 := by
  let A := axialGauge 1 Wl
  let u := fun x i => bondCoordinate 1 V Wl (x, i)
  have ha (z) : A (cellCentre F.depth z) * γ (cellCentre F.depth z) = 1 := by
    have hs' : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
    simpa only [hγ, mul_one] using axialGauge_cellCentre hs' hL 1 Wl z
  have he : AgreeOnBonds S F.depth (chartedField u V)
      (gaugeTransform (fun x => A x * γ x) (chartedField w V)) := by
    intro c hc
    rw [show chartedField u V c.1 c.2 = gaugeTransform A Wl c.1 c.2 from
      (TopLevelSites.axialGauge_eq_chartedField hL hs V Wl c.1 c.2).symm]
    unfold gaugeTransform; rw [hsame c hc]; simp only [gaugeTransform, mul_inv_rev, mul_assoc]
  rw [← minimalLog_expUnit _ hw, ← (TopLevelSites.expUnit_eq_of_gauge hL (fun x => A x * γ x) ha he b hb)]
  change bondCoordinate 1 V Wl b = minimalLog (expUnit (bondCoordinate 1 V Wl b)); unfold bondCoordinate
  split <;> rw [expUnit_minimalLog]
theorem isCrossingBond_add_unitStep (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (x : F.Site F.depth)
    (μ ν : Fin 4) (hne : μ ≠ ν) : IsCrossingBond (x + unitStep F.depth ν, μ) ↔ IsCrossingBond (x, μ) := by
  rw [isCrossingBond_iff hs hL, isCrossingBond_iff hs hL]
  simp only [cellOffset, Pi.sub_apply, cellCentre, siteOfCoords, siteCoords, enclosingCell,
    Pi.add_apply, unitStep_apply_atLevel, if_neg hne, add_zero]
theorem chartedField_zero_apply (V : F.GaugeField F.top) (x : F.Site F.depth) (i : Fin 4) :
    chartedField (fun _ _ => 0) V x i = if IsCrossingBond (x, i) then V (enclosingCell x) i else 1 := by
  simp only [chartedField, expUnit_at_zero, one_mul, ite_self]
theorem plaquetteDefect_chartedField_zero_le (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (S : Finset F.Cell)
    (V : F.GaugeField F.top) (r : ℝ) (hr : 0 ≤ r) (hV : IsCold S F.top r V) (p : F.Site F.depth × Fin 4 × Fin 4)
    (hp : p ∈ innerPlaquettes S F.depth) : plaquetteDefect (chartedField (fun _ _ => 0) V) p ≤ r := by
  have hs' : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  obtain ⟨x, μ, ν⟩ := p
  have hne : μ ≠ ν := (show μ < ν from (Finset.mem_filter.mp hp).2.1).ne
  have hP := isCrossingBond_add_unitStep hs hL x μ ν hne
  have hQ := isCrossingBond_add_unitStep hs hL x ν μ hne.symm
  simp only [plaquetteDefect, plaquetteHolonomy_eq_four_edges, chartedField_zero_apply, hP, hQ]
  by_cases h1 : IsCrossingBond (x, μ)
  swap
  · simp [h1, show enclosingCell (x + unitStep F.depth μ) = enclosingCell x from not_ne_iff.mp h1, hr]
  by_cases h2 : IsCrossingBond (x, ν)
  swap
  · simp [h2, show enclosingCell (x + unitStep F.depth ν) = enclosingCell x from not_ne_iff.mp h2, hr]
  have e1 := TopLevelSites.enclosingCell_add_unitStep hL hs x μ h1
  have e2 := TopLevelSites.enclosingCell_add_unitStep hL hs x ν h2
  have e3 := TopLevelSites.enclosingCell_add_unitStep hL hs (x + unitStep F.depth μ) ν (hQ.2 h2)
  have hmem : (enclosingCell x, μ, ν) ∈ innerPlaquettes S F.top := by
    simpa only [innerPlaquettes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      plaquetteCorners, Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_sitesOfCells_top,
      mem_sitesOfCells_depth hs' hL, e1, e2, e3] using hp
  simpa only [plaquetteDefect, plaquetteHolonomy_eq_four_edges, if_pos h1, if_pos h2, e1, e2] using (hV _ hmem).le
theorem plaquetteDefect_chartedField_le (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (S : Finset F.Cell)
    (V : F.GaugeField F.top) (r e : ℝ) (hr : 0 ≤ r) (hV : IsCold S F.top r V)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (he : 0 ≤ e)
    (hw : ∀ b : F.Site F.depth × Fin 4, ¬ IsAxialTreeBond b → ‖w b.1 b.2‖ ≤ e) (p : F.Site F.depth × Fin 4 × Fin 4)
    (hp : p ∈ innerPlaquettes S F.depth) : plaquetteDefect (chartedField w V) p ≤ r + 4 * e := by
  have h := ChartOverTop.chartedField_dist_le_of_not_tree w (fun _ _ => 0) V e
    (fun x i ht => by simpa only [sub_zero] using hw (x, i) ht) he
  exact (ChartOverTop.plaquetteDefect_le_add h he p).trans
    (add_le_add (plaquetteDefect_chartedField_zero_le hs hL S V r hr hV p hp) le_rfl)
end YangMills.Construction.GaugeFixing

namespace YangMills.Construction.NearTopCoordinates
open BlockAverages GaugeFixing LumpContours SquareDescent GroupMeans BondContours HoleBounds
theorem tree_axial (W : F.GaugeField F.depth) :
    ChartOverTop.treeGauge (fun _ => 1) W = axialGauge 1 W := funext fun x => by
  simp [ChartOverTop.treeGauge, axialGauge]
theorem card_centredCube (hL : Odd F.blockSide) : (centredCube F.blockSide).card = F.blockSide ^ 4 :=
  _root_.YangMills.Construction.BlockAverages.centredCube_card_of_odd hL
def factor (L : ℕ) : ℝ := 28 * (L : ℝ) ^ 2 + 4
theorem coord_aux (hc : IsAdmissibleAmbient F) (hL : Odd F.blockSide) (V : F.GaugeField F.top)
    (W : F.GaugeField F.depth) (S : Finset F.Cell) (r : ℝ) (hr : 0 ≤ r) (hnear : LiesNearTop r S V W) :
    ∃ w : F.Site F.depth → Fin 4 → imaginaryQuaternions, SupportedOnChords S w ∧ (∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤
    factor F.blockSide * r) ∧ AgreeOnBonds S F.depth (chartedField w V) (gaugeTransform (axialGauge 1 W) W) := by
  set Nx := (12 * (F.blockSide : ℝ) ^ 2 + 2) * r with hx
  set Nc := 2 * (F.blockSide : ℝ) * r with hc'
  rw [← tree_axial, show factor F.blockSide * r = 2 * (Nx + F.blockSide * Nc) by unfold factor; rw [hx, hc']; ring]
  refine ChartOverTop.exists_chart hc hL (k := fun _ => 1) (by unfold Nc; positivity) (by unfold Nx; positivity) ?_ ?_
  · intro y hy h i hh hh'
    refine ChartFloor.norm_le_of_tree_steps (gaugeTransform (ChartOverTop.treeGauge (fun _ => 1) W) W)
      (fun g => (g : ℍ[ℝ])) 1 hr hL hy (ChartOverTop.treeGauge_zero hL _ W y) ?_ h i hh hh'
    intro x j l hp _ e₁ e₂
    have hcurv := hnear.1 (x, j, l) (by rw [BlockLevels.cutBelow_eq_sitesOfCells]; exact hp)
    rw [← plaquetteDefect_gaugeTransform (ChartOverTop.treeGauge (fun _ => 1) W) W, plaquetteDefect,
      plaquetteHolonomy_eq_four_edges, e₁, e₂, inv_one, mul_one, mul_one, GaugeFixing.norm_mul_inv_sub_one] at hcurv
    exact hcurv
  intro y h1 h i hh hy'S; let c := (y, i)
  set I := allContours F with hI; set f := contourHolonomy W c with hf
  have hcS : c ∈ cutBonds S := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, Finset.mem_univ _⟩, hy'S⟩
  have hne : I.Nonempty := allContours_nonempty hL
  have hmem : (h, (1 : Equiv.Perm (Fin 4))) ∈ I := Finset.mem_product.2 ⟨hh, Finset.mem_univ _⟩
  -- Each contour stays within 4 L² r of the straight line. Averaging
  -- preserves this bound, and the fit measures the remaining angular error.
  let G := pathHolonomy W (refineSite y) (List.replicate F.blockSide (i, true))
  let M := contourAverage W c; let d := (F.blockSide : ℝ) ^ 2 * r
  have hd : 0 ≤ d := by unfold d; positivity
  have sub : blockPairPlaquettes c ⊆ cutPlaquettes (cutBelow F.depth S) := by
    apply BlockLevels.cutPlaquettes_mono; intro x hx; simp only [cutBelow, Finset.mem_biUnion]
    exact (Finset.mem_union.1 hx).elim (fun q => ⟨_, h1, q⟩) (fun q => ⟨_, hy'S, q⟩)
  have bound (e) (he : e ∈ I) : ‖(f e : ℍ[ℝ]) - G‖ ≤ 4 * d := by
    refine contourHolonomy_deviation_le_of_strips F.depth (Nat.lt_succ_self _) hL W c e he ?_
    refine @fun T hT hcard => (Finset.sum_le_card_nsmul T _ r fun p hp => hnear.1 p (sub (hT hp))).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hr
  have hM : ‖M - G‖ ≤ 4 * d := by
    rw [show M = quatAverage I (fun e => (f e : ℍ[ℝ])) from (BondMeans.quatAverage_allContours W c hL).symm,
      ← quatAverage_sub_const I hne]
    refine (norm_quatAverage_le I hne _).trans (le_trans ?_ (average_const I hne _).le)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum bound) (by positivity)
  have fit : ‖M - (V y i : ℍ[ℝ])‖ ≤ 4 * d + 2 * r := by
    have hrM := (abs_norm_sub_norm_le M (G : ℍ[ℝ])).trans hM; rw [BlockAverages.norm_coe_unitQuaternion] at hrM
    have hf : ‖M‖ - (M * (((V y i)⁻¹ : UnitQuaternion) : ℍ[ℝ])).re ≤ r ^ 2 := hnear.2 c hcS
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sub_sq_real, Quaternion.inner_def, BlockAverages.norm_coe_unitQuaternion]
    change ‖M‖ ^ 2 - 2 * (M * (((V y i)⁻¹ : UnitQuaternion) : ℍ[ℝ])).re + 1 ^ 2 ≤ _
    nlinarith only [hf, sq_le_sq.mpr (hrM.trans (le_abs_self _)), mul_nonneg hd hr, sq_nonneg r]
  simp only [one_mul, inv_one, mul_one, GaugeFixing.norm_mul_inv_sub_one]
  rw [← GaugeFixing.refineSite_eq_cellCentre]; refine (norm_sub_le_norm_sub_add_norm_sub _ (G : ℍ[ℝ]) _).trans ?_
  refine (add_le_add (bound _ hmem) ((norm_sub_le_norm_sub_add_norm_sub _ M _).trans
    (add_le_add ((norm_sub_rev _ _).trans_le hM) fit))).trans_eq ?_
  unfold Nx d; ring

theorem coordinates (hc : IsAdmissibleAmbient F) (hL : Odd F.blockSide) (V : F.GaugeField F.top)
    (S : Finset F.Cell) (t r ρ : ℝ) (hr : 0 ≤ r) (htr : t ≤ r)
    (hρ : factor F.blockSide * r ≤ ρ) : ColdInduction.Coordinates t r ρ S V := by
  intro W hW hfit
  have hnear : LiesNearTop r S V W := by
    rw [LiesNearTop, LumpContours.BlockLevels.cutBelow_eq_sitesOfCells]
    refine ⟨fun p hp => (hW p hp).le.trans htr, fun b hb => (hfit b ?_).le⟩
    unfold innerBonds; simpa only [BlockAverages.sitesOfCells_at_top] using! hb
  obtain ⟨w, hw, hb, he⟩ := coord_aux hc hL V W S r hr hnear
  refine ⟨w, axialGauge 1 W, hw, fun b h => (hb b h).trans hρ, fun z _ => ?_, he⟩
  rw [← tree_axial, ChartOverTop.treeGauge_cellCentre hL]
end YangMills.Construction.NearTopCoordinates

namespace YangMills.Construction.BlockAverages.ChartOverTop
open GaugeMap LumpContours NearTopCoordinates
open scoped Classical

/-- Fixing an already straightened tree makes no further change. -/
private theorem axial_fixed (ho : Odd F.blockSide) (X : F.GaugeField F.depth)
    (k : F.Cell → UnitQuaternion) {S : Finset F.Cell} {x : F.Site F.depth} (hx : x ∈ sitesOfCells S F.depth) :
    axialGauge 1 (gaugeTransform (treeGauge k X) X) x = 1 := by
  obtain ⟨y, -, h, hh, rfl⟩ := exists_blockPoint hx
  rw [axialGauge, enclosingCell_blockPoint ho y hh, cellOffset_blockPoint ho y hh,
    GaugeFixing.pathHolonomy_gaugeTransform, treeGauge_cellCentre ho, GaugeFixing.pathDisplacement_axisPath,
    ← blockPoint, treeGauge_blockPoint ho k X y hh, mul_inv_cancel]

/-- Curvature and misfit suffice for a chart, independently of the reference chain. -/
theorem chartOfTopBounds (hamb : IsAdmissibleAmbient F) (ho : Odd F.blockSide) {S : Finset F.Cell} {r : ℝ} (hr : 0 ≤ r)
    (V' : F.GaugeField F.top) (X : F.GaugeField F.depth) (k : F.Cell → UnitQuaternion)
    (hcurv : ∀ p ∈ innerPlaquettes S F.depth, plaquetteDefect X p ≤ r)
    (hMis : ∀ b ∈ innerBonds S F.top, normSubOne (V' b.1 b.2 * (polarUnit (gaugedContourAverage X k b))⁻¹) ≤ r) :
    ∃ w, SupportedOnChords S w ∧ (∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ factor F.blockSide * r) ∧
      AgreeOnBonds S F.depth (chartedField w V') (gaugeTransform (treeGauge k X) X) := by
  let W := gaugeTransform (treeGauge k X) X
  have hn : LiesNearTop r S V' W := by
    rw [LiesNearTop, BlockLevels.cutBelow_eq_sitesOfCells]; refine ⟨@fun p hp => ?_, @fun b hb => ?_⟩
    · unfold W; rw [GaugeFixing.plaquetteDefect_gaugeTransform]; exact hcurv p hp
    · have hb' : b ∈ innerBonds S F.top := by simpa only [innerBonds, sitesOfCells_at_top] using! hb
      have hav : contourAverage W b = gaugedContourAverage X k b := by
        unfold W; rw [GaugeCovariance.contourAverage_gaugeTransform _ (Nat.lt_succ_self F.depth)]
        simp only [GaugeFixing.refineSite_eq_cellCentre, treeGauge_cellCentre ho, gaugedContourAverage]
      rw [blockFit, hav]
      refine (CriticalShare.norm_sub_re_mul_inv_le _ (CriticalShare.norm_gaugedContourAverage_le ho X k b)
        (V' b.1 b.2)).trans ?_
      exact (half_le_self (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) (hMis b hb') 2)
  obtain ⟨w, hsup, hb, hag⟩ := coord_aux hamb ho V' W S r hr hn; refine ⟨w, hsup, hb, fun b h => ?_⟩
  obtain ⟨hx,hx'⟩ := mem_innerBonds.1 h
  exact (hag b h).trans (by rw [gaugeTransform, axial_fixed ho X k hx, axial_fixed ho X k hx',
    one_mul, inv_one, mul_one])
end YangMills.Construction.BlockAverages.ChartOverTop

namespace YangMills.Construction.BlockAverages.ReferenceChart
theorem referenceChordNearOne (hB : referenceBoundsStatement) : referenceChordNearOneStatement := by
  obtain ⟨C, c, L₀, hC, hc, hbd⟩ := hB; refine ⟨L₀, fun L hL hge => ?_⟩
  have hfac : 0 < NearTopCoordinates.factor L := by unfold NearTopCoordinates.factor; positivity
  refine ⟨c, NearTopCoordinates.factor L * C, hc, by positivity,
    fun F m S hFL hamb hm hreg s V hs hs' hcold b hb => ?_⟩
  have ho : Odd F.blockSide := hFL ▸ hL
  obtain ⟨-, hcurv, -, hdef, -, -⟩ := hbd F m S ho (hFL ▸ hge) hamb hm hreg s V hs hs' hcold
  let R := referenceFieldChain S V; have htop : R (F.depth + 1) = V := Function.update_self _ _ _
  obtain ⟨w, _, hwb, hsame⟩ := ChartOverTop.chartOfTopBounds (r := C * s) (S := S)
    hamb ho (by positivity) V (R F.depth) (fun _ => 1) (by
      exact @fun p hp => (hcurv F.depth (Nat.lt_succ_self _) p hp).trans
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀
          (ReferenceBounds.zero_le_levelScale (F := F) F.depth)
          (ReferenceBounds.levelScale_le_one ho F.depth)))) (by
      intro e he; have hd : unitDeviation (referenceDefect R F.depth e) ≤ C * s := hdef e he
      rw [referenceDefect, htop] at hd
      simpa [normSubOne, unitDeviation, gaugedContourAverage] using hd)
  rw [← ChartOverTop.expUnit_eq_gaugedBondElement hsame hb, mul_assoc, ← hFL]
  exact (norm_exp_sub_one_le (w b.1 b.2).2).trans (hwb b hb)
end YangMills.Construction.BlockAverages.ReferenceChart

end
