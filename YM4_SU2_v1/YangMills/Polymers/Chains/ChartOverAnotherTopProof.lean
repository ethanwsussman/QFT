import YangMills.Minimizers.Chains.FactsOfTheLogarithm
import YangMills.Polymers.Defects.BlocksOfTheLevels
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.SquareDescent
open GaugeFixing (pathDisplacement pathDisplacement_append pathDisplacement_replicate
  pathDisplacement_axisPath pathHolonomy_append pathHolonomy_reversePath)
open YangMills.Construction.BlockAverages YangMills.Construction.GroupMeans YangMills.Construction.LumpContours
namespace OneLevel
variable {F : BlockFrame}
def legHolonomy {j : ℕ} (W : F.GaugeField j) (y : F.Site (j + 1))
    (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : UnitQuaternion := pathHolonomy W (refineSite y) (axisPath e.1 e.2)
theorem contourHolonomy_eq (j : ℕ) (hj : j < F.top) (W : F.GaugeField j) (y : F.Site (j + 1))
    (i : Fin 4) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : contourHolonomy W (y, i) e = legHolonomy W y e *
      pathHolonomy W (refineSite y + siteOfCoords j e.1) (List.replicate F.blockSide (i, true)) *
      (legHolonomy W (y + unitStep (j + 1) i) e)⁻¹ := by
  unfold contourHolonomy bondContour legHolonomy
  rw [pathHolonomy_append, pathHolonomy_append, pathDisplacement_append, pathDisplacement_axisPath,
    pathDisplacement_replicate]
  suffices e1 : refineSite y + (siteOfCoords j e.1 + F.blockSide • stepDisplacement j (i, true)) =
      refineSite (y + unitStep (j + 1) i) + pathDisplacement j (axisPath e.1 e.2) by rw [e1, pathHolonomy_reversePath]
  · have := LumpContours.BlockLevels.refineSite_add_step j hj y (i, true)
    simp only [stepDisplacement, if_true] at this ⊢
    rw [this, pathDisplacement_axisPath]; abel
end OneLevel
end YangMills.Construction.SquareDescent

namespace YangMills.Construction
open GaugeFixing (pathDisplacement pathHolonomy_gaugeTransform)
namespace BlockAverages.ChartOverTop
open LatticePaths LatticeFractionalIntegration GaugeMap
variable {F : BlockFrame}
-- Log
theorem exists_expUnit_eq (g : UnitQuaternion) :
    ∃ w : imaginaryQuaternions, expUnit w = g ∧ ‖(w : ℍ[ℝ])‖ ≤ 2 * ‖(g : ℍ[ℝ]) - 1‖ := by
  exact ⟨LumpContours.minimalLog g, GaugeFixing.expUnit_minimalLog g, GaugeFixing.norm_minimalLog_le g⟩
-- Paths
theorem pathDisplacement_cons (j : ℕ) (st : PathStep) (l : List PathStep) :
    pathDisplacement (F := F) j (st :: l) = stepDisplacement j st + pathDisplacement j l := by
  simp [pathDisplacement]
alias siteOfCoords_endpoint := _root_.YangMills.Construction.GaugeFixing.siteOfCoords_endpoint
theorem pathHolonomy_close_of_bonds {j : ℕ} {P : F.Site j → Prop} {X Y : F.GaugeField j} {ε : ℝ}
    (h : ∀ x i, P x → P (x + unitStep j i) → ‖(X x i : ℍ[ℝ]) - (Y x i : ℍ[ℝ])‖ ≤ ε) (x : F.Site j)
    (l : List PathStep) (u : Lattice4) (hp : AllAlong (fun v => P (x + siteOfCoords j v)) u l) : ‖(pathHolonomy X
    (x + siteOfCoords j u) l : ℍ[ℝ]) - (pathHolonomy Y (x + siteOfCoords j u) l : ℍ[ℝ])‖ ≤ l.length * ε := by
  refine ChartCoordinates.pathHolonomy_comparison_of_offset_edges X Y x x (@fun a i ha hb => ?_) l u hp
  apply h _ i ha; simpa only [siteOfCoords_add, ← add_assoc, unitStep_eq] using hb
theorem norm_sub_pathHolonomy_le {j : ℕ} {W W' : F.GaugeField j} {ε : ℝ}
    (h : ∀ y i, ‖((W y i : UnitQuaternion) : ℍ[ℝ]) - ((W' y i : UnitQuaternion) : ℍ[ℝ])‖ ≤ ε) (l : List PathStep) :
    ∀ x : F.Site j, ‖((pathHolonomy W x l : UnitQuaternion) : ℍ[ℝ]) -
      ((pathHolonomy W' x l : UnitQuaternion) : ℍ[ℝ])‖ ≤ l.length * ε := by
  have hall : ∀ u, AllAlong (fun _ => True) u l := by
    induction l with
    | nil => exact fun _ => trivial
    | cons st r ih => exact fun x => ⟨trivial, ih _⟩
  intro x
  simpa only [ChartCoordinates.add_siteOfCoords_zero] using
    pathHolonomy_close_of_bonds (X := W) (Y := W') (P := fun _ => True) (fun y i _ _ => h y i) x l 0 (hall 0)
theorem plaquetteDefect_le_add {j : ℕ} {W W' : F.GaugeField j} {ε : ℝ}
    (h : ∀ y i, ‖((W y i : UnitQuaternion) : ℍ[ℝ]) - ((W' y i : UnitQuaternion) : ℍ[ℝ])‖ ≤ ε) (h0 : 0 ≤ ε)
    (p : F.Site j × Fin 4 × Fin 4) : plaquetteDefect W p ≤ plaquetteDefect W' p + 4 * ε := by
  have h1 : ‖(plaquetteHolonomy W p : ℍ[ℝ]) - (plaquetteHolonomy W' p : ℍ[ℝ])‖ ≤ 4 * ε := by
    unfold plaquetteHolonomy
    have hp := norm_sub_pathHolonomy_le h [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] p.1
    norm_num at hp; exact hp
  unfold plaquetteDefect
  rw [add_comm]; exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 le_rfl)
theorem chartedField_dist_le_of_not_tree {F : BlockFrame} (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (ε : ℝ)
    (h : ∀ z i, ¬ IsAxialTreeBond (z, i) → ‖w z i - w' z i‖ ≤ ε) (h0 : 0 ≤ ε) (x : F.Site F.depth) (i : Fin 4) :
    ‖((chartedField w V x i : UnitQuaternion) : ℍ[ℝ]) - ((chartedField w' V x i : UnitQuaternion) : ℍ[ℝ])‖ ≤ ε := by
  unfold chartedField; by_cases hc : IsCrossingBond (x, i)
  · simp only [hc, if_true]; refine (coe_mul_sub_mul_le _ _ _ _).trans ?_
    simpa using (QuaternionExp.expUnitLipschitzInjective_holds.1 _ _).trans (h x i fun ht => ht.1 hc)
  · by_cases htree : IsAxialTreeBond (x, i)
    · simpa [hc, htree, if_true, if_false] using h0
    · simp only [hc, htree, if_false]
      exact (QuaternionExp.expUnitLipschitzInjective_holds.1 _ _).trans (h x i htree)
theorem chartedField_dist_le {F : BlockFrame} (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (ε : ℝ) (h : ∀ z i, ‖w z i - w' z i‖ ≤ ε) (h0 : 0 ≤ ε) (x : F.Site F.depth) (i : Fin 4) :
    ‖((chartedField w V x i : UnitQuaternion) : ℍ[ℝ]) - ((chartedField w' V x i : UnitQuaternion) : ℍ[ℝ])‖ ≤ ε :=
  chartedField_dist_le_of_not_tree w w' V ε (fun z i _ => h z i) h0 x i
-- Blocks
def blockPoint (y : F.Cell) (h : Lattice4) : F.Site F.depth := cellCentre F.depth y + siteOfCoords F.depth h
theorem top_sub_depth : F.top - F.depth = 1 := by simp [BlockFrame.top]
theorem mem_centredCube_top_iff (h : Lattice4) :
    h ∈ centredCube (F.blockSide ^ (F.top - F.depth)) ↔ h ∈ centredCube F.blockSide := by
  rw [top_sub_depth, pow_one]
alias enclosingCell_cellCentre_add := _root_.YangMills.Construction.BlockLines.enclosingCell_cellCentre_add
theorem enclosingCell_blockPoint (hL : Odd F.blockSide) (y : F.Cell) {h : Lattice4}
    (hh : h ∈ centredCube F.blockSide) : enclosingCell (blockPoint y h) = y :=
  enclosingCell_cellCentre_add hL y h ((mem_centredCube_top_iff h).2 hh)
theorem cellOffset_blockPoint (hodd : Odd F.blockSide) (y : F.Cell)
    {h : Lattice4} (hh : h ∈ centredCube F.blockSide) : cellOffset (blockPoint y h) = h := by
  apply cellOffset_of_centered_decomposition hh
  rw [enclosingCell_blockPoint hodd y hh] <;> rfl
theorem blockPoint_add_unitStep (y : F.Cell) (h : Lattice4) (i : Fin 4) :
    blockPoint y h + unitStep F.depth i = blockPoint y (h + basisVector i) := by apply _root_.YangMills.Construction.GaugeFixing.cellCentre_add_siteOfCoords_add_unitStep
theorem blockPoint_neighbour (y : F.Cell) (h : Lattice4) (i : Fin 4) :
    blockPoint (y + siteOfCoords F.top (basisVector i)) h = blockPoint y (h + (F.blockSide : ℤ) • basisVector i) := by
  have e := cellCentre_add F.depth (by simp [BlockFrame.top]) y (basisVector i)
  have e2 : (fun l => (F.blockSide : ℤ) ^ (F.top - F.depth) * basisVector i l) =
      (F.blockSide : ℤ) • basisVector i := funext fun l => by
    simp [top_sub_depth]
  rw [e2] at e; simp only [blockPoint]
  rw [e, siteOfCoords_add]; abel
theorem blockPoint_mem {S : Finset F.Cell} {y : F.Cell} (hy : y ∈ S) {h : Lattice4}
    (hh : h ∈ centredCube F.blockSide) : blockPoint y h ∈ sitesOfCells S F.depth :=
  mem_sitesOfCells.2 ⟨y, hy, h, (mem_centredCube_top_iff h).2 hh, rfl⟩
theorem exists_blockPoint {S : Finset F.Cell} {x : F.Site F.depth} (hx : x ∈ sitesOfCells S F.depth) :
    ∃ y ∈ S, ∃ h ∈ centredCube F.blockSide, x = blockPoint y h := by
  obtain ⟨y, hy, h, hh, e⟩ := mem_sitesOfCells.1 hx; exact ⟨y, hy, h, (mem_centredCube_top_iff h).1 hh, e⟩
theorem mem_innerBonds {S : Finset F.Cell} {j : ℕ} {b : F.Site j × Fin 4} :
    b ∈ innerBonds S j ↔ b.1 ∈ sitesOfCells S j ∧ b.1 + unitStep j b.2 ∈ sitesOfCells S j := by simp [innerBonds]
theorem cellCentre_add_mem_innerBonds {D : Finset F.Cell} {y : F.Cell} (hy : y ∈ D) {v : Lattice4} {k : Fin 4}
    (hv : v ∈ centredCube F.blockSide) (hk : v + Pi.single k 1 ∈ centredCube F.blockSide) :
    ((cellCentre F.depth y + siteOfCoords F.depth v, k) : F.Site F.depth × Fin 4) ∈ innerBonds D F.depth := by
  refine mem_innerBonds.2 ⟨blockPoint_mem hy hv, ?_⟩
  show blockPoint y v + unitStep F.depth k ∈ sitesOfCells D F.depth
  exact (blockPoint_add_unitStep y v k).symm ▸ blockPoint_mem hy hk
def treeGauge (k : F.Cell → UnitQuaternion) (X : F.GaugeField F.depth) (x : F.Site F.depth) : UnitQuaternion :=
  k (enclosingCell x) * pathHolonomy X (cellCentre F.depth (enclosingCell x)) (axisPath (cellOffset x) 1)
theorem treeGauge_blockPoint (hodd : Odd F.blockSide) (k : F.Cell → UnitQuaternion)
    (X : F.GaugeField F.depth) (y : F.Cell) {h : Lattice4} (hh : h ∈ centredCube F.blockSide) :
    treeGauge k X (blockPoint y h) = k y * pathHolonomy X (cellCentre F.depth y) (axisPath h 1) := by
  rw [treeGauge, enclosingCell_blockPoint hodd y hh, cellOffset_blockPoint hodd y hh]
theorem treeGauge_cellCentre (hodd : Odd F.blockSide) (k : F.Cell → UnitQuaternion)
    (X : F.GaugeField F.depth) (y : F.Cell) : treeGauge k X (cellCentre F.depth y) = k y := by
  have e : cellCentre F.depth y = blockPoint y 0 := by simp [blockPoint, siteOfCoords_zero]
  rw [e, treeGauge_blockPoint hodd k X y (centredCube_origin hodd.pos), GaugeFixing.axisPath_zero]
  simp [pathHolonomy]
/-- The ordered tree path to the head is the path to the tail extended by this edge. -/
theorem treeGauge_zero (hodd : Odd F.blockSide) (k : F.Cell → UnitQuaternion) (X : F.GaugeField F.depth) (y : F.Cell)
    {h : Lattice4} {i : Fin 4} (hh : h ∈ centredCube F.blockSide) (hh' : h + basisVector i ∈ centredCube F.blockSide)
    (hl : ∀ l, i < l → h l = 0) : gaugeTransform (treeGauge k X) X (blockPoint y h) i = 1 := by
  have step := GaugeFixing.pathHolonomy_last X (cellCentre F.depth y) h i hl
  change pathHolonomy X _ (axisPath (h + basisVector i) 1) =
    pathHolonomy X _ (axisPath h 1) * X (blockPoint y h) i at step
  rw [gaugeTransform, blockPoint_add_unitStep, treeGauge_blockPoint hodd k X y hh,
    treeGauge_blockPoint hodd k X y hh', step, ← mul_assoc (k y), mul_inv_cancel]
-- Crossing
theorem bondContour_dist_le {S : Finset F.Cell} {j : ℕ} {X R : F.GaugeField j} {ε : ℝ}
    (hε : 0 ≤ ε) (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top)
    (hXR : ∀ b ∈ innerBonds S j, ‖(X b.1 b.2 : ℍ[ℝ]) - (R b.1 b.2 : ℍ[ℝ])‖ ≤ ε)
    {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds S (j + 1))
    {u : Lattice4} (hu : u ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    ‖(pathHolonomy X (refineSite c.1) (bondContour F.blockSide u π c.2) : ℍ[ℝ]) -
      (pathHolonomy R (refineSite c.1) (bondContour F.blockSide u π c.2) : ℍ[ℝ])‖ ≤ 5 * F.blockSide * ε := by
  have hs := pathHolonomy_close_of_bonds (P := fun x => x ∈ sitesOfCells S j) (X := X) (Y := R) (fun x i h1 h2 => hXR
    (x, i) (mem_innerBonds.2 ⟨h1, h2⟩)) (refineSite c.1) _ 0 (ChartCoordinates.allAlong_bondContour hodd hj hc hu π)
  rw [ChartCoordinates.add_siteOfCoords_zero] at hs; refine hs.trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast length_bondContour_le π c.2 hodd.pos hu) hε
theorem refineSite_eq_cellCentre (y : F.Cell) : refineSite y = cellCentre F.depth y := by apply _root_.YangMills.Construction.GaugeFixing.refineSite_eq_cellCentre <;> assumption
-- Value
theorem crossing_bondContour (hodd : Odd F.blockSide)
    (k : F.Cell → UnitQuaternion) (X : F.GaugeField F.depth) (y : F.Cell) {h : Lattice4} {i : Fin 4}
    (hh : h ∈ centredCube F.blockSide) : k y * pathHolonomy X (cellCentre F.depth y) (bondContour F.blockSide h 1 i) *
        (k (y + siteOfCoords F.top (basisVector i)))⁻¹ =
      gaugeTransform (treeGauge k X) X (blockPoint y h) i * pathHolonomy (gaugeTransform (treeGauge k X) X)
          (blockPoint (y + siteOfCoords F.top (basisVector i)) (h + basisVector i - (F.blockSide : ℤ) • basisVector i))
          (List.replicate (F.blockSide - 1) (i, true)) := by
  let E := y + siteOfCoords F.top (basisVector i)
  let v := h + basisVector i - (F.blockSide : ℤ) • basisVector i
  let W := gaugeTransform (treeGauge k X) X
  have straight : k y * pathHolonomy X (cellCentre F.depth y) (bondContour F.blockSide h 1 i) *
      (k E)⁻¹ = pathHolonomy W (blockPoint y h) (List.replicate F.blockSide (i, true)) := by
    have raw := SquareDescent.OneLevel.contourHolonomy_eq F.depth (Nat.lt_succ_self _) X y i (h, 1)
    simp only [SquareDescent.contourHolonomy, SquareDescent.OneLevel.legHolonomy,
      refineSite_eq_cellCentre, unitStep_eq] at raw
    have hend : blockPoint y h + pathDisplacement F.depth (List.replicate F.blockSide (i, true)) = blockPoint E h := by
      rw [GaugeFixing.pathDisplacement_replicate,
        show stepDisplacement F.depth (i, true) = unitStep (F := F) F.depth i from rfl,
        blockPoint, blockPoint, ← refineSite_eq_cellCentre,
        ← refineSite_eq_cellCentre, show E = y + unitStep F.top i by rw [unitStep_eq], BondMeans.refineSite_add_unitStep]
      abel
    unfold W
    rw [raw, pathHolonomy_gaugeTransform, hend, treeGauge_blockPoint hodd k X y hh, treeGauge_blockPoint hodd k X E hh]
    simp only [blockPoint, E, mul_inv_rev, mul_assoc]
  have hstep : blockPoint y h + stepDisplacement F.depth (i, true) = blockPoint E v := by
    simp only [stepDisplacement, ite_true, E, v, blockPoint_neighbour, blockPoint_add_unitStep, sub_add_cancel]
  have hr : List.replicate F.blockSide ((i, true) : PathStep) =
      (i, true) :: List.replicate (F.blockSide - 1) (i, true) := by
    rw [← List.replicate_succ, Nat.sub_add_cancel hodd.pos]
  rw [straight, hr, pathHolonomy, hstep]; rfl
theorem bond_cases (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) {S : Finset F.Cell}
    {y : F.Cell} {h : Lattice4} {i : Fin 4} (hh : h ∈ centredCube F.blockSide)
    (hb : blockPoint y h + unitStep F.depth i ∈ sitesOfCells S F.depth) :
    (h + basisVector i ∈ centredCube F.blockSide ∧ ¬ IsCrossingBond (blockPoint y h, i)) ∨
      (IsCrossingBond (blockPoint y h, i) ∧ h i = ((F.blockSide : ℤ) - 1) / 2 ∧
        y + siteOfCoords F.top (basisVector i) ∈ S ∧
        h + basisVector i - (F.blockSide : ℤ) • basisVector i ∈ centredCube F.blockSide) := by
  by_cases hc : h + basisVector i ∈ centredCube F.blockSide
  · left
    refine ⟨hc, ?_⟩; simp only [IsCrossingBond, ne_eq, not_not]
    rw [blockPoint_add_unitStep, enclosingCell_blockPoint hodd y hc, enclosingCell_blockPoint hodd y hh]
  · have hi : h i = GaugeFixing.halfSide F.blockSide := le_antisymm (GaugeFixing.mem_centredCube.1 hh i).2
        (not_lt.mp fun hlt => hc ((GaugeFixing.mem_centredCube_step_iff hh i).2 hlt))
    have hne : (unitStep F.top i : F.Cell) ≠ 0 :=
      GaugeFixing.unitStep_ne_zero_of_extent_ne_one (by rcases hamb with h|h <;> have := h i <;> omega)
    have hw := GaugeFixing.crossedOffset_mem hodd hh hi
    right; refine ⟨(GaugeFixing.crossingBond_at_offset hodd y hh hne).2 hi, hi, ?_, ?_⟩
    · have hcell := BlockLines.enclosingCell_mem hodd hb
      rw [blockPoint, GaugeFixing.cellCentre_add_siteOfCoords_add_unitStep_crossing,
        ← blockPoint, enclosingCell_blockPoint hodd _ hw] at hcell
      exact hcell
    · simpa only [basisVector, sub_smul, one_smul, ← add_sub_assoc] using hw
theorem exists_chart (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) {S : Finset F.Cell}
    {V : F.GaugeField F.top} {X : F.GaugeField F.depth} {k : F.Cell → UnitQuaternion} {Nc Nx : ℝ}
    (hc0 : 0 ≤ Nc) (hx0 : 0 ≤ Nx) (hNc : ∀ y ∈ S, ∀ (h : Lattice4) (i : Fin 4), h ∈ centredCube F.blockSide →
      h + basisVector i ∈ centredCube F.blockSide →
      ‖((gaugeTransform (treeGauge k X) X (blockPoint y h) i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ Nc)
    (hNx : ∀ y ∈ S, ∀ (h : Lattice4) (i : Fin 4), h ∈ centredCube F.blockSide →
      y + siteOfCoords F.top (basisVector i) ∈ S →
      ‖((k y * pathHolonomy X (cellCentre F.depth y) (bondContour F.blockSide h 1 i) *
          (k (y + siteOfCoords F.top (basisVector i)))⁻¹ * (V y i)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ Nx) :
    ∃ w : F.Site F.depth → Fin 4 → imaginaryQuaternions, (∀ b, b ∉ chordBonds S → w b.1 b.2 = 0) ∧
      (∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ 2 * (Nx + F.blockSide * Nc)) ∧
      AgreeOnBonds S F.depth (chartedField w V) (gaugeTransform (treeGauge k X) X) := by
  choose lg hlg1 hlg2 using exists_expUnit_eq
  set W := gaugeTransform (treeGauge k X) X with hW
  have hLr : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  refine ⟨fun x i => if (x, i) ∈ chordBonds S then
      (if IsCrossingBond (x, i) then lg (W x i * (V (enclosingCell x) i)⁻¹) else lg (W x i)) else 0,
    fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · have : (b.1, b.2) ∉ chordBonds S := hb; simp [this]
  · obtain ⟨x, i⟩ := b; obtain ⟨hx1, hx2⟩ := mem_innerBonds.1 ((Finset.mem_filter.1 hb).1)
    obtain ⟨y, hy, h, hh, rfl⟩ := exists_blockPoint hx1; simp only [hb, if_true]
    rcases bond_cases hamb hodd (i := i) hh hx2 with ⟨hc, hnc⟩ | ⟨hcr, hi, hE, h1c⟩
    · simp only [hnc, if_false]; have := hlg2 (W (blockPoint y h) i)
      have h2 := hNc y hy h i hh hc; have h3 : Nc ≤ Nx + F.blockSide * Nc := by nlinarith
      exact this.trans (by linarith)
    · simp only [hcr, if_true]; rw [enclosingCell_blockPoint hodd y hh]
      set E := y + siteOfCoords F.top (basisVector i) with hEdef
      set h1 := h + basisVector i - (F.blockSide : ℤ) • basisVector i with hh1
      set H := pathHolonomy W (blockPoint E h1) (List.replicate (F.blockSide - 1) (i, true)) with hH
      have hA := crossing_bondContour hodd k X y hh (i := i); rw [← hEdef, ← hh1, ← hW, ← hH] at hA
      have segment (n : ℕ) (u : Lattice4) (hu : u ∈ centredCube F.blockSide)
          (hend : u i + n ≤ GaugeFixing.halfSide F.blockSide) :
          ‖((pathHolonomy W (blockPoint E u) (List.replicate n (i, true)) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
            (n : ℝ) * Nc := by
        induction n generalizing u with
        | zero => simp [pathHolonomy]
        | succ n ih =>
          have hn := (GaugeFixing.mem_centredCube_step_iff hu i).2 (by omega)
          have hn' : (u + basisVector i) i + n ≤ GaugeFixing.halfSide F.blockSide := by simp [basisVector]; omega
          rw [List.replicate_succ, pathHolonomy]
          simp only [linkValue, stepDisplacement, if_true, blockPoint_add_unitStep]
          refine (norm_coe_mul_sub_one_le _ _).trans ?_
          exact (add_le_add (hNc E hE u i hu hn) (ih _ hn hn')).trans_eq (by push_cast; ring)
      have hHs : ‖((H : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ (F.blockSide - 1 : ℕ) * Nc := by
        apply segment (F.blockSide - 1) h1 h1c
        have h1i : h1 i = h i + 1 - (F.blockSide : ℤ) := by simp [hh1, basisVector]
        have := hodd.pos
        unfold GaugeFixing.halfSide; omega
      have hL1 : (((F.blockSide - 1 : ℕ) : ℝ)) ≤ F.blockSide := by exact_mod_cast Nat.sub_le _ _
      have hprod : ((W (blockPoint y h) i * (V y i)⁻¹ : UnitQuaternion)) =
          ((k y * pathHolonomy X (cellCentre F.depth y) (bondContour F.blockSide h 1 i) * (k E)⁻¹) *
            (V y i)⁻¹) * ((V y i) * H⁻¹ * (V y i)⁻¹) := by
        rw [hA]; group
      have hs : ‖((W (blockPoint y h) i * (V y i)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ Nx + F.blockSide * Nc := by
        refine hprod.symm ▸ (norm_coe_mul_sub_one_le _ _).trans ?_
        rw [norm_coe_conj_sub_one, norm_coe_inv_sub_one]; have := hNx y hy h i hh hE
        linarith [(mul_le_mul_of_nonneg_right hL1 hc0 : ((F.blockSide - 1 : ℕ) : ℝ) * Nc ≤ F.blockSide * Nc)]
      exact (hlg2 _).trans (by linarith)
  · obtain ⟨x, i⟩ := b; obtain ⟨hx1, hx2⟩ := mem_innerBonds.1 hb
    obtain ⟨y, hy, h, hh, rfl⟩ := exists_blockPoint hx1
    show chartedField _ V (blockPoint y h) i = W (blockPoint y h) i; unfold chartedField
    rcases bond_cases hamb hodd (i := i) hh hx2 with ⟨hc, hnc⟩ | ⟨hcr, hi, hE, h1c⟩
    · rw [if_neg hnc]; by_cases ht : IsAxialTreeBond (blockPoint y h, i)
      · rw [if_pos ht, hW, treeGauge_zero hodd k X y hh hc]
        · intro l hl
          have := ht.2 l hl; rwa [cellOffset_blockPoint hodd y hh] at this
      · rw [if_neg ht]
        have hmem : (blockPoint y h, i) ∈ chordBonds S := Finset.mem_filter.2 ⟨hb, ht⟩
        simp only [hmem, if_true, hnc, if_false]; exact hlg1 _
    · rw [if_pos hcr]
      have hmem : (blockPoint y h, i) ∈ chordBonds S := Finset.mem_filter.2 ⟨hb, fun ht => ht.1 hcr⟩
      simp only [hmem, if_true, hcr]; rw [hlg1, enclosingCell_blockPoint hodd y hh]; group
-- Energy
theorem plaquetteHolonomy_congr (S : Finset F.Cell) {j : ℕ} (X X' : F.GaugeField j)
    (h : AgreeOnBonds S j X X') (p : F.Site j × Fin 4 × Fin 4) (hp : p ∈ innerPlaquettes S j) :
    plaquetteHolonomy X p = plaquetteHolonomy X' p := by
  exact GaugeFixing.pathHolonomy_congr (Q := sitesOfCells S j) h _ _
    (GaugeFixing.pathWithin_plaquette p (Finset.mem_filter.1 hp).2.2)
theorem minimalAction_congr (a : ℝ) (S : Finset F.Cell) :
    ∀ (j : ℕ) (A B : F.GaugeField j), AgreeOnBonds S j A B → minimalAction a S j A = minimalAction a S j B
  | 0, A, B, h => by
    simp only [minimalAction, wilsonAction]
    exact Finset.sum_congr rfl fun p hp => by rw [plaquetteHolonomy_congr S A B h p hp]
  | j + 1, A, B, h => by
    simp only [minimalAction]; refine iInf_congr fun W => ?_
    have : ∑ c ∈ innerBonds S (j + 1), blockFit W A c = ∑ c ∈ innerBonds S (j + 1), blockFit W B c :=
      Finset.sum_congr rfl fun c hc => by simp only [blockFit, h c hc]
    rw [this]
-- Main
theorem chartChain_top (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) :
    chartChain R U V (F.depth + 1) = V := by apply _root_.YangMills.Construction.BlockAverages.ChartCoordinates.chartChain_top
theorem chartChain_depth (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) :
    chartChain R U V F.depth = chartField R U F.depth := Function.update_of_ne (by simp [BlockFrame.top]) _ _
theorem expUnit_eq_gaugedBondElement {S : Finset F.Cell} {V : F.GaugeField F.top} {X : F.GaugeField F.depth}
    {k : F.Cell → UnitQuaternion} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hsame : AgreeOnBonds S F.depth (chartedField w V) (gaugeTransform (treeGauge k X) X))
    {b : F.Site F.depth × Fin 4} (hb : b ∈ chordBonds S) : expUnit (w b.1 b.2) = gaugedBondElement X k V b := by
  have h1 := hsame b (Finset.mem_filter.1 hb).1
  have hnt := (Finset.mem_filter.1 hb).2
  obtain ⟨x, i⟩ := b
  simp only [chartedField, gaugeTransform, gaugedBondElement, treeHolonomy, treeGauge] at h1 ⊢
  by_cases hcr : IsCrossingBond (x, i)
  · rw [if_pos hcr] at h1 ⊢; rw [eq_mul_inv_iff_mul_eq.2 h1]; group
  · rw [if_neg hcr, if_neg hnt] at h1; rw [if_neg hcr, h1]; group

end BlockAverages.ChartOverTop
end YangMills.Construction

namespace YangMills.Construction.BlockAverages.ColdInduction
theorem rotationCold {F : BlockFrame} {S : Finset F.Cell} {s : ℝ} {V : F.GaugeField F.top}
    {v : F.Site F.top → Fin 4 → imaginaryQuaternions} (hs : 0 < s) (hc : IsCold S F.top s V)
    (hv : ∀ x i, ‖v x i‖ ≤ s) : IsCold S F.top (8*s) (rotatedField v V) := by
  refine @fun p hp => (ChartOverTop.plaquetteDefect_le_add (W' := V) ?_ hs.le p).trans_lt (by linarith [hc p hp])
  intro x i; rw [← GaugeFixing.norm_mul_inv_sub_one,rotatedField,mul_inv_cancel_right]
  exact (GaugeFixing.expUnit_dist_one_le _).trans (hv x i)
end YangMills.Construction.BlockAverages.ColdInduction
end
