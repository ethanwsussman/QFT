import YangMills.Polymers.Chains.FloorOfTheChartFormProof
import YangMills.Polymers.Chains.TheShareNearACellProof
open YangMills.Construction.TwistedTops (translateSite chartTranslate)
open scoped Quaternion Classical
noncomputable section
section
namespace YangMills.Construction.BlockAverages.SameOffsetCharts
open scoped Matrix.Norms.L2Operator
open BlockAverages.ChartOverTop (blockPoint enclosingCell_blockPoint
  cellOffset_blockPoint blockPoint_add_unitStep blockPoint_mem)
open LatticePaths ComplexChart.BlockGeometry ComplexLineChart SameOffsets LatticeFractionalIntegration
variable {F : BlockFrame}
-- Transfer
abbrev sameShapeFrame (F : BlockFrame) (sd : Fin 4 → ℕ) : BlockFrame := ⟨F.blockSide, F.depth, sd⟩
theorem siteAtOffset_top {G : BlockFrame} (Z : G.Cell) (a : Lattice4) :
    siteAtOffset Z (G.depth + 1) a = Z + siteOfCoords G.top a := by
  simp only [show cellCentre (G.depth + 1) Z = Z from cellCentre_top Z, siteAtOffset]
theorem siteAtOffset_blockPoint {G : BlockFrame} (Z : G.Cell) (a h : Lattice4) :
    siteAtOffset Z G.depth (scaleOffset G.blockSide a + h) = blockPoint (Z + siteOfCoords G.top a) h := by
  rw [siteAtOffset_add, ← refineSite_siteAtOffset (j := G.depth) le_rfl, siteAtOffset_top,
    ChartOverTop.refineSite_eq_cellCentre]
  rfl
theorem isSmallOffset_top {a : Lattice4} (hodd : Odd F.blockSide) (ha : ∀ i, |a i| ≤ 1) :
    IsSmallOffset F (F.depth + 1) a := fun i => by
  have h2 := ha i
  simp only [BlockFrame.top, Nat.sub_self, pow_zero]; omega
end YangMills.Construction.BlockAverages.SameOffsetCharts

namespace YangMills.Construction.BlockAverages.BallNormsAcrossFrames
open Offsets CoordinateSeminorms TwistedTops
variable {F F' : BlockFrame}
abbrev BallAgreement (S : Finset F.Cell) (S' : Finset F'.Cell) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) :=
  CellTransport.FramePairing S S' Y Y' r
variable {S : Finset F.Cell} {S' : Finset F'.Cell} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
theorem cellSupDist_transfer {d : ℕ} (hd : d ≤ 4) (t : BallAgreement S S' Y Y' r) {g o : Fin 4 → ℤ} (hg : ∀ i, |g i| + 10 ≤ (r : ℤ))
    (ho : ∀ i, |o i| + 10 ≤ (r : ℤ)) (h : cellSupDist (Y + siteOfCoords F.top g) (Y + siteOfCoords F.top o) ≤ d) :
    cellSupDist (Y' + siteOfCoords F'.top g) (Y' + siteOfCoords F'.top o) ≤ d := by
  have hdiff := PatchLocality.abs_offset_sub_le_of_near t.extent_cond
    (fun i => by have := hg i; omega) (fun i => by have := ho i; omega) h
  rw [BlockLines.cellSupDist_comm]
  have eq : Y' + siteOfCoords F'.top o = Y' + siteOfCoords F'.top g + siteOfCoords F'.top (o - g) := by
    rw [add_assoc, ← siteOfCoords_add, add_comm g, sub_add_cancel]
  exact eq.symm ▸ BlockWeights.cellSupDist_add_siteOfCoords_le _ _ hdiff
private theorem five_le_of_shift {ρ : ℕ} {g : Fin 4 → ℤ} (hg : ∀ i, |g i| + 5 ≤ (ρ : ℤ)) : 5 ≤ ρ := by
  have := hg 0
  have := abs_nonneg (g 0); omega
private theorem matched_shifted_balls {d : ℕ} (hd : d ≤ 4) (t : BallAgreement S S' Y Y' r) {ρ : ℕ} (hρ : ρ + 100 ≤ r)
    {g : Fin 4 → ℤ} (hg : ∀ i, |g i| + 5 ≤ (ρ : ℤ)) :
    CellTransport.MatchedCells (cellBall S (Y + siteOfCoords F.top g) d)
      (cellBall S' (Y' + siteOfCoords F'.top g) d) Y Y' (ρ - 1) := by
  have h5 := five_le_of_shift hg
  have near {G : BlockFrame} (T : Finset G.Cell) (Z y : G.Cell)
      (hy : y ∈ cellBall T (Z + siteOfCoords G.top g) d) : cellSupDist y Z ≤ ρ - 1 := by
    have h₁ : cellSupDist (Z + siteOfCoords G.top g) Z ≤ ρ - 5 :=
      BlockWeights.cellSupDist_add_siteOfCoords_le Z g fun i => by have := hg i; omega
    have h₂ : cellSupDist y (Z + siteOfCoords G.top g) ≤ d := by
      simpa only [BlockLines.cellSupDist_comm] using (Finset.mem_filter.1 hy).2
    have := BlockAverages.PatchLocality.cellSupDist_triangle y (Z + siteOfCoords G.top g) Z; omega
  refine ⟨near S Y, near S' Y', fun o ho => ?_⟩
  have hg' (i) : |g i| + 10 ≤ (r : ℤ) := by have := hg i; omega
  have ho' (i) : |o i| + 10 ≤ (r : ℤ) := by have := ho i; omega
  have hmem := t.mem_iff o (fun i => by have := ho' i; omega)
  simp only [cellBall, Finset.mem_filter]
  exact and_congr hmem ⟨cellSupDist_transfer hd t hg' ho', cellSupDist_transfer hd t.symm hg' ho'⟩
variable {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
open LatticeFractionalIntegration LatticePaths in
private theorem normSq_eq {d ρ : ℕ} (hd : d ≤ 4)
    (hL : F'.blockSide = F.blockSide) (ht : F'.depth = F.depth) (hodd : Odd F.blockSide)
    (hagree : AgreeOnBall S V S' V' Y Y' r)
    (hρ : ρ + 100 ≤ r) {A : ChainChart F} {A' : ChainChart F'} (hA : ChartsAgreeAtOffsets Y Y' ρ A A')
    (g : Fin 4 → ℤ) (hg : ∀ i, |g i| + 5 ≤ (ρ : ℤ)) :
    localNormSq S (cellBall S (Y + siteOfCoords F.top g) d) (referenceFieldChain S V) A (constOneWeights F) =
      localNormSq S' (cellBall S' (Y' + siteOfCoords F'.top g) d) (referenceFieldChain S' V') A' (constOneWeights F') := by
  have t : BallAgreement S S' Y Y' r := ⟨hodd, hL, ht, hagree.1, hagree.2.1, hagree.2.2.1⟩
  have hm := matched_shifted_balls hd t hρ hg
  have h5 := five_le_of_shift hg
  have eρ : ρ - 1 + 1 = ρ := by omega
  have hS := FrameComparison.sitesOfCellsAcrossFrames_holds F F' S S' V V' Y Y' r
  have hB (j : ℕ) (hj : j ≤ F.top) := CellTransport.sum_bonds_of_matched_cells (M := ℝ) t hm (by omega) hj
      (hS _ j hL ht hodd hj hagree (by omega))
  have hn := t.top_eq
  have box := AgreeingPairs.agreeOnBox_of_ball hL ht hodd hagree
  simp only [localNormSq, constOneWeights]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Real.sqrt ?_) ?_) ?_
  · refine hB 0 (Nat.zero_le _) _ _ fun p i hp _ => ?_; rw [eρ] at hp
    simp only; rw [hA.fine p i (CellTransport.withinCellRadius_of_unit_margin hp)]
  · refine CellTransport.sum_plaquettes_of_matched_cells t hm (by omega)
      (hS _ 0 hL ht hodd (Nat.zero_le _) hagree (by omega)) _ _ fun p μ ν hp hq => ?_
    rw [eρ] at hp
    let P := WithinCellRadius F.blockSide F.top ρ 0
    have vertices : AllAlong P p [(μ, true), (ν, true), (μ, false), (ν, false)] := by
      refine SameOffsets.allAlong_plaquette_offset (Y := Y) (q := p) (D := S)
        (Finset.mem_filter.1 hq).2.2 le_rfl (fun e => ((Finset.mem_filter.1 hq).2.1.ne e).elim) (fun v _ hb i => ?_)
      rw [pow_zero, one_mul, Pi.add_apply]
      exact (abs_add_le _ _).trans ((add_le_add le_rfl (hb i)).trans (hp i))
    have hinner {x} (h : P x) : IsInnerOffset F.blockSide F.top r 0 x := by
      exact fun i => (h i).trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))
    have edge (x : Lattice4) (i : Fin 4) (h : P x) (h' : P (x + basisVector i)) : A.fine
      (SameOffsets.siteAtOffset Y 0 x) i = A'.fine (SameOffsets.siteAtOffset Y' 0 x) i ∧ referenceFieldChain S V 0
      (SameOffsets.siteAtOffset Y 0 x) i = referenceFieldChain S' V' 0 (SameOffsets.siteAtOffset Y' 0 x) i := by
      exact ⟨hA.fine x i h, box.reference (p := x) (i := i) (Nat.succ_pos _) (hinner h) (hinner h')⟩
    have c₁ : P (p + basisVector μ) := vertices.2.1
    have c₃ : P (p + basisVector μ + basisVector ν) := vertices.2.2.1
    have c₂ : P (p + basisVector ν) := by
      rw [show p + basisVector ν = p + basisVector μ + basisVector ν + -basisVector μ by abel]
      exact vertices.2.2.2.1
    obtain ⟨a1, r1⟩ := edge p μ vertices.1 c₁; obtain ⟨a2, r2⟩ := edge _ ν c₁ c₃
    obtain ⟨a3, r3⟩ := edge _ μ c₂ (by rw [add_right_comm]; exact c₃)
    obtain ⟨a4, r4⟩ := edge p ν vertices.1 c₂
    have same {G : BlockFrame} (Z : G.Cell) : siteAtOffset 0 Z p = SameOffsets.siteAtOffset Z 0 p := rfl
    simp only [linearizedCurl, same, SameOffsets.siteAtOffset_add_unitStep, a1, a2, a3, a4, r1, r2, r3, r4]
  · have hr₀ : Finset.range (F'.top - 1) = Finset.range (F.top - 1) := by rw [hn]
    refine hr₀.symm ▸ Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + 1 < F.top := by
      have := Finset.mem_range.1 hj; omega
    refine hB (j + 1) hj'.le _ _ fun p i hp _ => ?_; rw [eρ] at hp
    simp only; rw [hA.coarse j p i hj' (CellTransport.withinCellRadius_of_unit_margin hp)]
theorem localNorm_chartTranslate_eq (hL : F'.blockSide = F.blockSide) (ht : F'.depth = F.depth)
    (hodd : Odd F.blockSide) (hr : 110 ≤ r) (hagree : AgreeOnBall S V S' V' Y Y' r) (A' : ChainChart F') :
    localNorm S (referenceFieldChain S V) (chartTranslate Y Y' A') (constOneWeights F) Y =
      localNorm S' (referenceFieldChain S' V') A' (constOneWeights F') Y' := by
  have he (i) : F.extent i = 0 ∨ 2 * 5 + 2 < F.extent i := (hagree.1 i).imp id fun h => by omega
  have hn := normSq_eq (by norm_num : 3 ≤ 4) hL ht hodd
    hagree (by omega : 5 + 100 ≤ r) (AgreeingPairs.chartsAgree_chartTranslate hodd.pos Y Y' he A')
    0 (by intro i; simp)
  rw [siteOfCoords_zero, add_zero, siteOfCoords_zero, add_zero] at hn; exact congrArg Real.sqrt hn
theorem localNorm_segment_le (S : Finset F.Cell) (R : F.FieldChain) (U W : ChainChart F)
    (y : F.Cell) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : localNorm S R (chartMove W (chartMove U W (-1)) t)
    (constOneWeights F) y ≤ 2 * (localNorm S R U (constOneWeights F) y + localNorm S R W (constOneWeights F) y) := by
  have bound := fun (A B : ChainChart F) (a : ℝ) =>
    localNorm_chartMove_le S R A B a (constOneWeights F) (fun _ _ => zero_le_one) y
  have hd := bound U W (-1); rw [abs_neg, abs_one, one_mul] at hd
  have ht1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
  have hn : 0 ≤ localNorm S R U (constOneWeights F) y := Real.sqrt_nonneg _
  refine (bound W _ t).trans ?_
  have h₁ := mul_le_of_le_one_left
    (show 0 ≤ localNorm S R (chartMove U W (-1)) (constOneWeights F) y from Real.sqrt_nonneg _) ht1
  linarith
end YangMills.Construction.BlockAverages.BallNormsAcrossFrames

namespace YangMills.Construction.BlockAverages
open scoped Matrix.Norms.L2Operator
open Metric
open BlockAverages.ChartOverTop (enclosingCell_blockPoint cellOffset_blockPoint blockPoint_mem exists_blockPoint)
open LatticePaths ComplexChart.BlockGeometry ComplexLineChart
variable {F : BlockFrame}
-- Congr
theorem treeHolonomy_congr (hodd : Odd F.blockSide) {S : Finset F.Cell} {X X' : F.GaugeField F.depth}
    (h : ChartCoordinates.GaugeAgreeOnBonds S F.depth X X') {x : F.Site F.depth} (hx : x ∈ sitesOfCells S F.depth) :
    treeHolonomy X x = treeHolonomy X' x := by
  obtain ⟨y, hy, g, hg, rfl⟩ := exists_blockPoint hx
  unfold treeHolonomy; rw [enclosingCell_blockPoint hodd y hg, cellOffset_blockPoint hodd y hg]
  have hp : AllAlong (fun v => cellCentre F.depth y + siteOfCoords F.depth v ∈
      (sitesOfCells S F.depth : Set (F.Site F.depth))) 0 (axisPath g 1) :=
    allAlong_mono (fun _ hv => blockPoint_mem hy hv) (allAlong_axisPath_in_centredCube hg 1)
  have := ChartCoordinates.pathHolonomy_congr (D := (sitesOfCells S F.depth : Set (F.Site F.depth)))
    (fun x i hx hx' => h x i hx hx') (cellCentre F.depth y) _ 0 hp
  rwa [ChartCoordinates.add_siteOfCoords_zero] at this
theorem bondChartCoord_congr (hodd : Odd F.blockSide) (R : F.FieldChain) (V : F.GaugeField F.top) {S : Finset F.Cell}
    {b : F.Site F.depth × Fin 4} (hb : b ∈ innerBonds S F.depth) {U U' : ChainChart F} (v : F.Site F.top → Fin 4 →
    imaginaryQuaternions) (h : ChartEqOnBonds S U U') : bondChartCoord R V b U v = bondChartCoord R V b U' v := by
  obtain ⟨hx, hx'⟩ := ChartOverTop.mem_innerBonds.1 hb
  have hf := ChartCoordinates.chartField_congr hodd (R := R) (R' := R)
    (fun j _ => ChartCoordinates.gaugeAgree_self S (R j)) h F.depth (by simp [BlockFrame.top])
  have hk : ∀ x : F.Site F.depth, x ∈ sitesOfCells S F.depth → chartGauge R U F.top (enclosingCell x) =
      chartGauge R U' F.top (enclosingCell x) := fun x hx =>
    ChartCoordinates.balancingGauge_congr hodd (by simp [BlockFrame.top]) (ChartCoordinates.gaugeAgree_self S (R F.depth)) hf
      (mem_sitesOfCells_top.2 (BlockLines.enclosingCell_mem hodd hx))
  unfold bondChartCoord gaugedBondElement
  rw [hk _ hx, hk _ hx', treeHolonomy_congr hodd hf hx, treeHolonomy_congr hodd hf hx', hf b.1 b.2 hx hx']
theorem chartLocality (hB : referenceBoundsStatement) (hRf : referenceChordNearOneStatement) : chartLocalityStatement := by
  obtain ⟨L₀, hfam⟩ := exists_bounded_extension_bondChartCoords hB hRf
  obtain ⟨P, hP⟩ := exists_leftInverse_imagToComplexCLM
  refine ⟨L₀, fun L hL hge => ?_⟩; obtain ⟨c, hcpos, hc⟩ := hfam L hL hge
  refine ⟨c, fun k => Analytic.cauchyHalvingConstant k * 1 / (c / ((k : ℝ) + 1)) ^ k, hcpos, fun k => ?_, ?_⟩
  · have := Analytic.cauchyHalvingConstant_pos k; positivity
  intro F m S hFL hamb hm hreg s V hs hsc hcold U b hb hU; have hodd : Odd F.blockSide := hFL ▸ hL
  set R := referenceFieldChain S V
  have hbS : b ∈ innerBonds S F.depth := (Finset.mem_filter.1 hb).1
  have hsmall := hU (BlockLines.enclosingCell_mem hodd (ChartOverTop.mem_innerBonds.1 hbS).1)
  refine localRepresentation_of_extension imagToComplexCLM P hP norm_imagToComplexCLM hcpos
    (fun U' U'' v h => bondChartCoord_congr hodd R V hbS v h) ?_
  exact @fun k A e w hw ρ hρ hbud => hc F m S hFL hamb hm hreg s V hs hsc hcold b hb U hsmall k A e w ρ hw hρ hbud
end YangMills.Construction.BlockAverages

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.BlockAverages.SameOffsets
variable {F F' : BlockFrame} {Y : F.Cell} {Y' : F'.Cell} {D : Finset F.Cell}
theorem referenceFieldChain_agree (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (hD : IsNearCells Y D) {S : Finset F.Cell} {S' : Finset F'.Cell} {V : F.GaugeField F.top}
    {V' : F'.GaugeField F'.top} {r : ℕ} (hr : 102 ≤ r) (P : AgreeingPairs.AgreeOnBox S S' V V' Y Y' r) :
    ∀ j, j < F.top → AgreeOnRegion Y Y' D j (referenceFieldChain S V j) (referenceFieldChain S' V' j) := by
  exact @fun j hj p i hp hp' => P.reference (i := i) hj (isInnerOffset_of_region hamb hodd hD hr hj.le hp)
    (isInnerOffset_of_region hamb hodd hD hr hj.le hp')
end YangMills.Construction.BlockAverages.SameOffsets

end

namespace YangMills.Construction.BlockAverages.SameOffsetShares
open YangMills.Construction.BlockAverages.SameOffsets YangMills.Construction.BlockAverages.SameOffsetCharts YangMills.Construction.LowerShare YangMills.Construction.ReferenceShare
variable {F : BlockFrame} {sd : Fin 4 → ℕ}
structure NeighbourhoodsAgree (S : Finset F.Cell) (S' : Finset (sameShapeFrame F sd).Cell) (Y : F.Cell)
    (Y' : (sameShapeFrame F sd).Cell) : Prop where
  ambient : IsAdmissibleAmbient F
  ambient' : IsAdmissibleAmbient (sameShapeFrame F sd)
  odd_blockSide : Odd F.blockSide
  mem_iff : ∀ a : LatticeFractionalIntegration.Lattice4, (∀ i, |a i| ≤ 1) →
    (Y + siteOfCoords F.top a ∈ S ↔ Y' + siteOfCoords (sameShapeFrame F sd).top a ∈ S')
theorem NeighbourhoodsAgree.symm {S : Finset F.Cell} {S' : Finset (sameShapeFrame F sd).Cell} {Y : F.Cell}
    {Y' : (sameShapeFrame F sd).Cell} (T : NeighbourhoodsAgree S S' Y Y') :
    NeighbourhoodsAgree (F := sameShapeFrame F sd) (sd := F.extent) S' S Y' Y :=
  ⟨T.ambient', T.ambient, T.odd_blockSide, fun a ha => (T.mem_iff a ha).symm⟩
variable {S : Finset F.Cell} {S' : Finset (sameShapeFrame F sd).Cell} {Y : F.Cell} {Y' : (sameShapeFrame F sd).Cell}
theorem isNearCells_cellBall (S : Finset F.Cell) (Y : F.Cell) : IsNearCells Y (cellBall S Y 1) := by
  intro y hy; obtain ⟨-, hd⟩ := Finset.mem_filter.1 hy
  refine ⟨_, fun i => ?_, PatchPoints.eq_add_siteOfCoords_cellDisplacement Y y⟩
  apply (PatchLocality.abs_cellDisplacement_le (z := Y) (y := y) i).trans
  rw [BlockLines.cellSupDist_comm]; exact_mod_cast hd
theorem isSmallOffset_add (T : NeighbourhoodsAgree S S' Y Y') {j : ℕ} (hj : j ≤ F.top)
    {q : LatticeFractionalIntegration.Lattice4} (hq : IsRegionOffset Y (cellBall S Y 1) j q)
    {w : LatticeFractionalIntegration.Lattice4} (hw : ∀ i, |w i| ≤ 4) : IsSmallOffset F j (q + w) := fun i => by
  have h1 := abs_offset_le_of_region T.ambient T.odd_blockSide hj (isNearCells_cellBall S Y) hq i
  have hK : (1 : ℤ) ≤ (F.blockSide : ℤ) ^ (F.top - j) := one_le_pow₀ (by exact_mod_cast T.odd_blockSide.pos)
  have h2 := hw i
  simp only [Pi.add_apply]; exact (abs_add_le _ _).trans_lt (by omega)
theorem translateSite_mem (T : NeighbourhoodsAgree S S' Y Y') {j : ℕ} (hj : j ≤ F.top) {x : F.Site j}
    (hx : x ∈ sitesOfCells (cellBall S Y 1) j) : translateSite Y Y' x ∈ sitesOfCells S' j ∧ (enclosingCell
    (translateSite Y Y' x) = Y' ↔ enclosingCell x = Y) ∧ translateSite Y' Y (translateSite Y Y' x) = x ∧ ∃ q,
    x = siteAtOffset Y j q ∧ IsRegionOffset Y (cellBall S Y 1) j q ∧ translateSite Y Y' x = siteAtOffset Y' j q := by
  obtain ⟨hy, hd⟩ := Finset.mem_filter.1 (BlockLines.enclosingCell_mem T.odd_blockSide hx)
  rw [BlockLines.cellSupDist_comm] at hd
  obtain ⟨a, g, ha, hg, hc, -, e, hb⟩ := CellDistances.exists_bounded_offsets_from_cell T.odd_blockSide hj x Y hd
  rw [hc] at hy
  let p := (fun i => (F.blockSide : ℤ) ^ (F.top - j) * a i) + g; change x = siteAtOffset Y j p at e
  have hsm : IsSmallOffset F j p := fun i => by
    have hN : (0 : ℤ) < (F.blockSide : ℤ) ^ (F.top - j) := pow_pos (by exact_mod_cast T.odd_blockSide.pos) _
    have hi : |p i| + 1 ≤ ((1 + 1 : ℕ) : ℤ) * (F.blockSide : ℤ) ^ (F.top - j) := (hb i).1
    norm_num at hi; omega
  have e' : translateSite Y Y' x = siteAtOffset Y' j p := by rw [e, translateSite_small_offset T.ambient Y Y' hsm]
  have e2 : translateSite Y Y' x = cellCentre j (Y' + siteOfCoords (sameShapeFrame F sd).top a) + siteOfCoords j g := by
    rw [e', cellCentre_add (F := sameShapeFrame F sd) j hj Y' a]; unfold p
    rw [siteAtOffset_add]; rfl
  have hoddG : Odd (sameShapeFrame F sd).blockSide := T.odd_blockSide
  have ha1 : ∀ i, |a i| ≤ 1 := by simpa using ha
  refine ⟨mem_sitesOfCells.2 ⟨_, (T.mem_iff a ha1).1 hy, g, hg, e2⟩, ?_, ?_, p, e, ⟨by rwa [← e], hsm⟩, e'⟩
  · rw [e2, BlockLines.enclosingCell_cellCentre_add hoddG _ g hg, hc]
    have hz {G : BlockFrame} (hamb : IsAdmissibleAmbient G) (ho : Odd G.blockSide) (Z : G.Cell) :
        Z + siteOfCoords G.top a = Z ↔ a = 0 := by
      refine ⟨fun he => ?_, fun he => ?_⟩
      · refine siteAtOffset_inj_of_small hamb Z (isSmallOffset_top ho ha1) (isSmallOffset_top ho (by simp)) ?_
        simp only [siteAtOffset_top, siteOfCoords_zero, add_zero, he]
      · rw [he, siteOfCoords_zero, add_zero]
    exact (hz T.ambient' hoddG Y').trans (hz T.ambient T.odd_blockSide Y).symm
  · have hsm' : IsSmallOffset (sameShapeFrame F sd) j p := hsm
    rw [e', translateSite_small_offset T.ambient' Y' Y hsm', ← e]
theorem translateSite_add_unitStep (T : NeighbourhoodsAgree S S' Y Y') {j : ℕ} (hj : j ≤ F.top) {x : F.Site j}
    (hx : x ∈ sitesOfCells (cellBall S Y 1) j) (i : Fin 4) :
    translateSite Y Y' (x + unitStep j i) = translateSite Y Y' x + unitStep j i := by
  obtain ⟨-, -, -, q, e, hq, e'⟩ := translateSite_mem T hj hx
  have hs := isSmallOffset_add T hj hq (w := LatticeFractionalIntegration.basisVector i)
    (fun μ => (PatchLocality.abs_basisVector_le i μ).trans (by norm_num))
  rw [e', e, siteAtOffset_add_unitStep, translateSite_small_offset T.ambient Y Y' hs, siteAtOffset_add_unitStep]
theorem bond_translateSite (T : NeighbourhoodsAgree S S' Y Y') {k : ℕ} (hk : k ≤ F.top) {c : F.Site k × Fin 4}
    (hc : c ∈ innerBonds S k) (hn : bondWeight Y c ≠ 0) :
    ((translateSite Y Y' c.1, c.2) : (sameShapeFrame F sd).Site k × Fin 4) ∈ innerBonds S' k ∧
      bondWeight Y' ((translateSite Y Y' c.1, c.2) : (sameShapeFrame F sd).Site k × Fin 4) = bondWeight Y c ∧
      translateSite Y' Y (translateSite Y Y' c.1) = c.1 := by
  have hbox := mem_innerBonds_cellBall_of_bondWeight_ne_zero T.odd_blockSide hk hc hn
  obtain ⟨h1, h2⟩ := ChartCoordinates.innerBonds_ends hbox
  obtain ⟨m1, w1, hi, -⟩ := translateSite_mem T hk h1
  obtain ⟨m2, w2, -⟩ := translateSite_mem T hk h2; rw [translateSite_add_unitStep T hk h1] at m2 w2
  exact ⟨ChartCoordinates.mem_innerBonds m1 m2, by simp only [bondWeight, w1, w2], hi⟩
theorem plaquetteCorners_subset (T : NeighbourhoodsAgree S S' Y Y') {p : F.Site 0 × Fin 4 × Fin 4} (hp : p ∈
    innerPlaquettes S 0) (hn : plaquetteWeight Y p ≠ 0) : plaquetteCorners p ⊆ sitesOfCells (cellBall S Y 1) 0 := by
  exact (Finset.mem_filter.1 (innerPlaquette_of_weight_ne_zero T.odd_blockSide hp hn)).2.2
private theorem shift_plaquette (T : NeighbourhoodsAgree S S' Y Y') {p : F.Site 0 × Fin 4 × Fin 4}
    (hlt : p.2.1 < p.2.2) (h3 : ∀ x ∈ plaquetteCorners p, x ∈ sitesOfCells (cellBall S Y 1) 0) :
    (translateSite Y Y' p.1, p.2) ∈ innerPlaquettes S' 0 ∧
      plaquetteCorners ((translateSite Y Y' p.1, p.2) : (sameShapeFrame F sd).Site 0 × Fin 4 × Fin 4) = (plaquetteCorners p).image (translateSite Y Y') := by
  have hz : (0 : ℕ) ≤ F.top := Nat.zero_le _
  have c0 := h3 p.1 (by simp [plaquetteCorners])
  have s1 := translateSite_add_unitStep T hz c0 p.2.1
  have s2 := translateSite_add_unitStep T hz c0 p.2.2
  have s3 := translateSite_add_unitStep T hz (h3 (p.1 + unitStep 0 p.2.1) (by simp [plaquetteCorners])) p.2.2
  have ecorn : plaquetteCorners ((translateSite Y Y' p.1, p.2) : (sameShapeFrame F sd).Site 0 × Fin 4 × Fin 4) =
      (plaquetteCorners p).image (translateSite Y Y') := by
    simp only [plaquetteCorners, Finset.image_insert, Finset.image_singleton, s3, s1, s2]
  have hsub : plaquetteCorners ((translateSite Y Y' p.1, p.2) : (sameShapeFrame F sd).Site 0 × Fin 4 × Fin 4) ⊆ sitesOfCells S' 0 := by
    rw [ecorn]; intro x' hx'; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    exact (translateSite_mem T hz (h3 x hx)).1
  exact ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hsub (by simp [plaquetteCorners]), by simp⟩, hlt, hsub⟩, ecorn⟩

theorem plaquette_translateSite (T : NeighbourhoodsAgree S S' Y Y') {p : F.Site 0 × Fin 4 × Fin 4}
    (hp : p ∈ innerPlaquettes S 0) (hn : plaquetteWeight Y p ≠ 0) :
    ((translateSite Y Y' p.1, p.2) : (sameShapeFrame F sd).Site 0 × Fin 4 × Fin 4) ∈ innerPlaquettes S' 0 ∧
    plaquetteWeight Y' ((translateSite Y Y' p.1, p.2) : (sameShapeFrame F sd).Site 0 × Fin 4 × Fin 4) =
    plaquetteWeight Y p ∧ translateSite Y' Y (translateSite Y Y' p.1) = p.1 := by
  have h3 : ∀ x ∈ plaquetteCorners p, x ∈ sitesOfCells (cellBall S Y 1) 0 :=
    fun _ hx => plaquetteCorners_subset T hp hn hx
  have hz : (0 : ℕ) ≤ F.top := Nat.zero_le _
  obtain ⟨hin, ecorn⟩ := shift_plaquette T (p := p) (Finset.mem_filter.1 hp).2.1 h3
  have hinj : Set.InjOn (translateSite Y Y' : F.Site 0 → (sameShapeFrame F sd).Site 0)
      (plaquetteCorners p : Finset _) := fun ⦃x⦄ hx ⦃x'⦄ hx' e => by
    rw [← ((translateSite_mem T hz (h3 x hx)).2.2.1), ← ((translateSite_mem T hz (h3 x' hx')).2.2.1), e]
  refine ⟨hin, ?_, (translateSite_mem T hz (h3 p.1 (by simp [plaquetteCorners]))).2.2.1⟩
  · unfold plaquetteWeight; rw [ecorn, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨-, m, -⟩ := translateSite_mem T hz (h3 x hx); simp only [m]

variable {X : F.GaugeField 0} {X' : (sameShapeFrame F sd).GaugeField 0} in
theorem plaquetteHolonomy_eq (T : NeighbourhoodsAgree S S' Y Y') (hX : AgreeOnRegion Y Y' (cellBall S Y 1) 0 X X')
    {p : F.Site 0 × Fin 4 × Fin 4} (hc : plaquetteCorners p ⊆ sitesOfCells (cellBall S Y 1) 0) : plaquetteHolonomy X p =
      plaquetteHolonomy X' ((translateSite Y Y' p.1, p.2) : (sameShapeFrame F sd).Site 0 × Fin 4 × Fin 4) := by
  have hz : (0 : ℕ) ≤ F.top := Nat.zero_le _
  obtain ⟨-, -, -, q, e, hq, e'⟩ := translateSite_mem T (Y' := Y') hz (hc (by simp [plaquetteCorners] : p.1 ∈ plaquetteCorners p))
  unfold plaquetteHolonomy; simp only; rw [e']
  nth_rewrite 1 [e]
  refine pathHolonomy_eq_of_agree (P := IsRegionOffset Y (cellBall S Y 1) 0) (fun r i h1 h2 => hX r i h1 h2) _ q ?_
  have corners : plaquetteCorners (siteAtOffset Y 0 q, p.2) ⊆ sitesOfCells (cellBall S Y 1) 0 := by rwa [← e]
  exact allAlong_plaquette_offset corners (by decide : (1 : ℤ) ≤ 4) (fun _ => by decide)
    (fun v hv hw => ⟨hv, isSmallOffset_add T hz hq hw⟩)
-- Terms
private theorem weightedSum_eq_of_offsets {α β ι : Type*}
    {s : Finset (α × ι)} {t : Finset (β × ι)} {f : α → β} {g : β → α} {w u : α × ι → ℝ} {w' u' : β × ι → ℝ}
    (forward : ∀ x ∈ s, w x ≠ 0 → (f x.1, x.2) ∈ t ∧ w' (f x.1, x.2) = w x ∧ g (f x.1) = x.1)
    (backward : ∀ y ∈ t, w' y ≠ 0 → (g y.1, y.2) ∈ s ∧ w (g y.1, y.2) = w' y ∧ f (g y.1) = y.1)
    (values : ∀ x ∈ s, w x ≠ 0 → u x = u' (f x.1, x.2)) : ∑ x ∈ s, w x * u x = ∑ y ∈ t, w' y * u' y := by
  refine Finset.sum_bij_ne_zero (fun x _ _ => (f x.1, x.2)) ?_ ?_ (fun y hy h => ?_) ?_
  · exact fun x hx h => (forward x hx (left_ne_zero_of_mul h)).1
  · intro x hx hx' y hy hy' h; have ex := (forward x hx (left_ne_zero_of_mul hx')).2.2
    have ey := (forward y hy (left_ne_zero_of_mul hy')).2.2
    exact Prod.ext (ex.symm.trans ((congrArg g (congrArg Prod.fst h)).trans ey)) (congrArg (fun a : β × ι => a.2) h)
  · obtain ⟨hx, hw, he⟩ := backward y hy (left_ne_zero_of_mul h)
    have hu := values _ hx (by rw [hw]; exact left_ne_zero_of_mul h)
    refine ⟨_, hx, ?_, Prod.ext he rfl⟩; simpa only [hw, hu, he, Prod.mk.eta] using h
  · intro x hx h; have hw := left_ne_zero_of_mul h; rw [(forward x hx hw).2.1, values x hx hw]
variable {R : F.FieldChain} {R' : (sameShapeFrame F sd).FieldChain}
variable (hR : ∀ j, j < F.top → AgreeOnRegion Y Y' (cellBall S Y 1) j (R j) (R' j))
include hR
open ChartOverTop (blockPoint enclosingCell_blockPoint cellOffset_blockPoint exists_blockPoint)
open LatticePaths LatticeFractionalIntegration
/-- Both tree paths are transported by the site correspondence. This works whether
the bond stays inside the central cell or ends in the adjoining cell. -/
theorem bondChartCoord_eq (T : NeighbourhoodsAgree S S' Y Y') (U' : ChainChart (sameShapeFrame F sd))
    (V : F.GaugeField F.top) (V' : (sameShapeFrame F sd).GaugeField (sameShapeFrame F sd).top)
    {b : F.Site F.depth × Fin 4} (hb : b ∈ chordBonds S) (hY : enclosingCell b.1 = Y) (hV : V Y b.2 = V' Y' b.2) :
    (translateSite Y Y' b.1, b.2) ∈ chordBonds S' ∧ bondChartCoord R V b (chartTranslate Y Y' U') (fun _ _ => 0) =
      bondChartCoord R' V' (translateSite Y Y' b.1, b.2) U' (fun _ _ => 0) := by
  have odd := T.odd_blockSide
  have odd' : Odd (sameShapeFrame F sd).blockSide := odd
  have hj : F.depth + 1 ≤ F.top := le_rfl
  have hd : F.depth ≤ F.top := Nat.le_succ _
  have hD := isNearCells_cellBall S Y
  let U := chartTranslate Y Y' U'; let X := chartField R U F.depth
  let X' := chartField R' U' (sameShapeFrame F sd).depth
  have hX : AgreeOnRegion Y Y' (cellBall S Y 1) F.depth X X' :=
    chartField_agree (F' := sameShapeFrame F sd) T.ambient odd rfl rfl hD R R' U' hR F.depth hj
  have point (x : F.Site F.depth) (hx : x ∈ sitesOfCells (cellBall S Y 1) F.depth) : cellOffset x = cellOffset
    (translateSite Y Y' x) ∧ treeHolonomy X x = treeHolonomy X' (translateSite Y Y' x) ∧ chartGauge R U F.top
    (enclosingCell x) = chartGauge R' U' (sameShapeFrame F sd).top (enclosingCell (translateSite Y Y' x)) := by
    obtain ⟨z, hz, h, hh, rfl⟩ := exists_blockPoint hx
    obtain ⟨a, ha, rfl⟩ := hD z hz
    have hq : IsRegionOffset Y (cellBall S Y 1) (F.depth + 1) a := by
      refine ⟨?_, isSmallOffset_top odd ha⟩; simpa only [siteAtOffset_top] using mem_sitesOfCells_top.2 hz
    have hsm : IsSmallOffset F F.depth (scaleOffset F.blockSide a + h) := fun i => by
      rw [show (F.blockSide : ℤ) ^ (F.top - F.depth) = F.blockSide by simp [BlockFrame.top]]
      exact (offset_bound_of_cube ha hh i).trans_lt (mul_lt_mul_of_pos_right (by norm_num) (by exact_mod_cast odd.pos))
    have e : translateSite Y Y' (blockPoint (Y + siteOfCoords F.top a) h) =
        blockPoint (Y' + siteOfCoords (sameShapeFrame F sd).top a) h := by
      rw [← siteAtOffset_blockPoint, translateSite_small_offset T.ambient Y Y' hsm]
      exact siteAtOffset_blockPoint Y' a h
    have ht := pathHolonomy_refineSite_eq (F := F) (F' := sameShapeFrame F sd) (q := a) rfl hj hj hX
      (allAlong_axisPath_region T.ambient odd hj hD hq hh 1)
    have hg := chartGauge_eq_of_agree (F := F) (F' := sameShapeFrame F sd) T.ambient odd rfl rfl hD R R' U' hR hj hq
    rw [siteAtOffset_top, siteAtOffset_top] at ht hg
    rw [ChartOverTop.refineSite_eq_cellCentre, ChartOverTop.refineSite_eq_cellCentre] at ht
    rw [e]; unfold treeHolonomy
    rw [enclosingCell_blockPoint odd _ hh, enclosingCell_blockPoint odd' _ hh,
      cellOffset_blockPoint odd _ hh, cellOffset_blockPoint odd' _ hh]
    exact ⟨rfl, ht, hg⟩
  have hn : bondWeight Y b ≠ 0 := by
    rw [bondWeight, if_pos hY]
    split <;> norm_num
  have hbS : b ∈ innerBonds S F.depth := (Finset.mem_filter.1 hb).1
  obtain ⟨hx, hx'⟩ := ChartCoordinates.innerBonds_ends (mem_innerBonds_cellBall_of_bondWeight_ne_zero odd hd hbS hn)
  obtain ⟨-, w, -, q, e, hq, e'⟩ := translateSite_mem T hd hx
  have w' := (translateSite_mem T hd hx').2.1
  obtain ⟨ho, ht, hg⟩ := point b.1 hx
  obtain ⟨-, ht', hg'⟩ := point _ hx'; rw [translateSite_add_unitStep T hd hx] at w' ht' hg'
  have hy := w.mpr hY
  have cross : IsCrossingBond (translateSite Y Y' b.1, b.2) ↔ IsCrossingBond b := by
    simp only [IsCrossingBond, hY, hy, ne_eq, w']
  refine ⟨Finset.mem_filter.2 ⟨(bond_translateSite T hd hbS hn).1, ?_⟩, ?_⟩
  · simpa only [IsAxialTreeBond, cross, ← ho] using (Finset.mem_filter.1 hb).2
  have hq' : IsRegionOffset Y (cellBall S Y 1) F.depth (q + basisVector b.2) :=
    ⟨by rwa [← siteAtOffset_add_unitStep, ← e], isSmallOffset_add T hd hq
      (fun i => (PatchLocality.abs_basisVector_le b.2 i).trans (by norm_num))⟩
  have hbX := hX q b.2 hq hq'; rw [← e, ← e'] at hbX
  unfold bondChartCoord; rw [AnalyticCellShares.rotatedField_zero, AnalyticCellShares.rotatedField_zero]
  apply congrArg LumpContours.minimalLog
  change gaugedBondElement X (chartGauge R U F.top) V b =
    gaugedBondElement X' (chartGauge R' U' (sameShapeFrame F sd).top) V' (translateSite Y Y' b.1, b.2)
  simp only [gaugedBondElement, cross, ht, ht', hg, hg', hbX]; rw [hY, hy, hV]
theorem localCellShare_eq (T : NeighbourhoodsAgree S S' Y Y') (a : ℝ) (V : F.GaugeField F.top)
    (V' : (sameShapeFrame F sd).GaugeField (sameShapeFrame F sd).top) (U' : ChainChart (sameShapeFrame F sd))
    (v : F.Site F.top → Fin 4 → imaginaryQuaternions)
    (v' : (sameShapeFrame F sd).Site (sameShapeFrame F sd).top → Fin 4 → imaginaryQuaternions)
    {r : ℕ} (hr : 102 ≤ r) (hT : ∀ b, BondWithinRadius r b → rotatedField v V (Y + siteOfCoords F.top b.1) b.2 =
        rotatedField v' V' (Y' + siteOfCoords (sameShapeFrame F sd).top b.1) b.2) :
    localCellShare a S R V Y (chartTranslate Y Y' U') v = localCellShare a S' R' V' Y' U' v' := by
  let X := chartChain R (chartTranslate Y Y' U') (rotatedField v V)
  let X' := chartChain R' U' (rotatedField v' V')
  have hF (j) (hj : j < F.top) : AgreeOnRegion Y Y' (cellBall S Y 1) j (X j) (X' j) := by
    unfold X X'; rw [ChartCoordinates.chartChain_of_lt R _ _ hj, ChartCoordinates.chartChain_of_lt R' _ _ hj]
    exact chartField_agree (F' := sameShapeFrame F sd) T.ambient T.odd_blockSide rfl rfl
      (isNearCells_cellBall S Y) R R' U' hR j hj
  have hpl : ∑ p ∈ innerPlaquettes S 0, plaquetteWeight Y p *
    (1 - ((plaquetteHolonomy (X 0) p : UnitQuaternion) : ℍ[ℝ]).re) = ∑ p ∈ innerPlaquettes S' 0,
    plaquetteWeight Y' p * (1 - ((plaquetteHolonomy (X' 0) p : UnitQuaternion) : ℍ[ℝ]).re) := by
    refine weightedSum_eq_of_offsets (fun p hp hn => plaquette_translateSite T hp hn)
      (fun p hp hn => plaquette_translateSite T.symm hp hn) (@fun p hpS hn => ?_)
    rw [plaquetteHolonomy_eq T (hF 0 (Nat.succ_pos _)) (plaquetteCorners_subset T hpS hn)]
  have hbd (j) (hj : j < F.top) : ∑ c ∈ innerBonds S (j + 1), bondWeight Y c *
    gaugedBlockFit (X j) (chartGauge R (chartTranslate Y Y' U') (j + 1)) (X (j + 1)) c = ∑ c ∈
    innerBonds S' (j + 1), bondWeight Y' c * gaugedBlockFit (X' j) (chartGauge R' U' (j + 1)) (X' (j + 1)) c := by
    have hk : j + 1 ≤ F.top := hj
    refine weightedSum_eq_of_offsets (fun c hc hn => bond_translateSite T hk hc hn)
      (fun c hc hn => bond_translateSite T.symm hk hc hn) (@fun c hcS hn => ?_)
    have hbox := mem_innerBonds_cellBall_of_bondWeight_ne_zero T.odd_blockSide hk hcS hn
    obtain ⟨e1, e2⟩ := ChartCoordinates.innerBonds_ends hbox
    obtain ⟨-, -, -, q, e, hq, e'⟩ := translateSite_mem T hk e1
    have hq' : IsRegionOffset Y (cellBall S Y 1) (j + 1) (q + LatticeFractionalIntegration.basisVector c.2) :=
      ⟨by rwa [← siteAtOffset_add_unitStep, ← e], isSmallOffset_add T hk hq
        (fun μ => (PatchLocality.abs_basisVector_le c.2 μ).trans (by norm_num))⟩
    have hm := contourAverage_eq_of_agree (F' := sameShapeFrame F sd) T.ambient T.odd_blockSide rfl hk hk
      (isNearCells_cellBall S Y) (hF j hj) hq hq'
    have hG (p) (hp : IsRegionOffset Y (cellBall S Y 1) (j + 1) p) := chartGauge_eq_of_agree
      (F' := sameShapeFrame F sd) T.ambient T.odd_blockSide rfl rfl (isNearCells_cellBall S Y) R R' U' hR hj hp
    have hg := hG _ hq
    have hg' := hG _ hq'; rw [← siteAtOffset_add_unitStep, ← siteAtOffset_add_unitStep] at hg'
    rw [← e, ← e'] at hm hg hg'
    have hlast : X (j + 1) c.1 c.2 = X' (j + 1) (translateSite Y Y' c.1) c.2 := by
      rcases hk.eq_or_lt with he | he
      · have ej : j = F.depth := Nat.succ.inj he
        subst j; change X F.top c.1 c.2 = X' (sameShapeFrame F sd).top (translateSite Y Y' c.1) c.2
        unfold X X'; rw [ChartCoordinates.chartChain_top, ChartCoordinates.chartChain_top]
        have near {o} (h : IsRegionOffset Y (cellBall S Y 1) (F.depth + 1) o) : WithinRadius r o := by
          intro i; have hk := h.2 i
          simp only [BlockFrame.top, Nat.sub_self, pow_zero] at hk; omega
        have he := hT (q, c.2) ⟨near hq, near hq'⟩
        rwa [e', e, siteAtOffset_top, siteAtOffset_top]
      · have := hF (j + 1) he q c.2 hq hq'; rwa [← e, ← e'] at this
    have hav : contourAverage (X j) c = contourAverage (X' j) (translateSite Y Y' c.1, c.2) := hm
    simp only [gaugedBlockFit, gaugedContourAverage, hav, hg, hg', hlast]
  exact congrArg₂ (· + ·) hpl (congrArg (a * ·) (Finset.sum_congr (rfl : Finset.range F.top = Finset.range F.top)
    fun j hj => hbd j (Finset.mem_range.1 hj)))
end YangMills.Construction.BlockAverages.SameOffsetShares

namespace YangMills.Construction.BlockAverages
theorem share_at_translated_chart {F F' : BlockFrame} {S : Finset F.Cell} {S' : Finset F'.Cell}
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
    (hL : F'.blockSide = F.blockSide) (ht : F'.depth = F.depth) (hodd : Odd F.blockSide)
    (hamb : IsAdmissibleAmbient F) (hamb' : IsAdmissibleAmbient F') (hr : 102 ≤ r)
    (hag : AgreeOnBall S V S' V' Y Y' r) (a : ℝ) (U' : ChainChart F') :
    localCellShare a S' (referenceFieldChain S' V') V' Y' U' (fun _ _ => 0) =
      localCellShare a S (referenceFieldChain S V) V Y (chartTranslate Y Y' U') (fun _ _ => 0) := by
  obtain ⟨L', t', sd⟩ := F'
  have hLL : L' = F.blockSide := hL
  have htt : t' = F.depth := ht
  subst hLL; subst htt
  have box := AgreeingPairs.agreeOnBox_of_ball (F := F) (F' := SameOffsetCharts.sameShapeFrame F sd) rfl rfl hodd hag
  obtain ⟨-, -, hSS, hVV⟩ := hag
  have T : SameOffsetShares.NeighbourhoodsAgree (sd := sd) S S' Y Y' :=
    ⟨hamb, hamb', hodd, fun b hb => hSS b fun i => (hb i).trans (by omega)⟩
  have hR := SameOffsets.referenceFieldChain_agree (Y := Y) (Y' := Y') (D := cellBall S Y 1) hamb hodd
    (F' := SameOffsetCharts.sameShapeFrame F sd) (SameOffsetShares.isNearCells_cellBall S Y) hr box
  refine (SameOffsetShares.localCellShare_eq hR T a V V' U' (fun _ _ => 0) (fun _ _ => 0) hr fun b hb => ?_).symm
  exact congrArg (expUnit 0 * ·) (hVV b hb)
open SameOffsets SameOffsetCharts SameOffsetShares LatticeFractionalIntegration in
/-- After translation, one short segment controls both readouts. -/
theorem translatedReadouts {F F' : BlockFrame} {S : Finset F.Cell} {S' : Finset F'.Cell}
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
    {a s c c₁ c₂ : ℝ} {C D : ℕ → ℝ} (hL : F'.blockSide = F.blockSide) (ht : F'.depth = F.depth)
    (hodd : Odd F.blockSide) (hamb : IsAdmissibleAmbient F) (hamb' : IsAdmissibleAmbient F')
    (hr : 1000 ≤ r) (hag : AgreeOnBall S V S' V' Y Y' r) (hs : 0 < s) (hc : 0 ≤ c)
    (U : ChainChart F) (U' : ChainChart F')
    (hU : ∀ z ∈ S, localNorm S (referenceFieldChain S V) U (oneSiteWeights F) z ≤ c)
    (hU' : ∀ z ∈ S', localNorm S' (referenceFieldChain S' V') U' (oneSiteWeights F') z ≤ c) (h4 : 4 * c ≤ min c₁ c₂)
    (hshare : ∀ X Z, (Z ∈ S → localNorm S (referenceFieldChain S V) X (oneSiteWeights F) Z ≤ c₁) →
      LocalShareEstimates a s S V X Z C)
    (hcoord : ∀ X b, b ∈ chordBonds S →
      (enclosingCell b.1 ∈ S → localNorm S (referenceFieldChain S V) X (oneSiteWeights F) (enclosingCell b.1) ≤ c₂) →
      IsLocalRepresentation S (referenceFieldChain S V) (enclosingCell b.1) (topBondsAt b) D X
        (bondChartCoord (referenceFieldChain S V) V b)) :
    |localCellShare a S (referenceFieldChain S V) V Y U (fun _ _ => 0) -
      localCellShare a S' (referenceFieldChain S' V') V' Y' U' (fun _ _ => 0)| ≤
      C 1 * (s + 4 * c) * offsetChartGapNorm S (referenceFieldChain S V) Y Y Y' U U' ∧
    ∀ b ∈ chordBonds S, enclosingCell b.1 = Y → (depthSiteAtSameOffset Y Y' b.1, b.2) ∈ chordBonds S' ∧
      ‖bondChartCoord (referenceFieldChain S V) V b U (fun _ _ => 0) -
        bondChartCoord (referenceFieldChain S' V') V' (depthSiteAtSameOffset Y Y' b.1, b.2) U' (fun _ _ => 0)‖ ≤
        D 1 * offsetChartGapNorm S (referenceFieldChain S V) Y Y Y' U U' := by
  obtain ⟨L', t', sd⟩ := F'
  have hLL : L' = F.blockSide := hL
  have htt : t' = F.depth := ht
  subst hLL; subst htt
  have box := AgreeingPairs.agreeOnBox_of_ball (F := F) (F' := sameShapeFrame F sd) rfl rfl hodd hag
  have hread := BallNormsAcrossFrames.localNorm_chartTranslate_eq
    (F := F) (F' := sameShapeFrame F sd) rfl rfl hodd (by omega : 110 ≤ r) hag U'
  let R := referenceFieldChain S V; let U₂ := chartTranslate Y Y' U'
  have seg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : Y ∈ S) :
      localNorm S R (chartMove U₂ (chartMove U U₂ (-1)) t) (oneSiteWeights F) Y ≤ 4 * c := by
    have hy' : Y' ∈ S' := by
      simpa only [siteOfCoords_zero, add_zero] using (box.mem_iff 0 (by intro i; simp)).mp
        (by rwa [siteOfCoords_zero, add_zero])
    exact (BallNormsAcrossFrames.localNorm_segment_le S R U U₂ Y ht).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hU Y hy) (hread.le.trans (hU' Y' hy')))
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
  constructor
  · rw [share_at_translated_chart (F := F) (F' := sameShapeFrame F sd) rfl rfl hodd hamb hamb'
      (by omega : 102 ≤ r) hag a U']
    have h := ChartCoordinates.value_gap_of_segment (U := U) (U₂ := U₂)
      (fun t ht => ((hshare _ Y (fun hy => (seg t ht hy).trans (le_of_le_min_left h4))).2 (s + 4 * c) (by positivity)
        (fun hy => add_le_add le_rfl (seg t ht hy))).2)
    simpa only [Real.norm_eq_abs, if_true, mul_comm (s + 4 * c) (C 1)] using! h
  intro b hb hbY
  have T : NeighbourhoodsAgree (sd := sd) S S' Y Y' :=
    ⟨hamb, hamb', hodd, fun o ho => box.mem_iff o fun i => (ho i).trans (by omega)⟩
  have hR := referenceFieldChain_agree (F' := sameShapeFrame F sd) (Y' := Y') hamb hodd
    (isNearCells_cellBall S Y) (by omega : 102 ≤ r) box
  have hVy : V Y b.2 = V' Y' b.2 := by
    have h := box.links_eq ((0 : Lattice4), b.2) ⟨fun i => by simp, fun i => by
      simp only [zero_add]
      exact (PatchLocality.abs_basisVector_le b.2 i).trans (by omega)⟩
    simpa only [siteOfCoords_zero, add_zero] using h
  obtain ⟨hmem, htransfer⟩ := bondChartCoord_eq hR T U' V V' hb hbY hVy; refine ⟨hmem, ?_⟩
  change ‖bondChartCoord R V b U (fun _ _ => 0) -
    bondChartCoord (referenceFieldChain S' V') V' (translateSite Y Y' b.1, b.2) U' (fun _ _ => 0)‖ ≤ _
  rw [← htransfer]
  refine ChartCoordinates.value_gap_of_segment (U := U) (U₂ := U₂) (B := topBondsAt b) (fun t ht => ?_)
  have loc := hcoord (chartMove U₂ (chartMove U U₂ (-1)) t) b hb; rw [hbY] at loc
  exact loc (fun hy => (seg t ht hy).trans (le_of_le_min_right h4))
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.FramedFirstVariation
open BlockAverages BlockAverages.Offsets BlockAverages.ChartCoordinates BlockAverages.MinimalCellShareSum
  LowerShare ReferenceShare LatticeFractionalIntegration
variable {F F' : BlockFrame} {S : Finset F.Cell} {S' : Finset F'.Cell} {Y : F.Cell} {Y' : F'.Cell}
private theorem chartAction_eq_shares (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (U : ChainChart F) : chartAction a S
    (referenceFieldChain S V) U V = ∑ z ∈ S, localCellShare a S (referenceFieldChain S V) V z U (fun _ _ => 0) := by
  unfold localCellShare chartAction; rw [AnalyticCellShares.rotatedField_zero]
  exact gaugedChainAction_eq_sum (period_zero_ne_one hamb hodd) hodd a _ _
theorem chartAgreeOn_chartMove_of_far {F : BlockFrame} {S : Finset F.Cell} {Y : F.Cell} (hodd : Odd F.blockSide)
    {B : ChainChart F} {ρ' d : ℕ} (hB : SupportedNear S Y ρ' B) (hd : ρ' < d) (A : ChainChart F) (τ : ℝ)
    {z : F.Cell} (hz : d < cellSupDist z Y) : ChartEqOnBonds (cellBall S z 1) (chartMove A B τ) A := by
  have hfar {j : ℕ} {x : F.Site j} : x ∈ sitesOfCells (cellBall S z 1) j →
      ρ' < cellSupDist (enclosingCell x) Y := fun hx => by
    have h1 : cellSupDist z (enclosingCell x) ≤ 1 := (Finset.mem_filter.1 (CoordinateSeminorms.enclosingCell_mem hodd hx)).2
    have h2 := BlockAverages.PatchLocality.cellSupDist_triangle z (enclosingCell x) Y; omega
  refine ⟨fun x hx => ?_, fun j hj x hx => ?_⟩
  · have hxS : x ∈ innerBonds S 0 := BlockLines.innerBonds_mono (BlockLines.cellBall_subset S z 1) 0 hx
    show A.fine x.1 x.2 + τ • B.fine x.1 x.2 = _
    rw [hB.fine x hxS (hfar (innerBonds_ends hx).1), smul_zero, add_zero]
  · have hxS := BlockLines.innerBonds_mono (BlockLines.cellBall_subset S z 1) (j + 1) hx
    show A.coarse j x.1 x.2 + τ • B.coarse j x.1 x.2 = _
    rw [hB.coarse j hj x hxS (hfar (innerBonds_ends hx).1), smul_zero, add_zero]
private theorem chartAgree_near {ρ d : ℕ} {A : ChainChart F} {A' : ChainChart F'}
    (hL : F'.blockSide = F.blockSide) (ht : F'.depth = F.depth) (hodd : Odd F.blockSide)
    (hs : ∀ i, F.extent i = 0 ∨ 8 < F.extent i) (hA : ChartsAgreeAtOffsets Y Y' ρ A A') (hd : d + 2 ≤ ρ)
    {o : Fin 4 → ℤ} (ho : WithinRadius d o) : ChartEqOnBonds (cellBall S (Y + siteOfCoords F.top o) 1) A
    (chartTranslate (Y + siteOfCoords F.top o) (Y' + siteOfCoords F'.top o) A') := by
  let Z := Y + siteOfCoords F.top o; let Z' := Y' + siteOfCoords F'.top o
  have hn : F'.top = F.top := congrArg Nat.succ ht
  have hs2 : ∀ i, F.extent i = 0 ∨ 2 * 2 + 2 < F.extent i := fun i => (hs i).imp_right fun h => by omega
  have shift {j : ℕ} (hj : j ≤ F.top) {x : F.Site j} (hx : x ∈ sitesOfCells (cellBall S Z 1) j) :
      ∃ q : Fin 4 → ℤ, WithinCellRadius F.blockSide F.top ρ j q ∧
        x = siteAtOffset j Y q ∧ translateSite Z Z' x = siteAtOffset j Y' q := by
    have hz : cellSupDist (enclosingCell x) Z ≤ 1 := by
      rw [BlockLines.cellSupDist_comm]
      exact (Finset.mem_filter.1 (CoordinateSeminorms.enclosingCell_mem hodd hx)).2
    obtain ⟨p, e, hp⟩ := AgreeingPairs.exists_siteAtOffset hodd hj hx Z hz
    let q := (fun i => (F.blockSide : ℤ) ^ (F.top - j) * o i) + p; refine ⟨q, fun i => ?_, ?_, ?_⟩
    · have hd' : (d : ℤ) + 2 ≤ ρ := by exact_mod_cast hd
      have hN : (0 : ℤ) ≤ (F.blockSide : ℤ) ^ F.top := by positivity
      have hpow : (F.blockSide : ℤ) ^ j * (F.blockSide : ℤ) ^ (F.top - j) = (F.blockSide : ℤ) ^ F.top := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      change (F.blockSide : ℤ) ^ j * |(F.blockSide : ℤ) ^ (F.top - j) * o i + p i| ≤ _
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
      rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (F.blockSide : ℤ) ^ (F.top - j) by positivity), mul_add,
        ← mul_assoc, hpow, mul_comm _ |o i|]
      have hm := add_le_add (mul_le_mul_of_nonneg_right (ho i) hN) (hp i); rw [← add_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (by simpa using hd') hN)
    · rw [e]; unfold siteAtOffset Z q; rw [cellCentre_add j hj, add_assoc, siteOfCoords_add]
    · rw [e, AgreeingPairs.translateSite_siteAtOffset hodd.pos hj Z Z' hs2 hp]; unfold siteAtOffset Z' q
      rw [cellCentre_add j (show j ≤ F'.top by omega), add_assoc, siteOfCoords_add, hL, hn]
  refine ⟨fun b hb => ?_, fun j hj b hb => ?_⟩
  · obtain ⟨q, hq, e, e'⟩ := shift (Nat.zero_le _) (innerBonds_ends hb).1
    change A.fine b.1 b.2 = A'.fine (translateSite Z Z' b.1) b.2; rw [e', e, hA.fine q b.2 hq]
  · obtain ⟨q, hq, e, e'⟩ := shift hj.le (innerBonds_ends hb).1
    change A.coarse j b.1 b.2 = A'.coarse j (translateSite Z Z' b.1) b.2; rw [e', e, hA.coarse j q b.2 hj hq]
theorem firstVariationAcrossFrames_holds {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
    {r ρ : ℕ} (a : ℝ) (hL : F'.blockSide = F.blockSide) (ht : F'.depth = F.depth) (hodd : Odd F.blockSide)
    (hamb : IsAdmissibleAmbient F) (hamb' : IsAdmissibleAmbient F')
    (hagree : AgreeOnBall S V S' V' Y Y' r) (hρ10 : 10 ≤ ρ) (hρ : ρ + 110 ≤ r) :
    ∀ (W : ChainChart F) (W' : ChainChart F') (B : ChainChart F) (B' : ChainChart F'),
      ChartsAgreeAtOffsets Y Y' ρ W W' → ChartsAgreeAtOffsets Y Y' ρ B B' →
      SupportedNear S Y (ρ - 10) B → SupportedNear S' Y' (ρ - 10) B' →
      IsStationaryAlong a S' (referenceFieldChain S' V') V' W' B' →
      IsStationaryAlong a S (referenceFieldChain S V) V W B := by
  intro W W' B B' hW hB h5 h6 hcrit; let d := ρ - 8
  have hd : ρ - 10 < d := by unfold d; omega
  have hdd : d + 2 ≤ ρ := by unfold d; omega
  have hodd' : Odd F'.blockSide := hL ▸ hodd
  have he {o : Fin 4 → ℤ} (ho : WithinRadius d o) {A : ChainChart F} {A' : ChainChart F'}
      (hA : ChartsAgreeAtOffsets Y Y' ρ A A') :
      localCellShare a S (referenceFieldChain S V) V (Y + siteOfCoords F.top o) A (fun _ _ => 0) =
      localCellShare a S' (referenceFieldChain S' V') V' (Y' + siteOfCoords F'.top o) A' (fun _ _ => 0) := by
    have hag := AnalyticChart.agreeOnBall_shift hagree (h := o) (r' := 110) fun i => by have := ho i; omega
    have hs8 : ∀ i, F.extent i = 0 ∨ 8 < F.extent i := fun i => (hagree.1 i).imp_right fun e => by omega
    exact (share_congr_near hodd a _ _ _ (chartAgree_near hL ht hodd hs8 hA hdd ho) _).trans
      (share_at_translated_chart hL ht hodd hamb hamb' (by decide : 102 ≤ 110) hag a A').symm
  have eq (τ : ℝ) : chartAction a S (referenceFieldChain S V) (chartMove W B τ) V -
    chartAction a S (referenceFieldChain S V) W V = chartAction a S' (referenceFieldChain S' V')
    (chartMove W' B' τ) V' - chartAction a S' (referenceFieldChain S' V') W' V' := by
    rw [chartAction_eq_shares hamb hodd, chartAction_eq_shares hamb hodd, chartAction_eq_shares hamb' hodd',
      chartAction_eq_shares hamb' hodd', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine AnalyticChart.sum_eq_by_offsets (d := d) (by omega) hagree.1 hagree.2.1
      (fun o ho => hagree.2.2.1 o fun i => by have := ho i; omega) _ _ ?_ ?_ ?_
    · exact @fun z _ hz => sub_eq_zero.mpr (share_congr_near hodd a _ _ z
        (chartAgreeOn_chartMove_of_far hodd h5 hd W τ (lt_of_not_ge hz)) _)
    · exact @fun z _ hz => sub_eq_zero.mpr (share_congr_near hodd' a _ _ z
        (chartAgreeOn_chartMove_of_far hodd' h6 hd W' τ (lt_of_not_ge hz)) _)
    · refine @fun o ho _ => congrArg₂ (· - ·) (he ho ?_) (he ho hW)
      exact ⟨fun p i hp => by simp only [chartMove, hW.fine p i hp, hB.fine p i hp],
        fun j p i hj hp => by simp only [chartMove, hW.coarse j p i hj hp, hB.coarse j p i hj hp]⟩
  unfold IsStationaryAlong at hcrit ⊢
  have e : (fun τ : ℝ => chartAction a S (referenceFieldChain S V) (chartMove W B τ) V) =
      fun τ : ℝ => chartAction a S' (referenceFieldChain S' V') (chartMove W' B' τ) V' +
        (chartAction a S (referenceFieldChain S V) W V - chartAction a S' (referenceFieldChain S' V') W' V') := by
    funext τ; linarith only [eq τ]
  rw [e]; exact hcrit.add_const _
end YangMills.Construction.FramedFirstVariation

open scoped Matrix.Norms.L2Operator
open Filter Topology
namespace YangMills.Construction.BlockAverages.AgreeingPairs
open CoordinateSeminorms ChartCoordinates SpanVariations ComplexFamilies TwistedTops Offsets CoordinateCutoffs CellDistances
variable {F F' : BlockFrame}
structure ComparisonData (a θ δ c C C₀ H Ct cT CT Kp Kg Cd rL s : ℝ) (S : Finset F.Cell)
    (S' : Finset F'.Cell) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ)
    (P : ChainChart F) (P' : ChainChart F') : Prop where
  odd_blockSide : Odd F.blockSide
  blockSide_eq : F'.blockSide = F.blockSide
  depth_eq : F'.depth = F.depth
  ambient : IsAdmissibleAmbient F
  ambient' : IsAdmissibleAmbient F'
  delta_pos : 0 < δ
  delta_le : δ ≤ 1 / 8
  C_pos : 0 < C
  C₀_pos : 0 < C₀
  CT_pos : 0 < CT
  Kp_pos : 0 < Kp
  Kg_pos : 0 < Kg
  s_pos : 0 < s
  rL_pos : 0 < rL
  H_pos : 0 < H
  rL_le : rL ≤ c
  radius_ge : 1000 ≤ r
  agree : AgreeOnBall S V S' V' Y Y' r
  point : IsSliceCriticalPoint a θ δ C₀ s S V P
  small : supWeightedNorm S δ (referenceFieldChain S V) P ≤ rL
  other : IsSliceCriticalPoint a θ δ C₀ s S' V' P'
  bounds : ComplexChartBounds a θ δ c C S V
  taylorBounds : ActionTaylorBounds a θ δ Ct cT CT s S V
  reference : ReferenceFormWeightedEstimate a θ δ H S V
  small_lip : H * (C * (2 * rL) * cutConst) ≤ 1/2
  projection : ∀ u : F.Site 0 → Fin 4 → imaginaryQuaternions, ∃ v : F.Site 0 → Fin 4 → imaginaryQuaternions,
    GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) (fun x i => u x i - v x i) ∧
    ∀ (φ : F.Cell → ℝ) (δ' : ℝ) (p : F.Site 0), 0 ≤ δ' → δ' ≤ 1 / 8 → (∀ y y', |φ y - φ y'| ≤ δ' * cellSupDist y y') →
      _root_.YangMills.Construction.BlockAverages.weightedNorm S (referenceFieldChain S V) (baseOnlyChart v) (classWeight F φ 0 p) ≤
        Kp * cellwiseL4Norm S (classWeight F φ 0 p 0) (covariantDiff (referenceFieldChain S V 0)
          (GaugeMap.gaugeMap S V (referenceFieldChain S V 0) fun x i => u x i))
  gaugeDiff : ∀ (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (M : ℝ), 0 ≤ M →
    (∀ z ∈ S, localNorm S (referenceFieldChain S V) (baseOnlyChart u) (constOneWeights F) z ≤ M) → ∀ z₀ ∈ S,
    cellL4 S (covariantDiff (referenceFieldChain S V 0)
      (GaugeMap.gaugeMap S V (referenceFieldChain S V 0) fun x i => u x i)) z₀ ≤ Kg * M
  sumExp : ∀ y : F.Cell, ∑ z ∈ S, Real.exp (-δ * cellSupDist z y) ≤ Cd
structure IsProjectedCut (Kp Kg Cd δ C₀ κ E : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (Y : F.Cell)
    (Y' : F'.Cell) (r : ℕ) (A' : ChainChart F') (U : ChainChart F)
    (v : F.Site 0 → Fin 4 → imaginaryQuaternions) : Prop where
  eq_chartMove : U = chartMove (cutTranslate Y Y' r A') (baseOnlyChart v) (-1)
  mem_slice : GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) U.fine
  supWeightedNorm_cut_le : supWeightedNorm S δ (referenceFieldChain S V) (cutTranslate Y Y' r A') ≤ supConst Cd δ C₀ * κ
  weightedNorm_le : _root_.YangMills.Construction.BlockAverages.weightedNorm S (referenceFieldChain S V) (baseOnlyChart v)
    (classWeight F (fun x => -δ * (cellSupDist x Y : ℝ)) 0 0) ≤ formConst Kp Kg Cd δ C₀ * κ * E
variable {a θ δ c C C₀ H Ct cT CT Kp Kg Cd rL s : ℝ} {S : Finset F.Cell} {S' : Finset F'.Cell}
  {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
  {P : ChainChart F} {P' : ChainChart F'}
/-- Outside the cutoff, changing to the half-rate weight pays for the exponential tail. -/
private theorem weightedNorm_half_of_vanish {δ : ℝ} {R : ℕ} (hdel : 0 ≤ δ) (Rc : F.FieldChain) (B : ChainChart F)
    (Y : F.Cell) (hzero : ∀ z ∈ S, cellSupDist z Y ≤ R → localNorm S Rc B (constOneWeights F) z = 0) :
    BlockAverages.weightedNorm S Rc B (classWeight F (fun x => δ / 2 * (cellSupDist x Y : ℝ)) 0 0) ≤
    (Real.exp (3 * δ / 2) * Real.exp (-δ * R / 2)) * BlockAverages.weightedNorm S Rc B
    (classWeight F (fun x => δ * (cellSupDist x Y : ℝ)) 0 0) := by
  let g := classWeight F (fun x => δ * (cellSupDist x Y : ℝ)) 0 0
  let u := classWeight F (fun x => δ / 2 * (cellSupDist x Y : ℝ)) 0 0
  let D := Real.exp (3 * δ / 2) * Real.exp (-δ * R / 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hle (z) (hz : z ∈ S) : localNorm S Rc B u z ≤ D * localNorm S Rc B g z := by
    by_cases hr : cellSupDist z Y ≤ R
    · have h := localNorm_exp_weight_le (S := S) (δ / 2) 0 Rc B Y z
      simp only [zero_mul, CoordinateSeminorms.classWeight_zero, show oneSiteWeights F = constOneWeights F from rfl,
        hzero z hz hr, mul_zero] at h
      exact h.trans (mul_nonneg hD (localNorm_nonneg _ _ _ _ _))
    refine (localNorm_exp_weight_le (S := S) (δ / 2) δ Rc B Y z).trans
      (mul_le_mul_of_nonneg_right ?_ (localNorm_nonneg _ _ _ _ _))
    unfold D; rw [← Real.exp_add, abs_of_nonpos (by linarith : δ / 2 - δ ≤ 0)]
    have hd : (R : ℝ) ≤ cellSupDist z Y := by exact_mod_cast le_of_not_ge hr
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hd hdel])
  change BlockAverages.weightedNorm S Rc B u ≤ D * BlockAverages.weightedNorm S Rc B g
  unfold BlockAverages.weightedNorm; rw [← Real.sqrt_sq hD, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  apply Real.sqrt_le_sqrt; refine Finset.sum_le_sum fun z hz => ?_
  rw [← mul_pow]; exact pow_le_pow_left₀ (localNorm_nonneg _ _ _ _ _) (hle z hz) 2
private theorem norm_real_sub (R : F.FieldChain) (U D : ChainChart F) (w : F.SiteWeights) : complexWeightedNorm S R
    (complexChartSub (realChart U) (realChart D)) w = BlockAverages.weightedNorm S R (chartMove U D (-1)) w := by
  change BlockAverages.weightedNorm S R (chartMove U D (-1)) w +
      BlockAverages.weightedNorm S R (chartMove (zeroChart F) (zeroChart F) (-1)) w = _
  simp [chartMove_zeroChart, BlockAverages.weightedNorm, CoordinateSeminorms.localNorm_zeroChart]
variable (t : ComparisonData a θ δ c C C₀ H Ct cT CT Kp Kg Cd rL s S S' V V' Y Y' r P P')
include t
theorem cutTranslate_agree (A' : ChainChart F') : ChartsAgreeAtOffsets Y Y' (r - 202) (cutTranslate Y Y' r A') A' := by
  have hr := t.radius_ge
  refine chartsAgree_chartSmul t.odd_blockSide.pos Y Y' (fun i => (t.agree.1 i).imp id fun e => by omega) ?_ A'
  have hcast : ((r - 202 : ℕ) : ℝ) = (r : ℝ) - 202 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast]; linarith only []
variable {A' : ChainChart F'}
theorem localNorm_cutTranslate_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, localNorm S' (referenceFieldChain S' V') A' (constOneWeights F') y ≤ M) (z : F.Cell) :
    localNorm S (referenceFieldChain S V) (cutTranslate Y Y' r A') (constOneWeights F) z ≤ 11700 * M := by
  unfold cutTranslate
  have hr := t.radius_ge; have hodd := t.odd_blockSide
  let g := cellDisplacement Y z
  have hz : z = Y + siteOfCoords F.top g := PatchPoints.eq_add_siteOfCoords_cellDisplacement Y z
  by_cases hin : ∀ i, |g i| + 5 ≤ ((r - 100 : ℕ) : ℤ)
  · have hs' (i) : F.extent i = 0 ∨ 2 * (r - 100) + 2 < F.extent i := (t.agree.1 i).imp id fun h => by omega
    have e := BallNormsAcrossFrames.normSq_eq (ρ := r - 100) (d := 4) le_rfl t.blockSide_eq t.depth_eq
      hodd t.agree (by omega) (chartsAgree_chartTranslate hodd.pos Y Y' hs' A') g hin
    rw [← hz] at e
    have h1 := localNormSq_chartSmul_le hodd S (referenceFieldChain S V) (tentCutoff_isCutoff hodd.pos Y ((r : ℝ) - 200))
      (chartTranslate Y Y' A') z
    rw [e] at h1
    exact Real.sqrt_le_iff.2 ⟨by positivity, h1.trans
      (localNormSq_cutoff_bound S' (referenceFieldChain S' V') A' (Y' + siteOfCoords F'.top g) (fun y _ => hM y))⟩
  · push_neg at hin; obtain ⟨i, hi⟩ := hin
    have hle : |g i| ≤ (cellSupDist z Y : ℤ) := PatchLocality.abs_cellDisplacement_le i
    have hd : (r : ℤ) - 104 ≤ (cellSupDist z Y : ℤ) := by omega
    have hfar {j : ℕ} (hj : j ≤ F.top) {x : F.Site j} : x ∈ sitesOfCells S j →
        enclosingCell x ∈ cellBall S z 4 → tentCutoff F Y ((r : ℝ) - 200) j x = 0 := fun hx hc => by
      refine tentCutoff_eq_zero_of_far hodd hj hx Y ?_
      have h1 : cellSupDist z (enclosingCell x) ≤ 4 := (Finset.mem_filter.1 hc).2
      have h2 := BlockAverages.PatchLocality.cellSupDist_triangle z (enclosingCell x) Y
      have h3 : (r : ℤ) - 108 ≤ (cellSupDist (enclosingCell x) Y : ℤ) := by omega
      linarith [(show (r : ℝ) - 108 ≤ (cellSupDist (enclosingCell x) Y : ℝ) by exact_mod_cast h3)]
    rw [localNorm_chartSmul_zero hodd (referenceFieldChain S V) _ z (tentCutoff F Y ((r : ℝ) - 200)) hfar]
    positivity
theorem gaugeMap_cutTranslate_eq_zero (hsl : GaugeMap.InGaugeSlice S' V' (referenceFieldChain S' V' 0) A'.fine) {x : F.Site 0}
    (hx : x ∈ sitesOfCells S 0) (hb : cellSupDist (enclosingCell x) Y ≤ r - 233) :
    GaugeMap.gaugeMap S V (referenceFieldChain S V 0) (fun y i => (cutTranslate Y Y' r A').fine y i) x = 0 := by
  obtain ⟨q, hxq, hw⟩ := exists_siteAtOffset t.odd_blockSide (Nat.zero_le _) hx Y hb
  have hr := t.radius_ge; rw [show r - 233 + 1 = r - 202 - 30 by omega] at hw
  rw [hxq] at hx ⊢
  rw [GaugeMapAcrossFrames.gaugeMapAcrossFrames (ρ := r - 202)
    t.blockSide_eq t.depth_eq t.odd_blockSide t.ambient t.agree (by omega) (by omega)
    _ (fun x i => (A'.fine x i : ℍ[ℝ])) (fun p i hp => by rw [(cutTranslate_agree t A').fine p i hp]) q hw hx]
  exact hsl _ ((FrameComparison.sitesOfCellsAcrossFrames_holds F F' S S' V V' Y Y' r (r - 202 - 30) 0
    t.blockSide_eq t.depth_eq t.odd_blockSide (Nat.zero_le _) t.agree (by omega) q hw).1 hx)
theorem cellL4_cutTranslate_eq_zero (hsl : GaugeMap.InGaugeSlice S' V' (referenceFieldChain S' V' 0) A'.fine) {z : F.Cell}
    (hz : cellSupDist z Y ≤ r - 236) : cellL4 S (covariantDiff (referenceFieldChain S V 0)
      (GaugeMap.gaugeMap S V (referenceFieldChain S V 0) fun y i => (cutTranslate Y Y' r A').fine y i)) z = 0 := by
  have hr := t.radius_ge; have hodd := t.odd_blockSide
  unfold cellL4
  have hzero (b) (hb : b ∈ bondsOver S {z} 0) : covariantDiff (referenceFieldChain S V 0)
      (GaugeMap.gaugeMap S V (referenceFieldChain S V 0) fun y i => (cutTranslate Y Y' r A').fine y i) b.1 b.2 = 0 := by
    obtain ⟨hbS, hc⟩ := mem_bondsOver.1 hb
    have hcz : enclosingCell b.1 = z := by simpa using hc
    obtain ⟨h1, h2⟩ := ChartOverTop.mem_innerBonds.1 hbS
    have h6 : cellSupDist (enclosingCell b.1) Y ≤ r - 233 := by rw [hcz]; omega
    have h7 : cellSupDist (enclosingCell (b.1 + unitStep 0 b.2)) Y ≤ r - 233 := by
      refine (PatchLocality.cellSupDist_triangle _ (enclosingCell b.1) _).trans ?_
      rw [BlockLines.cellSupDist_comm _ (enclosingCell b.1)]
      have hd := LumpContours.BlockLevels.cellSupDist_enclosingCell_step_le (Nat.zero_le _) hodd b.1 b.2
      rw [hcz] at hd ⊢; omega
    simp only [covariantDiff]
    rw [gaugeMap_cutTranslate_eq_zero t hsl h1 h6, gaugeMap_cutTranslate_eq_zero t hsl h2 h7]
    simp [BlockAverages.adjointAction]
  rw [Finset.sum_eq_zero fun b hb => by rw [hzero b hb]; simp]
  simp
theorem innerCut_agree (A : ChainChart F) :
    ChartsAgreeAtOffsets Y Y' (r - 202) (innerCut Y r A) (innerCut Y' r (chartTranslate Y' Y A)) := by
  have hr := t.radius_ge; have hL := t.odd_blockSide.pos
  have hn : F'.top = F.top := show F'.depth + 1 = F.depth + 1 by
    rw [t.depth_eq]
  have hs (i) : F.extent i = 0 ∨ 2 * (r - 202) + 2 < F.extent i := (t.agree.1 i).imp id fun e => by omega
  have hs' (i) : F'.extent i = 0 ∨ 2 * (r - 202) + 2 < F'.extent i := (t.agree.2.1 i).imp id fun e => by omega
  have cut {j : ℕ} (hj : j ≤ F.top) {p : Fin 4 → ℤ} (hp : WithinCellRadius F.blockSide F.top (r - 202) j p) :
      tentCutoff F Y ((r : ℝ) - 230) j (siteAtOffset j Y p) = tentCutoff F' Y' ((r : ℝ) - 230) j (siteAtOffset j Y' p) ∧
      translateSite Y' Y (siteAtOffset j Y' p) = siteAtOffset j Y p := by
    have hp' : WithinCellRadius F'.blockSide F'.top (r - 202) j p := by rwa [t.blockSide_eq, hn]
    have hL' : 0 < F'.blockSide := t.blockSide_eq ▸ hL
    have hj' : j ≤ F'.top := hn ▸ hj; refine ⟨?_, translateSite_siteAtOffset hL' hj' Y' Y hs' hp'⟩
    unfold tentCutoff
    rw [baseDistance_siteAtOffset_eq hL hj Y hs hp, baseDistance_siteAtOffset_eq hL' hj' Y' hs' hp', t.blockSide_eq, hn]
  refine ⟨fun p i hp => ?_, fun j p i hj hp => ?_⟩
  · obtain ⟨e, e'⟩ := cut (Nat.zero_le _) hp; simp only [innerCut, Offsets.chartSmul, chartTranslate, e, e']
  · obtain ⟨e, e'⟩ := cut hj.le hp; simp only [innerCut, Offsets.chartSmul, chartTranslate, e, e']
private theorem stationary {A : ChainChart F} (B : ChainChart F)
    (hA : supWeightedNorm S δ (referenceFieldChain S V) A ≤ rL)
    (hB : IsStationaryAlong a S (referenceFieldChain S V) V A B) :
    complexFirstVariation a S (referenceFieldChain S V) (realChart A) (complexifyField V) B = 0 :=
  by
    let W := realChart A
    have hA' : complexSupWeightedNorm S δ (referenceFieldChain S V) W ≤ c := by
      rw [complexSupWeightedNorm_realChart]; exact hA.trans t.rL_le
    have h := t.bounds.analyticAt_total 3 ![W.re, W.im, B] ![1, Complex.I, 0]
      (by rw [complexSpan_line W, complexChartMove_zero]; exact hA')
    have hr := ComplexChartCoordinates.complexFirstVariation_real (S := S) a (referenceFieldChain S V) A B V
      (differentiableAt_move (W := W) B (fun Z => complexTotalOverTop a S (referenceFieldChain S V) Z
        (complexifyField V)) h)
    exact Complex.ext (hr.1.unique hB) hr.2
theorem complexFirstVariation_innerCut_eq_zero (A : ChainChart F) (hcut : supWeightedNorm S δ
    (referenceFieldChain S V) (cutTranslate Y Y' r P') ≤ rL) : complexFirstVariation a S
    (referenceFieldChain S V) (realChart (cutTranslate Y Y' r P')) (complexifyField V) (innerCut Y r A) = 0 := by
  have hodd' : Odd F'.blockSide := t.blockSide_eq ▸ t.odd_blockSide
  have hr := t.radius_ge; apply stationary t (innerCut Y r A) hcut
  exact FramedFirstVariation.firstVariationAcrossFrames_holds (ρ := r - 202) a t.blockSide_eq t.depth_eq
    t.odd_blockSide t.ambient t.ambient' t.agree (by omega) (by omega) _ P' _
    (innerCut Y' r (chartTranslate Y' Y A)) (cutTranslate_agree t _)
    (innerCut_agree t A) (supportedNear_innerCut t.odd_blockSide t.radius_ge A)
    (supportedNear_innerCut hodd' t.radius_ge _) (t.other.critical _)
theorem exists_isProjectedCut : ∃ (U : ChainChart F) (v : F.Site 0 → Fin 4 → imaginaryQuaternions),
      IsProjectedCut Kp Kg Cd δ C₀ s (Real.exp (-δ * ((r - 236 : ℕ) : ℝ) / 2)) S V Y Y' r P' U v := by
  have hC₀ := t.C₀_pos; have hKp := t.Kp_pos
  have hKg := t.Kg_pos; have hdel := t.delta_pos
  let M := nearConst δ C₀ * s
  have hM0 : 0 ≤ M := by
    have := t.s_pos
    unfold M nearConst; positivity
  have hM (y) : localNorm S' (referenceFieldChain S' V') P' (constOneWeights F') y ≤ nearConst δ C₀ * s := by
    refine (localNorm_le_supWeightedNorm _ _ P' hdel.le y).trans ?_; rw [nearConst, mul_assoc]
    exact mul_le_mul_of_nonneg_left (WeightedChartBound.sup_le t.other.weighted) (Real.exp_pos _).le
  have localBound := localNorm_cutTranslate_le t hM0 hM
  have hcut (y : F.Cell) := weightedNorm_of_local (S := S) (D := Cd) hdel _ _ (by positivity : 0 ≤ 11700 * M)
    (fun z _ => localBound z) y (le_trans (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith : -(2 * δ) ≤ -δ) (by positivity))) (t.sumExp y))
  obtain ⟨v, hs, hp⟩ := t.projection (cutTranslate Y Y' r P').fine
  set f := covariantDiff (referenceFieldChain S V 0)
    (GaugeMap.gaugeMap S V (referenceFieldChain S V 0) fun y i => (cutTranslate Y Y' r P').fine y i)
  have hK0 : 0 ≤ Kg * (11700 * M) := by positivity
  have hQ (z) (hz : z ∈ S) : cellL4 S f z ≤ Kg * (11700 * M) := by
    exact t.gaugeDiff _ _ (by positivity) (fun y _ =>
      (localNorm_baseOnlyChart_le _ _ y).trans (localBound y)) z hz
  have bound (y : F.Cell) (R : ℕ) (hz : ∀ z ∈ S, cellSupDist z y < R → cellL4 S f z = 0) :=
    (hp (fun x => -δ * (cellSupDist x y : ℝ)) δ 0 hdel.le t.delta_le
      (fun z z' => abs_neg_mul_cellSupDist_sub_le δ hdel.le y z z')).trans
        (mul_le_mul_of_nonneg_left (cellwiseL4Norm_le_of_vanish hdel.le hK0 f y hQ hz (t.sumExp y)) hKp.le)
  have hY := bound Y (r - 236) (fun z _ hz => cellL4_cutTranslate_eq_zero t t.other.mem_slice hz.le)
  refine ⟨chartMove (cutTranslate Y Y' r P') (baseOnlyChart v) (-1), v, ⟨rfl, ?_, ?_, ?_⟩⟩
  · have e : (chartMove (cutTranslate Y Y' r P') (baseOnlyChart v) (-1)).fine =
        fun x i => (cutTranslate Y Y' r P').fine x i - v x i := funext fun x => funext fun i => by
      simp only [chartMove, baseOnlyChart, neg_one_smul_imag, sub_eq_add_neg]
    exact e.symm ▸ hs
  · refine supWeightedNorm_le S δ _ _ _ fun y => (hcut y).trans_eq ?_; unfold M supConst; ring
  · refine hY.trans (le_of_eq ?_); simp only [formConst, gaugeDiffConst, M]; ring

/-- Test the unprojected difference against the reference Hessian. The
interior variation vanishes in both frames. On the remaining test, split
the exponential weight between the field and the remote support. -/
private theorem reference_diff {E : ℝ} (hE : E = Real.exp (-δ * ((r - 236 : ℕ) : ℝ) / 2))
    (hcut : supWeightedNorm S δ (referenceFieldChain S V) (cutTranslate Y Y' r P') ≤ supConst Cd δ C₀ * s)
    (hsz : supConst Cd δ C₀ * s ≤ rL) (A : ChainChart F) :
    let Rc := referenceFieldChain S V
    let w := classWeight F (fun x => -δ * (cellSupDist x Y : ℝ)) 0 0
    let D := chartMove P (cutTranslate Y Y' r P') (-1)
    |referenceSecondDeriv a S Rc V D A| ≤ (C * (2 * rL) * cutConst * BlockAverages.weightedNorm S Rc D w +
       CT * (tailConst Cd δ C₀ * s) * (Real.exp (3 * δ / 2) * E * cutConst)) *
        BlockAverages.weightedNorm S Rc A (invertedWeights w) := by
  intro Rc w D; let Pc := cutTranslate Y Y' r P'
  have hdel := t.delta_pos; have hodd := t.odd_blockSide
  let g := classWeight F (fun x => δ * (cellSupDist x Y : ℝ)) 0 0
  have hwg : invertedWeights w = g := by simp only [w, g, invertedWeights_classWeight, neg_mul, neg_neg]
  have hlipg (y y') : |(δ * (cellSupDist y Y : ℝ)) - (δ * (cellSupDist y' Y : ℝ))| ≤ δ * cellSupDist y y' :=
    abs_mul_cellSupDist_sub_le δ hdel.le Y y y'
  let Q := BlockAverages.weightedNorm S Rc A g
  have hs : supWeightedNorm S δ Rc Pc ≤ rL := hcut.trans hsz
  obtain ⟨J,hJ⟩ := t.taylorBounds.hessian
  have hsplit : referenceSecondDeriv a S Rc V D A =
      referenceSecondDeriv a S Rc V D (innerCut Y r A) + referenceSecondDeriv a S Rc V D (outerCut Y r A) := by
    simp only [Rc, hJ, ← map_add (J (chartValues S D))]; congr 1
    simpa only [chartValues_chartMove, one_smul] using
      (congrArg (chartValues S) (chartMove_innerCut_outerCut Y r A)).symm
  rw [hsplit, hwg, add_mul]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hP : complexSupWeightedNorm S δ Rc (realChart P) ≤ rL := by
      rw [complexSupWeightedNorm_realChart]; exact t.small
    have hPc : complexSupWeightedNorm S δ Rc (realChart Pc) ≤ rL := by
      rw [complexSupWeightedNorm_realChart]; exact hs
    have h := t.bounds.firstVariation_sub_le _ _ (hP.trans t.rL_le) (hPc.trans t.rL_le) _ 0 0
      (Or.inr (Or.inl rfl)) (abs_neg_mul_cellSupDist_sub_le δ hdel.le Y) (innerCut Y r A)
    rw [stationary t (innerCut Y r A) t.small (t.point.critical _), complexFirstVariation_innerCut_eq_zero t A hs,
      sub_zero, zero_sub, norm_neg, norm_real_sub, hwg] at h
    have hq : BlockAverages.weightedNorm S Rc (innerCut Y r A) g ≤ cutConst * Q :=
      CoordinateCutoffs.weightedNorm_chartSmul_le hodd S _ (tentCutoff_isCutoff hodd.pos Y _)
        A _ 0 hdel.le t.delta_le hlipg
    have hsize : complexSupWeightedNorm S δ Rc (realChart P) +
        complexSupWeightedNorm S δ Rc (realChart Pc) ≤ 2 * rL := by
      simpa only [two_mul] using add_le_add hP hPc
    have hr := Complex.abs_re_le_norm
      (complexReferenceSecondDeriv a S Rc V (complexChartSub (realChart P) (realChart Pc)) (innerCut Y r A))
    simp only [complexReferenceSecondDeriv, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at hr
    have hN := CoordinateSeminorms.weightedNorm_nonneg S Rc D w
    have hC := t.C_pos; have hrL := t.rL_pos
    refine (hr.trans h).trans ((mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsize hC.le) hN) hq (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _)
      (by positivity)).trans_eq ?_)
    change C * (2 * rL) * BlockAverages.weightedNorm S Rc D w * (cutConst * Q) =
      C * (2 * rL) * cutConst * BlockAverages.weightedNorm S Rc D w * Q
    ring
  · have hq : BlockAverages.weightedNorm S Rc (outerCut Y r A) g ≤ cutConst * Q :=
      CoordinateCutoffs.weightedNorm_chartSmul_le hodd S _ (IsCutoff.one_sub (tentCutoff_isCutoff hodd.pos Y _))
        A _ 0 hdel.le t.delta_le hlipg
    let u := classWeight F (fun x => -(δ / 2) * (cellSupDist x Y : ℝ)) 0 0
    have htail : BlockAverages.weightedNorm S Rc D u ≤ tailConst Cd δ C₀ * s := by
      have h1 := supWeightedNorm_chartMove_le S hodd.pos δ hdel.le Rc P Pc (-1)
      rw [abs_neg, abs_one, one_mul] at h1
      have hb := h1.trans (add_le_add (WeightedChartBound.sup_le t.point.weighted) hcut)
      have h0 := (supWeightedNorm_nonneg _ _ _ _).trans hb
      have hloc (z) := (localNorm_le_supWeightedNorm S Rc D hdel.le z).trans
        (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
      refine (weightedNorm_of_local (by positivity : 0 < δ / 2) _ _ (mul_nonneg (Real.exp_pos _).le h0)
        (fun z _ => hloc z) Y (D := Cd) ?_).trans (le_of_eq ?_)
      · simpa only [show 2 * (δ / 2) = δ by ring] using t.sumExp Y
      · unfold tailConst; ring
    have hfs := weightedNorm_half_of_vanish (S := S) (R := r - 236) hdel.le Rc (outerCut Y r A) Y
      (fun z _ hz => localNorm_outerCut_eq_zero hodd _ A t.radius_ge hz)
    rw [← hE] at hfs
    have hu : invertedWeights u = classWeight F (fun x => δ / 2 * (cellSupDist x Y : ℝ)) 0 0 := by
      simp only [u, invertedWeights_classWeight, neg_mul, neg_neg]
    have hl (z z') : |-(δ/2) * (cellSupDist z Y : ℝ) - -(δ/2) * (cellSupDist z' Y : ℝ)| ≤ δ * cellSupDist z z' :=
      (abs_neg_mul_cellSupDist_sub_le (δ/2) (by positivity) Y z z').trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h := t.taylorBounds.hessian_le _ 0 0 ⟨Or.inr (Or.inl rfl), hl⟩ D (outerCut Y r A); rw [hu] at h
    have hn := (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _).trans htail
    refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left htail t.CT_pos.le)
      (hfs.trans (mul_le_mul_of_nonneg_left hq (by rw [hE]; positivity)))
      (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _) (mul_nonneg t.CT_pos.le hn)).trans_eq ?_)
    unfold Q Rc; ring

/-- Only the linear Hessian estimate uses the gauge projection. No
control of the projected chart in the nonlinear neighborhood is needed. -/
theorem localNorm_diff_le_of_large (hsz : supConst Cd δ C₀ * s ≤ rL) {z : F.Cell} (hz : cellSupDist z Y ≤ 3) :
    localNorm S (referenceFieldChain S V) (chartMove P (chartTranslate Y Y' P') (-1))
        (constOneWeights F) z ≤ finalConst Kp Kg Cd δ C₀ H CT * s * Real.exp (-δ * ((r - 236 : ℕ) : ℝ) / 2) := by
  let R := referenceFieldChain S V
  let w := classWeight F (fun x => -δ * (cellSupDist x Y : ℝ)) 0 0
  let E := Real.exp (-δ * ((r - 236 : ℕ) : ℝ) / 2)
  have hdel := t.delta_pos
  have hφ := abs_neg_mul_cellSupDist_sub_le δ hdel.le Y
  obtain ⟨U, v, p⟩ := exists_isProjectedCut t
  let G := baseOnlyChart v
  let D := chartMove P (cutTranslate Y Y' r P') (-1)
  let Z := chartMove P U (-1)
  let N := BlockAverages.weightedNorm S R D w
  have hN : 0 ≤ N := CoordinateSeminorms.weightedNorm_nonneg _ _ _ _
  let g := formConst Kp Kg Cd δ C₀ * s * E
  have hG : BlockAverages.weightedNorm S R G w ≤ g := p.weightedNorm_le
  have hg := (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _).trans hG
  have he : D = chartMove Z G (-1) := by unfold D Z G; rw [p.eq_chartMove, ← chartMove_split]
  have hNZ : N ≤ BlockAverages.weightedNorm S R Z w + g := by
    have hw (j x) : 0 ≤ w j x := by
      unfold w; rw [CoordinateCutoffs.classWeight_zero]; exact (Real.exp_pos _).le
    unfold N; rw [he]
    have h := CoordinateSeminorms.weightedNorm_chartMove_le S R Z G (-1) _ hw
    rw [abs_neg, abs_one, one_mul] at h; exact h.trans (add_le_add le_rfl hG)
  have hs : GaugeMap.InGaugeSlice S V (R 0) Z.fine := by
    change ofChart P + (-1 : ℝ) • ofChart U ∈ gaugeSliceSubmodule S V (R 0)
    exact Submodule.add_mem _ (mem_gaugeSliceSubmodule.2 t.point.mem_slice)
      (Submodule.smul_mem _ _ (mem_gaugeSliceSubmodule.2 p.mem_slice))
  let B := CT * (tailConst Cd δ C₀ * s) * (Real.exp (3 * δ / 2) * E * cutConst)
  let k := C * (2 * rL) * cutConst
  have hC := t.C_pos; have hr := t.rL_pos
  have hCT := t.CT_pos; have hH := t.H_pos
  have hβ : 0 ≤ k * N + B + CT * g := by
    have hc₀ := t.C₀_pos; have hs₀ := t.s_pos
    unfold k B tailConst E cutConst supConst nearConst; positivity
  have hZ : BlockAverages.weightedNorm S R Z w ≤ H * (k * N + B + CT * g) := by
    refine t.reference _ 0 0 (Or.inr (Or.inl rfl)) hφ Z _ hβ hs (fun A _ => ?_)
    obtain ⟨J,hJ⟩ := t.taylorBounds.hessian
    have hsum : referenceSecondDeriv a S R V Z A =
        referenceSecondDeriv a S R V D A + referenceSecondDeriv a S R V G A := by
      unfold R; rw [he, hJ, hJ, hJ, chartValues_chartMove S Z G, neg_one_smul, ← sub_eq_add_neg, map_sub]
      exact (sub_add_cancel (J (chartValues S Z) (chartValues S A)) (J (chartValues S G) (chartValues S A))).symm
    rw [hsum, add_mul]
    have hG' := t.taylorBounds.hessian_le _ 0 0 ⟨Or.inr (Or.inl rfl), hφ⟩ G A
    exact (abs_add_le _ _).trans (add_le_add (reference_diff t (E := E) rfl p.supWeightedNorm_cut_le hsz A)
      (hG'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hCT.le)
        (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _))))
  have hD : N ≤ 2 * (H * (B + CT * g) + g) := by
    linarith only [hNZ, hZ, mul_le_mul_of_nonneg_right (show H * k ≤ 1/2 from t.small_lip) hN]
  refine (localNorm_diff_le t.odd_blockSide hdel.le t.radius_ge R P P' hz hD).trans_eq ?_
  unfold B g E finalConst; ring
end YangMills.Construction.BlockAverages.AgreeingPairs

namespace YangMills.Construction.BlockAverages
open AgreeingPairs CoordinateSeminorms ChartCoordinates SpanVariations ComplexFamilies TwistedTops Offsets
  CoordinateCutoffs in
theorem agreeingPairsComparison (hD : complexChartBoundsStatement) (hT : actionTaylorBoundStatement)
    (hProj : sliceDecompositionStatement) (hGd : gaugeMapDifferenceNearCellStatement)
    : agreeingPairsComparisonStatement := fun C₀ hC₀ a θ δ Ca₄ ha hθ hθ8 hdel hdel8 hCa₄ hEl => by
  obtain ⟨L₂,hD⟩ := hD
  obtain ⟨Ct,L₃,_,hT⟩ := hT a θ δ ha hθ.le hθ8 hdel hdel8
  obtain ⟨L₁, heL⟩ := hEl
  obtain ⟨cp, Kp, L₅, hcp, hKp, hPL⟩ := hProj
  obtain ⟨cg, Kg, L₆, hcg, hKg, hG'⟩ := hGd
  let Cd := CellDistanceSums.expCellCount (δ / 2)
  have hCd : 0 < Cd := CellDistanceSums.expCellCount_pos (half_pos hdel)
  refine ⟨L₁ + L₂ + L₃ + L₅ + L₆ + 3, fun L hL hLge₀ => ?_⟩
  obtain ⟨c₁, hc₁, he⟩ := heL L hL (by omega)
  obtain ⟨cB, C, hcB, hC, hB⟩ := hD L a θ δ hL (by omega) ha hθ.le hθ8 hdel hdel8
  obtain ⟨cT, CT, hcT, hCT, htL⟩ := hT L hL (by omega)
  let rL := min cB (1 / (4 * Ca₄ * C * cutConst))
  have hrL : 0 < rL := by unfold rL cutConst; positivity
  have hlip : Ca₄ * (C * (2 * rL) * cutConst) ≤ 1/2 := by
    have h : rL ≤ 1 / (4 * Ca₄ * C * cutConst) := min_le_right _ _
    rw [le_div_iff₀ (by unfold cutConst; positivity)] at h
    linarith
  set Ns := supConst Cd δ C₀ with hNsd
  have hNs0 : 0 ≤ Ns := by simp only [hNsd, supConst, nearConst]; positivity
  set e₀ : ℝ := rL / (Ns + C₀) with he₀; have he₀0 : 0 < e₀ := by positivity
  set KA := finalConst Kp Kg Cd δ C₀ Ca₄ CT with hKA
  have hKA0 : 0 < KA := by
    simp only [hKA, finalConst, tailConst, formConst, supConst, gaugeDiffConst, nearConst, cutConst]; positivity
  set s₀ : ℝ := min (min (min cB cT) e₀) (min (min cp cg) c₁) with hs₀
  refine ⟨s₀, KA, (by unfold s₀; positivity), hKA0, ?_⟩
  intro F F' m S S' hFL hFL' ht hamb hamb' hm hreg hreg' s V V' Y Y' r hs hsle hcold hcold' hr hagree U U' hU hU'
  have hLF₁ : Odd F.blockSide := hFL ▸ hL
  have hLeq : F'.blockSide = F.blockSide := hFL'.trans hFL.symm
  simp only [hs₀, le_min_iff] at hsle; obtain ⟨⟨⟨gB, gT⟩, g2⟩, ⟨g4, g5⟩, ge⟩ := hsle
  have hscale := (le_div_iff₀ (by positivity : 0 < Ns + C₀)).mp g2
  have hsz : Ns * s ≤ rL := by nlinarith [mul_pos hC₀ hs]
  have hsmall : supWeightedNorm S δ (referenceFieldChain S V) U ≤ rL :=
    (WeightedChartBound.sup_le hU.weighted).trans (by nlinarith [mul_nonneg hNs0 hs.le])
  have hcomp : ComparisonData a θ δ cB C C₀ Ca₄ Ct cT CT Kp Kg Cd rL s S S' V V' Y Y' r U U' := by
    exact {
      odd_blockSide := hLF₁, blockSide_eq := hLeq, depth_eq := ht, ambient := hamb, ambient' := hamb',
      delta_pos := hdel, delta_le := hdel8, C_pos := hC,
      C₀_pos := hC₀, CT_pos := hCT, Kp_pos := hKp, Kg_pos := hKg, s_pos := hs, rL_pos := hrL,
      H_pos := hCa₄, rL_le := min_le_left _ _,
      radius_ge := hr, agree := hagree,
      point := hU, small := hsmall, other := hU'
      bounds := hB F m S hFL hamb hm hreg s V hs gB hcold
      taylorBounds := htL F m S hFL hamb hm hreg s V hs gT hcold
      reference := he F m S hFL hamb hm hreg s V hs ge hcold, small_lip := hlip
      projection := fun u => by
        obtain ⟨u₁, _, hin, -, -, -, hb⟩ := hPL F m S hLF₁ (by omega) hamb hm hreg s V hs g4 hcold u
        exact ⟨fun x i => u x i - u₁ x i, by simpa only [sub_sub_cancel] using hin, hb⟩
      gaugeDiff := hG' F m S hLF₁ (by omega) hamb hm hreg s V hs g5 hcold
      sumExp := CellDistanceSums.sum_exp_neg_dist_le hdel S }
  have hE : Real.exp (-δ * ((r - 236 : ℕ) : ℝ) / 2) ≤ Real.exp (-δ * r / 4) := by
    apply Real.exp_le_exp.2; rw [Nat.cast_sub (by omega : 236 ≤ r)]
    have hr' : (1000 : ℝ) ≤ r := by exact_mod_cast hr
    norm_num; nlinarith
  intro z hz
  exact (localNorm_diff_le_of_large hcomp hsz hz).trans (mul_le_mul_of_nonneg_left hE (mul_nonneg hKA0.le hs.le))
end YangMills.Construction.BlockAverages
end
