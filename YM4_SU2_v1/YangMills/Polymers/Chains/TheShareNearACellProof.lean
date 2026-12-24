import YangMills.Minimizers.Chains.HomotopyFormulaProof
import YangMills.Polymers.Chains.ComparisonOfAgreeingPairsProof
import YangMills.Minimizers.Chains.ChainsAtTheSameOffsets
import YangMills.Polymers.Chains.AnalyticSharesOfAColdTopProof
import YangMills.Polymers.Chains.ChartOnComplexLines
open scoped Quaternion Classical
namespace YangMills.Construction.ChartCoordinates
open BlockAverages CoordinateSeminorms
variable {F : BlockFrame}
variable {S : Finset F.Cell} {R : F.FieldChain} {Y : F.Cell} {B : Finset (F.Site F.top × Fin 4)} {Ck : ℕ → ℝ}
theorem chartMove_chartMove_neg_one (A A₂ : ChainChart F) : chartMove A₂ (chartMove A A₂ (-1)) 1 = A := by
  apply chainChart_ext
  all_goals
    funext; simp only [chartMove, one_smul]; module
theorem value_gap_of_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ψ : ChainChart F → (F.Site F.top → Fin 4 → imaginaryQuaternions) → E} {U U₂ : ChainChart F}
    (hl : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsLocalRepresentation S R Y B Ck (chartMove U₂ (chartMove U U₂ (-1)) r) Ψ) :
    ‖Ψ U (fun _ _ => 0) - Ψ U₂ (fun _ _ => 0)‖ ≤ Ck 1 * localNorm S R (chartMove U U₂ (-1)) (oneSiteWeights F) Y := by
  -- Only the first derivative in the direction of the segment is needed.
  let D := chartMove U U₂ (-1)
  let A := fun _ : Fin 1 => D
  let f := fun t => Ψ (chartMove U₂ D t) 0
  let df := fun t => localIteratedDeriv Ψ (chartMove U₂ D t) A 0
  have hd (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f (df r) r := by
    let g := fun x : Fin 1 → ℝ => Ψ (chartShiftAlong (chartMove U₂ D r) A x) (topVariationAlong 0 x)
    let d := fun t : ℝ => (t - r) • (Pi.single (0 : Fin 1) (1 : ℝ))
    have hg : HasFDerivAt g (fderiv ℝ g 0) (d r) := by
      simpa only [show d r = 0 by simp [d]] using ((hl r hr).analyticAt A 0).differentiableAt.hasFDerivAt
    have hd' : HasDerivAt d (Pi.single 0 1) r := by
      simpa [d] using ((hasDerivAt_id' r).sub_const r).smul_const (Pi.single 0 1 : Fin 1 → ℝ)
    have he : g ∘ d = f := funext fun t => by
      have ht : topVariationAlong (F := F) 0 (d t) = 0 := by funext x i; simp [topVariationAlong]
      simp only [Function.comp_apply, g, ht]
      simp [d, f, A, chartShiftAlong, chartMove,
        Fin.sum_univ_one, add_assoc, ← add_smul, show r + (t - r) = t by ring]
    rw [← he]
    unfold df localIteratedDeriv; simpa only [iteratedFDeriv_one_apply] using hg.comp_hasDerivAt r hd'
  have bound (r) (hr : r ∈ Set.Ico (0 : ℝ) 1) : ‖df r‖ ≤ Ck 1 * localNorm S R D (oneSiteWeights F) Y := by
    simpa [df, A, Fin.prod_univ_one, localDirectionSize, topVariationNorm] using
      (hl r (Set.Ico_subset_Icc_self hr)).iteratedDeriv_le 1 A 0
  have gap := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun r hr => (hd r hr).hasDerivWithinAt) bound
  have hzero : chartMove U₂ D 0 = U₂ := by apply chainChart_ext <;> funext <;> simp [chartMove]
  unfold f at gap; rwa [hzero, show chartMove U₂ D 1 = U from chartMove_chartMove_neg_one U U₂] at gap
end YangMills.Construction.ChartCoordinates

namespace YangMills.Construction.FrameComparison
open BlockAverages BlockAverages.Offsets
variable {F F' : BlockFrame}
theorem siteAtOffset_mem_sitesOfCells_of_agree (hodd : Odd F.blockSide) (hL' : F'.blockSide = F.blockSide)
    (ht : F'.depth = F.depth) {S : Finset F.Cell} {S' : Finset F'.Cell} {Y : F.Cell} {Y' : F'.Cell}
    {r ρ j : ℕ} (hj : j ≤ F.top) (hρ : ρ + 2 ≤ r) (hbox : ∀ h, WithinRadius r h → Y + siteOfCoords F.top h ∈
    S → Y' + siteOfCoords F'.top h ∈ S') {p : Fin 4 → ℤ} (hp : WithinCellRadius F.blockSide F.top ρ j p)
    (hx : siteAtOffset j Y p ∈ sitesOfCells S j) : siteAtOffset j Y' p ∈ sitesOfCells S' j := by
  have hn : F'.top = F.top := congrArg Nat.succ ht
  obtain ⟨a, h, hh, he⟩ := centredCube_exists_remainder (hodd.pow (n := F.top - j)) p
  have eq {G : BlockFrame} (Z : G.Cell) (hL : G.blockSide = F.blockSide) (htop : G.top = F.top) :
      siteAtOffset j Z p = cellCentre j (Z + siteOfCoords G.top a) + siteOfCoords j h := by
    rw [siteAtOffset, cellCentre_add (F := G) j (htop ▸ hj), add_assoc, ← siteOfCoords_add, hL, htop]
    have e : p = (fun i => (F.blockSide : ℤ) ^ (F.top - j) * a i) + h :=
      funext fun i => by simpa only [Pi.add_apply, Nat.cast_pow] using he i
    rw [e]
  have hc := CoordinateSeminorms.enclosingCell_mem hodd hx
  rw [eq Y rfl rfl, CoordinateSeminorms.enclosingCell_cellCentre_add hodd _ h hh] at hc
  have hb (i) : |p i| ≤ (ρ : ℤ) * ((F.blockSide ^ (F.top - j) : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact AgreeingPairs.abs_le_of_withinCellRadius hodd.pos hj hp i
  have ha : WithinRadius r a := fun i => (PatchPoints.abs_cell_quotient_le hh he hb i).trans (by omega)
  rw [eq Y' hL' hn]; exact mem_sitesOfCells.2 ⟨_, hbox a ha hc, h, by rwa [hL', hn], rfl⟩
theorem sitesOfCellsAcrossFrames_holds :
  ∀ (F F' : BlockFrame) (S : Finset F.Cell) (S' : Finset F'.Cell) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r ρ j : ℕ), F'.blockSide = F.blockSide →
    F'.depth = F.depth → Odd F.blockSide → j ≤ F.top → AgreeOnBall S V S' V' Y Y' r → ρ + 2 ≤ r →
    ∀ p : Fin 4 → ℤ, WithinCellRadius F.blockSide F.top ρ j p →
      (siteAtOffset j Y p ∈ sitesOfCells S j ↔ siteAtOffset j Y' p ∈ sitesOfCells S' j) := fun F F' S S' V V' Y Y' r ρ j hL ht hodd hj hagree hρ p hp => by
  obtain ⟨-, -, hS, -⟩ := hagree
  have hn : F'.top = F.top := congrArg Nat.succ ht
  have hodd' : Odd F'.blockSide := hL ▸ hodd
  constructor
  · exact siteAtOffset_mem_sitesOfCells_of_agree hodd hL ht hj hρ (fun h hb => (hS h hb).1) hp
  · refine siteAtOffset_mem_sitesOfCells_of_agree hodd' hL.symm ht.symm (hn ▸ hj) hρ (fun h hb => (hS h hb).2) ?_
    rwa [hL, hn]
end YangMills.Construction.FrameComparison
noncomputable section
namespace YangMills.Construction.GaugeMapAcrossFrames
open BlockAverages BlockAverages.Offsets GaugeMap LatticeFractionalIntegration LatticePaths CellTransport
variable {F F' : BlockFrame}
section Matched
structure MatchedBoxes (S : Finset F.Cell) (S' : Finset F'.Cell) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top)
    (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop
    extends AgreeingPairs.AgreeOnBox S S' V V' Y Y' r where
  ambient : IsAdmissibleAmbient F
  radius_ge : 140 ≤ r
variable {S : Finset F.Cell} {S' : Finset F'.Cell} {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell}
  {Y' : F'.Cell} {r : ℕ}
theorem MatchedBoxes.cellScale_eq (t : MatchedBoxes S S' V V' Y Y' r) :
    (F'.blockSide : ℤ) ^ F'.top = (F.blockSide : ℤ) ^ F.top := by rw [t.blockSide_eq, t.toAgreeOnBox.toFramePairing.top_eq]
theorem MatchedBoxes.cellScale_pos (t : MatchedBoxes S S' V V' Y Y' r) : (0 : ℤ) < (F.blockSide : ℤ) ^ F.top :=
  pow_pos (show (0 : ℤ) < F.blockSide by exact_mod_cast t.blockSide_odd.pos) _
private theorem valMinAbs_siteAtOffset_eq (t : MatchedBoxes S S' V V' Y Y' r) {p g : Fin 4 → ℤ}
    (hp : ∀ i, |p i| ≤ 30 * (F.blockSide : ℤ) ^ F.top) (hg : ∀ i, |g i| ≤ 40) (i : Fin 4) :
    ((siteAtOffset 0 Y p - cellCentre 0 (Y + siteOfCoords F.top g) : F.Site 0) i).valMinAbs =
    ((siteAtOffset 0 Y' p - cellCentre 0 (Y' + siteOfCoords F'.top g) : F'.Site 0) i).valMinAbs := by
  refine AgreeingPairs.valMinAbs_siteAtOffset_eq t.toAgreeOnBox (p := p) (g := g) i ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_of_pos t.cellScale_pos]
  have hr : (70 : ℤ) ≤ r := by have := t.radius_ge; omega
  linarith only [hp i, mul_le_mul_of_nonneg_left (hg i) t.cellScale_pos.le,
    mul_le_mul_of_nonneg_right hr t.cellScale_pos.le]
theorem MatchedBoxes.withinRadius_of_small (t : MatchedBoxes S S' V V' Y Y' r) {g : Lattice4} (hg : WithinRadius 40 g) :
    WithinRadius r g := fun i => (hg i).trans (by exact_mod_cast (show 40 ≤ r from le_trans (by decide) t.radius_ge))
-- Comparison of local frames
theorem MatchedBoxes.inner {d : ℤ} (t : MatchedBoxes S S' V V' Y Y' r) {p : Lattice4}
    (hd : d ≤ 40) (hp : ∀ i, |p i| ≤ d * (F.blockSide : ℤ) ^ F.top) :
    IsInnerOffset F.blockSide F.top r 0 p := fun i => by
  rw [pow_zero, one_mul]
  exact (hp i).trans (mul_le_mul_of_nonneg_right (by have := t.radius_ge; omega) t.cellScale_pos.le)
theorem cellPartition_eq (t : MatchedBoxes S S' V V' Y Y' r) {p g : Fin 4 → ℤ}
    (hp : ∀ i, |p i| ≤ 30 * (F.blockSide : ℤ) ^ F.top) (hg : ∀ i, |g i| ≤ 40) :
    cellPartition S (siteAtOffset 0 Y p) (Y + siteOfCoords F.top g) =
      cellPartition S' (siteAtOffset 0 Y' p) (Y' + siteOfCoords F'.top g) := by
  obtain ⟨_, -, -, -, weights⟩ := AgreeingPairs.partition_at_innerOffset t.toAgreeOnBox (t.inner (d := 30) (by decide) hp)
  exact (weights g (t.withinRadius_of_small hg)).1
theorem cellPartition_eq_zero_of_far {G : BlockFrame} (hodd : Odd G.blockSide) {S₁ : Finset G.Cell} (Y : G.Cell)
    {p : Fin 4 → ℤ} (hp : ∀ i, |p i| ≤ 30 * (G.blockSide : ℤ) ^ G.top) {y : G.Cell}
    (hd : ¬ cellSupDist y Y ≤ 40) : cellPartition S₁ (siteAtOffset 0 Y p) y = 0 := by
  apply LocalPartition.cellPartition_eq_zero_of_cellCutoff_eq_zero; by_contra hn
  have hy := PatchPoints.cellSupDist_le_one_of_cellCutoff hodd hn; rw [BlockLines.cellSupDist_comm] at hy
  have hc := PatchPoints.cellSupDist_enclosingCell_offset_le hodd (j := 0) Y 30 (a := p) fun i => by
    have hN : (0 : ℤ) < (G.blockSide : ℤ) ^ G.top := pow_pos (by exact_mod_cast hodd.pos) _
    simp only [Nat.cast_ofNat, Nat.sub_zero]
    have := hp i; omega
  exact hd ((BlockAverages.PatchLocality.cellSupDist_triangle y _ Y).trans ((Nat.add_le_add hy hc).trans (by decide)))
theorem closedOrthant_eq (t : MatchedBoxes S S' V V' Y Y' r) {g : Fin 4 → ℤ} (hg : ∀ i, |g i| ≤ 40) :
    closedOrthant S (Y + siteOfCoords F.top g) = closedOrthant S' (Y' + siteOfCoords F'.top g) := by
  apply BlockAverages.PatchLocality.closedOrthant_eq_of_agree t.mem_iff
  exact fun i => (add_le_add (hg i) le_rfl).trans (by have := t.radius_ge; omega)
theorem cellTransport_eq (t : MatchedBoxes S S' V V' Y Y' r) {g o : Fin 4 → ℤ} (hg : ∀ i, |g i| ≤ 40)
    (ho : ∀ i, |o i| ≤ 40) : cellTransport S V (Y + siteOfCoords F.top g) (Y + siteOfCoords F.top o) =
      cellTransport S' V' (Y' + siteOfCoords F'.top g) (Y' + siteOfCoords F'.top o) := by
  have hr := t.radius_ge
  have hd : ∀ i, |o i - g i| ≤ (r : ℤ) + 1 := fun i => (abs_sub _ _).trans ((add_le_add (ho i) (hg i)).trans (by omega))
  unfold cellTransport
  rw [← closedOrthant_eq t hg, AgreeingPairs.cellDisplacement_eq_of_withinRadius (Y := Y) t.extent_cond hd,
    AgreeingPairs.cellDisplacement_eq_of_withinRadius (Y := Y') t.extent_cond' hd]
  apply ChartCoordinates.pathHolonomy_congr_of_offset_edges V V' Y Y' (P := WithinRadius r)
    (fun v i hv hw => t.links_eq (v, i) ⟨hv, hw⟩)
  refine AgreeingPairs.axisPath_withinRadius (t.withinRadius_of_small ho) fun i => ?_
  have he := abs_le.mp (abs_closedOrthant_le_one S (Y + siteOfCoords F.top g) i); have hg' := abs_le.mp (hg i)
  simp only [Pi.add_apply, Pi.sub_apply, abs_le]; omega
-- Comparison of patches
structure MatchedRestrictions (S : Finset F.Cell) (S' : Finset F'.Cell) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) (R : F.GaugeField 0) (R' : F'.GaugeField 0)
    (u : F.Site 0 → Fin 4 → ℍ[ℝ]) (u' : F'.Site 0 → Fin 4 → ℍ[ℝ]) : Prop where
  boxes : MatchedBoxes S S' V V' Y Y' r
  reference_eq : ∀ (p : Fin 4 → ℤ) (i : Fin 4), (∀ l, |p l| ≤ 30 * (F.blockSide : ℤ) ^ F.top) →
    R (siteAtOffset 0 Y p) i = R' (siteAtOffset 0 Y' p) i
  form_eq : ∀ (p : Fin 4 → ℤ) (i : Fin 4), (∀ l, |p l| ≤ 30 * (F.blockSide : ℤ) ^ F.top) →
    u (siteAtOffset 0 Y p) i = u' (siteAtOffset 0 Y' p) i
variable {R : F.GaugeField 0} {R' : F'.GaugeField 0} {u : F.Site 0 → Fin 4 → ℍ[ℝ]} {u' : F'.Site 0 → Fin 4 → ℍ[ℝ]}
theorem frameChange_eq (t : MatchedRestrictions S S' V V' Y Y' r R R' u u') {p g : Fin 4 → ℤ}
    (hg : ∀ i, |g i| ≤ 40) (hp : ∀ i, |p i| ≤ 30 * (F.blockSide : ℤ) ^ F.top) :
    frameChange S V (Y + siteOfCoords F.top g) (siteAtOffset 0 Y p) =
      frameChange S' V' (Y' + siteOfCoords F'.top g) (siteAtOffset 0 Y' p) := by
  have tl := t.boxes; have hodd := tl.blockSide_odd
  have hp' (i) : |p i| ≤ 30 * (F'.blockSide : ℤ) ^ F'.top := tl.cellScale_eq.symm ▸ hp i
  unfold frameChange; congr 1
  refine AnalyticChart.sum_eq_by_offsets (d := 40) (le_trans (by decide) tl.radius_ge) tl.extent_cond tl.extent_cond'
    (fun o ho => tl.mem_iff o (tl.withinRadius_of_small ho)) _ _ (fun y _ hd => ?_) (fun y _ hd => ?_) fun o ho hoS => ?_
  · simp only [transportVector]; simp [cellPartition_eq_zero_of_far (S₁ := S) hodd Y hp hd]
  · simp only [transportVector]
    simp [cellPartition_eq_zero_of_far (S₁ := S') (tl.blockSide_eq ▸ hodd) Y' hp' hd]
  · simp only [transportVector]
    rw [cellPartition_eq tl hp ho, cellTransport_eq tl hg ho]
    unfold siteAtOffset
    rw [AgreeingPairs.leadingFrame_eq_of_innerOffset tl.toAgreeOnBox
      (tl.inner (d := 30) (by decide) hp) (tl.withinRadius_of_small ho)]
theorem cellSideLength_eq (t : MatchedBoxes S S' V V' Y Y' r) : cellSideLength F' = cellSideLength F := t.cellScale_eq
def patchDisplacement (N : ℤ) (e g x : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => N * g i + e i * (x i - (N - 1) / 2)
theorem patchSite_eq_siteAtOffset {G : BlockFrame} (S₁ : Finset G.Cell) (Y : G.Cell) (g x : Fin 4 → ℤ) :
    patchSite S₁ (Y + siteOfCoords G.top g) x =
      siteAtOffset 0 Y (patchDisplacement (cellSideLength G) (closedOrthant S₁ (Y + siteOfCoords G.top g)) g x) := by
  unfold patchSite siteAtOffset
  rw [cellCentre_add 0 (Nat.zero_le _), add_assoc, ← _root_.YangMills.Construction.BlockAverages.siteOfCoords_add]
  suffices e : (fun i => (G.blockSide : ℤ) ^ (G.top - 0) * g i) +
      (fun i => closedOrthant S₁ (Y + siteOfCoords G.top g) i * (x i - (cellSideLength G - 1) / 2)) =
      patchDisplacement (cellSideLength G) (closedOrthant S₁ (Y + siteOfCoords G.top g)) g x by rw [e]
  · funext i; simp [patchDisplacement, cellSideLength]
theorem localForm_eq (t : MatchedRestrictions S S' V V' Y Y' r R R' u u') {g : Fin 4 → ℤ} (hg : ∀ i, |g i| ≤ 5)
    {x : Lattice4} {i : Fin 4} (hx : x ∈ patchDomain S (Y + siteOfCoords F.top g))
    (hx' : x + basisVector i ∈ patchDomain S (Y + siteOfCoords F.top g)) :
    localForm S V R (Y + siteOfCoords F.top g) u x i = localForm S' V' R' (Y' + siteOfCoords F'.top g) u' x i := by
  have hg40 (i) : |g i| ≤ 40 := (hg i).trans (by decide)
  have hsign := closedOrthant_eq t.boxes hg40
  have hcs := cellSideLength_eq t.boxes
  have hN : 0 < cellSideLength F := t.boxes.cellScale_pos
  set e := closedOrthant S (Y + siteOfCoords F.top g) with he
  have hoff {w : Lattice4} (hw : w ∈ patchDomain S (Y + siteOfCoords F.top g)) (l : Fin 4) :
      |patchDisplacement (cellSideLength F) e g w l| ≤ 30 * cellSideLength F := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos hN]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hg l) hN.le)
      (mul_le_of_le_one_left (abs_nonneg _) (show |e l| ≤ 1 from abs_closedOrthant_le_one S _ l))).trans ?_
    have := PatchPoints.patchDomain_coord_bounds hw l
    rw [add_comm, ← le_sub_iff_add_le, abs_le]; omega
  have hs1 := patchSite_eq_siteAtOffset S Y g x
  have hs2 := patchSite_eq_siteAtOffset S Y g (x + basisVector i)
  have hs1' := patchSite_eq_siteAtOffset S' Y' g x
  have hs2' := patchSite_eq_siteAtOffset S' Y' g (x + basisVector i); rw [← hsign, hcs] at hs1' hs2'
  rw [← he] at hs1 hs2
  set p₁ := patchDisplacement (cellSideLength F) e g x with hp₁
  set p₂ := patchDisplacement (cellSideLength F) e g (x + basisVector i) with hp₂
  have hb1 : ∀ l, |p₁ l| ≤ 30 * (F.blockSide : ℤ) ^ F.top := hoff hx
  have hb2 : ∀ l, |p₂ l| ≤ 30 * (F.blockSide : ℤ) ^ F.top := hoff hx'; unfold localForm
  simp only; rw [hs1, hs2, hs1', hs2', frameChange_eq t hg40 hb1, ← hsign, ← he]
  if hc : e i = 1 then rw [if_pos hc, if_pos hc, t.form_eq p₁ i hb1] else ?neg
  · rw [if_neg hc, if_neg hc, t.reference_eq p₂ i hb2, t.form_eq p₂ i hb2]
-- Comparison of potentials
theorem localPotential_eq (t : MatchedRestrictions S S' V V' Y Y' r R R' u u') {g : Fin 4 → ℤ} (hg : ∀ i, |g i| ≤ 5)
    {x : Lattice4} (hx : x ∈ patchDomain S (Y + siteOfCoords F.top g)) :
    localPotential S V R (Y + siteOfCoords F.top g) u x =
      localPotential S' V' R' (Y' + siteOfCoords F'.top g) u' x := by
  obtain ⟨a, ha, _⟩ := (Finset.mem_filter.1 hx).2
  have hfill := BondShares.patchDomain_isFilledToward_of_corners
    (S := S) (z := Y + siteOfCoords F.top g) ⟨a, ha⟩ t.boxes.blockSide_odd.pos
  unfold localPotential
  rw [cellSideLength_eq t.boxes, StaircaseHomotopy.randomPathMean_eq_sum hfill _ _ hx,
    StaircaseHomotopy.randomPathMean_eq_sum hfill _ _ hx]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.1 hb; rw [localForm_eq t hg (Finset.mem_product.1 hx₁).1 hx₂]
theorem localPotentialMean_eq (t : MatchedRestrictions S S' V V' Y Y' r R R' u u') {g : Fin 4 → ℤ}
    (hg : ∀ i, |g i| ≤ 5) (hz : Y + siteOfCoords F.top g ∈ S) : localPotentialMean S V R (Y + siteOfCoords F.top g) u =
      localPotentialMean S' V' R' (Y' + siteOfCoords F'.top g) u' := by
  unfold localPotentialMean cellOffsets; rw [cellSideLength_eq t.boxes]
  refine congrArg (fun q : ℍ[ℝ] => (1 / (cellSideLength F : ℝ) ^ 4) • q) ?_
  exact Finset.sum_congr rfl fun x hx =>
    localPotential_eq t hg (BondShares.mem_patchDomain_of_mem_cellOffsets hz t.boxes.blockSide_odd.pos hx)
theorem patchChart_eq (t : MatchedRestrictions S S' V V' Y Y' r R R' u u') {p g : Fin 4 → ℤ} (hg : ∀ i, |g i| ≤ 40)
    (hp : ∀ i, |p i| ≤ 30 * (F.blockSide : ℤ) ^ F.top) : patchChart S (Y + siteOfCoords F.top g) (siteAtOffset 0 Y p) =
      patchChart S' (Y' + siteOfCoords F'.top g) (siteAtOffset 0 Y' p) := funext fun i => by
  unfold patchChart
  rw [valMinAbs_siteAtOffset_eq t.boxes hp hg i, cellSideLength_eq t.boxes, closedOrthant_eq t.boxes hg]
private theorem centralOffset_le (t : MatchedBoxes S S' V V' Y Y' r) {p : Lattice4}
    (hp : p ∈ centredCube (F.blockSide ^ F.top)) (i : Fin 4) : |p i| ≤ 30 * (F.blockSide : ℤ) ^ F.top := by
  have h := centredCube_mem_abs.1 hp i; rw [Nat.cast_pow] at h
  have := t.cellScale_pos; omega
theorem gluedPotential_eq (t : MatchedRestrictions S S' V V' Y Y' r R R' u u') {p : Fin 4 → ℤ}
    (hp : p ∈ centredCube (F.blockSide ^ F.top)) (hY : Y ∈ S) :
    gluedPotential S V R u (siteAtOffset 0 Y p) = gluedPotential S' V' R' u' (siteAtOffset 0 Y' p) := by
  have tl := t.boxes; have hodd := tl.blockSide_odd
  have hp30 := centralOffset_le tl hp
  have hp30' (i) : |p i| ≤ 30 * (F'.blockSide : ℤ) ^ F'.top := tl.cellScale_eq.symm ▸ hp30 i
  refine AnalyticChart.sum_eq_by_offsets (d := 40) (le_trans (by decide) tl.radius_ge) tl.extent_cond tl.extent_cond'
    (fun o ho => tl.mem_iff o (tl.withinRadius_of_small ho)) _ _ (fun y _ hd => ?_) (fun y _ hd => ?_) fun o ho hoS => ?_
  · rw [cellPartition_eq_zero_of_far (S₁ := S) hodd Y hp30 hd, zero_smul]
  · rw [cellPartition_eq_zero_of_far (S₁ := S') (tl.blockSide_eq ▸ hodd) Y' hp30' hd, zero_smul]
  · rw [← cellPartition_eq tl hp30 ho]
    by_cases h0 : cellPartition S (siteAtOffset 0 Y p) (Y + siteOfCoords F.top o) = 0
    · rw [h0, zero_smul, zero_smul]
    · have hnear : cellSupDist (enclosingCell (siteAtOffset 0 Y p)) (Y + siteOfCoords F.top o) ≤ 1 :=
        PatchPoints.cellSupDist_le_one_of_cellCutoff hodd (fun hc => h0 (by simp [cellPartition, hc]))
      unfold siteAtOffset at hnear
      rw [BlockLines.enclosingCell_cellCentre_add hodd (j := 0) Y p hp, BlockLines.cellSupDist_comm] at hnear
      have ho5 (i) : |o i| ≤ 5 := by
        have h := (PatchLocality.abs_cellDisplacement_le (z := Y) (y := Y + siteOfCoords F.top o) i)
        rw [AnalyticChart.displacement_of_withinRadius tl.extent_cond Y (tl.withinRadius_of_small ho)] at h
        exact h.trans (by exact_mod_cast (hnear.trans (by decide : 1 ≤ 5)))
      suffices hin : patchChart S (Y + siteOfCoords F.top o) (siteAtOffset 0 Y p) ∈
          patchDomain S (Y + siteOfCoords F.top o) by rw [frameChange_eq t ho hp30, ← patchChart_eq t ho hp30,
            localPotential_eq t ho5 hin, localPotentialMean_eq t ho5 hoS]
      exact PatchPoints.patchChart_mem_patchDomain tl.ambient hodd hY (hnear.trans (by decide)) hp
-- Comparison of gauge maps
theorem gaugeMap_eq (t : MatchedRestrictions S S' V V' Y Y' r R R' u u') {p : Lattice4}
    (hp : p ∈ centredCube (F.blockSide ^ F.top)) (hs : siteAtOffset 0 Y p ∈ sitesOfCells S 0) :
    gaugeMap S V R u (siteAtOffset 0 Y p) = gaugeMap S' V' R' u' (siteAtOffset 0 Y' p) := by
  have tl := t.boxes; have hodd := tl.blockSide_odd
  have hcs := cellSideLength_eq tl
  have hY : Y ∈ S := (BlockLines.enclosingCell_cellCentre_add hodd (j := 0) Y p hp) ▸
    BlockLines.enclosingCell_mem hodd hs
  have hY' : Y' ∈ S' := by
    have hz := tl.mem_iff 0 (by intro i; simp)
    simpa only [siteOfCoords_zero, add_zero] using hz.mp (by rwa [siteOfCoords_zero, add_zero])
  have h0 (i) : |(0 : Lattice4) i| ≤ 40 := by simp
  have hsign : closedOrthant S Y = closedOrthant S' Y' := by
    simpa only [siteOfCoords_zero, add_zero] using closedOrthant_eq tl h0
  -- At any offset in the central cell the three ingredients agree simultaneously.
  let matchAt (x : F.Site 0) (x' : F'.Site 0) := gluedPotential S V R u x = gluedPotential S' V' R' u' x' ∧
    frameChange S V Y x = frameChange S' V' Y' x' ∧ interiorBump x Y = interiorBump x' Y'
  have hmatch (q : Lattice4) (hq : q ∈ centredCube (F.blockSide ^ F.top)) :
      matchAt (siteAtOffset 0 Y q) (siteAtOffset 0 Y' q) := by
    refine ⟨gluedPotential_eq t hq hY, ?_, ?_⟩
    · simpa only [siteOfCoords_zero, add_zero] using frameChange_eq t (p := q) h0 (centralOffset_le tl hq)
    · refine Finset.prod_congr rfl fun i _ => ?_
      have e := valMinAbs_siteAtOffset_eq tl (p := q) (centralOffset_le tl hq) h0 i
      simp only [siteOfCoords_zero, add_zero] at e; rw [e, hcs]
  have hpatch (x) (hx : x ∈ cellOffsets F) : matchAt (patchSite S Y x) (patchSite S' Y' x) := by
    unfold patchSite
    rw [← hsign, hcs]; exact hmatch _ (CellBumps.signed_offset_mem_centredCube S hodd Y x hx)
  have hoff : cellOffsets F' = cellOffsets F := by unfold cellOffsets; rw [hcs]
  obtain ⟨hg, hf, hi⟩ := hmatch p hp
  have hmean : frameCellMean S V Y (gluedPotential S V R u) = frameCellMean S' V' Y' (gluedPotential S' V' R' u') := by
    unfold frameCellMean; rw [hoff, hcs]; congr 1
    refine Finset.sum_congr rfl fun x hx => ?_; rw [(hpatch x hx).1, (hpatch x hx).2.1]
  have hbump : normalizedBump S (siteAtOffset 0 Y p) Y = normalizedBump S' (siteAtOffset 0 Y' p) Y' := by
    unfold normalizedBump
    have hsum := Finset.sum_congr (rfl : cellOffsets F = cellOffsets F) fun x hx => (hpatch x hx).2.2
    rw [hi, hoff, hcs, hsum]
  have hp' : p ∈ centredCube (F'.blockSide ^ F'.top) := by rwa [tl.blockSide_eq, tl.toAgreeOnBox.toFramePairing.top_eq]
  change gluedPotential S V R u (siteAtOffset 0 Y p) - cellBumpSection S V (fun y => frameCellMean S V y
    (gluedPotential S V R u)) (siteAtOffset 0 Y p) = gluedPotential S' V' R' u' (siteAtOffset 0 Y' p) -
    cellBumpSection S' V' (fun y => frameCellMean S' V' y (gluedPotential S' V' R' u')) (siteAtOffset 0 Y' p)
  unfold siteAtOffset at hg hbump hf ⊢
  rw [CellBumps.cellBumpSection_cellCentre_add S V hodd _ Y hY p hp,
    CellBumps.cellBumpSection_cellCentre_add S' V' (tl.blockSide_eq ▸ hodd) _ Y' hY' p hp', hg, hbump, hf, hmean]
end Matched
theorem gaugeMapAcrossFrames {r ρ : ℕ} {S : Finset F.Cell} {S' : Finset F'.Cell}
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell}
    (hL : F'.blockSide = F.blockSide) (ht : F'.depth = F.depth) (hodd : Odd F.blockSide)
    (hamb : IsAdmissibleAmbient F) (hagree : AgreeOnBall S V S' V' Y Y' r) (hρ30 : 30 ≤ ρ) (hρ : ρ + 110 ≤ r) :
    ∀ (u : F.Site 0 → Fin 4 → ℍ[ℝ]) (u' : F'.Site 0 → Fin 4 → ℍ[ℝ]),
      (∀ (p : Fin 4 → ℤ) (i : Fin 4), WithinCellRadius F.blockSide F.top ρ 0 p →
        u (siteAtOffset 0 Y p) i = u' (siteAtOffset 0 Y' p) i) →
      ∀ q : Fin 4 → ℤ, WithinCellRadius F.blockSide F.top (ρ - 30) 0 q → siteAtOffset 0 Y q ∈ sitesOfCells S 0 →
        GaugeMap.gaugeMap S V (referenceFieldChain S V 0) u (siteAtOffset 0 Y q) =
          GaugeMap.gaugeMap S' V' (referenceFieldChain S' V' 0) u' (siteAtOffset 0 Y' q) := by
  intro u u' hu q hq hqS
  set N : ℤ := (F.blockSide : ℤ) ^ F.top with hN; have hN0 : 0 < N := pow_pos (by exact_mod_cast hodd.pos) _
  have hn : F'.top = F.top := congrArg Nat.succ ht; have hNe : (F'.blockSide : ℤ) ^ F'.top = N := by rw [hL, hn]
  obtain ⟨o, h, hh, he⟩ := centredCube_exists_remainder (hodd.pow (n := F.top)) q
  have hqe : q = (fun i => N * o i) + h := funext fun i => by simpa only [hN, Nat.cast_pow, Pi.add_apply] using he i
  have hob2 : ∀ i, |o i| ≤ ((ρ - 30 : ℕ) : ℤ) :=
    PatchPoints.abs_cell_quotient_le hh he (fun i => by simpa only [pow_zero, one_mul, Nat.cast_pow] using hq i)
  set r₂ : ℕ := r - (ρ - 30) with hr₂; have hr₂140 : 140 ≤ r₂ := by omega
  set cY : F.Cell := Y + siteOfCoords F.top o with hcY
  set cY' : F'.Cell := Y' + siteOfCoords F'.top o with hcY'
  have hag : AgreeOnBall S V S' V' cY cY' r₂ :=
    AnalyticChart.agreeOnBall_shift hagree fun i => by have := hob2 i; omega
  have shift {G : BlockFrame} (Z : G.Cell) (hZ : (G.blockSide : ℤ) ^ G.top = N) (p : Lattice4) :
      siteAtOffset 0 (Z + siteOfCoords G.top o) p = siteAtOffset 0 Z ((fun i => N * o i) + p) := by
    unfold siteAtOffset; rw [cellCentre_add 0 (Nat.zero_le _), BlockAverages.siteOfCoords_add, add_assoc]
    simp only [Nat.sub_zero, hZ]
  have hat : ∀ p : Lattice4, siteAtOffset 0 cY p = siteAtOffset 0 Y ((fun i => N * o i) + p) := shift Y rfl
  have hat' : ∀ p : Lattice4, siteAtOffset 0 cY' p = siteAtOffset 0 Y' ((fun i => N * o i) + p) := shift Y' hNe
  have tl : MatchedBoxes S S' V V' cY cY' r₂ := ⟨AgreeingPairs.agreeOnBox_of_ball hL ht hodd hag, hamb, hr₂140⟩
  have tR : MatchedRestrictions S S' V V' cY cY' r₂ (referenceFieldChain S V 0) (referenceFieldChain S' V' 0) u u' := by
    refine ⟨tl, fun p i hp => ?_, fun p i hp => ?_⟩
    · refine tl.toAgreeOnBox.reference (j := 0) (p := p) (i := i) (Nat.succ_pos F.depth) (tl.inner (d := 30) (by decide) hp)
        (tl.inner (d := 31) (by decide) fun l => ?_)
      simp only [Pi.add_apply]
      exact (abs_add_le _ _).trans (by
        have hs : |(Pi.single i (1 : ℤ) : Lattice4) l| ≤ 1 := PatchLocality.abs_basisVector_le i l
        linarith [hp l, (show (1 : ℤ) ≤ (F.blockSide : ℤ) ^ F.top by change 1 ≤ N; omega)])
    · rw [hat, hat']; refine hu _ i fun l => ?_
      rw [pow_zero, one_mul]; have h1 : |p l| ≤ 30 * N := hp l
      simp only [Pi.add_apply]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hN0]
      have h3 : N * |o l| ≤ N * ((ρ - 30 : ℕ) : ℤ) := mul_le_mul_of_nonneg_left (hob2 l) hN0.le
      have h4 : ((ρ - 30 : ℕ) : ℤ) = (ρ : ℤ) - 30 := by omega
      rw [h4] at h3; show _ ≤ (ρ : ℤ) * (F.blockSide : ℤ) ^ F.top
      rw [← hN]; nlinarith
  have hq1 : siteAtOffset 0 Y q = siteAtOffset 0 cY h := by rw [hat, ← hqe]
  rw [hq1, show siteAtOffset 0 Y' q = siteAtOffset 0 cY' h by rw [hat', ← hqe]]
  exact gaugeMap_eq tR hh (by rw [← hq1]; exact hqS)
end YangMills.Construction.GaugeMapAcrossFrames

namespace YangMills.Construction.CellShare
open scoped Matrix.Norms.L2Operator
open Metric Filter
open BlockAverages BlockAverages.ChartCoordinates LowerShare ReferenceShare ComplexTopFit NearbyCellTerms ComplexLineChart
  BlockLines CellSpans ComplexLevels ComplexDifferences ComplexCells CellNormBounds CellContexts Analytic
variable {F : BlockFrame} {S : Finset F.Cell} {Y : F.Cell} {R : F.FieldChain} {V : F.GaugeField F.top}
-- Top
theorem isBoundedHolomorphicExtension_sum {ι κ : Type} [Fintype ι] {T : Finset κ} {f : κ → (ι → ℝ) → ℝ}
    {g : κ → (ι → ℂ) → ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (wt : κ → ℝ) (hw : ∀ b, 0 ≤ wt b) (h : ∀ b ∈ T,
    IsBoundedHolomorphicExtension Complex.ofRealCLM (f b) (g b) ρ M) : IsBoundedHolomorphicExtension Complex.ofRealCLM
    (fun t => ∑ b ∈ T, wt b * f b t) (fun ζ => ∑ b ∈ T, (wt b : ℂ) * g b ζ) ρ ((∑ b ∈ T, wt b) * M) := by
  refine ⟨hρ, fun ζ hζ => ?_, fun ζ hζ => ?_, fun t ht => ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun b hb => analyticAt_const.mul ((h b hb).analyticOnNhd ζ hζ)
  · refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw b)]
    exact mul_le_mul_of_nonneg_left ((h b hb).norm_le ζ hζ) (hw b)
  · simp only [Complex.ofRealCLM_apply]; push_cast; refine Finset.sum_congr rfl fun b hb => ?_
    have := (h b hb).agrees_real t ht; simp only [Complex.ofRealCLM_apply] at this; rw [this]

def NearTop (S : Finset F.Cell) (Y : F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top) (c : ℝ) : Prop :=
  ∀ b ∈ topBondsMeetingCell S Y, ‖ofUnit (V b.1 b.2 *
    (polarUnit (_root_.YangMills.Construction.BlockAverages.contourAverage (R F.depth) b))⁻¹) - 1‖ ≤ 2 * c

theorem mem_innerBonds_cellBall_of_mem_topBondsMeetingCell (hodd : Odd F.blockSide) {b : F.Site (F.depth + 1) × Fin 4}
    (hb : b ∈ topBondsMeetingCell S Y) : b ∈ innerBonds (cellBall S Y 1) (F.depth + 1) := by
  obtain ⟨hS, hY⟩ := Finset.mem_filter.1 hb
  refine BlockLines.mem_innerBonds_cellBall_of_endpoint hodd le_rfl hS ?_
  simpa only [PotentialMeans.enclosingCell_self] using hY
theorem exists_isBoundedHolomorphicExtension_topInChart (hodd : Odd F.blockSide)
    {a c C₀ s : ℝ} (ha : 0 ≤ a) (hc0 : 0 < c) (ctx : CellNormBounds.CellHypotheses S Y R C₀ s (2 * c))
    (hv : NearTop S Y R V c) {U : ChainChart F} (hU : localNorm S R U (oneSiteWeights F) Y ≤ c)
    {k : ℕ} (A : Fin k → ChainChart F) (e : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions) (w : Fin k → ℝ)
    (hw : ∀ l, 0 ≤ w l) {ρ : ℝ} (hρ : 0 < ρ)
    (hbud : ρ * ∑ l, w l * localDirectionSize S R (topBondsMeetingCell S Y) Y (A l) (e l) ≤ c) :
    ∃ g, IsBoundedHolomorphicExtension Complex.ofRealCLM (fun t : Fin k → ℝ => topRestriction a S R V Y
      (chartShiftAlong U A (fun l => w l * t l)) (topVariationAlong e (fun l => w l * t l))) g ρ
        (8 * a * (((32 * hullBondCount F.blockSide + 2) * (2 * c)) ^ 2)) := by
  let q l := localDirectionSize S R (topBondsMeetingCell S Y) Y (A l) (e l)
  have hnear (l) : localNorm S R (A l) (oneSiteWeights F) Y ≤ q l :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hext (b) (hb : b ∈ topBondsMeetingCell S Y) : IsBoundedHolomorphicExtension Complex.ofRealCLM (fun t : Fin k → ℝ =>
      gaugedBlockFit (chartField R (chartShiftAlong U A (fun l => w l * t l)) F.depth)
        (chartGauge R (chartShiftAlong U A (fun l => w l * t l)) (F.depth + 1))
        (rotatedField (topVariationAlong e (fun l => w l * t l)) V) b)
      (complexTopFit R V b U A w (fun l => e l b.1 b.2)) ρ ((((32 * hullBondCount F.blockSide + 2) * (2 * c)) ^ 2)) := by
    have hbD := mem_innerBonds_cellBall_of_mem_topBondsMeetingCell hodd hb
    refine isBoundedHolomorphicExtension_gaugedBlockFit hodd ctx hbD (hv b hb) hc0
      U A e _ (fun l => rfl) w q hw hρ hbud hU hnear (fun l => ?_)
    exact (Finset.single_le_sum (f := fun b : F.Site F.top × Fin 4 => ‖e l b.1 b.2‖)
      (fun _ _ => norm_nonneg _) hb).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hs := isBoundedHolomorphicExtension_sum (T := topBondsMeetingCell S Y) hρ (fun b => a * bondWeight Y b)
    (fun b => mul_nonneg ha (bondWeight_nonneg Y b)) hext
  have hM : 0 ≤ (((32 * hullBondCount F.blockSide + 2) * (2 * c)) ^ 2) := sq_nonneg _
  have hc : ∑ b ∈ topBondsMeetingCell S Y, a * bondWeight Y b ≤ 8 * a := by
    rw [← Finset.mul_sum]
    have h1 : ∑ b ∈ topBondsMeetingCell S Y, bondWeight Y b ≤ (topBondsMeetingCell S Y).card • (1 : ℝ) :=
      Finset.sum_le_card_nsmul _ _ _ fun b _ => bondWeight_le_one Y b
    have h2 : ((topBondsMeetingCell S Y).card : ℝ) ≤ 8 := by exact_mod_cast AgreeingPairShares.card_topBondsMeetingCell_le S Y
    rw [nsmul_eq_mul, mul_one] at h1; nlinarith
  refine ⟨fun ζ => ∑ b ∈ topBondsMeetingCell S Y, ((a * bondWeight Y b : ℝ) : ℂ) *
    complexTopFit R V b U A w (fun l => e l b.1 b.2) ζ, ?_⟩
  simp only [topRestriction_eq_sum_topBondsMeetingCell]
  exact ⟨hs.radius_pos, hs.analyticOnNhd, fun x hx => (hs.norm_le x hx).trans (mul_le_mul_of_nonneg_right hc hM),
    hs.agrees_real⟩
open ComplexifiedQuaternions CellFirstVariation
def shareScale (L : ℕ) (a : ℝ) : ℝ := 4 * (81 * (plaquetteConstant + |a| * 9) + 8 * a * (32 * hullBondCount L + 2) ^ 2)

def shareDerivativeBound (L : ℕ) (a : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  cauchyHalvingConstant n * (shareScale L a * c ^ 2) / (c / ((n : ℝ) + 1)) ^ n

section Estimates
variable (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) {a c C₀ s : ℝ} (ha : 0 ≤ a)
  (hc : 0 < c) (ctx : ∀ z, CellNormBounds.CellHypotheses S z R C₀ s (2 * c)) (hv : NearTop S Y R V c)
  {U : ChainChart F} (hU : localNorm S R U (oneSiteWeights F) Y ≤ c)
include hamb hodd ha hc ctx hv hU

theorem share_extension {m : ℕ} (A : Fin m → ChainChart F) (e : Fin m → F.Site F.top → Fin 4 → imaginaryQuaternions)
    (w : Fin m → ℝ) (hw : ∀ l, 0 ≤ w l) {ρ : ℝ} (hρ : 0 < ρ) (hbud : ρ * ∑ l, w l * localDirectionSize S R
    (topBondsMeetingCell S Y) Y (A l) (e l) ≤ c) : ∃ g, IsBoundedHolomorphicExtension Complex.ofRealCLM
    (fun t : Fin m → ℝ => localCellShare a S R V Y (chartShiftAlong U A (fun l => w l * t l))
    (topVariationAlong e (fun l => w l * t l))) g ρ (shareScale F.blockSide a * c ^ 2) := by
  obtain ⟨g,hg⟩ := exists_isBoundedHolomorphicExtension_topInChart hodd ha hc (ctx Y) hv hU A e w hw hρ hbud
  let scale (ζ : Fin m → ℂ) := fun l => (w l : ℂ) * ζ l
  have hsz (ζ) (hζ : ζ ∈ ball (0 : Fin m → ℂ) ρ) : spanLocalNorm S R U A (scale ζ) Y ≤ 2 * c := by
    exact ComplexLineChart.spanLocalNorm_on_ball hU A w (fun l => localDirectionSize S R (topBondsMeetingCell S Y) Y
      (A l) (e l)) hw hρ hbud (fun l => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hζ
  refine ⟨fun ζ => lowerExtension a S Y R (spanChart U A (scale ζ)) V + g ζ, hρ, ?_, ?_, ?_⟩
  · intro ζ hζ
    have hs : AnalyticAt ℂ scale ζ :=
      analyticAt_pi_iff.2 fun i => analyticAt_const.mul (analyticAt_pi_iff.1 analyticAt_id i)
    exact ((analyticAt_lowerExtension_spanChart hodd a V ctx U A (hsz ζ hζ)).comp hs).add (hg.analyticOnNhd ζ hζ)
  · intro ζ hζ
    refine (norm_add_le _ _).trans ((add_le_add (norm_lowerExtension_le hodd a V ctx U A (hsz ζ hζ))
      (hg.norm_le ζ hζ)).trans ?_)
    unfold shareScale; exact le_of_eq (by ring)
  · intro t ht; have ht' := hg.agrees_real t ht; simp only [Complex.ofRealCLM_apply] at ht' ⊢
    have hsc : spanChart U A (scale (complexifyCLM t)) = realChart (chartShiftAlong U A (fun l => w l * t l)) :=
      ComplexLineChart.complexLineChart_complexify U A w t
    rw [cellShareInChart_eq_lowerShareInChart_add_topShareInChart, Complex.ofReal_add, hsc, ht']
    congr 1; exact ofReal_lowerSlice_eq_lowerExtension hodd a V _

theorem share_representation :
    IsLocalRepresentation S R Y (topBondsMeetingCell S Y) (fun n => shareDerivativeBound F.blockSide a n c) U
      (localCellShare a S R V Y) :=
  let sub := BlockLines.innerBonds_mono (BlockLines.cellBall_subset S Y 1)
  localRepresentation_of_extension Complex.ofRealCLM Complex.reCLM (fun x => by simp) (fun x => by simp) hc
    (fun U' U'' v h => share_congr_near (S := S) (U := U') (U' := U'') hodd a R V Y
      ⟨fun b hb => h.1 b (sub 0 hb), fun j hj c hc => h.2 j hj c (sub (j + 1) hc)⟩ v)
    (fun _ A e => share_extension hamb hodd ha hc ctx hv hU A e)
end Estimates

private theorem bound_nonneg (L : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (n : ℕ) :
    0 ≤ shareDerivativeBound L a n c := by
  have := cauchyHalvingConstant_pos n
  unfold shareDerivativeBound shareScale plaquetteConstant; positivity

private theorem bound_scale_one (L : ℕ) (a : ℝ) {K d : ℝ} (hK : 0 < K) (hd : 0 < d) :
    shareDerivativeBound L a 1 (K * d) = shareDerivativeBound L a 1 K * d := by
  unfold shareDerivativeBound; rw [pow_one, pow_one]; field_simp

theorem cellShareIsLocal (hbd : referenceBoundsStatement)
    : cellShareIsLocalStatement := by
  intro a ha; obtain ⟨C, L1, hC, hctx⟩ := cellHypotheses_of_referenceBounds hbd
  obtain ⟨C', c', L2, hC', hc', hb⟩ := hbd; refine ⟨max (max L1 L2) 5, fun L hL hge => ?_⟩
  obtain ⟨⟨g1, g2⟩, g5⟩ := (max_le_iff.mp hge).imp max_le_iff.mp id
  obtain ⟨c₀, y₀, hc₀, hy₀, hcx⟩ := hctx L hL g1 g5
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL.pos

  let K := 26 * C + C' + 1
  have hK : 0 < K := by unfold K; positivity
  let D := shareDerivativeBound L a; let Ck := fun n => D n (y₀ / 2) + (D 0 K + D 1 K)
  have hfixed (n) : 0 ≤ D n (y₀ / 2) := bound_nonneg L ha.le (by positivity) n
  have hk (n) : 0 ≤ D n K := bound_nonneg L ha.le hK n
  have hCk (n) : 0 ≤ Ck n := add_nonneg (hfixed n) (add_nonneg (hk 0) (hk 1))
  let cD := min (min c₀ c') (y₀ / (4 * K)); have hcD : 0 < cD := lt_min (lt_min hc₀ hc') (by positivity)
  have d1 : cD ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : cD ≤ c' := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : cD * (4 * K) ≤ y₀ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨cD, Ck, hcD, hCk, fun F m S hFL hamb hm hreg s V hs hsc hcold U Y hU => ?_⟩
  subst hFL; have hodd : Odd F.blockSide := hL
  obtain ⟨R, hRv⟩ : ∃ R : F.FieldChain, R = referenceFieldChain S V := ⟨_, rfl⟩
  unfold LocalShareEstimates; rw [← hRv] at hU ⊢
  by_cases hY : Y ∈ S
  swap
  · have hz : localCellShare a S R V Y = fun _ _ => 0 := funext fun U' => funext fun v =>
      BlockAverages.MinimalCellShareSum.gaugedCellShare_of_not_mem hodd hY _ _
    have empty (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) :
        IsLocalRepresentation S R Y (topBondsMeetingCell S Y) q U (localCellShare a S R V Y) := by
      rw [hz]; refine ⟨fun _ _ _ _ => rfl, fun A e => analyticAt_const, fun n A e => ?_⟩
      simpa [localIteratedDeriv] using mul_nonneg (hq n) (Finset.prod_nonneg fun l _ =>
        localDirectionSize_nonneg S R (topBondsMeetingCell S Y) Y (A l) (e l))
    refine ⟨empty Ck hCk, fun r hr _ => ⟨?_, empty _ (fun n => ?_)⟩⟩
    · simpa [hz] using mul_nonneg (hCk 0) (sq_nonneg r)
    · split_ifs
      · exact mul_nonneg hr (hCk 1)
      · exact hCk n
  have hnY := hU hY
  obtain ⟨-, -, -, b4, -, -⟩ := hb F m S hodd (by omega) hamb hm hreg s V hs (hsc.trans d2) hcold
  rw [← hRv] at b4
  let d := s + localNorm S R U (oneSiteWeights F) Y
  have hu : 0 ≤ localNorm S R U (oneSiteWeights F) Y := Real.sqrt_nonneg _
  have hd : 0 < d := add_pos_of_pos_of_nonneg hs hu
  have hd₂ : d ≤ 2 * cD := by unfold d; linarith
  have hUK : localNorm S R U (oneSiteWeights F) Y ≤ K * d := by
    exact (le_add_of_nonneg_left hs.le).trans (le_mul_of_one_le_left hd.le (by unfold K; linarith))
  have hKd : K * d ≤ y₀ / 2 := by linarith [mul_le_mul_of_nonneg_left hd₂ hK.le]
  have hsmall : 26 * C * s ≤ K * d := mul_le_mul (by unfold K; linarith) (le_add_of_nonneg_right hu) hs.le hK.le
  have hsource : C' * s ≤ K * d := mul_le_mul (by unfold K; linarith) (le_add_of_nonneg_right hu) hs.le hK.le
  have ctx (r : ℝ) (hlo : K * d ≤ r) (hi : r ≤ y₀ / 2) (z : F.Cell) : CellNormBounds.CellHypotheses S z R C s (2 * r) :=
    hRv.symm ▸ hcx F m S rfl hamb hm hreg s V hs (hsc.trans d1) hcold z _ (by linarith) (by linarith)
  have hv (r : ℝ) (hlo : K * d ≤ r) : NearTop S Y R V r := by
    intro b hb
    have h4 : unitDeviation (referenceDefect R F.depth b) ≤ C' * s := by simpa using b4 b ((Finset.mem_filter.1 hb).1)
    have hr : R (F.depth + 1) = V := by rw [hRv]; exact Function.update_self _ _ _
    rw [CellContexts.norm_ofUnit_sub_one]; unfold referenceDefect at h4
    rw [hr] at h4; exact h4.trans (by linarith)
  have fixedTop := hv _ hKd; have fixedU := hUK.trans hKd
  have uniform := share_representation hamb hodd ha.le (by positivity : 0 < y₀ / 2) (ctx _ hKd le_rfl) fixedTop fixedU
  have scaled := share_representation hamb hodd ha.le (mul_pos hK hd) (ctx _ le_rfl hKd) (hv _ le_rfl) hUK
  have fixedRep : IsLocalRepresentation S R Y (topBondsMeetingCell S Y) Ck U (localCellShare a S R V Y) :=
    ⟨uniform.congr_of_agree, fun A e => uniform.analyticAt A e, fun n A e =>
      (uniform.iteratedDeriv_le n A e).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (add_nonneg (hk 0) (hk 1)))
          (Finset.prod_nonneg fun l _ => localDirectionSize_nonneg _ _ _ _ _ _))⟩
  refine ⟨fixedRep, fun r hr hbound => ⟨?_, ?_⟩⟩
  · let A : Fin 0 → ChainChart F := Fin.elim0
    let e : Fin 0 → F.Site F.top → Fin 4 → imaginaryQuaternions := Fin.elim0
    have h := scaled.iteratedDeriv_le 0 A e
    simp only [localIteratedDeriv, iteratedFDeriv_zero_apply, chartShiftAlong, topVariationAlong,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Real.norm_eq_abs, Finset.prod_empty, mul_one] at h
    have e₀ : shareDerivativeBound F.blockSide a 0 (K * d) = D 0 K * d ^ 2 := by unfold D shareDerivativeBound; ring
    rw [e₀] at h
    have h₀ : D 0 K ≤ Ck 0 := by unfold Ck; linarith [hfixed 0, hk 1]
    exact h.trans (mul_le_mul h₀ (pow_le_pow_left₀ hd.le (hbound hY) _) (sq_nonneg _) (hCk 0))
  · refine ⟨fixedRep.congr_of_agree, fun A e => fixedRep.analyticAt A e, fun n A e => ?_⟩
    by_cases hn : n = 1
    · subst n; have h := scaled.iteratedDeriv_le 1 A e; rw [bound_scale_one _ _ hK hd] at h
      have h₁ : D 1 K ≤ Ck 1 := by unfold Ck; linarith [hfixed 1, hk 0]
      simp only [if_pos rfl, mul_comm r (Ck 1)]
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul h₁ (hbound hY) hd.le (hCk 1))
        (Finset.prod_nonneg fun l _ => localDirectionSize_nonneg _ _ _ _ _ _))
    · simpa only [if_neg hn] using fixedRep.iteratedDeriv_le n A e
end YangMills.Construction.CellShare
end
