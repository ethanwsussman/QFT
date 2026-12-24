import YangMills.Polymers.Bounds.SumOfTheWeightsAboutACell
import YangMills.Polymers.Frames.SumOfTheSharesProof
import YangMills.Minimizers.IntegerSegmentPrimitives
import YangMills.Minimizers.Defects.TreeGaugeOfAField
import YangMills.Minimizers.Chains.WeightsUpTheLevels
import YangMills.Minimizers.ActionsNearTheFlatField
section
namespace YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
open YangMills.Construction.BlockAverages
theorem SharedEstimates.re_expUnit (w : imaginaryQuaternions) :
    ((expUnit w : UnitQuaternion) : Quaternion ℝ).re = Real.cos ‖w‖ := GaugeFixing.re_coe_expUnit w
section
open scoped Classical
variable {F : BlockFrame}
def extendByZero {j : ℕ} {B : Finset (F.Site j × Fin 4)} (A : ↥B → imaginaryQuaternions) :
    F.Site j → Fin 4 → imaginaryQuaternions :=
  fun y i => if h : (y, i) ∈ B then A ⟨(y, i), h⟩ else 0
def formComposition {E : Type} {j : ℕ} (B : Finset (F.Site j × Fin 4)) (G : F.GaugeField j → E)
    (W : F.GaugeField j) (A : ↥B → imaginaryQuaternions) : E := G (leftTranslate (extendByZero A) W)
theorem leftTranslate_analytic {j : ℕ} (B : Finset (F.Site j × Fin 4)) (W : F.GaugeField j) :
    RunningCouplingSlope.IsAnalyticFieldFamily
      (fun A : ↥B → imaginaryQuaternions => leftTranslate (extendByZero A) W) 0 := by
  intro x i
  have hA : AnalyticAt ℝ (fun A : ↥B → imaginaryQuaternions => extendByZero A x i) 0 := by
    unfold extendByZero; split_ifs with h
    · exact ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ↥B → imaginaryQuaternions) (F := imaginaryQuaternions)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥B => imaginaryQuaternions) ⟨(x, i), h⟩) 0
    · exact analyticAt_const
  exact (analyticAt_expUnit_of_analyticAt hA).mul analyticAt_const
def singleBondForm {j : ℕ} {B : Finset (F.Site j × Fin 4)} (b : ↥B) (X : imaginaryQuaternions) :
    ↥B → imaginaryQuaternions := Pi.single b X
def FormCompositionJet : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : BlockFrame) (j : ℕ)
    (B : Finset (F.Site j × Fin 4)) (G : F.GaugeField j → E) (W : F.GaugeField j),
    ContDiffThreeAlongBonds G W → ContDiffAt ℝ 3 (formComposition B G W) 0 ∧
    (∀ (k : ℕ) (c : Fin k → ↥B) (X : Fin k → imaginaryQuaternions), k ≤ 3 →
      iteratedFDeriv ℝ k (formComposition B G W) 0 (fun l => singleBondForm (c l) (X l)) =
        bondDeriv G W (fun l => (c l).1) X) ∧
    ∀ (k : ℕ) (e : (Fin k → ↥B) → ℝ), k ≤ 3 → (∀ c, 0 ≤ e c) →
      (∀ (c : Fin k → ↥B) (X : Fin k → imaginaryQuaternions), AreUnitVectors X →
        ‖bondDeriv G W (fun l => (c l).1) X‖ ≤ e c) →
      ∀ Z : Fin k → ↥B → imaginaryQuaternions,
        ‖iteratedFDeriv ℝ k (formComposition B G W) 0 Z‖ ≤ ∑ c : Fin k → ↥B, e c * ∏ l, ‖Z l (c l)‖
end

theorem blocksCoverLowerLevel : BlocksCoverLowerLevel := fun _ hL hs x =>
  mem_sitesOfCells_of_all_cells hL (mem_finiteCells_of_pos_extent hs) x
variable {F : BlockFrame}
theorem FlatResponseSums.siteSupDist_comm {j : ℕ} (x y : F.Site j) : siteSupDist x y = siteSupDist y x :=
  LumpContours.FrameDistance.supDist_comm x y

theorem siteSupDist_cellCentre_depth (hL : 0 < F.blockSide) (w w' : F.Cell) :
    siteSupDist (cellCentre F.depth w) (cellCentre F.depth w') = F.blockSide * cellSupDist w w' := by
  simpa only [siteSupDist, F.top_sub_depth, pow_one] using supDistance_cellCentre F.depth_le_top hL w w'

theorem blockSide_mul_cellSupDist_le_add (hL : 0 < F.blockSide) (w w' : F.Cell) (x x' : F.Site F.depth) {A B : ℕ}
    (hx : siteSupDist x (cellCentre F.depth w) ≤ A) (hx' : siteSupDist x' (cellCentre F.depth w') ≤ B) :
    F.blockSide * cellSupDist w w' ≤ siteSupDist x x' + A + B := by
  have hscale := siteSupDist_cellCentre_depth hL w w'
  have h1 := LumpContours.FrameDistance.supDist_triangle (cellCentre F.depth w) x (cellCentre F.depth w')
  rw [LumpContours.FrameDistance.supDist_comm (cellCentre F.depth w) x] at h1
  change siteSupDist (cellCentre F.depth w) (cellCentre F.depth w') ≤
    siteSupDist x (cellCentre F.depth w) + siteSupDist x (cellCentre F.depth w') at h1
  have h2 := LumpContours.FrameDistance.supDist_triangle x x' (cellCentre F.depth w')
  change siteSupDist x (cellCentre F.depth w') ≤ siteSupDist x x' + siteSupDist x' (cellCentre F.depth w') at h2
  omega
theorem siteSupDist_enclosingCentre_le_half (hL : Odd F.blockSide) {j : ℕ} (x : F.Site j) :
    siteSupDist x (cellCentre j (enclosingCell x)) ≤ (F.blockSide ^ (F.top - j) - 1) / 2 := by
  obtain ⟨u, hu, e⟩ := exists_offset_from_enclosingCell hL x
  nth_rw 1 [e]
  refine siteSupDist_add_coords_le _ u fun i => ?_
  have hi := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hu) i)
  have hLp := pow_pos hL.pos (F.top - j); rw [abs_le]
  constructor <;> omega
theorem blockSide_mul_cellSupDist_enclosingCell_le_pred (hL : Odd F.blockSide) (x x' : F.Site F.depth) :
    F.blockSide * cellSupDist (enclosingCell x) (enclosingCell x') ≤ siteSupDist x x' + (F.blockSide - 1) :=
  (blockSide_mul_cellSupDist_le_add hL.pos _ _ x x' (siteSupDist_enclosingCentre_le_half hL x)
    (siteSupDist_enclosingCentre_le_half hL x')).trans (by rw [F.top_sub_depth,pow_one]; omega)
theorem blockSide_mul_cellSupDist_enclosingCell_le (hL : Odd F.blockSide) (x x' : F.Site F.depth) :
    F.blockSide * cellSupDist (enclosingCell x) (enclosingCell x') ≤ siteSupDist x x' + F.blockSide :=
  (blockSide_mul_cellSupDist_enclosingCell_le_pred hL x x').trans (Nat.add_le_add_left (Nat.sub_le _ _) _)

private def sideIntervalCount (h : ℤ) : ℤ := (h - 8192) / 16384
private def intervalIndex (h o : ℤ) : ℤ :=
  if (o - 8193) / 16384 < sideIntervalCount h - 1 then (o - 8193) / 16384 else sideIntervalCount h - 1
private def intervalLower (h o : ℤ) : ℤ := 8193 + intervalIndex h o * 16384
private def intervalUpper (h o : ℤ) : ℤ :=
  if (o - 8193) / 16384 < sideIntervalCount h - 1 then 8192 + (intervalIndex h o + 1) * 16384 else h
private def lowerEnd (h o : ℤ) : ℤ :=
  if |o| ≤ 8192 then -8192 else if 0 < o then intervalLower h o else -intervalUpper h (-o)
private def upperEnd (h o : ℤ) : ℤ :=
  if |o| ≤ 8192 then 8192 else if 0 < o then intervalUpper h o else -intervalLower h (-o)
theorem lumpGridExists (L : ℕ) (hL : 2 ^ 16 ≤ L) : Nonempty (LumpContours.LumpGrid L) := by
  have hh : 32767 ≤ ((L : ℤ) - 1) / 2 := by omega
  refine ⟨⟨lowerEnd (((L : ℤ) - 1) / 2), upperEnd (((L : ℤ) - 1) / 2), ?_, ?_, ?_, ?_⟩⟩
  all_goals generalize he : ((L : ℤ) - 1) / 2 = h at *
  · intro o ho; simp only [lowerEnd, upperEnd, intervalLower, intervalUpper, intervalIndex, sideIntervalCount]
    split_ifs <;> simp only [abs_le, not_and_or, not_le] at * <;> omega
  · intro o o' ho h1 h2
    simp only [lowerEnd, upperEnd, intervalLower, intervalUpper, intervalIndex, sideIntervalCount] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> simp only [abs_le, not_and_or, not_le] at * <;> first | omega | simp
  · intro o ho
    simp only [lowerEnd, upperEnd, intervalLower, intervalUpper, intervalIndex, sideIntervalCount]; norm_num
    split_ifs <;> simp only [abs_le, not_and_or, not_le] at * <;> omega
  · intro o ho; simp only [lowerEnd, upperEnd, abs_neg, neg_neg]
    split_ifs <;> simp only [abs_le, not_and_or, not_le] at * <;> first | rfl | omega

namespace TwoTopLabels

def cellIndex (L : ℕ) (z : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => (z i + ((L : ℤ) - 1) / 2) / L
def cellRemainder (L : ℕ) (z : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => z i - (L : ℤ) * cellIndex L z i

theorem cellRemainder_mem_centredCube {L : ℕ} (hL : Odd L) (z : Fin 4 → ℤ) : cellRemainder L z ∈ centredCube L :=
  centredCube_mem_abs.2 fun i => OddRadixDigits.quotient_residual_bound hL (z i)

theorem mul_abs_cellIndex_le {L : ℕ} (hL : Odd L) (z : Fin 4 → ℤ) (i : Fin 4) :
    (L : ℤ) * |cellIndex L z i| ≤ |z i| + L := by
  have hr := centredCube_mem_abs.1 (cellRemainder_mem_centredCube hL z) i
  have he : (L : ℤ) * cellIndex L z i = z i - cellRemainder L z i := by unfold cellRemainder; ring
  have habs : |(L : ℤ) * cellIndex L z i| = (L : ℤ) * |cellIndex L z i| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  rw [← habs, he]; exact (abs_sub _ _).trans (add_le_add le_rfl (by omega))

theorem cellCentre_add_siteOfCoords_eq (Y : F.Cell) (z : Fin 4 → ℤ) :
    (cellCentre F.depth Y + siteOfCoords F.depth z : F.Site F.depth) = cellCentre F.depth
    (Y + siteOfCoords F.top (cellIndex F.blockSide z)) + siteOfCoords F.depth (cellRemainder F.blockSide z) := by
  rw [cellCentre_add F.depth F.depth_le_top Y (cellIndex F.blockSide z), add_assoc, ← siteOfCoords_add]
  congr 2; funext l
  simp only [F.top_sub_depth, pow_one, Pi.add_apply, cellRemainder]; ring
end TwoTopLabels

theorem SmallFrames.cellCentre_zero {j : ℕ} : (cellCentre j (0 : F.Cell) : F.Site j) = 0 := funext fun i => by
  simp [cellCentre, siteOfCoords, siteCoords]

namespace SiteCellDistance
open TwoTopLabels

theorem enclosingCell_siteOfCoords (hL : Odd F.blockSide) (o : Fin 4 → ℤ) :
    enclosingCell (siteOfCoords (F := F) F.depth o) = siteOfCoords F.top (cellIndex F.blockSide o) := by
  have he := cellCentre_add_siteOfCoords_eq (0 : F.Cell) o
  rw [SmallFrames.cellCentre_zero, zero_add, zero_add] at he
  rw [he]; apply BlockLines.enclosingCell_cellCentre_add hL
  rw [F.top_sub_depth, pow_one]; exact cellRemainder_mem_centredCube hL o

theorem enclosingCell_refineSite (hL : Odd F.blockSide) (y : F.Cell) : enclosingCell (refineSite y) = y := by
  simpa only [BlockAverages.siteOfCoords_zero, add_zero, PotentialMeans.enclosingCell_self] using
    BlockLines.enclosingCell_refineSite_add hL (j := F.depth) (Nat.lt_succ_self _) y
      (BlockAverages.centredCube_origin hL.pos)

theorem siteSupDist_le_blockSide (hL : Odd F.blockSide) (x y : F.Site F.depth) :
    (siteSupDist x y : ℝ) ≤ (F.blockSide : ℝ) * ((siteSupDist (enclosingCell x) (enclosingCell y) : ℝ) + 1) := by
  let c (x : F.Site F.depth) := cellCentre F.depth (enclosingCell x)
  have near (x : F.Site F.depth) : LumpContours.supDist x (c x) ≤ F.blockSide / 2 := by
    have h := siteSupDist_enclosingCentre_le_half hL x
    rw [F.top_sub_depth, pow_one] at h; exact h.trans (by omega)
  have h₁ := LumpContours.FrameDistance.supDist_triangle x (c x) y
  have h₂ := LumpContours.FrameDistance.supDist_triangle (c x) (c y) y
  rw [LumpContours.FrameDistance.supDist_comm (c y) y] at h₂
  have h : LumpContours.supDist x y ≤ LumpContours.supDist (c x) (c y) + F.blockSide := by
    have hx := near x
    have hy := near y; omega
  change siteSupDist x y ≤ siteSupDist (cellCentre F.depth (enclosingCell x)) (cellCentre F.depth (enclosingCell y)) + F.blockSide at h
  rw [siteSupDist_cellCentre_depth hL.pos (enclosingCell x) (enclosingCell y)] at h
  change siteSupDist x y ≤ F.blockSide * siteSupDist (enclosingCell x) (enclosingCell y) + F.blockSide at h
  rw [mul_add, mul_one]; exact_mod_cast h
end SiteCellDistance
end
end YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.RunningCouplingSlope
open BlockAverages GaugeFixing
variable {α : Type}
open AxialIntegration in
/-- The axial tree connects each site to the origin by at most four segments. -/
theorem abs_sub_le_of_tree_moves (L : ℕ) (u : (Fin 4 → ℤ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ o i, o ∈ centredCube L → o + Pi.single i 1 ∈ centredCube L → (∀ l, i < l → o l = 0) →
      |u (o + Pi.single i 1) - u o| ≤ M) (o : Fin 4 → ℤ) (ho : o ∈ centredCube L) :
    |u o - u 0| ≤ 4 * L * M := by
  let A (v : Fin 4 → ℤ) (i : Fin 4) := u (v + axisVec i 1) - u v
  have step (k : Fin 4) : segmentSum (fun s => A (leadingCoords o k.val + axisVec k s) k) (o k) =
        u (leadingCoords o (k.val + 1)) - u (leadingCoords o k.val) := by
    have e := segmentSum_telescope (fun s => u (leadingCoords o k.val + axisVec k s)) (o k)
    simp only [axisVec_zero, add_zero] at e
    rw [leadingCoords_succ, ← e]; simp only [A, add_assoc, axisVec_add]
  have e : latticePathSum A o = u o - u 0 := by
    unfold latticePathSum; simp_rw [step]
    have e := Finset.sum_range_sub (fun i => u (leadingCoords o i)) 4; rw [← Fin.sum_univ_eq_sum_range] at e
    simpa [leadingCoords_four, show leadingCoords o 0 = 0 by funext j; simp [leadingCoords]] using e
  rw [← e]; rw [mem_centredCube_iff_abs_le] at ho
  apply abs_latticePathSum_le _ _ hM
  · intro j; have := ho j
    rw [Int.abs_eq_natAbs] at this; unfold halfSide at this; omega
  intro k s hs; have hL := (abs_nonneg _).trans (ho k)
  have ha : stripSite o k s ∈ centredCube L := by
    rw [mem_centredCube_iff_abs_le, ← Int.toNat_of_nonneg hL]
    exact abs_stripSite_le _ _ _ hs _ (by rwa [Int.toNat_of_nonneg hL])
  refine h _ _ ha ((mem_centredCube_step_iff ha k).mpr ?_) (@fun j hj => ?_)
  · have := abs_le.mp (ho k)
    simp only [stripSite, Pi.add_apply, leadingCoords, lt_self_iff_false, if_false, zero_add, axisVec,
      Pi.single_eq_same, stepStart]
    split <;> omega
  · simp [stripSite, axisVec, leadingCoords, hj.ne', not_lt.mpr hj.le]
theorem apply_eq_apply_zero_of_tree_moves (L : ℕ) (u : (Fin 4 → ℤ) → α)
    (h : ∀ o i, o ∈ centredCube L → o + Pi.single i 1 ∈ centredCube L → (∀ l, i < l → o l = 0) →
      u o = u (o + Pi.single i 1)) :
    ∀ o ∈ centredCube L, u o = u 0 := fun o ho => by
  classical
  let f := fun z => if u z = u 0 then (0 : ℝ) else 1
  have hle := abs_sub_le_of_tree_moves L f (M := 0) le_rfl (fun v i hv hv' hl => by simp [f, h v i hv hv' hl]) o ho
  by_contra hn; norm_num [f, hn] at hle
variable {F : BlockFrame}
theorem isAxialTreeBond_cellCentre_add (hL : Odd F.blockSide) (y : F.Cell)
    (o : Fin 4 → ℤ) (i : Fin 4) (ho : o ∈ centredCube F.blockSide) (ho' : o + Pi.single i 1 ∈ centredCube F.blockSide)
    (hz : ∀ l, i < l → o l = 0) : IsAxialTreeBond (cellCentre F.depth y + siteOfCoords F.depth o, i) := by
  have center {v : Fin 4 → ℤ} (hv : v ∈ centredCube F.blockSide) :
      enclosingCell (cellCentre F.depth y + siteOfCoords F.depth v) = y := by
    apply BlockLines.enclosingCell_cellCentre_add hL; simpa only [GaugeFixing.top_sub_depth, pow_one] using hv
  refine ⟨?_, @fun l hl => ?_⟩
  · simp only [IsCrossingBond, cellCentre_add_siteOfCoords_add_unitStep, center ho', center ho]; simp
  · change cellOffset (cellCentre F.depth y + siteOfCoords F.depth o) l = 0
    rw [cellOffset, center ho, add_sub_cancel_left]; simp [siteOfCoords, hz l hl]
theorem apply_eq_at_block_centre (hL : Odd F.blockSide) (u : F.Site F.depth → α) (z : F.Cell)
    (hedge : ∀ o i, o ∈ centredCube F.blockSide → o + Pi.single i 1 ∈ centredCube F.blockSide → IsAxialTreeBond
    (cellCentre F.depth z + siteOfCoords F.depth o, i) → u (cellCentre F.depth z + siteOfCoords F.depth o) =
    u (cellCentre F.depth z + siteOfCoords F.depth o + unitStep F.depth i)) (o : Fin 4 → ℤ) (ho : o ∈
    centredCube F.blockSide) : u (cellCentre F.depth z + siteOfCoords F.depth o) = u (cellCentre F.depth z) := by
  have h := apply_eq_apply_zero_of_tree_moves F.blockSide
    (fun v => u (cellCentre F.depth z + siteOfCoords F.depth v)) (fun v i hv hv' hz => by
      rw [← cellCentre_add_siteOfCoords_add_unitStep]
      exact hedge v i hv hv' (isAxialTreeBond_cellCentre_add hL z v i hv hv' hz)) o ho
  simpa only [GaugeFixing.siteOfCoords_zero, add_zero] using h
end YangMills.Construction.RunningCouplingSlope
open scoped Classical
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
open scoped Quaternion
variable {F : BlockFrame}
namespace BlockOffsets
theorem top_sub_depth : F.top - F.depth = 1 := by simp [BlockFrame.top]
theorem period_top (i : Fin 4) : F.period F.top i = F.extent i := by simp [BlockFrame.period]
theorem period_depth (i : Fin 4) : F.period F.depth i = F.extent i * F.blockSide := by simp [BlockFrame.period]
def halfSide (L : ℕ) : ℤ := ((L : ℤ) - 1) / 2
theorem mem_centredCube_iff {L : ℕ} (h : Fin 4 → ℤ) :
    h ∈ centredCube L ↔ ∀ i, -halfSide L ≤ h i ∧ h i ≤ halfSide L := by apply LatticePaths.mem_centredCube_iff
theorem siteCoords_offset (hL : Odd F.blockSide) (hext : ∀ i, 2 ≤ F.extent i) (z : F.Cell) (h : Fin 4 → ℤ)
    (hh : h ∈ centredCube F.blockSide) (i : Fin 4) :
    ∃ e : ℤ, siteCoords (cellCentre F.depth z + siteOfCoords F.depth h : F.Site F.depth) i =
      (F.blockSide : ℤ) * siteCoords z i + h i + (F.extent i : ℤ) * F.blockSide * e := by
  have hc : (((F.blockSide : ℤ) * siteCoords z i + h i : ℤ) : ZMod (F.period F.depth i)) =
      (siteCoords (cellCentre F.depth z + siteOfCoords F.depth h : F.Site F.depth) i : ZMod (F.period F.depth i)) := by
    simp [siteCoords, siteOfCoords, cellCentre, top_sub_depth]
  obtain ⟨e, he⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc; rw [period_depth, Nat.cast_mul] at he
  exact ⟨e, by rw [← he]; abel⟩
theorem enclosingCell_offset (hL : Odd F.blockSide) (hext : ∀ i, 2 ≤ F.extent i) (z : F.Cell) (h : Fin 4 → ℤ)
    (hh : h ∈ centredCube F.blockSide) :
    enclosingCell (cellCentre F.depth z + siteOfCoords F.depth h : F.Site F.depth) = z := by
  apply BlockLines.enclosingCell_cellCentre_add hL; simpa only [top_sub_depth, pow_one] using hh
theorem cellOffset_offset (hL : Odd F.blockSide) (hext : ∀ i, 2 ≤ F.extent i) (z : F.Cell) (h : Fin 4 → ℤ)
    (hh : h ∈ centredCube F.blockSide) :
    cellOffset (cellCentre F.depth z + siteOfCoords F.depth h : F.Site F.depth) = h :=
  GaugeFixing.cellOffset_cellCentre_add (fun i => by have := hext i; omega) hL z h hh
theorem sum_bonds_at (hs : ∀ i, 0 < F.extent i) (g : F.Cell × Fin 4 → ℝ) (z : Fin 4 → F.Cell) :
    ∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = z c.2), g c = ∑ i : Fin 4, g (z i, i) := by
  have hb (c : F.Cell × Fin 4) : c ∈ innerBonds (finiteCells F) F.top := by
    simp [innerBonds, mem_sitesOfCells_top, mem_finiteCells_of_pos_extent hs]
  symm
  refine Finset.sum_nbij' (fun i => (z i, i)) Prod.snd (fun i _ => Finset.mem_filter.2 ⟨hb _, rfl⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  exact fun c hc => Prod.ext (Finset.mem_filter.mp hc).2.symm rfl
theorem sum_bonds_touching (hs : ∀ i, 2 ≤ F.extent i) (Y : F.Cell) (g : F.Cell × Fin 4 → ℝ) :
    ∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y ∨ c.1 + unitStep F.top c.2 = Y), g c =
    ∑ i : Fin 4, (g (Y, i) + g (Y - unitStep F.top i, i)) := by
  have hp : ∀ i, 0 < F.extent i := fun i => lt_of_lt_of_le (by decide) (hs i)
  rw [Finset.filter_or, Finset.sum_union]
  · have he := sum_bonds_at hp g (fun i => Y - unitStep F.top i); simp only [eq_sub_iff_add_eq] at he
    rw [Finset.sum_add_distrib, sum_bonds_at hp g (fun _ => Y), he]
  · refine Finset.disjoint_left.mpr fun c hc hd => ?_
    have h := (Finset.mem_filter.mp hd).2; rw [(Finset.mem_filter.mp hc).2] at h
    exact GaugeFixing.unitStep_top_ne_zero hs c.2 (add_eq_left.mp h)
theorem sum_block_eq {G : BlockFrame} (hL : Odd G.blockSide) (hs : ∀ i, 2 ≤ G.extent i) (Y : G.Cell)
    (g : G.Site G.depth → ℝ) : ∑ y ∈ (sitesOfCells (finiteCells G) G.depth).filter (fun y => enclosingCell y = Y), g y =
      ∑ o ∈ centredCube G.blockSide, g (cellCentre G.depth Y + siteOfCoords G.depth o) := by
  symm
  refine Finset.sum_bij (fun o _ => cellCentre G.depth Y + siteOfCoords G.depth o) ?_ ?_ ?_ (fun _ _ => rfl)
  · refine @fun o ho => Finset.mem_filter.mpr ⟨?_, enclosingCell_offset hL hs Y o ho⟩
    refine mem_sitesOfCells.mpr ⟨Y, CellShares.mem_finiteCells hs Y, o, ?_, rfl⟩; rwa [top_sub_depth, pow_one]
  · exact @fun o ho o' ho' he => (cellOffset_offset hL hs Y o ho).symm.trans
      ((congrArg cellOffset he).trans (cellOffset_offset hL hs Y o' ho'))
  · intro y hy; obtain ⟨hy, hY⟩ := Finset.mem_filter.mp hy
    obtain ⟨z, _, o, ho, rfl⟩ := mem_sitesOfCells.mp hy; rw [top_sub_depth, pow_one] at ho
    rw [enclosingCell_offset hL hs z o ho] at hY; subst z; exact ⟨o, ho, rfl⟩
theorem isCrossingBond_iff (hL : Odd F.blockSide) (hext : ∀ i, 2 ≤ F.extent i)
    (z : F.Cell) (h : Fin 4 → ℤ) (hh : h ∈ centredCube F.blockSide) (i : Fin 4) : IsCrossingBond
    ((cellCentre F.depth z + siteOfCoords F.depth h : F.Site F.depth), i) ↔ h i = halfSide F.blockSide := by
  exact GaugeFixing.crossingBond_at_offset hL z hh (GaugeFixing.unitStep_top_ne_zero hext i)
def distFromOne (g : UnitQuaternion) : ℝ := ‖(g : ℍ[ℝ]) - 1‖
theorem distFromOne_nonneg (g : UnitQuaternion) : 0 ≤ distFromOne g := norm_nonneg _
theorem distFromOne_one : distFromOne (1 : UnitQuaternion) = 0 := by simp [distFromOne]
theorem distFromOne_mul (g h : UnitQuaternion) : distFromOne (g * h) ≤ distFromOne g + distFromOne h := by apply BlockAverages.norm_coe_mul_sub_one_le
theorem exp_imaginary_eq (w : imaginaryQuaternions) : NormedSpace.exp (w : ℍ[ℝ]) =
    ((Real.cos ‖(w : ℍ[ℝ])‖ : ℝ) : ℍ[ℝ]) + (Real.sin ‖(w : ℍ[ℝ])‖ / ‖(w : ℍ[ℝ])‖) • (w : ℍ[ℝ]) :=
  Quaternion.exp_of_re_eq_zero _ w.2
theorem distFromOne_expUnit_le (w : imaginaryQuaternions) : distFromOne (expUnit w) ≤ ‖w‖ := by
  exact GaugeFixing.expUnit_dist_one_le w
theorem distFromOne_chartedField_le (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (x : F.Site F.depth) (i : Fin 4) {q s : ℝ} (hq : 0 ≤ q) (hw : ¬ IsAxialTreeBond (x, i) → ‖w x i‖ ≤ q)
    (hv : distFromOne (V (enclosingCell x) i) ≤ s) : distFromOne (chartedField w V x i) ≤ q + s := by
  have hs := (distFromOne_nonneg _).trans hv
  unfold chartedField; split_ifs with hcr ht
  · exact (distFromOne_mul _ _).trans (add_le_add ((distFromOne_expUnit_le _).trans (hw fun h => h.1 hcr)) hv)
  · exact distFromOne_one.le.trans (add_nonneg hq hs)
  · exact (distFromOne_expUnit_le _).trans ((hw ht).trans (le_add_of_nonneg_right hs))
end BlockOffsets

section
open BlockOffsets
namespace TwoTopLabels
variable {F' : BlockFrame}
theorem isAxialTreeBond_iff (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (Y : F.Cell) (h o : Fin 4 → ℤ)
    (ho : o ∈ centredCube F.blockSide) (i : Fin 4) :
    IsAxialTreeBond ((cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o : F.Site F.depth), i) ↔
      ¬ o i = halfSide F.blockSide ∧ ∀ l, i < l → o l = 0 := by
  unfold IsAxialTreeBond
  rw [isCrossingBond_iff hL hs _ o ho i]; simp only [cellOffset_offset hL hs _ o ho]
theorem bondKind_iff (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (hL' : Odd F'.blockSide)
    (hs' : ∀ i, 2 ≤ F'.extent i) (hLL : F'.blockSide = F.blockSide)
    (Y : F.Cell) (Y' : F'.Cell) (h h' o : Fin 4 → ℤ) (ho : o ∈ centredCube F.blockSide) (i : Fin 4) :
    (IsCrossingBond ((cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o : F.Site F.depth), i) ↔
      IsCrossingBond ((cellCentre F'.depth (Y' + siteOfCoords F'.top h') + siteOfCoords F'.depth o :
        F'.Site F'.depth), i)) ∧
    (IsAxialTreeBond ((cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o : F.Site F.depth), i) ↔
      IsAxialTreeBond ((cellCentre F'.depth (Y' + siteOfCoords F'.top h') + siteOfCoords F'.depth o :
        F'.Site F'.depth), i)) := by
  have ho' : o ∈ centredCube F'.blockSide := by rw [hLL]; exact ho
  rw [isCrossingBond_iff hL hs _ o ho i, isCrossingBond_iff hL' hs' _ o ho' i, isAxialTreeBond_iff hL hs _ _ o ho i,
    isAxialTreeBond_iff hL' hs' _ _ o ho' i, hLL]
  exact ⟨Iff.rfl, Iff.rfl⟩
theorem fineBond_chord_iff (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (hL' : Odd F'.blockSide)
    (hs' : ∀ i, 2 ≤ F'.extent i) (hLL : F'.blockSide = F.blockSide)
    (Y : F.Cell) (Y' : F'.Cell) (h o : Fin 4 → ℤ) (ho : o ∈ centredCube F.blockSide) (i : Fin 4) :
    fineBondAt Y h o i ∈ chordBonds (finiteCells F) ↔ fineBondAt Y' h o i ∈ chordBonds (finiteCells F') := by
  rw [blocksCoverLowerLevel.mem_chordBonds_iff hL (F.extent_ge_of_lower hs (by decide)),
    blocksCoverLowerLevel.mem_chordBonds_iff hL' (F'.extent_ge_of_lower hs' (by decide))]
  exact not_congr (bondKind_iff hL hs hL' hs' hLL Y Y' h h o ho i).2
end TwoTopLabels

namespace FourPlaquette
theorem signed_four_exp_remainder_sum (a b c d : imaginaryQuaternions) (hs : ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ ≤ 1) :
    ‖((expUnit a * expUnit b * (expUnit c)⁻¹ * (expUnit d)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1 -
        ((a : ℍ[ℝ]) + b - c - d)‖ ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := by
  have bound (x y z w : imaginaryQuaternions) (h : ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ ≤ 1) :
      ‖((expUnit x * expUnit y * expUnit z * expUnit w : UnitQuaternion) : ℍ[ℝ]) - 1 -
        ((x : ℍ[ℝ]) + y + z + w)‖ ≤ (‖x‖ + ‖y‖ + ‖z‖ + ‖w‖) ^ 2 := by
    have px := norm_nonneg x; have py := norm_nonneg y
    have pz := norm_nonneg z; have pw := norm_nonneg w
    have lin := add_le_add (add_le_add (add_le_add (expUnit_linear_remainder_le_sq x (by linarith))
      (expUnit_linear_remainder_le_sq y (by linarith))) (expUnit_linear_remainder_le_sq z (by linarith)))
      (expUnit_linear_remainder_le_sq w (by linarith))
    have small (u) : ‖((expUnit u : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ‖u‖ := BlockOffsets.distFromOne_expUnit_le u
    apply (four_unit_linear_remainder_pairwise (expUnit x) (expUnit y) (expUnit z) (expUnit w) x y z w).trans
    calc _ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2 + ‖x‖ * ‖y‖ + (‖x‖ + ‖y‖) * ‖z‖ + (‖x‖ + ‖y‖ + ‖z‖) * ‖w‖ := by
          exact add_le_add (add_le_add (add_le_add lin (mul_le_mul (small x) (small y) (norm_nonneg _) px))
            (mul_le_mul (add_le_add (small x) (small y)) (small z) (norm_nonneg _) (by positivity)))
            (mul_le_mul (add_le_add (add_le_add (small x) (small y)) (small z)) (small w) (norm_nonneg _) (by positivity))
         _ ≤ _ := by linarith [mul_nonneg px py, mul_nonneg px pz, mul_nonneg px pw,
           mul_nonneg py pz, mul_nonneg py pw, mul_nonneg pz pw]
  simpa only [BlockAverages.expUnit_line_neg, Submodule.coe_neg, sub_eq_add_neg, norm_neg] using
    bound a b (-c) (-d) (by simpa using hs)
end FourPlaquette
def fourPlaquette (a : Fin 4 → imaginaryQuaternions) : UnitQuaternion :=
  expUnit (a 0) * expUnit (a 1) * (expUnit (a 2))⁻¹ * (expUnit (a 3))⁻¹
def ScaledPlaquetteBound : Prop :=
  ∀ (a : Fin 4 → imaginaryQuaternions) (c : Fin 4 → ℝ), (∀ i, 0 ≤ c i ∧ c i ≤ 1) → ∑ i, ‖a i‖ ≤ 1 →
    distFromOne (fourPlaquette fun i => c i • a i) ≤
      c 0 * distFromOne (fourPlaquette a) + ∑ i, |c i - c 0| * ‖a i‖ + 4 * (∑ i, ‖a i‖) ^ 2

namespace CellSums
theorem cellSupDist_triangle (_hs : ∀ i, 0 < F.extent i) (x y z : F.Cell) :
    cellSupDist x z ≤ cellSupDist x y + cellSupDist y z := BlockLines.cellSupDist_le_add x y z
theorem two_mul_abs_le_of_mem_centredCube {L : ℕ} {h : Fin 4 → ℤ} (hh : h ∈ centredCube L)
    (i : Fin 4) : 2 * |h i| ≤ (L : ℤ) - 1 := by
  have hi := GaugeFixing.mem_centredCube_iff_abs_le.mp hh i
  unfold GaugeFixing.halfSide at hi; omega
end CellSums
end
def CellEnergyShareAtMinimizingChart : Prop := ∀ (F : BlockFrame) (a ρ : ℝ)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top),
    0 ≤ a → Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → IsMinimizingChart a (finiteCells F) V ρ w →
    (∀ X, IsMinimalChain a (finiteCells F) V X → ∀ Y, cellShare a (finiteCells F) Y X =
    minimalCellShare a (finiteCells F) Y V) → ∀ Y, cellEnergyShare a Y w V = minimalCellShare a (finiteCells F) Y V
namespace MinimizingChart
theorem period_depth (i : Fin 4) : F.period F.depth i = F.extent i * F.blockSide := F.depth_period_eq_extent_mul_side i
theorem round_ediv_round_ediv (c : ℤ) (A M : ℤ) (hA : Odd A) (hM : Odd M) (hA0 : 0 < A) :
    ((c + (A - 1) / 2) / A + (M - 1) / 2) / M = (c + (A * M - 1) / 2) / (A * M) := by
  obtain ⟨p, rfl⟩ := hA; obtain ⟨q, rfl⟩ := hM
  have e1 : (2 * p + 1 - 1) / 2 = p := by omega
  have e2 : (2 * q + 1 - 1) / 2 = q := by omega
  have e3 : ((2 * p + 1) * (2 * q + 1) - 1) / 2 = p + (2 * p + 1) * q := by
    have : (2 * p + 1) * (2 * q + 1) - 1 = 2 * (p + (2 * p + 1) * q) := by ring
    exact this.symm ▸ (by omega)
  rw [e1, e2, e3, ← Int.ediv_ediv_of_nonneg hA0.le]
  congr 1; rw [← add_assoc, Int.add_mul_ediv_left _ _ hA0.ne']
theorem enclosingCell_ancestorSite (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.depth) (x : F.Site j) :
    enclosingCell (ancestorSite (F := F) F.depth x) = enclosingCell x := by
  let q := fun i => (siteCoords x i + ((F.blockSide : ℤ) ^ (F.depth - j) - 1) / 2) / (F.blockSide : ℤ) ^ (F.depth - j)
  refine (SiteCellDistance.enclosingCell_siteOfCoords hodd q).trans ?_; unfold enclosingCell
  congr 1; funext i; have hL : Odd (F.blockSide : ℤ) := by exact_mod_cast hodd
  have : (0 : ℤ) < F.blockSide := by exact_mod_cast hodd.pos
  unfold TwoTopLabels.cellIndex q
  rw [round_ediv_round_ediv _ ((F.blockSide : ℤ) ^ (F.depth - j)) _ hL.pow hL (by positivity),
    show F.top - j = (F.depth - j) + 1 by unfold BlockFrame.top; omega, pow_succ]
end MinimizingChart

open ClusterExpansionOfAStep.LevelShare MinimizingChart in
private theorem exists_chain_for_chart (a : ℝ) (hodd : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) : ∃ Z : F.FieldChain,
    chainAction a (finiteCells F) Z = chartedEnergy a w V ∧ (∀ ρ, IsMinimizingChart a (finiteCells F) V ρ w →
    IsMinimalChain a (finiteCells F) V Z) ∧ ∀ Y, cellEnergyShare a Y w V = cellShare a (finiteCells F) Y Z := by
  have hcov := blocksCoverLowerLevel F hodd (F.extent_ge_of_lower hs (by omega))
  obtain ⟨W, hWd⟩ : ∃ W, W = chartedField w V := ⟨_, rfl⟩
  obtain ⟨X, hXm, hXv, hshareBelow⟩ := CellShares.exists_chain_realizing_shares a W
  let Z := Function.update X F.top V
  have hZlow (j) (hj : j ≤ F.depth) : Z j = X j := update_top_of_le_depth X V hj
  have hZt : Z F.depth = W := (hZlow _ le_rfl).trans hXm
  have hZn : Z (F.depth + 1) = V := Function.update_self _ _ _
  refine ⟨Z, ?_, ?_, fun Y => ?_⟩
  · unfold chartedEnergy BlockAverages.blockEnergy
    refine (ColdInduction.cost_succ a (finiteCells F) F.depth Z).trans ?_
    rw [(ColdInduction.cost_congr a (finiteCells F) F.depth Z X hZlow).trans hXv, hZt, hZn, hWd]
  · refine @fun ρ hw => MinimalChain.extend_minimizer a (finiteCells F) V W ?_ X hXm hXv.le
    simpa only [hWd] using hw.2.2
  have hsites (y) : minimalSiteShare a y W = chainSiteShare a (finiteCells F) y Z :=
    (hshareBelow y).trans (chainSiteShare_congr a _ y Z X hZlow).symm
  have hfil (u : F.Site F.depth) (c : ℝ) :
      ∑ y ∈ (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y),
      (if u = y then c else 0) = if enclosingCell u = Y then c else 0 := by
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_filter, hcov u, true_and]
  unfold cellEnergyShare cellShare
  rw [← hWd, Finset.sum_range_succ, mul_add, ← add_assoc, hZt, hZn]; congr 1
  · simp only [hsites, chainSiteShare]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_; rw [hfil, enclosingCell_ancestorSite hodd (Nat.zero_le _)]
    · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < F.depth := Finset.mem_range.mp hj; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_mul]; congr 1
      rw [Finset.sum_add_distrib, hfil, hfil, enclosingCell_ancestorSite hodd hj', enclosingCell_ancestorSite hodd hj']
  · rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    have hc1 : (enclosingCell c.1 : F.Cell) = c.1 := PotentialMeans.enclosingCell_self _
    have hc2 : (enclosingCell (c.1 + unitStep (F.depth + 1) c.2) : F.Cell) = c.1 + unitStep F.top c.2 :=
      PotentialMeans.enclosingCell_self _
    rw [hc1, hc2]
    have hne : c.1 ≠ c.1 + unitStep F.top c.2 :=
      fun e => GaugeFixing.unitStep_top_ne_zero hs c.2 (add_eq_left.mp e.symm)
    by_cases h1 : c.1 = Y
    · have h2 : c.1 + unitStep F.top c.2 ≠ Y := fun e => hne (h1.trans e.symm)
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]; ring
    · simp only [h1, false_or, if_false, zero_add]
      split_ifs <;> ring
theorem cellEnergyShareAtMinimizingChart_proof : CellEnergyShareAtMinimizingChart := by
  intro F a ρ w V _ hodd hs hw hshare Y; obtain ⟨Z, -, hmin, hcell⟩ := exists_chain_for_chart a hodd hs w V
  exact (hcell Y).trans (hshare Z (hmin ρ hw) Y)
theorem sumCellSharesEqAction_holds : sumCellSharesEqAction := by
  intro F a w V ha hodd hs
  have hp (i) : F.period 0 i ≠ 1 :=
    (show 1 < F.period 0 i from (hs i).trans (Nat.le_mul_of_pos_right _ (pow_pos hodd.pos _))).ne'
  obtain ⟨Z, heq, -, hcell⟩ := exists_chain_for_chart a hodd hs w V
  refine ⟨(MinimalCellShareSum.minimalAction_eq_sum BlockAverages.minimalChainExistence ha hp hodd V).symm, ?_⟩
  rw [← heq, MinimalCellShareSum.chainAction_eq_sum hp hodd]; exact Finset.sum_congr rfl fun Y _ => hcell Y
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.TopLevelSites
open YangMills.Construction.BlockAverages
open scoped Quaternion
variable {F : BlockFrame}
theorem gauge_eq_one_on_sites (hL : Odd F.blockSide) {S : Finset F.Cell}
    (γ : F.Site F.depth → UnitQuaternion) (h1 : ∀ z, γ (cellCentre F.depth z) = 1)
    (hb : ∀ b ∈ innerBonds S F.depth, IsAxialTreeBond b → γ b.1 = γ (b.1 + unitStep F.depth b.2)) :
    ∀ z ∈ S, ∀ h ∈ centredCube F.blockSide, γ (cellCentre F.depth z + siteOfCoords F.depth h) = 1 := by
  refine @fun z hz o ho => (RunningCouplingSlope.apply_eq_at_block_centre hL γ z ?_ o ho).trans (h1 z)
  have hcube (v) (hv : v ∈ centredCube F.blockSide) :
      (cellCentre F.depth z + siteOfCoords F.depth v : F.Site F.depth) ∈ sitesOfCells S F.depth := by
    rw [mem_sitesOfCells]; exact ⟨z, hz, v, by rwa [GaugeFixing.top_sub_depth, pow_one], rfl⟩
  refine @fun v i hv hv' ht => hb _ ?_ ht
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hcube v hv, Finset.mem_univ i⟩, ?_⟩
  change cellCentre F.depth z + siteOfCoords F.depth v + unitStep F.depth i ∈ sitesOfCells S F.depth
  rw [GaugeFixing.cellCentre_add_siteOfCoords_add_unitStep]; exact hcube _ hv'
-- Tree edges determine the gauge throughout each block. Thus the group
-- elements on chord bonds agree even before imposing a logarithm radius.
theorem expUnit_eq_of_gauge (hL : Odd F.blockSide) {S : Finset F.Cell} {V : F.GaugeField F.top}
    {w₁ w₂ : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (γ : F.Site F.depth → UnitQuaternion) (hγ : ∀ z, γ (cellCentre F.depth z) = 1)
    (hsame : AgreeOnBonds S F.depth (chartedField w₁ V) (gaugeTransform γ (chartedField w₂ V)))
    (b : F.Site F.depth × Fin 4) (hc : b ∈ chordBonds S) : expUnit (w₁ b.1 b.2) = expUnit (w₂ b.1 b.2) := by
  have htreeval (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (b : F.Site F.depth × Fin 4)
      (hb : IsAxialTreeBond b) : chartedField w V b.1 b.2 = 1 := by
    rw [chartedField, if_neg hb.1, if_pos hb]
  have hb (b) (hbS : b ∈ innerBonds S F.depth) (ht : IsAxialTreeBond b) : γ b.1 = γ (b.1 + unitStep F.depth b.2) := by
    have h := hsame b hbS; rw [htreeval w₁ b ht] at h; unfold gaugeTransform at h
    rw [htreeval w₂ b ht, mul_one] at h; exact (mul_inv_eq_one.mp h.symm)
  have hsite (x) (hx : x ∈ sitesOfCells S F.depth) : γ x = 1 := by
    obtain ⟨y, hy, h, hh, rfl⟩ := mem_sitesOfCells.mp hx
    rw [GaugeFixing.top_sub_depth, pow_one] at hh; exact (gauge_eq_one_on_sites hL γ hγ hb) y hy h hh
  obtain ⟨x, i⟩ := b
  obtain ⟨hbS, hnt⟩ := Finset.mem_filter.mp hc
  obtain ⟨hx, hx'⟩ := ChartCoordinates.innerBonds_ends hbS
  have h := hsame _ hbS; simp only [gaugeTransform, hsite x hx, hsite _ hx', one_mul, inv_one, mul_one] at h
  unfold chartedField at h; by_cases hcr : IsCrossingBond (x, i)
  · rw [if_pos hcr, if_pos hcr] at h; exact mul_right_cancel h
  · rwa [if_neg hcr, if_neg hcr, if_neg hnt, if_neg hnt] at h

theorem minimizingChart_unique (hL : Odd F.blockSide) {a ρ : ℝ} (hπ : ρ < Real.pi)
    {S : Finset F.Cell} {V : F.GaugeField F.top} {w₁ w₂ : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (h₁ : IsMinimizingChart a S V ρ w₁) (h₂ : IsMinimizingChart a S V ρ w₂) (hone : ∀ W', (∀ W'',
    blockEnergy a S F.depth W' V ≤ blockEnergy a S F.depth W'' V) → ∃ γ : F.Site F.depth → UnitQuaternion, (∀ z,
    γ (cellCentre F.depth z) = 1) ∧ AgreeOnBonds S F.depth W' (gaugeTransform γ (chartedField w₂ V))) : w₁ = w₂ := by
  obtain ⟨γ, hγ, hsame⟩ := hone (chartedField w₁ V) h₁.2.2
  funext x i; by_cases hc : (x, i) ∈ chordBonds S
  · exact QuaternionExp.expUnitLipschitzInjective_holds.2 (w₁ x i) (w₂ x i)
      ((h₁.2.1 (x, i) hc).trans_lt hπ) ((h₂.2.1 (x, i) hc).trans_lt hπ)
      (expUnit_eq_of_gauge hL (S := S) (V := V) (w₁ := w₁) (w₂ := w₂) γ hγ hsame (x, i) hc)
  · rw [h₁.1 _ hc, h₂.1 _ hc]

theorem minimizingCoordinates_cold {a ρ ρ₀ N0 s : ℝ} (hL : Odd F.blockSide) (hπ : ρ < Real.pi)
    (hρ : ρ₀ ≤ ρ) {S : Finset F.Cell} {V : F.GaugeField F.top} (hone : HasColdMinimizer a ρ₀ N0 s S V) :
    IsMinimizingChart a S V (min ρ₀ (N0 * s)) (minimizingCoordinates a S V ρ) ∧ IsCold S F.depth (s / 8) (chartedField
    (minimizingCoordinates a S V ρ) V) ∧ ∀ w, IsMinimizingChart a S V ρ w → w = minimizingCoordinates a S V ρ := by
  obtain ⟨w, hw, hcold, hu⟩ := hone
  have hw' : IsMinimizingChart a S V ρ w := ⟨hw.1, fun b hb => (hw.2.1 b hb).trans ((min_le_left _ _).trans hρ), hw.2.2⟩
  have hex : ∃ w, IsMinimizingChart a S V ρ w := ⟨w, hw'⟩
  rw [minimizingCoordinates, dif_pos hex, minimizingChart_unique hL hπ hex.choose_spec hw' hu]
  exact ⟨hw, hcold, fun _ hw'' => minimizingChart_unique hL hπ hw'' hw' hu⟩
end YangMills.Construction.TopLevelSites
end
end
open Finset YangMills.Construction.BlockAverages
namespace YangMills.Construction.CellCounting
open scoped Classical
variable {F : BlockFrame}
/-- Count sites in a cell with an optional finite label, including oriented bonds. -/
theorem taggedSitesPerCell (hL : Odd F.blockSide) {ι α : Type} [Fintype ι] [Fintype α]
    (j : ι → F.Site F.depth × α) (hj : Function.Injective j) (z : F.Cell) :
    (univ.filter fun b => enclosingCell (j b).1 = z).card ≤ F.blockSide ^ 4 * Fintype.card α := by
  let sites := (centredCube F.blockSide).image fun o => cellCentre F.depth z + siteOfCoords F.depth o
  have hcard : sites.card ≤ F.blockSide ^ 4 := card_image_le.trans (LatticePaths.card_centredCube hL).le
  refine le_trans (b := (sites ×ˢ (univ : Finset α)).card) (card_le_card_of_injOn j ?_ hj.injOn) ?_
  · intro b hb; obtain ⟨o, ho, hx⟩ := exists_offset_from_enclosingCell hL (j b).1
    rw [F.top_sub_depth, pow_one] at ho
    rw [(mem_filter.mp hb).2] at hx; exact mem_product.mpr ⟨mem_image.mpr ⟨o, ho, hx.symm⟩, mem_univ _⟩
  · rw [card_product, card_univ]; exact Nat.mul_le_mul_right _ hcard
theorem bondsAtCell (hL : Odd F.blockSide) {ι : Type} [Fintype ι]
    (j : ι → F.Site F.depth × Fin 4) (hj : Function.Injective j) (z : F.Cell) :
    (univ.filter fun b => enclosingCell (j b).1 = z).card ≤ F.blockSide ^ 4 * 4 := by
  simpa only [Fintype.card_fin] using taggedSitesPerCell (F := F) hL j hj z
theorem bondsPerCellBounded_holds : BondsPerCellBounded := fun L hL => by
  refine ⟨L ^ 4 * 4, fun F hF ι _ j hj z => ?_⟩; simpa only [hF] using bondsAtCell (F := F) (hF ▸ hL) j hj z
theorem abs_sum_le_mul_of_card_le {ι : Type} {S : Finset ι} {f : ι → ℝ} {B N : ℝ}
    (hcard : (S.card : ℝ) ≤ N) (hB : 0 ≤ B) (h : ∀ i ∈ S, |f i| ≤ B) : |∑ i ∈ S, f i| ≤ N * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hB

noncomputable def weightTotal (hS : ExpDecaySumBounded) (L : ℕ) (κ : ℝ) : ℝ :=
  if h : 0 < κ then Classical.choose (hS (L ^ 4 * 4) (2 * κ) (by positivity)) else 0
theorem weightTotal_spec (hS : ExpDecaySumBounded) {L : ℕ} (hL : Odd L) {κ : ℝ} (h : 0 < κ) :
    0 ≤ weightTotal hS L κ ∧ ∀ (F : BlockFrame), F.blockSide = L →
      ∀ (ι : Type) [Fintype ι] (j : ι → F.Site F.depth × Fin 4), Function.Injective j →
      ∀ z : F.Cell, ∑ b, Real.exp (-(2 * κ * (cellSupDist (enclosingCell (j b).1) z : ℝ))) ≤ weightTotal hS L κ := by
  simp only [weightTotal, dif_pos h]
  obtain ⟨h0, hW⟩ := Classical.choose_spec (hS (L ^ 4 * 4) (2 * κ) (by positivity))
  refine ⟨h0, fun F hFL ι _ j hj => hW F ι (fun b => enclosingCell (j b).1) fun z => ?_⟩
  simpa only [hFL] using bondsAtCell (F := F) (hFL ▸ hL) j hj z

open ColdStepAtMirrorFrames in
/-- One multiplicity bound covers both the chord bonds and the cells themselves. -/
theorem expWeightSumsBounded (L : ℕ) (s : ℝ) (hL : Odd L) (hs : 0 < s) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (F : BlockFrame), F.blockSide = L → ∀ z : F.Cell,
      ∑ b : FrameChordBond F, Real.exp (-(s * (cellSupDist (enclosingCell b.1.1) z : ℝ))) ≤ S ∧
      ∑ y ∈ finiteCells F, Real.exp (-(s * (cellSupDist y z : ℝ))) ≤ S := by
  obtain ⟨S, h0, hS⟩ := expDecaySumBounded_holds (L ^ 4 * 4 + 1) s hs; refine ⟨S, h0, fun F hFL z => ?_⟩
  subst L; constructor
  · refine hS F (FrameChordBond F) (fun b => enclosingCell b.1.1) (fun y => ?_) z
    exact (bondsAtCell (F := F) hL (fun b : FrameChordBond F => b.1) Subtype.val_injective y).trans (Nat.le_succ _)
  · rw [← Finset.sum_coe_sort]; refine hS F ↥(finiteCells F) Subtype.val (fun y => ?_) z
    refine le_trans (Finset.card_le_one.mpr ?_) (Nat.le_add_left 1 _)
    exact fun a ha b hb => Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
end YangMills.Construction.CellCounting
