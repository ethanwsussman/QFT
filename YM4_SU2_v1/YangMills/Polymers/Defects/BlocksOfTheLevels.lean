import YangMills.Minimizers.Chains.SitesOfAPatch
import YangMills.Minimizers.Defects.SquareGoesDown
import YangMills.Polymers.Frames.OffsetsInABlock
open scoped Quaternion Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.LumpContours
open BlockAverages
theorem BlockLevels.period_eq_pow_mul {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.top) (k : Fin 4) :
    F.period i k = F.blockSide ^ (j - i) * F.period j k := by
  simp only [BlockFrame.period]; have : F.top - i = (F.top - j) + (j - i) := by omega
  rw [this, pow_add]; ring
namespace CutAction
theorem plaquetteEnergy_nonneg (U : F.GaugeField 0) (p : F.Site 0 × Fin 4 × Fin 4) :
    0 ≤ plaquetteEnergy U p := MinimalChain.one_sub_re_nonneg _
theorem siteOfCoords_scale_siteCoords {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.top) (u e : Fin 4 → ℤ) :
    (siteOfCoords i (fun k => (F.blockSide : ℤ) ^ (j - i) * siteCoords (siteOfCoords j u : F.Site j) k + e k) :
        F.Site i) =
      siteOfCoords i fun k => (F.blockSide : ℤ) ^ (j - i) * u k + e k := funext fun k => by
  simp only [siteOfCoords]; rw [Int.cast_add, Int.cast_add]
  have hp : (F.period i k : ℤ) = F.period j k * (F.blockSide : ℤ) ^ (j - i) := by
    rw [BlockLevels.period_eq_pow_mul hij hj k, Nat.cast_mul, Nat.cast_pow, mul_comm]
  rw [intCast_mul_eq_of_eq hp (BlockAverages.siteCoords_cast (F := F) (j := j) u k)]
theorem mem_centredCube (M : ℕ) (x : Fin 4 → ℤ) :
    x ∈ centredCube M ↔ ∀ k, -(((M : ℤ) - 1) / 2) ≤ x k ∧ x k ≤ ((M : ℤ) - 1) / 2 := by apply LatticePaths.mem_centredCube_iff
/-- Refining via an intermediate level gives the same sites as refining directly. -/
theorem cutBelow_sitesBelow {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (hm : m ≤ F.top)
    (hL : Odd F.blockSide) (x : F.Site m) : cutBelow i (sitesBelow j x) = sitesBelow i x := by
  have hA : Odd (F.blockSide ^ (j - i)) := hL.pow
  have hB : Odd (F.blockSide ^ (m - j)) := hL.pow
  have hAB : F.blockSide ^ (m - i) = F.blockSide ^ (j - i) * F.blockSide ^ (m - j) := by
    rw [← pow_add, show j - i + (m - j) = m - i by omega]
  let centre (k) := (F.blockSide : ℤ) ^ (m - j) * siteCoords x k
  have combine (u v : Fin 4 → ℤ) : (siteOfCoords i (fun k => (F.blockSide : ℤ) ^ (j - i) *
        siteCoords (siteOfCoords (F := F) j (centre + u)) k + v k) : F.Site i) =
      siteOfCoords i (fun k => (F.blockSide : ℤ) ^ (m - i) * siteCoords x k +
        (((F.blockSide ^ (j - i) : ℕ) : ℤ) * u k + v k)) := by
    rw [siteOfCoords_scale_siteCoords hij (hjm.trans hm)]; congr 1; funext k
    simp only [Pi.add_apply, centre, Nat.cast_pow, show m - i = j - i + (m - j) by omega, pow_add]; ring
  ext z; simp only [cutBelow, sitesBelow, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩
    exact ⟨_, hAB ▸ LocalQuarticNorms.mul_add_mem_centredCube hA hB hu hv, (combine u v).symm⟩
  · rintro ⟨e, he, rfl⟩; obtain ⟨u, hu, v, hv, rfl⟩ := centredCube_exists_digits hA hB (hAB ▸ he)
    exact ⟨_, ⟨u, hu, rfl⟩, v, hv, combine u v⟩
theorem cutBelow_sitesOfCells (hL : Odd F.blockSide) (S : Finset F.Cell) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ F.top) : cutBelow i (sitesOfCells S j) = sitesOfCells S i := by
  rw [← BlockLevels.cutBelow_eq_sitesOfCells, ← BlockLevels.cutBelow_eq_sitesOfCells]
  unfold cutBelow; rw [Finset.biUnion_biUnion]
  exact Finset.biUnion_congr rfl fun z _ => cutBelow_sitesBelow hij hj le_rfl hL z
theorem cutChainEnergy_sitesOfCells (hL : Odd F.blockSide) (a : ℝ) (S : Finset F.Cell) {j : ℕ}
    (hj : j ≤ F.top) (U : F.FieldChain) : cutChainEnergy a j (sitesOfCells S j) U = ColdInduction.cost a S j U := by
  unfold cutChainEnergy ColdInduction.cost
  rw [cutBelow_sitesOfCells hL S (Nat.zero_le j) hj]; congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cutBelow_sitesOfCells hL S (by have := Finset.mem_range.1 hi; omega) hj]
  rfl
theorem cutEffectiveAction_eq_minimalAction (a : ℝ) (hL : Odd F.blockSide) (S : Finset F.Cell) {j : ℕ}
    (hj : j ≤ F.top) (V : F.GaugeField j) : cutEffectiveAction a j (sitesOfCells S j) V = minimalAction a S j V := by
  obtain ⟨U, hU, hmin⟩ := MinimalChain.exists_chain_partialChainAction_eq a S j V
  have : Nonempty {U : F.FieldChain // U j = V} := ⟨⟨U, hU⟩⟩
  simp only [cutEffectiveAction, cutChainEnergy_sitesOfCells hL a S hj]
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun W => ?_) fun _ h => ⟨⟨U, hU⟩, lt_of_eq_of_lt hmin h⟩
  have h := MinimalChain.minimalAction_le_partialChainAction a S W.1 j; rwa [W.2] at h
end CutAction
end YangMills.Construction.LumpContours
namespace YangMills.Construction.BlockTrees
open BlockAverages LumpContours
noncomputable def blockCurvatureNorm {j : ℕ} (X : F.GaugeField j) (y : F.Site (j + 1)) : ℝ :=
  Real.sqrt (∑ p ∈ cutPlaquettes (sitesBelow j y), plaquetteDefect X p ^ 2)
end YangMills.Construction.BlockTrees

noncomputable section
namespace YangMills.Construction.LumpContours.BlockLevels
open GaugeFixing (pathDisplacement)
open YangMills.Construction.BlockAverages
theorem norm_sub_inv_inv (g g' : UnitQuaternion) :
    ‖((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) - ((g'⁻¹ : UnitQuaternion) : ℍ[ℝ])‖ = ‖(g : ℍ[ℝ]) - g'‖ := by
  rw [← GaugeFixing.norm_coe_mul g, ← GaugeFixing.norm_mul_coe g', mul_sub, sub_mul,
    GaugeFixing.coe_mul_coe_inv, one_mul, mul_assoc, GaugeFixing.coe_inv_mul_coe, mul_one, norm_sub_rev]
theorem period_succ (j : ℕ) (hj : j < F.top) (i : Fin 4) : F.period j i = F.blockSide * F.period (j + 1) i := by
  rw [Nat.mul_comm]; exact_mod_cast BlockAverages.period_eq_succ_mul (F := F) j hj i
theorem siteCoords_cast {j : ℕ} (x : F.Site j) (i : Fin 4) :
    ((siteCoords x i : ℤ) : ZMod (F.period j i)) = x i := by simp [siteCoords]
theorem refineSite_add (j : ℕ) (hj : j < F.top) (y y' : F.Site (j + 1)) :
    refineSite (y + y') = refineSite y + refineSite y' := by
  have h := BlockAverages.refineSite_add j hj y (siteCoords y')
  rwa [BlockAverages.siteOfCoords_siteCoords] at h
theorem refineSite_unitStep (j : ℕ) (hj : j < F.top) (i : Fin 4) :
    refineSite (unitStep (j + 1) i : F.Site (j + 1)) = F.blockSide • unitStep j i := by
  rw [unitStep, BlockLines.refineSite_siteOfCoords hj]
  funext k; simp [unitStep, siteOfCoords, Pi.smul_apply, nsmul_eq_mul]
theorem refineSite_add_step (j : ℕ) (hj : j < F.top) (y : F.Site (j + 1)) (st : PathStep) :
    refineSite (y + stepDisplacement (j + 1) st) = refineSite y + F.blockSide • stepDisplacement j st := by
  rw [ChartCoordinates.stepDisplacement_eq_siteOfCoords, ChartCoordinates.stepDisplacement_eq_siteOfCoords,
    BlockAverages.refineSite_add j hj]
  exact congrArg (refineSite y + ·) (by
    simpa only [Pi.smul_def, smul_eq_mul, natCast_zsmul] using
      (LocalQuarticNorms.siteOfCoords_zsmul (F := F) j (F.blockSide : ℤ) (FlatPairing.stepDisplacement st)))
def WithinBlock (L : ℕ) (o : Fin 4 → ℤ) : Prop := ∀ m, |o m| ≤ ((L : ℤ) - 1) / 2
alias siteOfCoords_add := _root_.YangMills.Construction.GaugeFixing.siteOfCoords_add
theorem mem_centredCube_of_withinBlock {L : ℕ} {o : Fin 4 → ℤ} (ho : WithinBlock L o) :
    o ∈ centredCube L := centredCube_mem_abs.2 ho
theorem withinBlock_of_mem_centredCube {L : ℕ} {o : Fin 4 → ℤ} (ho : o ∈ centredCube L) :
    WithinBlock L o := centredCube_mem_abs.1 ho
theorem refineSite_add_mem_sitesBelow (j : ℕ) (y : F.Site (j + 1)) {o : Fin 4 → ℤ}
    (ho : WithinBlock F.blockSide o) : refineSite y + siteOfCoords j o ∈ sitesBelow j y := by
  simp only [sitesBelow, show j + 1 - j = 1 by omega, pow_one]
  refine Finset.mem_image.2 ⟨o, mem_centredCube_of_withinBlock ho, funext fun k => ?_⟩
  simp [refineSite, siteOfCoords]
theorem siteOfCoords_mem_sitesBelow {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.top) (c h : Fin 4 → ℤ) (hh : h ∈ centredCube
    (F.blockSide ^ (j - i))) : siteOfCoords i (fun k => (F.blockSide : ℤ) ^ (j - i) * c k + h k) ∈ sitesBelow i
    (siteOfCoords (F := F) j c) := Finset.mem_image.2 ⟨h, hh, CutAction.siteOfCoords_scale_siteCoords hij hj c h⟩
theorem moveAlongAxis {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.top) (hL : Odd F.blockSide)
    {y : F.Site j} {x : F.Site i} (hx : x ∈ sitesBelow i y) (μ : Fin 4) {r : ℕ} (hr : r ≤ F.blockSide ^ (j - i)) :
    ∃ a : ℕ, a ≤ 1 ∧ x + r • unitStep i μ ∈ sitesBelow i (y + a • unitStep j μ) := by
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx
  set n := F.blockSide ^ (j - i) with hn
  let v := h + (r : ℤ) • (Pi.single μ 1 : Fin 4 → ℤ)
  obtain ⟨a, ha, hw⟩ : ∃ a : ℕ, a ≤ 1 ∧ v - ((a : ℤ) * n) • (Pi.single μ 1 : Fin 4 → ℤ) ∈ centredCube n := by
    rcases LocalQuarticNorms.twoBlockHull_split (hL.pow (n := j - i))
      (BlockLines.add_smul_basisVector_mem_twoBlockHull hh μ hr) with h | h
    · exact ⟨0, by decide, by simpa only [Nat.cast_zero, zero_mul, zero_smul, sub_zero] using! h⟩
    · exact ⟨1, le_rfl, by simpa only [Nat.cast_one, one_mul] using! h⟩
  refine ⟨a, ha, ?_⟩
  have hu := siteOfCoords_mem_sitesBelow hij hj (siteCoords y + (a : ℤ) • (Pi.single μ 1 : Fin 4 → ℤ)) _ hw
  rw [siteOfCoords_add, BlockAverages.siteOfCoords_siteCoords, GaugeFixing.siteOfCoords_single, natCast_zsmul] at hu
  convert hu using 1
  have es : r • unitStep i μ = siteOfCoords (F := F) i ((r : ℤ) • Pi.single μ 1) := by
    rw [GaugeFixing.siteOfCoords_single, natCast_zsmul]
  rw [es, ← siteOfCoords_add]; congr 1; funext k
  simp only [v, hn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]; ring

theorem mem_adjacent_blocks (j : ℕ) (hj : j < F.top) (hL : Odd F.blockSide) (y : F.Site (j + 1))
    (i : Fin 4) {o : Fin 4 → ℤ} (ho : WithinBlock F.blockSide o) (r : ℕ) (hr : r ≤ F.blockSide) :
    refineSite y + siteOfCoords j o + r • unitStep j i ∈ sitesBelow j y ∪ sitesBelow j (y + unitStep (j + 1) i) := by
  have hr' : r ≤ F.blockSide ^ (j + 1 - j) := by simpa using hr
  obtain ⟨a, ha, h⟩ := moveAlongAxis (Nat.le_succ j) hj hL (refineSite_add_mem_sitesBelow j y ho) i hr'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · exact Finset.mem_union_left _ (by simpa using h)
  · exact Finset.mem_union_right _ (by simpa using h)
open GaugeFixing (partialOffset partialOffset_succ)
theorem axisPathOffset_flow_withinBlock (L : ℕ) (h : Fin 4 → ℤ) (hh : WithinBlock L h)
    (π : Equiv.Perm (Fin 4)) (k : Fin 4) (r : ℕ) (hr : r ≤ (h (π k)).natAbs) : WithinBlock L (partialOffset h π k +
      (if decide (0 ≤ h (π k)) then (r : ℤ) else -(r : ℤ)) • Pi.single (π k) 1) :=
  withinBlock_of_mem_centredCube (LatticePaths.mem_centredCube_of_betweenOrigin (mem_centredCube_of_withinBlock hh)
      (LatticePaths.axisStep_betweenOrigin h π k r hr))
def axisPathFlow (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (k : Fin 4) : List PathStep :=
  List.replicate (h (π k)).natAbs (π k, decide (0 ≤ h (π k)))
theorem add_axisPathFlow (j : ℕ) (x : F.Site j) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (k : Fin 4) :
    x + siteOfCoords j (partialOffset h π k) + pathDisplacement j (axisPathFlow h π k) =
      x + siteOfCoords j (partialOffset h π ((k : ℕ) + 1)) := by
  rw [partialOffset_succ, siteOfCoords_add, GaugeFixing.siteOfCoords_single, axisPathFlow,
    GaugeFixing.pathDisplacement_replicate_axis, add_assoc]
theorem gaugePathWithin_bondContour (j : ℕ) (hj : j < F.top) (hL : Odd F.blockSide)
    (c : F.Site (j + 1) × Fin 4) (h : Fin 4 → ℤ) (hh : WithinBlock F.blockSide h) (π : Equiv.Perm (Fin 4)) :
    GaugeFixing.PathWithin (sitesBelow j c.1 ∪ sitesBelow j (c.1 + unitStep (j + 1) c.2)) (refineSite c.1)
      (bondContour F.blockSide h π c.2) := by
  refine GaugeFixing.pathWithin_of_allAlong _ (fun v hv => ?_)
    (LatticePaths.bondContour_spec π c.2 hL.pos (mem_centredCube_of_withinBlock hh)).1
  exact LocalQuarticNorms.refineSite_mem_of_mem_twoBlockHull hj hL hv
    (fun _ ho => Finset.mem_union_left _ (refineSite_add_mem_sitesBelow j _ (withinBlock_of_mem_centredCube ho)))
    (fun _ ho => Finset.mem_union_right _ (refineSite_add_mem_sitesBelow j _ (withinBlock_of_mem_centredCube ho)))
theorem mem_centredCube_iff {M : ℕ} {o : Fin 4 → ℤ} :
    o ∈ centredCube M ↔ ∀ m, |o m| ≤ ((M : ℤ) - 1) / 2 := by apply GaugeFixing.mem_centredCube_iff_abs_le
theorem _root_.YangMills.Construction.HoleSites.mem_thicken_iff {j : ℕ} (m : ℕ) (X : Finset (F.Site j)) (x : F.Site j) :
    x ∈ thicken m X ↔ ∃ y ∈ X, supDist y x ≤ m := by
  rw [thicken, Finset.mem_biUnion]; refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [Finset.mem_image, FrameDistance.supDist_comm, FrameDistance.supDist_le_iff]
  simp only [BlockLevels.mem_centredCube_iff, BlockAverages.centredCube_halfWidth m rfl]
  refine ⟨?_, fun hd => ?_⟩
  · rintro ⟨h, hh, rfl⟩ i; simp only [Pi.add_apply, add_sub_cancel_left, siteOfCoords]
    refine (BlockWeights.natAbs_valMinAbs_intCast_le _).trans ?_
    have := abs_le.mp (hh i); omega
  · refine ⟨fun i => (x i - y i).valMinAbs, fun i => ?_, ?_⟩
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hd i
    · funext i; simp [siteOfCoords, ZMod.coe_valMinAbs]
theorem _root_.YangMills.Construction.LumpContours.mem_cellBall_dist (x : F.Cell) (r : ℕ)
    (y : F.Cell) : y ∈ cellBall x r ↔ cellSupDist x y ≤ r := by
  have := HoleSites.mem_thicken_iff r ({x} : Finset F.Cell) y
  simpa only [thicken, Finset.singleton_biUnion, Finset.mem_singleton, exists_eq_left] using! this
theorem sitesBelow_trans {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (hm : m ≤ F.top) (hL : Odd F.blockSide)
    (x : F.Site m) {w : F.Site j} (hw : w ∈ sitesBelow j x) {z : F.Site i} (hz : z ∈ sitesBelow i w) :
    z ∈ sitesBelow i x := by
  rw [← CutAction.cutBelow_sitesBelow hij hjm hm hL x]; exact Finset.mem_biUnion.2 ⟨w, hw, hz⟩
theorem enclosingCell_cell (hL : 0 < F.blockSide) (z : F.Cell) : enclosingCell z = z :=
  PotentialMeans.enclosingCell_self z
theorem mem_sitesBelow_enclosingCell {j : ℕ} (hj : j ≤ F.top) (hL : Odd F.blockSide) (x : F.Site j) :
    x ∈ sitesBelow j (enclosingCell x) := by
  obtain ⟨o, ho, hx⟩ := BlockAverages.exists_offset_from_enclosingCell hL x
  rw [sitesBelow_cell_eq]; exact Finset.mem_image.2 ⟨o, ho, hx.symm⟩
theorem enclosingCell_of_mem_sitesBelow {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.top) (hL : Odd F.blockSide)
    {y : F.Site j} {x : F.Site i} (hx : x ∈ sitesBelow i y) : enclosingCell x = enclosingCell y := by
  have hz := sitesBelow_trans hij hj le_rfl hL _ (mem_sitesBelow_enclosingCell hj hL y) hx
  rw [sitesBelow_cell_eq] at hz; obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
  exact BlockLines.enclosingCell_cellCentre_add hL _ _ ho
theorem mem_sitesOfCells_iff {j : ℕ} (hj : j ≤ F.top) (hL : Odd F.blockSide) {S : Finset F.Cell}
    {x : F.Site j} : x ∈ sitesOfCells S j ↔ enclosingCell x ∈ S := BlockLines.sitesOfCells_iff_enclosingCell_mem hL
theorem eq_of_mem_sitesBelow_of_mem_sitesBelow {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.top) (hL : Odd F.blockSide)
    {x : F.Site i} {y y' : F.Site j} (h1 : x ∈ sitesBelow i y) (h2 : x ∈ sitesBelow i y') : y = y' := by
  obtain ⟨h, hh, e1⟩ := Finset.mem_image.1 h1
  obtain ⟨h', hh', e2⟩ := Finset.mem_image.1 h2
  have hp (k) : (F.period i k : ℤ) = F.period j k * ((F.blockSide ^ (j - i) : ℕ) : ℤ) := by
    rw [period_eq_pow_mul hij hj k, Nat.cast_mul, mul_comm]
  refine (centeredSite_injective (pow_pos hL.pos _) hp (y := y) (y' := y') hh hh' ?_).1
  rw [← siteOfCoords_add, ← siteOfCoords_add, Nat.cast_pow]; exact e1.trans e2.symm
theorem card_cells_meeting_cutBelow_le {i : ℕ} (hi : i ≤ F.top) (hL : Odd F.blockSide)
    (S : Finset F.Cell) (A : Finset (F.Site i)) (r : ℕ) (h : ∀ y ∈ S, ∃ x ∈ A, x ∈ cutBelow i (cellBall y r)) :
    S.card ≤ A.card * (2 * r + 1) ^ 4 := by
  have hsub : S ⊆ A.biUnion fun x => cellBall (enclosingCell x) r := fun {y} hy => by
    obtain ⟨x, hx, hcut⟩ := h y hy; rw [cutBelow_eq_sitesOfCells, mem_sitesOfCells_iff hi hL] at hcut
    refine Finset.mem_biUnion.2 ⟨x, hx, ?_⟩
    rwa [mem_cellBall_dist, BlockLines.cellSupDist_comm, ← mem_cellBall_dist]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => ?_)
  exact Finset.card_image_le.trans (LatticePaths.card_centredCube (⟨r, rfl⟩ : Odd (2 * r + 1))).le
theorem sum_sum_le_mul_sum_of_card_le {A B : Type} [DecidableEq B] (P : Finset A) (E : A → Finset B)
    (Q : Finset B) (f : B → ℝ) (hf : ∀ x, 0 ≤ f x) (K : ℕ) (hsub : ∀ p ∈ P, E p ⊆ Q)
    (hcount : ∀ x ∈ Q, (P.filter fun p => x ∈ E p).card ≤ K) : ∑ p ∈ P, ∑ x ∈ E p, f x ≤ K * ∑ x ∈ Q, f x := by
  rw [Finset.sum_comm' (t' := Q) (s' := fun x => P.filter fun p => x ∈ E p), Finset.mul_sum]
  · refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount x hx) (hf x)
  · intro p x; rw [Finset.mem_filter]; exact ⟨fun h => ⟨h, hsub p h.1 h.2⟩, And.left⟩
theorem blockFit_nonneg {l : ℕ} (W : F.GaugeField l) (V : F.GaugeField (l + 1)) (c : F.Site (l + 1) × Fin 4) :
    0 ≤ blockFit W V c := by apply BlockAverages.MinimalChain.blockFit_nonneg
theorem cutBelow_mono {m : ℕ} (i : ℕ) {Z Z' : Finset (F.Site m)} (h : Z ⊆ Z') :
    cutBelow i Z ⊆ cutBelow i Z' := Finset.biUnion_subset_biUnion_of_subset_left _ h
theorem cutPlaquettes_mono {l : ℕ} {Z Z' : Finset (F.Site l)} (h : Z ⊆ Z') :
    cutPlaquettes Z ⊆ cutPlaquettes Z' := fun {p} hp => by
  simp only [cutPlaquettes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
  exact ⟨h hp.1, hp.2.1, hp.2.2.trans h⟩
theorem cutBonds_mono {l : ℕ} {Z Z' : Finset (F.Site l)} (h : Z ⊆ Z') : cutBonds Z ⊆ cutBonds Z' := by
  intro b hb; simp only [cutBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb ⊢
  exact ⟨h hb.1, h hb.2⟩
theorem enclosingCell_add_unitStep {j : ℕ} (hj : j ≤ F.top) (hL : Odd F.blockSide) (x : F.Site j) (i : Fin 4) :
    enclosingCell (x + unitStep j i) = enclosingCell x ∨
      enclosingCell (x + unitStep j i) = enclosingCell x + unitStep F.top i := by
  have hr : 1 ≤ F.blockSide ^ (F.top - j) := pow_pos hL.pos _
  obtain ⟨a, ha, hin⟩ := moveAlongAxis hj le_rfl hL (mem_sitesBelow_enclosingCell hj hL x) i hr
  rw [one_smul] at hin
  have he := enclosingCell_of_mem_sitesBelow hj le_rfl hL hin; rw [enclosingCell_cell hL.pos] at he
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · exact Or.inl (by simpa using he)
  · exact Or.inr (by simpa using he)
theorem add_mem_cellBall_one (z : F.Cell) (h : Fin 4 → ℤ) (hh : ∀ m, |h m| ≤ 1) :
    z + siteOfCoords F.top h ∈ cellBall z 1 :=
  Finset.mem_image.2 ⟨h, mem_centredCube_iff.2 fun m => by simpa using hh m, rfl⟩
theorem abs_single_le_one (i m : Fin 4) : |(Pi.single i (1 : ℤ) : Fin 4 → ℤ) m| ≤ 1 := by apply PeriodicLattice.IsometryInvariance.abs_single_one_le
theorem cellSupDist_enclosingCell_step_le {j : ℕ} (hj : j ≤ F.top) (hL : Odd F.blockSide)
    (x : F.Site j) (i : Fin 4) : cellSupDist (enclosingCell x) (enclosingCell (x + unitStep j i)) ≤ 1 := by
  rcases enclosingCell_add_unitStep hj hL x i with h | h
  · rw [h, BlockLines.cellSupDist_self]; decide
  · rw [h]; exact BlockWeights.cellSupDist_add_unitStep_le _ _
theorem enclosingCell_corner_mem_cellBall {j : ℕ} (hj : j ≤ F.top) (hL : Odd F.blockSide)
    (p : F.Site j × Fin 4 × Fin 4) (hlt : p.2.1 < p.2.2) {x : F.Site j} (hx : x ∈ plaquetteCorners p) :
    enclosingCell x ∈ cellBall (enclosingCell p.1) 1 := by
  obtain ⟨a, he, ha⟩ := BlockLines.corner_offset hlt.ne hx
  obtain ⟨o, ho, hp⟩ := exists_offset_from_enclosingCell hL p.1
  have hL' : 0 < (F.blockSide : ℤ) ^ (F.top - j) := pow_pos (by exact_mod_cast hL.pos) _
  have hd := PatchPoints.cellSupDist_enclosingCell_shift_le hL (enclosingCell p.1) (B := 1) (g := a) ho
    (fun i => by
      simp only [Nat.cast_one, one_mul]
      have := ha i; rw [abs_le]
      omega)
  rwa [siteOfCoords_add, ← add_assoc, ← hp, ← he, BlockLines.cellSupDist_comm, ← mem_cellBall_dist] at hd
end YangMills.Construction.LumpContours.BlockLevels

namespace YangMills.Construction.PathHolonomy
open GaugeFixing (pathDisplacement)
open BlockAverages LumpContours
open LumpContours.BlockLevels (WithinBlock refineSite_add_mem_sitesBelow axisPathFlow)
theorem card_offsets_le (hL : Odd F.blockSide) (base : F.Site F.depth) (i : Fin 4) (A : (k : Fin 4) → Finset
    (ZMod (F.period F.depth k))) (N : ℕ) (hA : ∀ k, (A k).card ≤ N) : ((centredCube F.blockSide).filter fun ξ =>
    ∀ k, k ≠ i → (base + siteOfCoords F.depth ξ : F.Site F.depth) k ∈ A k).card ≤ F.blockSide * N ^ 3 := by
  obtain ⟨q, hq⟩ := hL
  -- Pull the three constrained coordinates back to offsets before counting.
  let B (k : Fin 4) := if k = i then Finset.Icc (-(q : ℤ)) q
    else (A k).image (fun x => (x - base k).valMinAbs)
  refine (Finset.card_le_card (t := Fintype.piFinset B) (fun ξ hξ => ?_)).trans ?_
  · obtain ⟨hc, hb⟩ := Finset.mem_filter.mp hξ
    refine Fintype.mem_piFinset.mpr fun k => ?_; unfold B; split_ifs with hk
    · have h := Fintype.mem_piFinset.mp hc k; rwa [BlockAverages.centredCube_halfWidth q hq] at h
    · exact Finset.mem_image.mpr ⟨_, hb k hk, congrFun (centeredOffset_after_translation base hc) k⟩
  · rw [Fintype.card_piFinset]
    refine (Finset.prod_le_prod (g := fun k => if k = i then F.blockSide else N) ?_).trans_eq ?_
    · intro k _; unfold B; split_ifs
      · rw [Int.card_Icc]; omega
      · exact Finset.card_image_le.trans (hA k)
    · fin_cases i <;> simp [Fin.prod_univ_four] <;> ring
theorem exists_offset_of_mem_sitesBelow (j : ℕ) (y : F.Site (j + 1)) {x : F.Site j} (hx : x ∈ sitesBelow j y) :
    ∃ o ∈ centredCube F.blockSide, x = refineSite y + siteOfCoords j o := by
  simp only [sitesBelow, show j + 1 - j = 1 by omega, pow_one] at hx
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨o, ho, funext fun k => by simp [refineSite, siteOfCoords]⟩
theorem mem_pathSites_append {j : ℕ} (P Q : List PathStep) (x z : F.Site j) (hz : z ∈ pathSites x (P ++ Q)) :
    z ∈ pathSites x P ∨ z ∈ pathSites (x + pathDisplacement j P) Q := by
  let S := (pathSites x P).toFinset ∪ (pathSites (x + pathDisplacement j P) Q).toFinset
  have hp : GaugeFixing.PathWithin S x (P ++ Q) := GaugeFixing.pathWithin_append P Q x
      (GaugeFixing.pathWithin_iff.mpr fun _ h => Finset.mem_union_left _ (List.mem_toFinset.mpr h))
      (GaugeFixing.pathWithin_iff.mpr fun _ h => Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  simpa only [S, Finset.mem_union, List.mem_toFinset] using GaugeFixing.pathWithin_iff.mp hp z hz
theorem mem_pathSites_replicate {j : ℕ} (st : PathStep) (m : ℕ) (x z : F.Site j)
    (hz : z ∈ pathSites x (List.replicate m st)) : ∃ r ≤ m, z = x + r • stepDisplacement j st := by
  let S := (Finset.range (m + 1)).image fun r => x + r • stepDisplacement j st
  have hp : GaugeFixing.PathWithin S x (List.replicate m st) := GaugeFixing.pathWithin_replicate st m x fun r hr =>
    Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (GaugeFixing.pathWithin_iff.mp hp z hz)
  exact ⟨r, Nat.le_of_lt_succ (Finset.mem_range.mp hr), rfl⟩
open LatticePaths in
theorem axisPath_between {L : ℕ} {o o' : Fin 4 → ℤ} (ho : WithinBlock L o) (ho' : WithinBlock L o')
    (π : Equiv.Perm (Fin 4)) : AllAlong (fun v => o + v ∈ centredCube L) 0 (axisPath (o' - o) π) := by
  refine allAlong_mono (fun v hv => centredCube_mem_abs.2 fun i => ?_) (axisPath_spec (o' - o) π).1
  have h := hv i; simp only [Pi.sub_apply] at h
  have h₁ := abs_le.1 (ho i); have h₂ := abs_le.1 (ho' i)
  rw [Pi.add_apply, abs_le]; omega
theorem axisPath_sites_mem_sitesBelow (j : ℕ) (y : F.Site (j + 1)) {o o' : Fin 4 → ℤ}
    (ho : WithinBlock F.blockSide o) (ho' : WithinBlock F.blockSide o') (π : Equiv.Perm (Fin 4)) :
    ∀ z ∈ pathSites (refineSite y + siteOfCoords j o) (axisPath (o' - o) π), z ∈ sitesBelow j y := by
  refine GaugeFixing.pathSites_of_allAlong _ (Q := fun z => z ∈ sitesBelow j y) (fun v hv => ?_)
    (axisPath_between ho ho' π)
  rw [add_assoc, ← GaugeFixing.siteOfCoords_add]
  exact refineSite_add_mem_sitesBelow _ _ (centredCube_mem_abs.1 hv)
end YangMills.Construction.PathHolonomy

namespace YangMills.Construction.BondMeans
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
def baseLeg (b : F.Cell → F.Site F.depth) (y : F.Cell) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : List PathStep :=
  axisPath (minimalOffset (b y) (cellCentre F.depth y + siteOfCoords F.depth e.1)) e.2
def legRotation (Wp : F.GaugeField F.depth) (b : F.Cell → F.Site F.depth) (y : F.Cell)
    (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : UnitQuaternion :=
  pathHolonomy Wp (b y) (baseLeg b y e) * (pathHolonomy Wp (cellCentre F.depth y) (axisPath e.1 e.2))⁻¹
def cellRotation (Wp : F.GaugeField F.depth) (b : F.Cell → F.Site F.depth) (y : F.Cell) : UnitQuaternion :=
  GroupMeans.meanDirection (allContours F) (legRotation Wp b y)
def baseContourHolonomy (W : F.GaugeField F.depth) (b : F.Cell → F.Site F.depth) (c : F.Cell × Fin 4)
    (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : UnitQuaternion := pathHolonomy W (b c.1) (contourPath b c e.1 e.2)
end YangMills.Construction.BondMeans
end

namespace YangMills.Construction
open GaugeFixing (pathDisplacement pathDisplacement_append pathDisplacement_replicate
  pathDisplacement_axisPath pathHolonomy_append pathHolonomy_reversePath)
open BlockAverages PathHolonomy LumpContours GroupMeans TurnedMeans BondContours SquareDescent
namespace BondMeans
theorem siteOfCoords_minimalOffset {j : ℕ} (x x' : F.Site j) :
    siteOfCoords j (minimalOffset x x') = x' - x := funext fun k => by
  simp [siteOfCoords, minimalOffset, ZMod.coe_valMinAbs]
theorem minimalOffset_add_siteOfCoords (hS : ∀ i, 64 ≤ F.extent i) (x : F.Site F.depth) {o o' : Fin 4 → ℤ}
    (ho : o ∈ centredCube F.blockSide) (ho' : o' ∈ centredCube F.blockSide) :
    minimalOffset (x + siteOfCoords F.depth o) (x + siteOfCoords F.depth o') = o' - o :=
  _root_.YangMills.Construction.BlockAverages.centeredOffsets_after_translation (fun i => by have := hS i; omega) x ho ho'
theorem baseLeg_eq_axisPath (hS : ∀ i, 64 ≤ F.extent i) (b : F.Cell → F.Site F.depth) (y : F.Cell)
    {ob : Fin 4 → ℤ} (hob : ob ∈ centredCube F.blockSide) (hb : b y = refineSite y + siteOfCoords F.depth ob)
    {e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)} (he : e.1 ∈ centredCube F.blockSide) :
    baseLeg b y e = axisPath (e.1 - ob) e.2 := by
  rw [baseLeg, hb, ← GaugeFixing.refineSite_eq_cellCentre, minimalOffset_add_siteOfCoords hS _ hob he]
theorem norm_mul_mul_sub_mul_mul (u v v' w : UnitQuaternion) :
    ‖((u * v * w : UnitQuaternion) : ℍ[ℝ]) - ((u * v' * w : UnitQuaternion) : ℍ[ℝ])‖ = ‖(v : ℍ[ℝ]) - v'‖ := by
  simp only [GaugeFixing.coe_mul_unitQuaternion, ← sub_mul, ← mul_sub, GaugeFixing.norm_mul_coe, GaugeFixing.norm_coe_mul]
theorem oscillationAtMost_of_near {E : Type} (I : Finset E) (f : E → UnitQuaternion) (T : UnitQuaternion)
    (m η : ℝ) (hm : 2 * m ≤ η)
    (h : ∀ e ∈ I, ‖(f e : ℍ[ℝ]) - (T : ℍ[ℝ])‖ ≤ m) : OscillationAtMost I f η := fun e he e' he' => by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T : ℍ[ℝ]) _).trans ?_
  rw [norm_sub_rev (T : ℍ[ℝ])]; linarith only [hm, h e he, h e' he']
theorem refineSite_add_unitStep (y : F.Cell) (i : Fin 4) :
    refineSite (y + unitStep F.top i) = refineSite y + F.blockSide • unitStep F.depth i := by
  have hj : F.depth < F.top := by simp [BlockFrame.top]
  simpa [stepDisplacement] using (BlockLevels.refineSite_add_step F.depth hj y (i, true) :)
theorem baseLeg_end (b : F.Cell → F.Site F.depth) (u : F.Cell) (ξ : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : b u +
    pathDisplacement F.depth (axisPath (minimalOffset (b u) (cellCentre F.depth u + siteOfCoords F.depth ξ)) π) =
    refineSite u + siteOfCoords F.depth ξ := by
    rw [pathDisplacement_axisPath, siteOfCoords_minimalOffset, ← GaugeFixing.refineSite_eq_cellCentre]; abel
theorem baseContour_return (b : F.Cell → F.Site F.depth) (y : F.Cell) (i : Fin 4) (ξ : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) :
      b y + pathDisplacement F.depth
        (axisPath (minimalOffset (b y) (cellCentre F.depth y + siteOfCoords F.depth ξ)) π ++
        List.replicate F.blockSide (i, true)) =
      b (y + unitStep F.top i) + pathDisplacement F.depth (axisPath (minimalOffset (b (y + unitStep F.top i))
          (cellCentre F.depth (y + unitStep F.top i) + siteOfCoords F.depth ξ)) π) := by
    rw [pathDisplacement_append, ← add_assoc, baseLeg_end, baseLeg_end, pathDisplacement_replicate,
      refineSite_add_unitStep]
    simp only [stepDisplacement, if_true]; abel
theorem baseContourHolonomy_eq_mul (X : F.GaugeField F.depth) (b : F.Cell → F.Site F.depth) (y : F.Cell) (i : Fin 4)
    (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : baseContourHolonomy X b (y, i) e = pathHolonomy X (b y) (baseLeg b y e) *
    pathHolonomy X (refineSite y + siteOfCoords F.depth e.1) (List.replicate F.blockSide (i, true)) *
    (pathHolonomy X (b (y + unitStep F.top i)) (baseLeg b (y + unitStep F.top i) e))⁻¹ := by
  show pathHolonomy X (b y) (baseLeg b y e ++ List.replicate F.blockSide (i, true) ++
    reversePath (baseLeg b (y + unitStep F.top i) e)) = _
  simp only [baseLeg]
  rw [pathHolonomy_append, pathHolonomy_append, baseLeg_end, baseContour_return, pathHolonomy_reversePath]
theorem card_allContours (hL : Odd F.blockSide) : (allContours F).card = F.blockSide ^ 4 * 24 := by
  simp [allContours, LatticePaths.card_centredCube hL, Finset.card_product, Finset.card_univ,
    Fintype.card_perm, Nat.factorial]
theorem quatAverage_allContours {j : ℕ} (X : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (hL : Odd F.blockSide) :
    quatAverage (allContours F) (fun e => (contourHolonomy X c e : ℍ[ℝ])) = contourAverage X c := by
  unfold quatAverage contourAverage; rw [card_allContours hL]; unfold allContours
  rw [Finset.sum_product]; congr 1
  push_cast; ring_nf
end BondMeans
end YangMills.Construction

namespace YangMills.Construction.ChainTerms
open BlockAverages LumpContours CellTerms
theorem chainActionEqSumTerms (F : BlockFrame) (a : ℝ) (S : Finset F.Cell) (ha : 0 ≤ a) (hL : Odd F.blockSide)
    (X : F.FieldChain) (k : F.SiteGauge) :
    (∀ z, 0 ≤ cellTerms a S X k z) ∧ gaugedChainAction a S X k = ∑ z ∈ S, cellTerms a S X k z := by
  refine ⟨fun z => ?_, ?_⟩
  · refine add_nonneg (Finset.sum_nonneg fun p _ => CutAction.plaquetteEnergy_nonneg _ p) (mul_nonneg ha ?_)
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun c _ => PatchLocality.gaugedBlockFit_nonneg _ _ _ c
  · unfold gaugedChainAction cellTerms; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    · exact BlockWeights.sum_innerPlaquettes_eq_sum_cells hL S (plaquetteEnergy (X 0))
    · congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        BlockWeights.sum_innerBonds_eq_sum_cells hL S (j + 1) (gaugedBlockFit (X j) (k (j + 1)) (X (j + 1)))
end YangMills.Construction.ChainTerms

namespace YangMills.Construction
/-- Scalar multiplication commutes with all field derivatives, even off the smooth locus. -/
theorem iteratedFDeriv_const_mul_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (g : E → ℝ)
    (a : ℝ) (x : E) (v : Fin k → E) : iteratedFDeriv ℝ k (fun τ => a * g τ) x v = a * iteratedFDeriv ℝ k g x v := by
  have scale (n : ℕ) : iteratedFDeriv ℝ n (a • g) = a • iteratedFDeriv ℝ n g := by
    induction n with
    | zero =>
      funext y; ext w; rfl
    | succ n ih =>
      funext y; ext w; rw [iteratedFDeriv_succ_apply_left, ih]
      exact congrArg (fun D => D y (w 0) (Fin.tail w)) (fderiv_const_smul_field (𝕜 := ℝ) (f := iteratedFDeriv ℝ n g) a)
  exact congrArg (fun f => f x v) (scale k)
end YangMills.Construction

namespace YangMills.Construction.TorusLumps.DensityExpansion
open BlockAverages TorusFields ColdStepAtMirrorFrames
variable {n k : ℕ}
theorem mixedDeriv_const_mul (a : ℝ) (G : TorusField n → ℝ) (W : TorusField n)
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) : mixedDeriv (fun W => a * G W) W c X = a *
    mixedDeriv G W c X := iteratedFDeriv_const_mul_eval (fun σ => G (perturb c X σ W)) a 0 (fun l => Pi.single l 1)
theorem mixedDeriv_sub_const (hk : 1 ≤ k) (G : TorusField n → ℝ) (a : ℝ) (W : TorusField n) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) : mixedDeriv (fun W => G W - a) W c X = mixedDeriv G W c X := by
  unfold mixedDeriv; rw [iteratedFDeriv_sub_const_eq_of_ne_zero (show k ≠ 0 by omega)]
end YangMills.Construction.TorusLumps.DensityExpansion
