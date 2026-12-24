import YangMills.Polymers.Contours.TreesOfABlock
import YangMills.Polymers.Frames.MeansOverContoursOfAFormForm
import YangMills.Polymers.Bounds.TwoLevelsOnOneTorus
import YangMills.Minimizers.Chains.MeansOfAPotential
open scoped Classical
noncomputable section
section
namespace YangMills.Construction.TorusContours
open scoped Quaternion
open BlockAverages LumpContours TorusLumps
section Paths
variable {F : BlockFrame} {j : ℕ}
theorem siteOfCoords_add (a b : Fin 4 → ℤ) :
    (siteOfCoords j (a + b) : F.Site j) = siteOfCoords j a + siteOfCoords j b := by apply GaugeFixing.siteOfCoords_add
theorem siteOfCoords_neg (a : Fin 4 → ℤ) : (siteOfCoords j (-a) : F.Site j) = - siteOfCoords j a :=
  _root_.YangMills.Construction.BlockAverages.siteOfCoords_neg (F := F) j a
theorem siteOfCoords_zero : (siteOfCoords j 0 : F.Site j) = 0 := by apply GaugeFixing.siteOfCoords_zero
end Paths
section BaseContourLengths
open LumpContours
variable {F : BlockFrame}

theorem usedContours_subset_allContours (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth)))
    (b : F.Cell → F.Site F.depth) (d : F.Cell × Fin 4) : usedContours J₀ h b d ⊆ allContours F := by
  classical
  unfold usedContours; split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.filter_subset _ _

end BaseContourLengths

variable {F : BlockFrame} {j m : ℕ} in
theorem intCast_siteCoords (x : F.Site j) [∀ i, NeZero (F.period j i)] (k : Fin 4) :
    ((siteCoords x k : ℤ) : ZMod (F.period j k)) = x k := by simp [siteCoords, ZMod.intCast_zmod_cast]
section Frames
variable {F : BlockFrame} [∀ j i, NeZero (F.period j i)]
section
omit [∀ j i, NeZero (F.period j i)]
theorem top_sub_depth : F.top - F.depth = 1 := by simp [BlockFrame.top]
theorem period_depth (i : Fin 4) : F.period F.depth i = F.period F.top i * F.blockSide := by
  simp [BlockFrame.period, BlockFrame.top]
theorem cellCentre_eq (y : F.Cell) : (cellCentre F.depth y : F.Site F.depth) =
      siteOfCoords F.depth fun i => (F.blockSide : ℤ) * siteCoords y i := by
  simp only [cellCentre, top_sub_depth, pow_one]
end
theorem cellCentre_siteOfCoords (z : Fin 4 → ℤ) :
    (cellCentre F.depth (siteOfCoords F.top z : F.Cell) : F.Site F.depth) =
      siteOfCoords F.depth fun i => (F.blockSide : ℤ) * z i := BlockOffsets.cellCentre_depth_siteOfCoords z
theorem cellCentre_add_unitStep (y : F.Cell) (i : Fin 4) :
    (cellCentre F.depth (y + BlockAverages.unitStep F.top i) : F.Site F.depth) =
      cellCentre F.depth y + siteOfCoords F.depth (Pi.single i (F.blockSide : ℤ)) := by
  rw [GaugeFixing.cellCentre_add_unitStep]; congr 1; funext k
  by_cases h : k = i <;> simp [siteOfCoords, BlockAverages.unitStep, h]
omit [∀ j i, NeZero (F.period j i)] in
theorem siteOfCoords_minimalOffset {j : ℕ} (x x' : F.Site j) :
    siteOfCoords j (minimalOffset x x') = x' - x := by apply BondMeans.siteOfCoords_minimalOffset
theorem pathEndpoint_contourPath (b : F.Cell → F.Site F.depth) (c : F.Cell × Fin 4) (ξ : Fin 4 → ℤ)
    (π : Equiv.Perm (Fin 4)) : b c.1 + GaugeFixing.pathDisplacement F.depth (contourPath b c ξ π) =
      b (c.1 + BlockAverages.unitStep F.top c.2) := by
  rw [contourPath, GaugeFixing.pathDisplacement_append, GaugeFixing.pathDisplacement_append,
    GaugeFixing.pathDisplacement_replicate, GaugeFixing.pathDisplacement_reversePath,
    GaugeFixing.pathDisplacement_axisPath, GaugeFixing.pathDisplacement_axisPath,
    siteOfCoords_minimalOffset, siteOfCoords_minimalOffset, GaugeFixing.cellCentre_add_unitStep]
  simp only [stepDisplacement, if_true, natCast_zsmul]; abel
section
omit [∀ j i, NeZero (F.period j i)]
theorem mem_centredCube_iff {M : ℕ} {z : Fin 4 → ℤ} :
    z ∈ centredCube M ↔ ∀ i, -(((M : ℤ) - 1) / 2) ≤ z i ∧ z i ≤ ((M : ℤ) - 1) / 2 := by apply _root_.YangMills.Construction.LumpContours.CutAction.mem_centredCube
theorem zero_mem_centredCube {M : ℕ} (hM : 1 ≤ M) : (0 : Fin 4 → ℤ) ∈ centredCube M :=
  YangMills.Construction.BlockAverages.centredCube_origin hM
theorem siteAtOffset_eq (y : F.Cell) (z : Fin 4 → ℤ) : (siteAtOffset y z : F.Site F.depth) =
      siteOfCoords F.depth fun i => (F.blockSide : ℤ) * siteCoords y i + z i := by
  rw [siteAtOffset, cellCentre_eq]; funext k; simp [siteOfCoords]
theorem mem_sitesBelow_iff (y : F.Cell) (x : F.Site F.depth) :
    x ∈ sitesBelow F.depth y ↔ ∃ z ∈ centredCube F.blockSide, x = siteAtOffset y z := by
  simp only [sitesBelow, top_sub_depth, pow_one, Finset.mem_image, siteAtOffset_eq]
  exact exists_congr fun _ => and_congr Iff.rfl eq_comm
theorem baseSitesAt_subset_sitesBelow (hL : 0 < F.blockSide) {J₀ : ℕ} {h : Finset (Finset (F.Site F.depth))}
    {y : F.Cell} : baseSitesAt J₀ h y ⊆ sitesBelow F.depth y := by
  unfold baseSitesAt; split
  · exact Finset.singleton_subset_iff.mpr ((mem_sitesBelow_iff y _).mpr
      ⟨0, zero_mem_centredCube hL, by rw [siteAtOffset, siteOfCoords_zero, add_zero]⟩)
  · exact Finset.filter_subset _ _
theorem mem_sitesBelow_of_isBaseChoice (hL : 0 < F.blockSide) {J₀ : ℕ} {h : Finset (Finset (F.Site F.depth))}
    {b : F.Cell → F.Site F.depth} (hB : IsBaseChoice J₀ h b) (y : F.Cell) : b y ∈ sitesBelow F.depth y :=
  baseSitesAt_subset_sitesBelow hL (TorusLumps.isBaseChoice_iff_membership.mp hB y)
end
theorem exists_centredCube_of_isBaseChoice (hL : 1 ≤ F.blockSide) {J₀ : ℕ}
    {h : Finset (Finset (F.Site F.depth))} {b : F.Cell → F.Site F.depth}
    (hb : IsBaseChoice J₀ h b) (y : F.Cell) : ∃ z ∈ centredCube F.blockSide, b y = siteAtOffset y z := by
  exact (mem_sitesBelow_iff y _).mp (mem_sitesBelow_of_isBaseChoice hL hb y)
theorem contourMean_gaugeTransform (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth)))
    (γ : F.Site F.depth → UnitQuaternion) (b : F.Cell → F.Site F.depth) (W : F.GaugeField F.depth)
    (c : F.Cell × Fin 4) : contourMean J₀ h b (gaugeTransform γ W) c = ((γ (b c.1) : UnitQuaternion) : ℍ[ℝ]) *
    contourMean J₀ h b W c * (((γ (b (c.1 + BlockAverages.unitStep F.top c.2)))⁻¹ : UnitQuaternion) : ℍ[ℝ]) := by
  unfold contourMean
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [GaugeFixing.pathHolonomy_gaugeTransform, pathEndpoint_contourPath, Submonoid.coe_mul]
end Frames
section Step
variable {L n : ℕ} [NeZero L] [NeZero n]
alias stepBlockFrame_period_zero := _root_.YangMills.Construction.BlockOffsets.period_zero
alias stepBlockFrame_period_one := _root_.YangMills.Construction.BlockOffsets.period_one
theorem parentBlock_siteAtOffset (y : (stepBlockFrame L n).Cell) {z : Fin 4 → ℤ} (hz : z ∈ centredCube L) :
    parentBlock L (toTorusSite (n * L) (siteAtOffset y z : (stepBlockFrame L n).Site 0)) = toTorusSite n y := by
  rw [siteAtOffset_eq, FrameTorusAction.toTorusSite_siteOfCoords (F := stepBlockFrame L n)
    (j := (stepBlockFrame L n).depth) (fun i => stepBlockFrame_period_zero i)]
  exact funext fun k => parentBlock_intCast_of_offset (n := n) (L := L) (siteCoords y k) (z k)
    (abs_le.mpr (mem_centredCube_iff.mp hz k))
end Step
-- Kernels
variable {ℓ : StepParameters} {n : ℕ}
def meanKernel (s : ℝ) (q : ℍ[ℝ]) (g : UnitQuaternion) : ℝ :=
  Real.exp (s * (q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re) / partitionFn (s * ‖q‖)
def baseChoicesOf (ℓ : StepParameters) (n : ℕ) [NeZero n] (H : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0))) :
    Finset ((stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0) :=
  Finset.univ.filter fun b => IsBaseChoice ℓ.baseDepth H b
theorem baseChoices_eq [NeZero n] (ℓ : StepParameters) (W : (stepBlockFrame ℓ.side n).GaugeField 0) :
    baseChoices ℓ W = baseChoicesOf ℓ n (fineHotLumps ℓ W) := rfl
end YangMills.Construction.TorusContours
open scoped Quaternion
namespace YangMills.Construction.TorusLumps.AwayFromLumps
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusLumps YangMills.Construction.TorusContours
variable {F : BlockFrame}
theorem excludedBoxes_eq_empty {J₀ : ℕ} {h : Finset (Finset (F.Site F.depth))} {z : F.Cell}
    (hz : nearbyLumps h z = ∅) : excludedBoxes J₀ h z = ∅ := by
  unfold excludedBoxes; split_ifs
  · rfl
  · rw [hz, Finset.image_empty]
theorem usedContours_eq_allContours {J₀ : ℕ} {h : Finset (Finset (F.Site F.depth))} {b : F.Cell → F.Site F.depth}
    {c : F.Cell × Fin 4} (h1 : nearbyLumps h c.1 = ∅) (h2 : nearbyLumps h (c.1 + BlockAverages.unitStep F.top c.2) = ∅) :
    usedContours J₀ h b c = allContours F := by
  have hf : (allContours F).filter (fun e => IsGoodContour J₀ h b c e.1 e.2) = allContours F := by
    apply Finset.filter_true_of_mem; intro e _ x _ B hB
    rw [excludedBoxes_eq_empty h1, excludedBoxes_eq_empty h2] at hB; simp at hB
  unfold usedContours; split_ifs
  · rfl
  · exact hf
theorem contourMean_eq_contourAverage (hL : 1 ≤ F.blockSide) (hodd : Odd F.blockSide) {J₀ : ℕ}
    {h : Finset (Finset (F.Site F.depth))} {b : F.Cell → F.Site F.depth} {y : F.Cell} {i : Fin 4}
    (W : F.GaugeField F.depth) (h₀ : nearbyLumps h y = ∅) (h₁ : nearbyLumps h (y + unitStep F.top i) = ∅)
    (hb₀ : b y = cellCentre F.depth y) (hb₁ : b (y + unitStep F.top i) = cellCentre F.depth (y + unitStep F.top i)) :
    contourMean J₀ h b W (y, i) = contourAverage (j := F.depth) W (y, i) := by
  have hcard : ((allContours F).card : ℝ) = 24 * (F.blockSide : ℝ) ^ 4 := by
    rw [allContours, Finset.card_product, LatticePaths.card_centredCube hodd, Finset.card_univ, Fintype.card_perm]
    push_cast; norm_num; ring
  have hpath (ξ) (hξ : ξ ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
      contourPath b (y, i) ξ π = bondContour F.blockSide ξ π i := by
    have hoff (z : F.Cell) : minimalOffset (cellCentre F.depth z) (cellCentre F.depth z + siteOfCoords F.depth ξ) = ξ :=
      BlockAverages.centeredOffset_after_translation (cellCentre F.depth z) hξ
    simp only [contourPath, bondContour, hb₀, hb₁, hoff]
  have hrefine : b y = refineSite (j := F.depth) y := by rw [hb₀, cellCentre_eq]; rfl
  have hused : usedContours J₀ h b (y, i) = allContours F := usedContours_eq_allContours (c := (y, i)) h₀ h₁
  unfold contourMean contourAverage; rw [hused, hcard]
  refine congrArg _ ?_; unfold allContours; rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun ξ hξ => Finset.sum_congr rfl fun π _ => ?_
  simp only []; rw [hpath ξ hξ π, hrefine]
end YangMills.Construction.TorusLumps.AwayFromLumps
end

namespace YangMills.Construction.TorusChain
open scoped Quaternion
open BlockAverages TorusFields TorusLumps TorusContours LevelAction StepCosts
variable {F : BlockFrame} {n : ℕ} [NeZero n]
section Top
variable [periodNonzero : ∀ i, NeZero (F.period F.top i)] (hp : ∀ i, F.period F.top i = n)
include hp
omit [∀ i, NeZero (F.period F.top i)] in
theorem cellSupDist_torusSiteInFrame (x y : TorusSite n) :
    cellSupDist (torusSiteInFrame F F.top x) (torusSiteInFrame F F.top y) = supDist x y := by
  unfold cellSupDist supDist; congr 1
  exact funext fun i => natAbs_valMinAbs_sub_intCast_cast (hp i).symm (x i) (y i)
theorem isOrthantRegular_of_isRegularRegion {X : Finset (TorusSite n)} {m : ℕ} (hX : IsRegularRegion X m) :
    IsOrthantRegular (TorusFields.cellsOfSites F X) m := fun z => by
  obtain ⟨eps, he, h⟩ := hX (toTorusSite n z); refine ⟨eps, he, fun q hq hd hh hb hb' => ?_⟩
  have hs : ∀ i, F.extent i = n := fun i => (TopLevelSites.period_top (F := F) i).symm.trans (hp i)
  rw [TopLevelSites.mem_cellsOfSites_iff hs] at hq ⊢
  have hq' : q = torusSiteInFrame F F.top (toTorusSite n q) := (TopLevelSites.torusSiteInFrame_toTorusSite hp q).symm
  have hz' : z = torusSiteInFrame F F.top (toTorusSite n z) := (TopLevelSites.torusSiteInFrame_toTorusSite hp z).symm
  have hd' : supDist (toTorusSite n q) (toTorusSite n z) ≤ m := by
    rwa [← cellSupDist_torusSiteInFrame hp, ← hq', ← hz']
  have := h _ hq hd' hh hb hb'; rwa [TopLevelSites.toTorusSite_add_siteOfCoords hp]
theorem isCold_of_isColdOn {s : ℝ} {X : Finset (TorusSite n)} {W : TorusField n} (h : IsColdOn s X W) :
    IsCold (TorusFields.cellsOfSites F X) F.top s (readAtLevel F F.top W) :=
  TopLevelSites.isCold_readAtLevel_of_torusPlaquettes hp
    (fun z hz => (TopLevelSites.mem_cellsOfSites_iff (F := F)
      (fun i => (TopLevelSites.period_top (F := F) i).symm.trans (hp i))).mp (by rwa [sitesOfCells_at_top] at hz)) h
theorem readAtLevel_perturb {k : ℕ} (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (σ : Fin k → ℝ)
    (W : TorusField n) : readAtLevel F F.top (perturb c Xs σ W) =
      rotatedField (bondSpread (fun l => (torusSiteInFrame F F.top (c l).1, (c l).2)) Xs σ)
        (readAtLevel F F.top W) := RunningCouplingSlope.TorusComparison.readAtLevel_perturb hp c Xs σ W
theorem mixedDeriv_readAtLevel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (G : F.GaugeField F.top → E) (W : TorusField n) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) :
    mixedDeriv (fun W' => G (readAtLevel F F.top W')) W c Xs =
      mixedBondDerivative G (readAtLevel F F.top W) (fun l => (torusSiteInFrame F F.top (c l).1, (c l).2)) Xs := by
  simp only [mixedDeriv, mixedBondDerivative, readAtLevel_perturb hp]
theorem contDiffThreeAt_of_isBondAnalyticAt {G : F.GaugeField F.top → ℝ} {W : TorusField n}
    (hG : IsBondAnalyticAt G (readAtLevel F F.top W)) :
    ContDiffThreeAt (fun W' => G (readAtLevel F F.top W')) W := fun k c Xs => by
  simpa only [readAtLevel_perturb hp] using! (hG k (fun l => (torusSiteInFrame F F.top (c l).1, (c l).2)) Xs).contDiffAt
end Top
theorem sum_finiteCells_eq_sum_sites {L t : ℕ} {M : Type*} [AddCommMonoid M] (g : (torusFrame L t n).Cell → M) :
    ∑ Y ∈ ColdStepAtMirrorFrames.finiteCells (torusFrame L t n), g Y =
      ∑ y : TorusSite n, g (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top y) := by
  have hp (i) : (torusFrame L t n).period (torusFrame L t n).top i = n :=
    TopLevelSites.period_top (F := torusFrame L t n) i
  symm; refine Finset.sum_equiv (TopLevelSites.torusSiteEquiv hp) (fun y => ?_) (fun _ _ => rfl)
  exact iff_of_true (Finset.mem_univ _) (TopLevelSites.mem_finiteCells (F := torusFrame L t n)
    (fun _ => NeZero.pos n) _)
section Sums
variable [∀ j i, NeZero (F.period j i)]
theorem sum_cellShare (h1 : ∀ i, 1 < F.period 0 i) (a : ℝ) (S : Finset F.Cell) (X : F.FieldChain) :
    ∑ Y : F.Cell, cellShare a S Y X = chainAction a S X := by
  unfold cellShare chainAction BlockAverages.wilsonAction
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_mul]; have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp).2.1
    have : ∑ Y : F.Cell, ∑ x ∈ plaquetteCorners p, (if enclosingCell x = Y then (1 / 4 : ℝ) else 0) = 1 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, nsmul_eq_mul]
      have hc : (plaquetteCorners p).card = 4 :=
        MinimalCellShareSum.card_plaquetteCorners (F := F) (fun i => (h1 i).ne') p.1 (ne_of_lt hlt)
      rw [hc]; norm_num
    rw [this, one_mul]
  · congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_mul]
    have : ∑ Y : F.Cell, ((if enclosingCell c.1 = Y then (1 / 2 : ℝ) else 0) +
        (if enclosingCell (c.1 + BlockAverages.unitStep (j + 1) c.2) = Y then (1 / 2 : ℝ) else 0)) = 1 := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]; norm_num
    rw [this, one_mul]
theorem minimalAction_eq_sum_minimalCellShare (hLV : minimalChainExistenceStatement)
    (h1 : ∀ i, 1 < F.period 0 i) {a : ℝ} (ha : 0 ≤ a) (S : Finset F.Cell) (V : F.GaugeField F.top) :
    minimalAction a S F.top V = ∑ Y : F.Cell, minimalCellShare a S Y V := by
  obtain ⟨X1, hm1, ht1⟩ := (hLV F a S ha).2.2.2 V
  have hex : ∃ X, IsMinimalChain a S V X := ⟨X1, hm1⟩
  have hs (Y) : minimalCellShare a S Y V = cellShare a S Y hex.choose := by rw [minimalCellShare, dif_pos hex]
  simp only [hs]; rw [sum_cellShare h1, ← ht1]
  exact le_antisymm (hm1.2 _ hex.choose_spec.1) (hex.choose_spec.2 _ hm1.1)
theorem actionAtLevel_succ_eq_sum_levelShare (hLV : minimalChainExistenceStatement)
    {a : ℝ} (ha : 0 ≤ a) {L : ℕ} (hL : 0 < L) (t : ℕ) (hn : 2 ≤ n) (X : Finset (TorusSite n)) :
    actionAtLevel a L (t + 1) X = fun W => ∑ y, levelShare a L (t + 1) X y W := by
  let F : BlockFrame := torusFrame L t n
  have hp (i) : F.period F.top i = n := by simp [F, torusFrame, BlockFrame.period]
  haveI : ∀ j i, NeZero (F.period j i) := fun j i =>
    ⟨show n * L ^ _ ≠ 0 from mul_ne_zero (NeZero.ne n) (pow_ne_zero _ hL.ne')⟩
  have h1 (i) : 1 < F.period 0 i := by show 1 < n * L ^ _; nlinarith [Nat.one_le_pow (F.top - 0) L hL]
  funext W
  change minimalAction a (cellsOfSites F X) F.top (readAtLevel F F.top W) =
    ∑ y, minimalCellShare a (cellsOfSites F X) (torusSiteInFrame F F.top y) (readAtLevel F F.top W)
  rw [minimalAction_eq_sum_minimalCellShare hLV h1 ha]
  exact (Equiv.sum_comp (TopLevelSites.torusSiteEquiv hp) fun Y => minimalCellShare a (cellsOfSites F X) Y
    (readAtLevel F F.top W)).symm
end Sums
end YangMills.Construction.TorusChain

namespace YangMills.Construction.StepCosts
open BlockAverages
theorem sharesSumToAction (hLV : minimalChainExistenceStatement) : SharesSumToAction := by
  intro a L t n _ S V ha hL hn
  exact (congrFun (TorusChain.actionAtLevel_succ_eq_sum_levelShare hLV ha hL t hn S) V).symm
end YangMills.Construction.StepCosts
end
