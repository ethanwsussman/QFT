import YangMills.Polymers.Contours.AdmissionEqualInBoxes
import YangMills.Polymers.Contours.ContoursOnTheTorus
import YangMills.Polymers.Contours.ChartOnTheTorus
set_option linter.unusedSectionVars false
noncomputable section
open scoped Quaternion
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.TorusFrame
open YangMills.Construction.StepCosts YangMills.Construction.TopLevelSites
namespace YangMills.Construction.ClusterExpansionOfAStep
namespace LevelShare
theorem parentBlock_ancestorSite {L t n : ℕ} [NeZero n] [NeZero L] (hL : Odd L) {j : ℕ} (hj : j ≤ t)
    (x : (torusFrame L t n).Site j) :
    parentBlock L (toTorusSite (n * L) (ancestorSite (F := torusFrame L t n) t x)) = siteOfCell (enclosingCell x) := by
  have he : ∀ i, (torusFrame L t n).extent i = n := fun _ => rfl
  have hp : ∀ i, (torusFrame L t n).period (torusFrame L t n).depth i = n * L := period_depth_of_extent he
  have h := TopLevelSites.enclosingCell_torusSiteInFrame he
    (toTorusSite (n * L) (ancestorSite (F := torusFrame L t n) t x))
  erw [torusSiteInFrame_toTorusSite hp,
    MinimizingChart.enclosingCell_ancestorSite (F := torusFrame L t n) hL hj] at h
  exact ((congrArg (siteOfCell (L := L) (t := t) (m := n)) h).trans (siteOfCell_torusSiteInFrame _)).symm
open ColdFieldSecondVariation
section Carry
variable (L k : ℕ) (side : Fin 4 → ℕ)
abbrev coarseFrame : BlockFrame := ⟨L, k + 1, side⟩
abbrev refinedFrame : BlockFrame := ⟨L, k, fun i => side i * L⟩
variable {L k side}
theorem period_upper_eq {j : ℕ} (hj : j ≤ k + 1) (i : Fin 4) :
    (refinedFrame L k side).period j i = (coarseFrame L k side).period j i :=
  (ColdStepAtMirrorFrames.lowerFrame_period (L := L) (j := k) (ext := side) j hj i).symm
def toLower (j : ℕ) (x : (refinedFrame L k side).Site j) : (coarseFrame L k side).Site j :=
  siteOfCoords j (siteCoords x)
def toUpper (j : ℕ) (x : (coarseFrame L k side).Site j) : (refinedFrame L k side).Site j :=
  siteOfCoords j (siteCoords x)
theorem toLower_toUpper {j : ℕ} (hj : j ≤ k + 1) (x : (coarseFrame L k side).Site j) :
    toLower j (toUpper j x) = x := FrameTorusAction.transferSite_transferSite' (period_upper_eq hj) x

abbrev liftChain (X : (coarseFrame L k side).FieldChain) : (refinedFrame L k side).FieldChain :=
  ColdInduction.chainBelow X
def lowerChain (Z : (refinedFrame L k side).FieldChain) : (coarseFrame L k side).FieldChain :=
  fun j => FrameTransfer.transferField _ j (Z j)
theorem liftChain_lowerChain (Z : (refinedFrame L k side).FieldChain) {j : ℕ} (hj : j ≤ k + 1) :
    liftChain (lowerChain Z) j = Z j := funext fun x => congrArg (Z j) ((siteEquivBelow hj).apply_symm_apply x)

-- It suffices to identify the cells at the new top. The lower-chain
-- reindexing theorem then identifies every level below it.
def SitesCorrespond (Sa : Finset (coarseFrame L k side).Cell) (Sb : Finset (refinedFrame L k side).Cell) : Prop :=
  Odd L ∧ Sb = cellsBelow Sa
section Sets
open scoped Classical
variable {Sa : Finset (coarseFrame L k side).Cell} {Sb : Finset (refinedFrame L k side).Cell}
theorem chainAction_liftChain (hm : SitesCorrespond Sa Sb) (a : ℝ) (X : (coarseFrame L k side).FieldChain) :
    chainAction a Sb (liftChain X) = chainActionBelow a Sa X := by
  rw [hm.2]; exact (ColdInduction.cost_below hm.1 a Sa le_rfl X).symm
theorem chainActionBelow_lowerChain (hm : SitesCorrespond Sa Sb) (a : ℝ) (Z : (refinedFrame L k side).FieldChain) :
    chainActionBelow a Sa (lowerChain Z) = chainAction a Sb Z :=
  (chainAction_liftChain hm _ _).symm.trans (ColdInduction.cost_congr a Sb _ _ _ fun _ hj => liftChain_lowerChain Z hj)

theorem cellShare_liftChain (hm : SitesCorrespond Sa Sb) (a : ℝ) (X : (coarseFrame L k side).FieldChain)
    (y : (coarseFrame L k side).Site (k + 1)) :
    cellShare a Sb (toUpper (k + 1) y) (liftChain X) = chainSiteShare a Sa y X := by
  rw [hm.2]; symm
  have enc {j} (hj : j ≤ k + 1) (x : (coarseFrame L k side).Site j) :
      enclosingCell (siteEquivBelow hj x) = toUpper (k + 1) y ↔ ancestorSite (k + 1) x = y := by
    rw [enclosingCell_below]; exact (siteEquivBelow (L := L) (side := side) (le_refl (k + 1))).injective.eq_iff
  unfold cellShare chainSiteShare; refine congrArg₂ (· + ·) ?_ (congrArg (a * ·) ?_)
  · have h0 := Nat.zero_le (k + 1)
    refine Finset.sum_equiv (plaquetteEquivBelow h0) (mem_innerPlaquettes_below_iff hm.1 h0 Sa) fun p _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · have corners : plaquetteCorners (plaquetteEquivBelow h0 p) = (plaquetteCorners p).image (siteEquivBelow h0) := by
        change plaquetteCorners (siteEquivBelow h0 p.1, p.2) = _
        simp [plaquetteCorners, map_add, siteEquivBelow_unitStep]
      rw [corners, Finset.sum_image (siteEquivBelow h0).injective.injOn]
      exact Finset.sum_congr rfl fun x _ => if_congr (enc h0 x).symm rfl rfl
    · exact congrArg (fun q : UnitQuaternion => 1 - (q : ℍ[ℝ]).re) (ColdInduction.holonomy_below X h0 p).symm
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ k + 1 := Finset.mem_range.mp hj
    refine Finset.sum_equiv (bondEquivBelow hj') (mem_innerBonds_below_iff hm.1 hj' Sa) fun b _ => ?_
    refine congrArg₂ (· * ·) ?_ (ColdInduction.fit_below X hj' b).symm
    have h := enc hj' (b.1 + BlockAverages.unitStep _ b.2); rw [map_add, siteEquivBelow_unitStep] at h
    exact congrArg₂ (· + ·) (if_congr (enc hj' b.1).symm rfl rfl) (if_congr h.symm rfl rfl)
theorem cellShare_congr (a : ℝ) (y : (refinedFrame L k side).Cell) (Z Z' : (refinedFrame L k side).FieldChain)
    (h : ∀ j, j ≤ k + 1 → Z j = Z' j) : cellShare a Sb y Z = cellShare a Sb y Z' := by
  have h0 : Z 0 = Z' 0 := h 0 (by omega)
  unfold cellShare; refine congrArg₂ (· + ·) ?_ (congrArg (a * ·) ?_)
  · exact Finset.sum_congr rfl fun p _ => by rw [h0]
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun c _ => ?_
    have hj' : j + 1 ≤ k + 1 := Finset.mem_range.1 hj
    rw [(h j (by omega) : Z j = Z' j), (h (j + 1) hj' : Z (j + 1) = Z' (j + 1))]

theorem sitesCorrespond_of_sharePeriods (h : SharePeriods (coarseFrame L k side) (refinedFrame L k side) (k + 1)) :
    SitesCorrespond (finiteCells (coarseFrame L k side)) (finiteCells (refinedFrame L k side)) := by
  refine ⟨h.blockSide_odd, Finset.ext fun x => iff_of_true (TopLevelSites.mem_finiteCells h.extent_pos_right x) ?_⟩
  obtain ⟨y, rfl⟩ := (siteEquivBelow (L := L) (side := side) (le_refl (k + 1))).surjective x
  exact Finset.mem_image_of_mem _ (mem_sitesOfCells_finiteCells h.blockSide_odd h.extent_pos_left h.le_top_left y)
end Sets
end Carry
section Torus
variable (L k n : ℕ)
abbrev lowerFrame := coarseFrame L k (fun _ => n)
abbrev upperFrame := refinedFrame L k (fun _ => n)
variable {L k n}
theorem torusSiteInFrame_upper {k : ℕ} (y : TorusSite (n * L)) :
    torusSiteInFrame (upperFrame L k n) (k + 1) y = toUpper (k + 1) (torusSiteInFrame (lowerFrame L k n) (k + 1) y) :=
  funext fun i => (FrameTorusAction.intCast_cast_intCast (period_upper_eq (L := L) (k := k) (side := fun _ => n) (j := k + 1) le_rfl i).symm _).symm

theorem sitesCorrespond_sitesInBlocks [NeZero n] [NeZero L] (hL : Odd L) (S : Finset (TorusSite n)) :
    SitesCorrespond (cellsOfSites (lowerFrame L k n) S) (cellsOfSites (upperFrame L k n) (sitesInBlocks L S)) := by
  have ht : ∀ i, (upperFrame L k n).extent i = n * L := fun _ => rfl
  have hb : ∀ i, (lowerFrame L k n).extent i = n := fun _ => rfl
  refine ⟨hL, Finset.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (torusSiteEquiv (period_top_of_extent ht)).surjective x
  erw [torusSiteInFrame_mem_cellsOfSites_iff ht]
  change y ∈ sitesInBlocks L S ↔ torusSiteInFrame (upperFrame L k n) (k+1) y ∈ cellsBelow _
  rw [torusSiteInFrame_upper]
  erw [mem_cellsBelow_iff (L := L) (side := fun _ => n) (t := k) hL,
    enclosingCell_torusSiteInFrame hb, torusSiteInFrame_mem_cellsOfSites_iff hb]
  simp [sitesInBlocks]
end Torus
section Split
variable {L t n : ℕ}
theorem period_depth (i : Fin 4) : (torusFrame L t n).period t i = n * L := by apply CongruentAdmission.torusFrame_period_depth
open Classical
theorem sum_sitesInBlocks_ancestorSite [NeZero n] [NeZero L] (hL : Odd L) {j : ℕ} (hj : j ≤ t)
    (x : (torusFrame L t n).Site j) (Y : TorusSite n) (c : ℝ) : ∑ y ∈ sitesInBlocks L {Y},
        (if ancestorSite (F := torusFrame L t n) t x = torusSiteInFrame (torusFrame L t n) t y then c else 0) =
      if (enclosingCell x : (torusFrame L t n).Cell) =
        torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top Y then c else 0 := by
  have hp : ∀ i, (torusFrame L t n).period t i = n * L := period_depth
  set y0 : TorusSite (n * L) := toTorusSite (n * L) (ancestorSite (F := torusFrame L t n) t x) with hy0
  have e (y : TorusSite (n * L)) : ancestorSite (F := torusFrame L t n) t x =
    torusSiteInFrame (torusFrame L t n) t y ↔ y0 = y := (TopLevelSites.torusSiteEquiv hp).symm.eq_symm_apply
  simp only [e, Finset.sum_ite_eq, sitesInBlocks, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, hy0, parentBlock_ancestorSite hL hj]
  have ht : ∀ i, (torusFrame L t n).period (torusFrame L t n).top i = n := period_torusFrame
  exact if_congr (TopLevelSites.torusSiteEquiv ht).symm.apply_eq_iff_eq_symm_apply rfl rfl
theorem cellShare_eq_sum_add [NeZero n] [NeZero L] (hL : Odd L) (a : ℝ) (S : Finset (torusFrame L t n).Cell)
    (X : (torusFrame L t n).FieldChain) (Y : TorusSite n) :
    cellShare a S (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top Y) X =
      ∑ y ∈ sitesInBlocks L {Y}, chainSiteShare a S (torusSiteInFrame (torusFrame L t n) t y) X +
      a * ∑ c ∈ innerBonds S (t + 1), ((if (enclosingCell c.1 : (torusFrame L t n).Cell) =
            torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top Y then (1 / 2 : ℝ) else 0) +
          (if (enclosingCell (c.1 + BlockAverages.unitStep (t + 1) c.2) : (torusFrame L t n).Cell) =
            torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top Y then (1 / 2 : ℝ) else 0)) *
        blockFit (j := t) (X t) (X (t + 1)) c := by
  have hr1 : Finset.range (torusFrame L t n).top = Finset.range (t + 1) := rfl
  have hr2 : Finset.range (torusFrame L t n).depth = Finset.range t := rfl
  unfold cellShare chainSiteShare; rw [hr1, hr2, Finset.sum_range_succ, mul_add, ← add_assoc]
  refine congrArg (· + _) ?_; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ (congrArg (a * ·) ?_)
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun x _ => (sum_sitesInBlocks_ancestorSite hL (Nat.zero_le t) x Y _).symm
  · rw [Finset.sum_comm (s := sitesInBlocks L {Y})]; refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ t := Finset.mem_range.1 hj
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    erw [← Finset.sum_mul, Finset.sum_add_distrib, sum_sitesInBlocks_ancestorSite hL hj' c.1 Y,
      sum_sitesInBlocks_ancestorSite hL hj' (c.1 + BlockAverages.unitStep (j + 1) c.2) Y]
end Split
section Top
variable {L t n : ℕ}
theorem ancestorSite_self {F : BlockFrame} {j : ℕ} (x : F.Site j) : ancestorSite j x = x := funext fun i => by
  show (((siteCoords x i + ((F.blockSide : ℤ) ^ (j - j) - 1) / 2) / (F.blockSide : ℤ) ^ (j - j) : ℤ) :
    ZMod (F.period j i)) = x i
  simp only [Nat.sub_self, pow_zero, sub_self, Int.zero_ediv, add_zero, Int.ediv_one]
  exact ZMod.intCast_zmod_cast (x i)
open Classical
theorem sum_half_weights [NeZero n] (S : Finset (TorusSite n)) (Y : TorusSite n) (hY : Y ∈ S) (e : TorusSite n)
    (g : TorusSite n → ℝ) :
    ∑ x : TorusSite n, (if x ∈ S ∧ x + e ∈ S then
        ((if x = Y then (1 / 2 : ℝ) else 0) + (if x + e = Y then (1 / 2 : ℝ) else 0)) * g x else 0) =
      1 / 2 * ((if Y + e ∈ S then g Y else 0) + (if Y - e ∈ S then g (Y - e) else 0)) := by
  -- Count each end of the bond separately, also when the two ends coincide.
  let w := fun x : TorusSite n => if x ∈ S ∧ x + e ∈ S then (1 / 2 : ℝ) * g x else 0
  trans (∑ x : TorusSite n, if x = Y then w x else 0) + ∑ x : TorusSite n, if x = Y - e then w x else 0
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [← eq_sub_iff_add_eq]; by_cases hx : x ∈ S ∧ x + e ∈ S
    · simp only [w, if_pos hx, add_mul, ite_mul, zero_mul]
    · simp [w, hx]
  · rw [Finset.sum_ite_eq', Finset.sum_ite_eq', mul_add]; simp [w, hY, mul_ite]
theorem sum_top_bonds [NeZero n] (S : Finset (TorusSite n)) (Y : TorusSite n) (hY : Y ∈ S)
    (g : TorusBond n → ℝ) (f : (torusFrame L t n).Cell × Fin 4 → ℝ)
    (hf : ∀ b : TorusBond n, f (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top b.1, b.2) = g b) :
    ∑ c ∈ innerBonds (cellsOfSites (torusFrame L t n) S) (t + 1), ((if (enclosingCell c.1 : (torusFrame L t n).Cell) =
            torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top Y then (1 / 2 : ℝ) else 0) +
          (if (enclosingCell (c.1 + BlockAverages.unitStep (t + 1) c.2) : (torusFrame L t n).Cell) =
            torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top Y then (1 / 2 : ℝ) else 0)) * f c =
      1 / 2 * ∑ i : Fin 4, ((if Y + TorusFields.unitStep n i ∈ S then g (Y, i) else 0) +
        (if Y - TorusFields.unitStep n i ∈ S then g (Y - TorusFields.unitStep n i, i) else 0)) := by
  have hp : ∀ i, (torusFrame L t n).period (t + 1) i = n := period_torusFrame
  have hsame (x : TorusSite n) : torusSiteInFrame (torusFrame L t n) (t + 1) x = torusSiteInFrame
    (torusFrame L t n) (torusFrame L t n).top Y ↔ x = Y := (TopLevelSites.torusSiteEquiv hp).injective.eq_iff
  have hmem (x : TorusSite n) : torusSiteInFrame (torusFrame L t n) (t + 1) x ∈ sitesOfCells (cellsOfSites
    (torusFrame L t n) S) (t + 1) ↔ x ∈ S := (BlockAverages.mem_sitesOfCells_top (F := torusFrame L t n)).trans
    (TopLevelSites.torusSiteInFrame_mem_cellsOfSites_iff (F := torusFrame L t n) (fun _ => rfl))
  have htop (x : (torusFrame L t n).Site (t + 1)) :
      (enclosingCell x : (torusFrame L t n).Cell) = x := ancestorSite_self x
  have hfit (x : TorusSite n) (i : Fin 4) : f (torusSiteInFrame (torusFrame L t n) (t + 1) x, i) = g (x, i) := hf (x, i)
  trans ∑ b ∈ (Finset.univ : Finset (TorusBond n)).filter
      (fun b => b.1 ∈ S ∧ b.1 + TorusFields.unitStep n b.2 ∈ S),
    ((if b.1 = Y then (1 / 2 : ℝ) else 0) +
      (if b.1 + TorusFields.unitStep n b.2 = Y then (1 / 2 : ℝ) else 0)) * g b
  · symm
    have happly (x : TorusSite n) : TopLevelSites.torusSiteEquiv hp x = torusSiteInFrame (torusFrame L t n) (t + 1) x := rfl
    refine Finset.sum_equiv ((TopLevelSites.torusSiteEquiv hp).prodCongr (Equiv.refl _)) ?_ ?_
    · rintro ⟨x, i⟩
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, happly, Finset.mem_filter,
        Finset.mem_univ, true_and, ChartOverTop.mem_innerBonds, ← TopLevelSites.torusSiteInFrame_step hp, hmem]
    · rintro ⟨x, i⟩ _
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, happly,
        htop, ← TopLevelSites.torusSiteInFrame_step hp]
      erw [hfit x i, hsame x, hsame (x + TorusFields.unitStep n i)]
      split_ifs <;> rfl
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_half_weights S Y hY (TorusFields.unitStep n i) fun x => g (x, i)
end Top
variable {L t n : ℕ} in
theorem blockFit_readAtLevel [NeZero n] [NeZero L] (W : TorusField (n * L)) (V : TorusField n) (b : TorusBond n) :
    blockFit (F := torusFrame L t n) (j := t) (readAtLevel (torusFrame L t n) t W) (readAtLevel
    (torusFrame L t n) (t + 1) V) (torusSiteInFrame (torusFrame L t n) (t + 1) b.1, b.2) = blockFitAt L W V b := by
  exact (TorusContours.blockFit_readAtLevel (F := torusFrame L t n) (n := n) (fun _ => rfl) W V b.1 b.2).trans
    (TorusContours.blockFit_readAtLevel (F := stepBlockFrame L n) (n := n) (fun _ => rfl) W V b.1 b.2).symm
variable {L n : ℕ}
-- Zero
theorem mem_sitesOfCells_zero [NeZero n] [NeZero L] (hL : Odd L) (S : Finset (TorusSite n))
    (x : (torusFrame L 0 n).Site 0) :
    x ∈ sitesOfCells (cellsOfSites (torusFrame L 0 n) S) 0 ↔ toTorusSite (n * L) x ∈ sitesInBlocks L S := by
  have h1 : toTorusSite (n * L) x ∈ sitesInBlocks L S ↔ parentBlock L (toTorusSite (n * L) x) ∈ S := by
    simp [sitesInBlocks]
  have h2 := parentBlock_ancestorSite (t := 0) (n := n) hL (le_refl 0) x; rw [ancestorSite_self] at h2
  rw [LumpContours.BlockLevels.mem_sitesOfCells_iff (F := torusFrame L 0 n) (Nat.zero_le _) hL, h1, h2]
  exact TopLevelSites.mem_cellsOfSites_iff (F := torusFrame L 0 n) (n := n) (fun _ => rfl)
theorem mem_plaquetteCorners_iff [NeZero n] [NeZero L] (x : TorusSite (n * L)) (μ ν : Fin 4)
    (z : (torusFrame L 0 n).Site 0) : z ∈ plaquetteCorners ((torusSiteInFrame (torusFrame L 0 n) 0 x,
    μ, ν) : (torusFrame L 0 n).Site 0 × Fin 4 × Fin 4) ↔ toTorusSite (n * L) z ∈ plaquetteVertices x μ ν := by
  have hp : ∀ i, (torusFrame L 0 n).period 0 i = n * L := period_depth
  rw [TopLevelSites.mem_plaquetteCorners_iff_toTorusSite hp, toTorusSite_torusSiteInFrame hp]
theorem mem_plaquettesIn_iff [NeZero n] [NeZero L] (hL : Odd L) (S : Finset (TorusSite n))
    (p : TorusPlaquette (n * L)) : p ∈ plaquettesIn (sitesInBlocks L S) ↔ ((torusSiteInFrame (torusFrame L 0 n) 0 p.1,
    p.2) : (torusFrame L 0 n).Site 0 × Fin 4 × Fin 4) ∈ innerPlaquettes (cellsOfSites (torusFrame L 0 n) S) 0 := by
  have hp : ∀ i, (torusFrame L 0 n).period 0 i = n * L := period_depth
  refine ⟨?_, fun h => ?_⟩
  · exact TopLevelSites.mem_innerPlaquettes_of_mem_torusPlaquettes hp (fun z hz => by
      rw [mem_sitesOfCells_zero hL, toTorusSite_torusSiteInFrame hp]
      exact hz)
  · have ht := TopLevelSites.mem_torusPlaquettes_of_mem_innerPlaquettes hp
      (fun z hz => (mem_sitesOfCells_zero hL S z).mp hz) h
    rwa [toTorusSite_torusSiteInFrame hp] at ht
open Classical in
theorem levelShare_zero [NeZero n] [NeZero L] (hL : Odd L) (hN : 2 ≤ n * L) (a : ℝ) (S : Finset (TorusSite n))
    (W : TorusField (n * L)) (Z : (torusFrame L 0 n).FieldChain) (hZ : Z 0 = readAtLevel (torusFrame L 0 n) 0 W)
    (y : TorusSite (n * L)) : levelShare a L 0 (sitesInBlocks L S) y W =
      chainSiteShare a (cellsOfSites (torusFrame L 0 n) S) (torusSiteInFrame (torusFrame L 0 n) 0 y) Z := by
  have hp : ∀ i, (torusFrame L 0 n).period 0 i = n * L := period_depth
  let e := TopLevelSites.torusSiteEquiv hp
  have h2 : Finset.range (torusFrame L 0 n).depth = ∅ := rfl
  unfold chainSiteShare; rw [h2, Finset.sum_empty, mul_zero, add_zero]
  show ∑ p ∈ plaquettesIn (sitesInBlocks L S),
      (((plaquetteVertices p.1 p.2.1 p.2.2).count y : ℕ) : ℝ) / 4 * plaquetteEnergy W p.1 p.2.1 p.2.2 = _
  refine Finset.sum_equiv (e.prodCongr (Equiv.refl _)) (fun p => mem_plaquettesIn_iff hL S p) ?_
  rintro ⟨x, μ, ν⟩ hpl
  have hlt : μ < ν := by simp only [plaquettesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hpl; exact hpl.1
  refine congrArg₂ (· * ·) ?_ ?_
  · have hperiod (i) : (torusFrame L 0 n).period 0 i ≠ 1 := by rw [hp]; omega
    have hn : (plaquetteVertices x μ ν).Nodup := by
      rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
      change (plaquetteVertices x μ ν).toFinset.card = 4
      refine (Finset.card_equiv e ?_).trans
        (MinimalCellShareSum.card_plaquetteCorners (F := torusFrame L 0 n) hperiod (e x) (ne_of_lt hlt))
      intro z
      change z ∈ (plaquetteVertices x μ ν).toFinset ↔ torusSiteInFrame (torusFrame L 0 n) 0 z ∈
        plaquetteCorners (torusSiteInFrame (torusFrame L 0 n) 0 x, μ, ν)
      rw [List.mem_toFinset, mem_plaquetteCorners_iff, toTorusSite_torusSiteInFrame hp]
    show (((plaquetteVertices x μ ν).count y : ℕ) : ℝ) / 4 =
      ∑ z ∈ plaquetteCorners ((torusSiteInFrame (torusFrame L 0 n) 0 x, μ, ν) :
        (torusFrame L 0 n).Site 0 × Fin 4 × Fin 4),
        if ancestorSite 0 z = torusSiteInFrame (torusFrame L 0 n) 0 y then (1 / 4 : ℝ) else 0
    simp only [hn.count, ancestorSite_self, Finset.sum_ite_eq', mem_plaquetteCorners_iff,
      toTorusSite_torusSiteInFrame hp]
    split <;> norm_num
  · show plaquetteEnergy W x μ ν = 1 - ((plaquetteHolonomy (Z 0) ((torusSiteInFrame (torusFrame L 0 n) 0 x, μ, ν) :
        (torusFrame L 0 n).Site 0 × Fin 4 × Fin 4) : UnitQuaternion) : ℍ[ℝ]).re
    rw [hZ, FrameTorusAction.plaquetteHolonomy_readAtLevel_eq hp, toTorusSite_torusSiteInFrame hp]; rfl
-- Lower
theorem readAtLevel_toLower {k : ℕ} (W : TorusField (n * L)) (s : (upperFrame L k n).Site (k + 1)) (i : Fin 4) :
    readAtLevel (lowerFrame L k n) (k + 1) W (toLower (k + 1) s) i = readAtLevel (upperFrame L k n) (k + 1) W s i := by
  have hc : siteCoords (toLower (k + 1) s) = siteCoords s :=
    FrameTorusAction.siteCoords_transferSite (period_upper_eq (L := L) (k := k) (side := fun _ => n) le_rfl) s
  show W (fun j => ((siteCoords (toLower (k + 1) s) j : ℤ) : ZMod (n * L))) i =
    W (fun j => ((siteCoords s j : ℤ) : ZMod (n * L))) i
  rw [hc]
theorem exists_chain_levelShare [NeZero n] [NeZero L] (hlv : minimalChainExistenceStatement) (hL : Odd L)
    (hN : 2 ≤ n * L) (a : ℝ) (ha : 0 ≤ a) (S : Finset (TorusSite n)) (W : TorusField (n * L)) (t : ℕ) :
    ∃ Z : (torusFrame L t n).FieldChain, Z t = readAtLevel (torusFrame L t n) t W ∧
      chainActionBelow a (cellsOfSites (torusFrame L t n) S) Z ≤
        minimalAction a (cellsOfSites (torusFrame L t n) S) t (readAtLevel (torusFrame L t n) t W) ∧
      ∀ y : TorusSite (n * L), levelShare a L t (sitesInBlocks L S) y W =
        chainSiteShare a (cellsOfSites (torusFrame L t n) S) (torusSiteInFrame (torusFrame L t n) t y) Z := by
  cases t with
  | zero =>
    obtain ⟨Z, hZ, ht⟩ := BlockAverages.MinimalChain.exists_chain_partialChainAction_eq a
      (cellsOfSites (torusFrame L 0 n) S) 0 (readAtLevel (torusFrame L 0 n) 0 W)
    exact ⟨Z, hZ, ht.le, fun y => levelShare_zero hL hN a S W Z hZ y⟩
  | succ k =>
    have hm := sitesCorrespond_sitesInBlocks (k := k) hL S
    have hex : ∃ X, IsMinimalChain a (cellsOfSites (upperFrame L k n) (sitesInBlocks L S))
        (readAtLevel (upperFrame L k n) (k + 1) W) X := by
      obtain ⟨X, hX, -⟩ := (hlv (upperFrame L k n) a (cellsOfSites (upperFrame L k n) (sitesInBlocks L S)) ha).2.2.2
        (readAtLevel (upperFrame L k n) (k + 1) W)
      exact ⟨X, hX⟩
    have hX₀ := hex.choose_spec
    set X₀ := hex.choose with hX₀d
    have hA : lowerChain X₀ (k + 1) = readAtLevel (lowerFrame L k n) (k + 1) W := funext fun s => funext fun i => by
      have h1 : X₀ (k + 1) = readAtLevel (upperFrame L k n) (k + 1) W := hX₀.1
      show X₀ (k + 1) (toUpper (k + 1) s) i = _; rw [h1, ← readAtLevel_toLower, toLower_toUpper le_rfl]
    refine ⟨lowerChain X₀, hA, ?_, fun y => ?_⟩
    · erw [chainActionBelow_lowerChain hm]
      obtain ⟨Z1, hZ1, ht⟩ := BlockAverages.MinimalChain.exists_chain_partialChainAction_eq a
        (cellsOfSites (lowerFrame L k n) S) (k + 1) (readAtLevel (lowerFrame L k n) (k + 1) W)
      have hB : liftChain Z1 (upperFrame L k n).top = readAtLevel (upperFrame L k n) (k + 1) W := funext fun s => funext fun i => by
        show Z1 (k + 1) (toLower (k + 1) s) i = _; exact hZ1.symm ▸ readAtLevel_toLower W s i
      have h1 := hX₀.2 (liftChain Z1) hB
      rw [chainAction_liftChain hm] at h1; exact h1.trans ht.le
    · have e1 : levelShare a L (k + 1) (sitesInBlocks L S) y W = cellShare a (cellsOfSites
        (upperFrame L k n) (sitesInBlocks L S)) (torusSiteInFrame (upperFrame L k n) (k + 1) y) X₀ := dif_pos hex
      rw [e1, torusSiteInFrame_upper]
      exact (cellShare_congr a _ X₀ (liftChain (lowerChain X₀))
        (fun j hj => (liftChain_lowerChain X₀ hj).symm)).trans (cellShare_liftChain hm a (lowerChain X₀) _)
end LevelShare
open LevelShare in
theorem levelShareSplits_holds (hlv : minimalChainExistenceStatement) : LevelShareSplits := by
  intro a δ L _ lam ρ σA cg N ha hL hch t n _ S V s Y hn hs hsσ hS hc hY
  obtain ⟨-, -, -, -, hρ, -, -, -, main⟩ := hch
  have hN : 2 ≤ n * L := by nlinarith [(hL.pos : 0 < L)]
  have hall := main (torusFrame L t n) 1024 (cellsOfSites (torusFrame L t n) S) rfl
    (isAdmissibleAmbient_torusFrame hn) le_rfl (isOrthantRegular_torusFrame hS) s
    (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) hs hsσ (isCold_torusFrame hc)
  obtain ⟨h1, -, h3, -⟩ := hall
  have hW := (minimizingCoordinates_cold (F := torusFrame L t n) (ρ := ρ) hL
    (by linarith [Real.pi_gt_three]) le_rfl h1).1.2.2
  rw [← SettingRegionFacts.readAtLevel_minimizingField] at hW
  obtain ⟨Z, hZ, hlow, hsh⟩ := exists_chain_levelShare hlv hL hN a ha.le S (minimizingField a ρ L t S V) t
  let U := readAtLevel (torusFrame L t n) (torusFrame L t n).top V
  let Z' := Function.update Z (torusFrame L t n).top U
  have hmin := BlockAverages.MinimalChain.extend_minimizer (F := torusFrame L t n) a
    (cellsOfSites (torusFrame L t n) S) U _ hW Z hZ hlow
  have hlo (j) (hj : j ≤ (torusFrame L t n).depth) : Z' j = Z j := update_top_of_le_depth Z U hj
  have e1 : levelShare a L (t + 1) S Y V = cellShare a (cellsOfSites (torusFrame L t n) S)
    (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top Y) Z' := (h3.2.2.1 _ hmin _).symm
  rw [e1, cellShare_eq_sum_add hL]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ =>
    (chainSiteShare_congr a _ _ _ Z hlo).trans (hsh y).symm) (congrArg (a * ·) ?_)
  refine sum_top_bonds (L := L) (t := t) S Y hY (blockFitAt L (minimizingField a ρ L t S V) V)
    (blockFit (j := t) (Z' t) (Z' (t + 1))) fun b => ?_
  have ht : Z' (t + 1) = readAtLevel (torusFrame L t n) (t + 1) V := hmin.1
  erw [hlo t le_rfl, hZ, ht]; exact blockFit_readAtLevel _ V b
end YangMills.Construction.ClusterExpansionOfAStep
end
