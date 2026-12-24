import YangMills.Polymers.Chains.AnalyticSharesOfAColdTopProof
import YangMills.Polymers.Defects.CarriedSitesAndPaths
import YangMills.Response.States.ProductsOfMarksAtOneLevelProof
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages hiding unitStep
open LumpContours hiding supDist
open TorusFields TorusLumps StepSettings StepCosts StepMarks HoleOnTori TorusShares TorusBalls TorusFrame TopLevelSites
-- The total weight of bond twists is uniform in both period and patch radius.
def twistMass (δ : ℝ) : ℝ := 4 * ExponentialSums.expLatticeSum δ
theorem twistMass_nonneg (δ : ℝ) : 0 ≤ twistMass δ := by unfold twistMass ExponentialSums.expLatticeSum; positivity
namespace ShareStability
variable {m : ℕ}
def LeftMovedWithin (ε : ℝ) (G W : TorusField m) : Prop :=
  ∀ x i, ∃ v : imaginaryQuaternions, ‖(v : ℍ[ℝ])‖ ≤ ε ∧ G x i = expUnit v * W x i
theorem norm_mul_expUnit_sub_le (v : imaginaryQuaternions) (g : UnitQuaternion) :
    ‖((expUnit v * g : UnitQuaternion) : ℍ[ℝ]) - g‖ ≤ ‖(v : ℍ[ℝ])‖ := by
  have h := (TopLevelSites.norm_mul_sub_mul_le (expUnit v) (expUnit 0) g g).trans
    (add_le_add (TopLevelSites.norm_expUnit_sub_le v 0) le_rfl)
  simpa [TorusFields.expUnit_zero] using h
theorem isColdOn_of_leftMoved {X : Finset (TorusSite m)} {W G : TorusField m} {s s' ε : ℝ} (hW : IsColdOn X s' W)
    (hG : LeftMovedWithin ε G W) (hs : s' + 4 * ε ≤ s) : IsColdOn X s G := fun x μ ν hμν hc => by
  have h1 (y) (i) : ‖(G y i : ℍ[ℝ]) - W y i‖ ≤ ε := by
    obtain ⟨v, hv, e⟩ := hG y i; rw [e]; exact (norm_mul_expUnit_sub_le v _).trans hv
  linarith [FieldMoves.curvature_le_add_of_close h1 x μ ν, hW x μ ν hμν hc]
def patchField (F : Finset (TorusBond m)) (G W : TorusField m) : TorusField m :=
  fun x i => if (x, i) ∈ F then G x i else W x i
theorem patchField_empty (G W : TorusField m) : patchField ∅ G W = W := by funext x i; simp [patchField]
theorem patchField_insert {F : Finset (TorusBond m)} {G W : TorusField m} {b : TorusBond m} (hb : b ∉ F)
    {v : imaginaryQuaternions} (hv : G b.1 b.2 = expUnit v * W b.1 b.2) :
    patchField (insert b F) G W = multiplyAtBond b v (patchField F G W) := by
  funext x i; rcases (open Classical in Decidable.em ((x, i) = b)) with rfl | h
  · simp [patchField, multiplyAtBond, hb, hv]
  · simp [patchField, multiplyAtBond, h]
-- When the ball wraps round the torus the hypotheses already imply global equality.
theorem abs_levelShare_sub_le_of_agreement {a : ℝ} {L : ℕ} {s₀ A δ : ℝ} (hS : ShareLocality a L s₀ A δ) (hA : 0 ≤ A)
    [NeZero m] (t : ℕ) (X X' : Finset (TorusSite m)) (G W : TorusField m) (y : TorusSite m) (ρ : ℕ)
    (s : ℝ) (hm : 64 ≤ m) (hs0 : 0 < s) (hs : s ≤ s₀)
    (hX : IsLocallyOrthantClosed X 1024) (hX' : IsLocallyOrthantClosed X' 1024)
    (hG : IsColdOn X s G) (hW : IsColdOn X' s W)
    (hρ : 4 ≤ ρ) (hreg : ∀ z, TorusFields.supDist y z ≤ ρ + 1 → (z ∈ X ↔ z ∈ X'))
    (hlink : ∀ z i, TorusFields.supDist y z ≤ ρ + 1 →
      TorusFields.supDist y (z + unitStep m i) ≤ ρ + 1 → G z i = W z i) :
    |levelShare a L t X y G - levelShare a L t X' y W| ≤ A * Real.exp (-(δ * ρ)) := by
  by_cases hside : 2 * ρ + 2 < m
  · refine hS.decay_of_agreement t m X X' G W y ρ s hm hs0 hs hX hX' hG hW hρ
      ⟨hside, fun h hh => hreg _ ((TorusFields.supDist_add_le_of_offsetInBox y hh).trans (Nat.le_succ _)), fun b hb => ?_⟩
    have h := TorusFields.supDist_add_le_of_offsetInBox y hb.1
    exact hlink (y + siteOfInt b.1) b.2 (h.trans (Nat.le_succ _))
      ((TorusFields.supDist_triangle _ _ _).trans (Nat.add_le_add h (TorusFields.supDist_add_unitStep_le _ _)))
  have hall (z) : TorusFields.supDist y z ≤ ρ + 1 := by
    have := TorusFields.two_mul_supDist_le y z; omega
  have he : G = W := funext fun z => funext fun i => hlink z i (hall z) (hall _)
  rw [Finset.ext (fun z => hreg z (hall z)), he, sub_self, abs_zero]; exact mul_nonneg hA (Real.exp_pos _).le
theorem abs_levelShare_sub_le_of_near {a : ℝ} {L : ℕ} {s₀ A δ : ℝ} (hS : ShareLocality a L s₀ A δ) (hA : 0 ≤ A)
    (hδ : 0 < δ) [NeZero m] (t : ℕ) (X X' : Finset (TorusSite m)) (G W : TorusField m) (y : TorusSite m) (ρ : ℕ)
    (s s' ε : ℝ) (hm : 64 ≤ m) (hs0 : 0 < s) (hs : s ≤ s₀) (hε : 0 ≤ ε) (hX : IsLocallyOrthantClosed X 1024)
    (hX' : IsLocallyOrthantClosed X' 1024) (hG : IsColdOn X s G) (hW : IsColdOn X' s' W) (hss : s' + 4 * ε ≤ s)
    (hρ : 4 ≤ ρ) (hreg : ∀ z, TorusFields.supDist y z ≤ ρ + 1 → (z ∈ X ↔ z ∈ X'))
    (hclose : ∀ z i, TorusFields.supDist y z ≤ ρ + 1 → TorusFields.supDist y (z + unitStep m i) ≤ ρ + 1 →
      ∃ v : imaginaryQuaternions, ‖(v : ℍ[ℝ])‖ ≤ ε ∧ G z i = expUnit v * W z i) :
    |levelShare a L t X y G - levelShare a L t X' y W| ≤ A * Real.exp (-(δ * ρ)) + twistMass δ * (A * ε) := by
  let F := Finset.univ.filter fun b : TorusBond m =>
    TorusFields.supDist y b.1 ≤ ρ + 1 ∧ TorusFields.supDist y (b.1 + unitStep m b.2) ≤ ρ + 1
  have hf : ∀ b ∈ F, ∃ v : imaginaryQuaternions, ‖(v : ℍ[ℝ])‖ ≤ ε ∧ G b.1 b.2 = expUnit v * W b.1 b.2 :=
    fun b hb => hclose b.1 b.2 (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
  have patch_close (D : Finset (TorusBond m)) (hD : D ⊆ F) : LeftMovedWithin ε (patchField D G W) W := by
    intro x i; by_cases hb : (x, i) ∈ D
    · simpa only [patchField, if_pos hb] using hf (x, i) (hD hb)
    · exact ⟨0, by simpa using hε, by simp [patchField, hb, TorusFields.expUnit_zero]⟩
  have hc' := isColdOn_of_leftMoved hW (patch_close F (Finset.Subset.refl _)) hss
  have h1 := abs_levelShare_sub_le_of_agreement hS hA t X X' G (patchField F G W) y ρ s hm hs0 hs hX hX' hG hc'
    hρ hreg fun z i h₁ h₂ => by
      have e : (z, i) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩; simp only [patchField, if_pos e]
  refine (abs_sub_le _ _ _).trans (add_le_add h1 ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ExponentialSums.sum_bonds_exp_le hδ y F) (mul_nonneg hA hε))
  generalize hD : F = D
  have hsub : D ⊆ F := by simpa only [hD] using Finset.Subset.refl F
  clear hD
  induction D using Finset.induction_on with
  | empty => simp [patchField_empty]
  | insert b D hb ih =>
    obtain ⟨hbf, hdf⟩ := Finset.insert_subset_iff.mp hsub; obtain ⟨v, hv, e⟩ := hf b hbf
    have hstep := hS.twist_bound t m X' (patchField D G W) b v y s hm hs0 hs hX' (fun τ h0 h1 =>
      isColdOn_of_leftMoved hW (fun x i => by
        by_cases h : (x, i) = b
        · subst b; refine ⟨τ • v, ?_, by simp [multiplyAtBond, patchField, hb]⟩
          change ‖τ • (v : ℍ[ℝ])‖ ≤ ε; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
          exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hv
        · simpa only [multiplyAtBond, if_neg h] using patch_close D hdf x i) hss)
    rw [← patchField_insert hb e, TorusFields.supDist_comm y b.1, ← neg_mul] at hstep
    rw [Finset.sum_insert hb, add_mul, mul_comm (Real.exp _)]
    refine (abs_sub_le _ (levelShare a L t X' y (patchField D G W)) _).trans (add_le_add ?_ (ih hdf))
    exact hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hA) (Real.exp_pos _).le)
end ShareStability
-- Only the two endpoint cells of a bond enter its averaged contour.
theorem abs_blockFit_sub_le {F : BlockFrame} {U : Finset F.Cell} {ε : ℝ}
    (hL : Odd F.blockSide) (hε : 0 ≤ ε) (X X' : F.GaugeField F.depth)
    (V : F.GaugeField F.top) (c : F.Cell × Fin 4) (hc : c ∈ innerBonds U F.top)
    (h : ∀ b ∈ innerBonds U F.depth, ‖(X b.1 b.2 : ℍ[ℝ]) - X' b.1 b.2‖ ≤ ε) :
    |blockFit X V c - blockFit X' V c| ≤ 10 * F.blockSide * ε := by
  have hmean := NearBlockMean.norm_contour_sub_contour_le hL X X' c (fun _ hu π =>
    ChartOverTop.bondContour_dist_le hε hL le_rfl h hc hu π)
  exact (VariationRates.abs_fit_difference_le (BlockAverages.contourAverage X c)
    (BlockAverages.contourAverage X' c) ((V c.1 c.2)⁻¹)).trans (by linarith)
open ColdStepAtMirrorFrames
namespace TorusMinimizer
variable {n L : ℕ} [NeZero n] [NeZero L]
theorem minimizingField_apply (hL : Odd L) (h2 : 2 ≤ n) (a ρ : ℝ) (t : ℕ) (S : Finset (TorusSite n)) (V : TorusField n)
    (x : TorusSite (n * L)) (i : Fin 4) : minimizingField a ρ L t S V x i =
      if IsCrossingBond (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 x, i)
      then expUnit (minimizerCoord a ρ L t S V (x, i)) * V (parentBlock L x) i
      else if IsAxialTreeBond (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 x, i) then 1
      else expUnit (minimizerCoord a ρ L t S V (x, i)) := by
  have h : minimizingField a ρ L t S V x i = TorusCharts.torusChart L (minimizerCoord a ρ L t S V) V x i :=
    TorusCharts.chartedField_readAtLevel (F := torusFrame L t n) (fun _ => rfl) hL h2 (minimizingCoordinates a
    (cellsOfSites (torusFrame L t n) S) (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) ρ) V x i
  have hc : IsCrossingBond (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 x, i) ↔
      TorusCharts.IsBlockEndBond L x i :=
    isCrossingBond_torusSiteInFrame_iff (F := stepBlockFrame L n) (n := n) (fun _ => rfl) hL h2 x i
  have ht : IsAxialTreeBond (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 x, i) ↔
      TorusCharts.IsBlockTreeBond L x i :=
    isAxialTreeBond_torusSiteInFrame_iff (F := stepBlockFrame L n) (n := n) (fun _ => rfl) hL h2 x i
  simp only [h, TorusCharts.torusChart, hc, ht]
end TorusMinimizer
namespace ClassNeighbourhood
open TorusMinimizer ShareStability
variable {n : ℕ} [NeZero n] {R : StepSetup} {s : ChartSetting R n} {c : SettingCore R n}
  {K : Finset (TorusSite (n * R.params.side))} {D : ℕ}
section GeometryAndFrames
theorem mem_piece_of_supDist_le (hK : s.IsPiece c K) {u v : TorusSite (n * R.params.side)}
    (hu : u ∈ K) (hv : v ∈ pieceSites s c) (huv : TorusFields.supDist u v ≤ 10 * R.range) : v ∈ K := by
  obtain ⟨P, hP, rfl⟩ := hK.1
  obtain ⟨X, hX, huX⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨X, hX, mem_of_mem_chainComponents_of_supDist_le (hP hX) huX hv huv⟩
structure Sizes (R : StepSetup) (D : ℕ) : Prop where
  admissible : R.params.Admissible
  zone_le : R.params.side * (D + 8) ≤ R.range
  range_large : 2 ^ 16 ≤ R.range
  nextRange_large : 2 ^ 16 ≤ clusterRange R.nextCoupling
theorem Sizes.near (hS : Sizes R D) {z w : TorusSite (n * R.params.side)} (h : TorusFields.supDist
    (parentBlock R.params.side z) (parentBlock R.params.side w) ≤ D + 4) : TorusFields.supDist z w ≤ R.range := by
  refine (CongruentBoxes.supDist_le_mul_parentBlock_add z w).trans (le_trans ?_ hS.zone_le)
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
theorem exists_near_of_mem_thickening (hS : Sizes R D) {Z : TorusSite n}
    (hz : Z ∈ thickening (D + 4) (blocksNear R.params.side R.range K)) : ∃ u ∈ K,
    ∀ z : TorusSite (n * R.params.side), parentBlock R.params.side z = Z → TorusFields.supDist z u ≤ 6 * R.range := by
  obtain ⟨Y, hY, hZY⟩ := (mem_thickening _ _ _).mp hz
  obtain ⟨w, rfl, u, hu, hd⟩ := mem_blocksNear.mp hY
  refine ⟨u, hu, fun z hzZ => (TorusFields.supDist_triangle z w u).trans ?_⟩
  have := hS.near (z := z) (w := w) (by rwa [hzZ]); omega
theorem not_mem_storedBlockSet_of_zone (hS : Sizes R D) (hK : s.IsPiece c K) {Z Y : TorusSite n}
    (hz : Z ∈ thickening (D + 4) (blocksNear R.params.side R.range K)) (hY : Y ∉ blocksNear R.params.side R.range K)
    (hZY : TorusFields.supDist Z Y ≤ D + 4) : Z ∉ s.storedBlockSet c := fun hZ => by
  obtain ⟨u, hu, hnear⟩ := exists_near_of_mem_thickening hS hz
  obtain ⟨z, hzZ, v, hv, hzv⟩ := (mem_storedBlockSet s c).mp hZ
  obtain ⟨y, hy⟩ := exists_parentBlock_eq R.params.side Y
  refine hY (mem_blocksNear.mpr ⟨y, hy, v, mem_piece_of_supDist_le hK hu hv ?_, ?_⟩)
  · refine (TorusFields.supDist_triangle u z v).trans ?_; rw [TorusFields.supDist_comm u z]
    have := hnear z hzZ; omega
  · refine (TorusFields.supDist_triangle y z v).trans ?_; rw [TorusFields.supDist_comm y z]
    have := hS.near (z := z) (w := y) (by rwa [hzZ, hy]); omega
theorem axialGauge_eq_one_of_blockTree {L : ℕ} [NeZero L] (hL : Odd L) (h2 : 2 ≤ n) (Wf : TorusField (n * L))
    (x : TorusSite (n * L)) (hWf : ∀ b : TorusBond (n * L), parentBlock L b.1 = parentBlock L x →
      IsAxialTreeBond (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 b.1, b.2) → Wf b.1 b.2 = 1) :
    axialGauge 1 (readAtLevel (stepBlockFrame L n) 0 Wf) (torusSiteInFrame (stepBlockFrame L n) 0 x) = 1 := by
  refine (BlockTrees.blockGauge_congr hL h2 Wf (fun _ _ => 1) x (fun z i hz ht => hWf (z, i) hz ht)).trans ?_
  exact ChartOverTop.pathHolonomy_one (F := stepBlockFrame L n) (j := 0) _ _
theorem gaugeAt_fine_eq_one (hL : Odd R.params.side) (h2 : 2 ≤ n) (hm : s.IsCoreOf c) (x : TorusSite (n * R.params.side))
    (hx : parentBlock R.params.side x ∉ s.storedBlockSet c) : gaugeAt s.fine x = 1 :=
  axialGauge_eq_one_of_blockTree hL h2 s.fine x fun b hb ht => hm.fine_on_trees b (by rw [hb]; exact hx) ht
theorem mem_chartBonds_iff {b : TorusBond (n * R.params.side)} : b ∈ StepCosts.chartBonds R.params.side n ↔
    ¬ IsAxialTreeBond (F := stepBlockFrame R.params.side n) (torusSiteInFrame (stepBlockFrame R.params.side n) 0 b.1, b.2) := by
  simp [StepCosts.chartBonds]
def FramesNearMinimizer (s : ChartSetting R n) (C S : Finset (TorusSite n)) (g : ℝ) : Prop :=
  ∀ b ∈ StepCosts.chartBonds R.params.side n, parentBlock R.params.side b.1 ∉ C →
    ‖(s.frame b : ℍ[ℝ]) - (minimizerCoord R.params.coupling R.anchorRadius R.params.side R.depth S s.coarse b : ℍ[ℝ])‖ ≤ g
theorem exists_field_zero_eq (hL : Odd R.params.side) (h2 : 2 ≤ n) (hs : s.IsAdmissible) (hst : s.IsCoreOf c)
    {S : Finset (TorusSite n)} {g : ℝ} (hg : 0 ≤ g) (hf : FramesNearMinimizer s c.core S g)
    (x : TorusSite (n * R.params.side)) (i : Fin 4) (h1 : parentBlock R.params.side x ∉ s.storedBlockSet c)
    (h3 : parentBlock R.params.side (x + unitStep (n * R.params.side) i) ∉ s.storedBlockSet c) :
    ∃ v : imaginaryQuaternions, ‖(v : ℍ[ℝ])‖ ≤ 2 * g ∧
      s.field 0 x i = expUnit v * minimizingField R.params.coupling R.anchorRadius R.params.side R.depth S s.coarse x i := by
  rw [minimizingField_apply hL h2]
  by_cases htree : IsAxialTreeBond (F := stepBlockFrame R.params.side n)
      (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i)
  · refine ⟨0, by simpa using hg, ?_⟩
    have hnc : ¬ IsCrossingBond (F := stepBlockFrame R.params.side n)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i) := htree.1
    have hnf : (x, i) ∉ s.free := fun h => (mem_chartBonds_iff.mp (hs.subset_chart h)) htree
    rw [if_neg hnc, if_pos htree, TorusFields.expUnit_zero, one_mul]
    simpa only [ChartSetting.field, dif_neg hnf] using! hst.fine_on_trees (x, i) h1 htree
  · have hch : (x, i) ∈ StepCosts.chartBonds R.params.side n := mem_chartBonds_iff.mpr htree
    have hnC : parentBlock R.params.side x ∉ c.core := fun h => h1 (Finset.mem_union_left _ h)
    have hfree : (x, i) ∈ s.free := hst.free_eq.symm ▸ Finset.mem_filter.mpr ⟨hch, hnC, fun h => h1 h.1⟩
    have hgap := hf (x, i) hch hnC
    set f : imaginaryQuaternions := s.frame (x, i) with hfdef
    set w : imaginaryQuaternions :=
      minimizerCoord R.params.coupling R.anchorRadius R.params.side R.depth S s.coarse (x, i) with hw
    obtain ⟨v, hlog, hv⟩ := ChartOverTop.exists_expUnit_eq (expUnit f * (expUnit w)⁻¹); refine ⟨v, ?_, ?_⟩
    · refine hv.trans ?_
      rw [← GaugedCriticality.norm_coe_sub_coe]; linarith [TopLevelSites.norm_expUnit_sub_le f w]
    · have hval : s.field 0 x i = chartLink s x i f := by
        simp only [ChartSetting.field, dif_pos hfree]
        have hz : toImaginary ((0 : FreeCoords s.free) ⟨(x, i), hfree⟩) = 0 := BondCoordinates.toImaginary_zero
        rw [hz, add_zero]
      rw [hval, hlog]; unfold chartLink
      rw [gaugeAt_fine_eq_one hL h2 hst x h1, gaugeAt_fine_eq_one hL h2 hst _ h3]
      by_cases hc : IsCrossingBond (F := stepBlockFrame R.params.side n)
          (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i)
      · rw [if_pos hc, if_pos hc]; group
      · rw [if_neg hc, if_neg hc, if_neg htree]; group
def glueFields (L : ℕ) [NeZero L] (Z : Finset (TorusSite n)) (W Wl : TorusField (n * L)) : TorusField (n * L) :=
  open Classical in fun x i => if parentBlock L x ∈ Z then W x i else Wl x i
structure NearPieceData (s : ChartSetting R n) (c : SettingCore R n) (K : Finset (TorusSite (n * R.params.side))) (D : ℕ)
    (S₀ S : Finset (TorusSite n)) (g s' : ℝ) : Prop where
  sizes : Sizes R D
  two_le : 2 ≤ n
  twoBlocks : ContourMeanReadsTwoBlocks
  depth_ge : 16 ≤ D
  admissible : s.IsAdmissible
  core : s.IsCoreOf c
  piece : s.IsPiece c K
  gap_nonneg : 0 ≤ g
  frames_near : FramesNearMinimizer s c.core S g
  cold : IsColdOn (sitesInBlocks R.params.side S) s'
    (minimizingField R.params.coupling R.anchorRadius R.params.side R.depth S s.coarse)
  small : s' + 8 * g < R.params.threshold
  zone_sub : ∀ Z ∈ thickening (D + 6) (blocksNear R.params.side R.range K), Z ∈ S₀
  rest_sub : ∀ Z ∈ S₀, Z ∉ blocksNear R.params.side R.range K → Z ∈ S
  cut_sub : S ⊆ S₀
  mem_cut_of_not_core : ∀ Z, Z ∉ c.core → Z ∈ S
  mem_cut_of_near_not_core : ∀ Z, Z ∉ c.core → ∀ Z', TorusFields.supDist Z' Z ≤ 1 → Z' ∈ S
  gap_le : g ≤ R.ballRadius / 8
  minimizer_small : ∀ b : TorusBond (n * R.params.side),
    ‖(minimizerCoord R.params.coupling R.anchorRadius R.params.side R.depth S s.coarse b : ℍ[ℝ])‖ < Real.pi
  regular_outer : IsLocallyOrthantClosed S₀ 2047
  regular_cut : IsLocallyOrthantClosed S 2047
variable {S₀ S : Finset (TorusSite n)} {g s' : ℝ}
theorem field_extendByZero_of_not_mem (Nb : Finset (TorusSite n)) (ζ : s.freeNear Nb → EuclideanSpace ℝ (Fin 3))
    (x : TorusSite (n * R.params.side)) (i : Fin 4) (hx : parentBlock R.params.side x ∉ Nb) :
    s.field (s.extendByZero Nb ζ) x i = s.field 0 x i := by
  unfold ChartSetting.field; split_ifs with h
  · have hn : (⟨(x, i), h⟩ : s.free) ∉ s.freeNear Nb := fun hm => hx (Finset.mem_filter.mp hm).2
    simp only [ChartSetting.extendByZero, dif_neg hn, Pi.zero_apply]
  · rfl
theorem mem_pieceSites_of_mem_hotSites (hb : NearPieceData s c K D S₀ S g s') {z : TorusSite (n * R.params.side)}
    (hz : z ∈ torusHotSites R.params s.fine) : z ∈ pieceSites s c := by
  have h0 := s.inBalls_zero (R.ballRadius_pos_of_threshold hb.sizes.admissible.σ_pos).le
  unfold torusHotSites at hz; rw [← hb.admissible.hotLumps_eq 0 h0] at hz
  have hsub := (hb.admissible.isHull 0 h0).1 (subset_thickening_self _ _ hz)
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hsub)
theorem side_dvd_fine : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
theorem lump_subset_piece (hb : NearPieceData s c K D S₀ S g s') {l : Finset (TorusSite (n * R.params.side))}
    (hl : l ∈ torusHotLumps R.params s.fine) {z : TorusSite (n * R.params.side)} (hz : z ∈ l)
    {u : TorusSite (n * R.params.side)} (hu : u ∈ K) (hd : TorusFields.supDist z u ≤ 9 * R.range) : l ⊆ K := by
  intro z' hz'
  have h1 := _root_.YangMills.Construction.TorusLumps.supDist_lt_of_mem_torusHotLumps hb.sizes.admissible side_dvd_fine hl hz hz'
  have hbig := hb.sizes.range_large
  refine mem_piece_of_supDist_le hb.piece hu
    (mem_pieceSites_of_mem_hotSites hb (TorusLumps.mem_torusHotSites_iff.mpr ⟨l, hl, hz'⟩)) ?_
  have := TorusFields.supDist_triangle_left u z z'; omega
theorem supDist_parentBlock_of_near {ℓ : TorusLumps.StepParameters} (hfit : ℓ.Admissible)
    {x z : TorusSite (n * ℓ.side)} (hz : TorusFields.supDist x z ≤ 4) :
    TorusFields.supDist (parentBlock ℓ.side z) (parentBlock ℓ.side x) ≤ 1 := by
  have hL := hfit.L_ge
  have hd := TorusBalls.supDist_parentBlock_le_div_add_one ℓ.side z x
  rwa [TorusFields.supDist_comm z x, Nat.div_eq_of_lt (by omega : TorusFields.supDist x z < ℓ.side)] at hd
theorem supDist_parentBlock_add_unitStep_le (hb : NearPieceData s c K D S₀ S g s') (x : TorusSite (n * R.params.side))
    (i : Fin 4) :
    TorusFields.supDist (parentBlock R.params.side (x + unitStep (n * R.params.side) i)) (parentBlock R.params.side x) ≤ 1 :=
  supDist_parentBlock_of_near hb.sizes.admissible ((TorusFields.supDist_add_unitStep_le x i).trans (by omega))
theorem supDist_parentBlock_corner_le (hb : NearPieceData s c K D S₀ S g s') {x z : TorusSite (n * R.params.side)}
    {μ ν : Fin 4} (hz : z ∈ plaquetteVertices x μ ν) :
    TorusFields.supDist (parentBlock R.params.side z) (parentBlock R.params.side x) ≤ 2 :=
  (supDist_parentBlock_of_near hb.sizes.admissible
    ((InBoxTransfer.supDist_le_two_of_mem_plaquetteVertices hz).trans (by omega))).trans (by omega)
theorem thickening_mono {m m' : ℕ} (h : m ≤ m') {X : Finset (TorusSite n)} : thickening m X ⊆ thickening m' X :=
  fun z hz => by
    obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).mp hz; exact (mem_thickening _ _ _).mpr ⟨x, hx, hd.trans h⟩
theorem mem_thickening_add {m e : ℕ} {X : Finset (TorusSite n)} {z z' : TorusSite n} (hz : z ∈ thickening m X)
    (hd : TorusFields.supDist z' z ≤ e) : z' ∈ thickening (m + e) X := by
  obtain ⟨x, hx, h⟩ := (mem_thickening _ _ _).mp hz; refine (mem_thickening _ _ _).mpr ⟨x, hx, ?_⟩
  have := TorusFields.supDist_triangle z' z x; omega
abbrev nearPieceField (s : ChartSetting R n) (Nb : Finset (TorusSite n)) (ζ : s.freeNear Nb → EuclideanSpace ℝ (Fin 3)) :
    TorusField (n * R.params.side) := s.field (s.extendByZero Nb ζ)
abbrev minimizerOn (s : ChartSetting R n) (S : Finset (TorusSite n)) : TorusField (n * R.params.side) :=
  minimizingField R.params.coupling R.anchorRadius R.params.side R.depth S s.coarse
abbrev splicedField (s : ChartSetting R n) (K : Finset (TorusSite (n * R.params.side))) (D : ℕ) (S : Finset (TorusSite n))
    (ζ : s.freeNear (blocksNear R.params.side R.range K) → EuclideanSpace ℝ (Fin 3)) : TorusField (n * R.params.side) :=
  glueFields R.params.side (thickening D (blocksNear R.params.side R.range K)) (nearPieceField s _ ζ) (minimizerOn s S)
variable (ζ : s.freeNear (blocksNear R.params.side R.range K) → EuclideanSpace ℝ (Fin 3))
theorem splicedField_of_mem (x : TorusSite (n * R.params.side)) (i : Fin 4)
    (h : parentBlock R.params.side x ∈ thickening D (blocksNear R.params.side R.range K)) :
    splicedField s K D S ζ x i = nearPieceField s _ ζ x i := by simp only [splicedField, glueFields, if_pos h]
theorem splicedField_of_not_mem (x : TorusSite (n * R.params.side)) (i : Fin 4)
    (h : parentBlock R.params.side x ∉ thickening D (blocksNear R.params.side R.range K)) :
    splicedField s K D S ζ x i = minimizerOn s S x i := by simp only [splicedField, glueFields, if_neg h]
theorem exists_splicedField_eq (hb : NearPieceData s c K D S₀ S g s') (x : TorusSite (n * R.params.side)) (i : Fin 4)
    (h1 : parentBlock R.params.side x ∉ blocksNear R.params.side R.range K)
    (h3 : parentBlock R.params.side (x + unitStep (n * R.params.side) i) ∉ blocksNear R.params.side R.range K)
    {r : ℝ} (hr : 0 ≤ r) (hmove : parentBlock R.params.side x ∈ thickening D (blocksNear R.params.side R.range K) → r = g) :
    ∃ v : imaginaryQuaternions, ‖(v : ℍ[ℝ])‖ ≤ 2 * r ∧ splicedField s K D S ζ x i = expUnit v * minimizerOn s S x i := by
  by_cases hz : parentBlock R.params.side x ∈ thickening D (blocksNear R.params.side R.range K)
  · rw [hmove hz, splicedField_of_mem ζ x i hz, nearPieceField, field_extendByZero_of_not_mem _ _ x i h1]
    have hz4 := thickening_mono (by omega : D ≤ D + 4) hz
    have hz' : parentBlock R.params.side (x + unitStep (n * R.params.side) i) ∈
        thickening (D + 4) (blocksNear R.params.side R.range K) :=
      thickening_mono (by omega) (mem_thickening_add hz (_root_.YangMills.Construction.ClusterExpansionOfAStep.ClassNeighbourhood.supDist_parentBlock_add_unitStep_le hb x i))
    have n1 := not_mem_storedBlockSet_of_zone (s := s) (c := c) hb.sizes hb.piece hz4 h1
      (by rw [TorusFields.supDist_self]; omega)
    have n2 := not_mem_storedBlockSet_of_zone (s := s) (c := c) hb.sizes hb.piece hz' h3
      (by rw [TorusFields.supDist_self]; omega)
    exact exists_field_zero_eq hb.sizes.admissible.L_odd hb.two_le hb.admissible hb.core hb.gap_nonneg
      hb.frames_near x i n1 n2
  · rw [splicedField_of_not_mem ζ x i hz]
    refine ⟨0, by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr, ?_⟩
    rw [TorusFields.expUnit_zero, one_mul]
theorem norm_sub_le_of_eq_mul {v : imaginaryQuaternions} {ε : ℝ} (hv : ‖(v : ℍ[ℝ])‖ ≤ ε) {A B : UnitQuaternion}
    (h : A = expUnit v * B) : ‖(A : ℍ[ℝ]) - B‖ ≤ ε := h.symm ▸ (norm_mul_expUnit_sub_le v B).trans hv
theorem curvature_splicedField_cases (hb : NearPieceData s c K D S₀ S g s') (x : TorusSite (n * R.params.side))
    (μ ν : Fin 4) : (curvature (splicedField s K D S ζ) x μ ν = curvature (nearPieceField s _ ζ) x μ ν ∧
        parentBlock R.params.side x ∈ thickening (D - 2) (blocksNear R.params.side R.range K)) ∨
      (curvature (splicedField s K D S ζ) x μ ν ≤ curvature (minimizerOn s S) x μ ν + 8 * g ∧
        ∀ z ∈ plaquetteVertices x μ ν, parentBlock R.params.side z ∉ blocksNear R.params.side R.range K) := by
  have hD := hb.depth_ge
  by_cases hz : parentBlock R.params.side x ∈ thickening (D - 2) (blocksNear R.params.side R.range K)
  · left
    refine ⟨TorusFields.curvature_eq_on_vertices
      (P := fun z => parentBlock R.params.side z ∈ thickening D (blocksNear R.params.side R.range K))
      (fun z i h _ => splicedField_of_mem ζ z i h) ?_, hz⟩
    exact fun z h => thickening_mono (by omega) (mem_thickening_add hz (supDist_parentBlock_corner_le hb h))
  · have hoff (z) (h : z ∈ plaquetteVertices x μ ν) : parentBlock R.params.side z ∉ blocksNear R.params.side R.range K := by
      refine fun hin => hz ((mem_thickening _ _ _).mpr ⟨_, hin, ?_⟩)
      rw [TorusFields.supDist_comm]; exact (supDist_parentBlock_corner_le hb h).trans (by omega)
    right; refine ⟨?_, hoff⟩
    rw [show 8 * g = 4 * (2 * g) by ring]
    refine TorusFields.curvature_le_add_of_close_on_vertices
      (P := fun z => parentBlock R.params.side z ∉ blocksNear R.params.side R.range K) ?_ hoff
    intro z i hz hz'; obtain ⟨v, hv, h⟩ := exists_splicedField_eq ζ hb z i hz hz' hb.gap_nonneg (fun _ => rfl)
    exact norm_sub_le_of_eq_mul hv h
theorem hot_of_splicedField (hb : NearPieceData s c K D S₀ S g s') {x : TorusSite (n * R.params.side)} {μ ν : Fin 4}
    (hμν : μ < ν) (hcorner : ∀ z ∈ plaquetteVertices x μ ν, z ∈ sitesInBlocks R.params.side S₀)
    (hhot : R.params.threshold ≤ curvature (splicedField s K D S ζ) x μ ν) :
    R.params.threshold ≤ curvature (nearPieceField s _ ζ) x μ ν ∧
      parentBlock R.params.side x ∈ thickening (D - 2) (blocksNear R.params.side R.range K) := by
  rcases curvature_splicedField_cases ζ hb x μ ν with ⟨e, h⟩ | ⟨hle, hoff⟩
  · exact ⟨e ▸ hhot, h⟩
  · exfalso
    have hc := hb.cold x μ ν hμν (fun z hz => mem_sitesInBlocks.mpr
      (hb.rest_sub _ (mem_sitesInBlocks.mp (hcorner z hz)) (hoff z hz)))
    linarith [hb.small]
theorem image_splicedLumps (hb : NearPieceData s c K D S₀ S g s') (hζ : s.InBalls (s.extendByZero _ ζ)) :
    frameHotLumpSites R.params (sitesInBlocks R.params.side S₀) (splicedField s K D S ζ) = s.lumpsInPiece K := by
  have hfit := hb.sizes.admissible
  have hLn : R.params.side ∣ n * R.params.side := side_dvd_fine
  ext l; rw [CongruentAdmission.frameHotLumpSites_eq_hotLumpsOn, mem_hotLumpsOn_iff _ hfit hLn]
  have hsame := hb.admissible.hotLumps_eq _ hζ; refine ⟨?_, fun hl => ?_⟩
  · rintro ⟨x, μ, ν, hlt, hσ, hX, z, hz, hl⟩; obtain ⟨h1, h3⟩ := hot_of_splicedField ζ hb hlt hX hσ
    have hzD : parentBlock R.params.side z ∈ thickening (D + 4) (blocksNear R.params.side R.range K) :=
      thickening_mono (by have := hb.depth_ge; omega) (mem_thickening_add h3 (_root_.YangMills.Construction.ClusterExpansionOfAStep.ClassNeighbourhood.supDist_parentBlock_corner_le hb hz))
    obtain ⟨u, hu, hnear⟩ := exists_near_of_mem_thickening hb.sizes hzD
    have hlump : torusLumpOf R.params z ∈ torusHotLumps R.params s.fine :=
      hsame ▸ (mem_torusHotLumps_iff R.params hfit hLn _ _).mpr ⟨x, μ, ν, hlt, h1, z, hz, rfl⟩
    have hsub := lump_subset_piece hb hlump (mem_torusLumpOf_self z) hu
      (by have := hnear z rfl; have := hb.sizes.range_large; omega)
    rw [hl]; exact Finset.mem_filter.mpr ⟨hlump, hsub⟩
  · obtain ⟨h1, hsub⟩ := Finset.mem_filter.mp hl; rw [← hsame] at h1
    obtain ⟨x, μ, ν, hlt, hσ, z, hz, e⟩ := (mem_torusHotLumps_iff R.params hfit hLn _ _).mp h1
    have hzK : z ∈ K := hsub (e ▸ mem_torusLumpOf_self z)
    have hzN : parentBlock R.params.side z ∈ blocksNear R.params.side R.range K :=
      mem_blocksNear.mpr ⟨z, rfl, z, hzK, by rw [TorusFields.supDist_self]; omega⟩
    refine ⟨x, μ, ν, hlt, ?_, fun z' hz' => ?_, z, hz, e⟩
    · rcases curvature_splicedField_cases (S := S) ζ hb x μ ν with ⟨h5, -⟩ | ⟨-, hoff⟩
      · rwa [h5]
      · exact absurd hzN (hoff z hz)
    · refine mem_sitesInBlocks.mpr (hb.zone_sub _ ?_)
      have hd := supDist_parentBlock_of_near hb.sizes.admissible
        (TorusLumps.supDist_le_four_of_mem_plaquetteVertices (x, μ, ν) hz hz')
      exact (mem_thickening _ _ _).mpr ⟨_, hzN, hd.trans (by have := hb.depth_ge; omega)⟩
theorem mem_splicedLumps_iff (hb : NearPieceData s c K D S₀ S g s') (hζ : s.InBalls (s.extendByZero _ ζ)) (l : Finset
    ((stepBlockFrame R.params.side n).Site 0)) : l ∈ HoleOnTori.stepHotLumps R.params (sitesInBlocks R.params.side S₀)
    (splicedField s K D S ζ) ↔ (open Classical in l.image (toTorusSite (n * R.params.side))) ∈ s.lumpsInPiece K := by
  rw [← image_splicedLumps ζ hb hζ]
  exact (CoarseFactors.image_toTorusSite_injective R.params).mem_finset_image.symm
theorem nearbyLumps_splicedField_of_mem (hb : NearPieceData s c K D S₀ S g s')
    (hζ : s.InBalls (s.extendByZero _ ζ)) {y : (stepBlockFrame R.params.side n).Cell}
    (hy : toTorusSite n y ∈ thickening D (blocksNear R.params.side R.range K)) :
    nearbyLumps (HoleOnTori.stepHotLumps R.params (sitesInBlocks R.params.side S₀) (splicedField s K D S ζ)) y =
      nearbyLumps (StepCosts.stepHotLumps R.params s.fine) y := by
  refine TorusLumps.nearbyLumps_eq_of_mem_iff fun l hsub => ?_
  refine (mem_splicedLumps_iff ζ hb hζ l).trans
    (Iff.trans ?_ (CoarseFactors.mem_stepHotLumps_iff R.params s.fine l).symm)
  constructor <;> intro h
  · exact (Finset.mem_filter.mp h).1
  · refine Finset.mem_filter.mpr ⟨h, ?_⟩
    obtain ⟨z, hz, hbl, -⟩ := InBoxTransfer.exists_corner_of_hotLump_below hb.sizes.admissible h hsub
    have hD : parentBlock R.params.side z ∈ thickening (D + 4) (blocksNear R.params.side R.range K) :=
      thickening_mono (by omega) (mem_thickening_add hy hbl)
    obtain ⟨u, hu, hnear⟩ := exists_near_of_mem_thickening hb.sizes hD
    exact lump_subset_piece hb h hz hu (by have := hnear z rfl; have := hb.sizes.range_large; omega)
theorem nearbyLumps_splicedField_of_not_mem (hb : NearPieceData s c K D S₀ S g s') (hζ : s.InBalls (s.extendByZero _ ζ))
    {y : (stepBlockFrame R.params.side n).Cell}
    (hy : ∀ Z : TorusSite n, TorusFields.supDist Z (toTorusSite n y) ≤ 2 → Z ∉ blocksNear R.params.side R.range K) :
    nearbyLumps (HoleOnTori.stepHotLumps R.params (sitesInBlocks R.params.side S₀) (splicedField s K D S ζ)) y = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun l h1 hsub => ?_
  obtain ⟨h3, h4⟩ := Finset.mem_filter.mp ((mem_splicedLumps_iff ζ hb hζ l).mp h1)
  obtain ⟨z, hz, hd, -⟩ := InBoxTransfer.exists_corner_of_hotLump_below hb.sizes.admissible h3 hsub
  exact hy _ hd (mem_blocksNear.mpr ⟨z, rfl, z, h4 hz, by rw [TorusFields.supDist_self]; omega⟩)
theorem nearbyLumps_fine_eq_empty (hb : NearPieceData s c K D S₀ S g s') {y : (stepBlockFrame R.params.side n).Cell}
    (hy : ∀ Z : TorusSite n, TorusFields.supDist Z (toTorusSite n y) ≤ 2 → Z ∉ s.storedBlockSet c) :
    nearbyLumps (StepCosts.stepHotLumps R.params s.fine) y = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun l h1 hsub => ?_
  have h3 := (CoarseFactors.mem_stepHotLumps_iff R.params _ l).mp h1
  obtain ⟨z, hz, hd, -⟩ := InBoxTransfer.exists_corner_of_hotLump_below hb.sizes.admissible h3 hsub
  refine hy _ hd ((mem_storedBlockSet s c).mpr ⟨z, rfl, z,
    mem_pieceSites_of_mem_hotSites hb (TorusLumps.mem_torusHotSites_iff.mpr ⟨_, h3, hz⟩), ?_⟩)
  rw [TorusFields.supDist_self]; omega
def splicedBases (s : ChartSetting R n) (Z : Finset (TorusSite n)) : BaseChoice R.params.side n :=
  open Classical in
  fun y => if toTorusSite n y ∈ Z then s.bases y else cellCentre (F := stepBlockFrame R.params.side n) 0 y
theorem splicedBases_isBaseChoice (hb : NearPieceData s c K D S₀ S g s') (hζ : s.InBalls (s.extendByZero _ ζ)) :
    IsBaseChoice R.params.baseDepth (HoleOnTori.stepHotLumps R.params (sitesInBlocks R.params.side S₀)
    (splicedField s K D S ζ)) (splicedBases s (thickening D (blocksNear R.params.side R.range K))) := by
  intro y; by_cases hy : toTorusSite n y ∈ thickening D (blocksNear R.params.side R.range K)
  · have e := nearbyLumps_splicedField_of_mem ζ hb hζ hy
    have hex : excludedBoxes R.params.baseDepth (HoleOnTori.stepHotLumps R.params (sitesInBlocks R.params.side S₀)
      (splicedField s K D S ζ)) y = excludedBoxes R.params.baseDepth (StepCosts.stepHotLumps R.params s.fine) y := by
      unfold excludedBoxes; exact if_congr (by simp only [IsCrowded, e]) rfl (congrArg (Finset.image _) e)
    simpa only [splicedBases, if_pos hy, IsCrowded, hex, e] using hb.admissible.isBaseChoice y
  · have e := nearbyLumps_splicedField_of_not_mem (y := y) ζ hb hζ fun Z hZ hB =>
      hy ((mem_thickening _ _ _).mpr ⟨Z, hB, by rw [TorusFields.supDist_comm]; have := hb.depth_ge; omega⟩)
    simp only [splicedBases, if_neg hy]; exact ⟨fun _ => rfl, fun h => absurd (Or.inl e) h⟩
end GeometryAndFrames
variable {S₀ S : Finset (TorusSite n)} {g s' : ℝ}
variable (ζ : s.freeNear (blocksNear R.params.side R.range K) → EuclideanSpace ℝ (Fin 3))
section Contours
theorem torusHotLumps_nearPieceField (hb : NearPieceData s c K D S₀ S g s') (hζ : s.InBalls (s.extendByZero _ ζ)) :
    torusHotLumps R.params (nearPieceField s _ ζ) = torusHotLumps R.params s.fine := hb.admissible.hotLumps_eq _ hζ
open SettingFits (toTorusSite_cell toTorusSite_cell_add)
-- A fit only uses bonds in its two endpoint blocks.
theorem bondFit_congr (hb : NearPieceData s c K D S₀ S g s') (e : TorusBond n)
    {h h' : Finset (Finset ((stepBlockFrame R.params.side n).Site 0))}
    {W W' : TorusField (n * R.params.side)} {b' : BaseChoice R.params.side n}
    (l : ∀ y : (stepBlockFrame R.params.side n).Cell, toTorusSite n y = e.1 ∨ toTorusSite n y = e.1 + unitStep n e.2 →
      nearbyLumps h y = nearbyLumps h' y ∧ s.bases y = b' y)
    (hW : ∀ x i, parentBlock R.params.side x = e.1 ∨ parentBlock R.params.side x = e.1 + unitStep n e.2 →
      W x i = W' x i) :
    HoleOnTori.bondFit R.params h W s.coarse s.bases e = HoleOnTori.bondFit R.params h' W' s.coarse b' e := by
  unfold HoleOnTori.bondFit contourFit
  rw [SettingFits.contourMean_eq_on_blocks hb.twoBlocks hb.sizes.admissible.L_odd hb.two_le
    s hb.admissible.isBaseChoice e l hW]
theorem bondFit_nearPieceField_eq (hb : NearPieceData s c K D S₀ S g s') (hζ : s.InBalls (s.extendByZero _ ζ))
    (e : TorusBond n) (he : e.1 ∈ thickening (D - 12) (blocksNear R.params.side R.range K)) :
    StepCosts.bondFit R.params (nearPieceField s _ ζ) s.coarse s.bases e = HoleOnTori.bondFit R.params
    (HoleOnTori.stepHotLumps R.params (sitesInBlocks R.params.side S₀) (splicedField s K D S ζ))
    (splicedField s K D S ζ) s.coarse (splicedBases s (thickening D (blocksNear R.params.side R.range K))) e := by
  have hD := hb.depth_ge
  have inside (x : TorusSite n) (hx : x = e.1 ∨ x = e.1 + unitStep n e.2) :
      x ∈ thickening D (blocksNear R.params.side R.range K) := by
    rcases hx with rfl | rfl
    · exact thickening_mono (by omega) he
    · have h1 := TorusFields.supDist_add_unitStep_le e.1 e.2; rw [TorusFields.supDist_comm] at h1
      exact thickening_mono (by omega) (mem_thickening_add he h1)
  unfold StepCosts.bondFit
  refine bondFit_congr hb e (h := StepCosts.stepHotLumps R.params (nearPieceField s _ ζ))
    (W := nearPieceField s _ ζ) (W' := splicedField s K D S ζ) ?_ ?_
  · intro y hy; have hin := inside _ hy
    rw [CoarseFactors.stepHotLumps_congr R.params (torusHotLumps_nearPieceField ζ hb hζ)]
    exact ⟨(nearbyLumps_splicedField_of_mem ζ hb hζ hin).symm, by simp only [splicedBases, if_pos hin]⟩
  · exact fun x i hx => (splicedField_of_mem ζ x i (inside _ hx)).symm
private theorem dist_bondStart_le_dist_end_add_one (e : TorusBond n) (Z : TorusSite n) :
    TorusFields.supDist Z e.1 ≤ TorusFields.supDist Z (e.1 + unitStep n e.2) + 1 := by
  refine (TorusFields.supDist_triangle Z (e.1 + unitStep n e.2) e.1).trans (Nat.add_le_add_left ?_ _)
  rw [TorusFields.supDist_comm]; exact TorusFields.supDist_add_unitStep_le e.1 e.2
private theorem bondFit_off_blocks {H : Finset (Finset ((stepBlockFrame R.params.side n).Site 0))}
    {b : BaseChoice R.params.side n} {B : Finset (TorusSite n)}
    (hL : Odd R.params.side) (hB : IsBaseChoice R.params.baseDepth H b)
    (hoff : ∀ y : (stepBlockFrame R.params.side n).Cell,
      (∀ Z : TorusSite n, TorusFields.supDist Z (toTorusSite n y) ≤ 2 → Z ∉ B) → nearbyLumps H y = ∅)
    (e : TorusBond n) (h1 : ∀ Z : TorusSite n, TorusFields.supDist Z e.1 ≤ 4 → Z ∉ B)
    (W : TorusField (n * R.params.side)) (V : TorusField n) :
    HoleOnTori.bondFit R.params H W V b e = blockFitAt R.params.side W V e := by
  let F := stepBlockFrame R.params.side n
  let y : F.Cell := torusSiteInFrame F F.top e.1
  have hy : toTorusSite n y = e.1 := toTorusSite_cell e.1 R.params.side
  have hy' : toTorusSite n (y + BlockAverages.unitStep F.top e.2 : F.Cell) = e.1 + unitStep n e.2 :=
    toTorusSite_cell_add e.1 R.params.side e.2
  have e1 := hoff y fun Z hZ => by rw [hy] at hZ; exact h1 Z (by omega)
  have e2 := hoff (y + BlockAverages.unitStep F.top e.2 : F.Cell) fun Z hZ => by
    rw [hy'] at hZ; exact h1 Z ((dist_bondStart_le_dist_end_add_one e Z).trans (by omega))
  unfold HoleOnTori.bondFit blockFitAt contourFit blockFit
  erw [TorusLumps.AwayFromLumps.contourMean_eq_contourAverage (F := F) (J₀ := R.params.baseDepth) (b := b) hL.pos hL
    (readAtLevel F F.depth W) e1 e2 ((hB y).1 (Or.inl e1)) ((hB _).1 (Or.inl e2))] <;> rfl
theorem bondFit_eq_blockFitAt (hb : NearPieceData s c K D S₀ S g s')
    (W : TorusField (n * R.params.side)) (hW : torusHotLumps R.params W = torusHotLumps R.params s.fine) (e : TorusBond n)
    (h1 : ∀ Z : TorusSite n, TorusFields.supDist Z e.1 ≤ 4 → Z ∉ s.storedBlockSet c) :
    StepCosts.bondFit R.params W s.coarse s.bases e = blockFitAt R.params.side W s.coarse e := by
  unfold StepCosts.bondFit; rw [CoarseFactors.stepHotLumps_congr R.params hW]
  exact bondFit_off_blocks (R := R) (B := s.storedBlockSet c) hb.sizes.admissible.L_odd hb.admissible.isBaseChoice
    (fun y => nearbyLumps_fine_eq_empty (y := y) hb) e h1 W s.coarse
theorem abs_blockFitAt_sub_le (hb : NearPieceData s c K D S₀ S g s') (G G' : TorusField (n * R.params.side))
    (V : TorusField n) (e : TorusBond n) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x i, TorusFields.supDist (parentBlock R.params.side x) e.1 ≤ 10 → ‖(G x i : ℍ[ℝ]) - G' x i‖ ≤ ε) :
    |blockFitAt R.params.side G V e - blockFitAt R.params.side G' V e| ≤ 10 * R.params.side * ε := by
  set F := stepBlockFrame R.params.side n with hF
  have hL : Odd F.blockSide := hb.sizes.admissible.L_odd
  let U : Finset F.Cell := Finset.univ.filter fun y => TorusFields.supDist (toTorusSite n y) e.1 ≤ 10
  unfold blockFitAt
  refine abs_blockFit_sub_le (F := F) (U := U) hL hε _ _ _ (torusSiteInFrame F F.top e.1, e.2) ?_ ?_
  · have mem {y : F.Cell} (hy : TorusFields.supDist (toTorusSite n y) e.1 ≤ 10) : y ∈ sitesOfCells U F.top := by
      rw [LumpContours.BlockLevels.mem_sitesOfCells_iff le_rfl hL, LumpContours.BlockLevels.enclosingCell_cell hL.pos]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    refine ChartOverTop.mem_innerBonds.mpr ⟨mem ?_, mem ?_⟩
    · rw [toTorusSite_cell, TorusFields.supDist_self]; exact Nat.zero_le _
    · rw [toTorusSite_cell_add, TorusFields.supDist_comm]
      exact (TorusFields.supDist_add_unitStep_le e.1 e.2).trans (by omega)
  · intro b hb
    have hu := (LumpContours.BlockLevels.mem_sitesOfCells_iff (Nat.le_succ F.depth) hL).mp
      (ChartOverTop.mem_innerBonds.mp hb).1
    refine h (toTorusSite (n * R.params.side) b.1) b.2 ?_
    change TorusFields.supDist (parentBlock F.blockSide (toTorusSite (n * F.blockSide) b.1)) e.1 ≤ 10
    rw [parentBlock_at_fineSite (F := F) (n := n) (fun _ => rfl)]; exact (Finset.mem_filter.mp hu).2
end Contours
section SharesOnRegions
section Torus
variable {m : ℕ} [NeZero m]
theorem isLocallyOrthantClosed_compl_lumps {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters} (hc : ComplementOfThickenedLumpsRegular)
    (hfit : ℓ.Admissible) (hLm : ℓ.side ∣ m) (𝓗 : Finset (Finset (TorusSite m)))
    (hl : ∀ l ∈ 𝓗, ∃ z, l = torusLumpOf ℓ z) :
    IsLocallyOrthantClosed (Finset.univ \ thickening lumpRange (𝓗.biUnion id)) 2047 := by
  exact SettingRegionFacts.isLocallyOrthantClosed_of_cells (F := torusFrame ℓ.side 0 m) (fun _ => rfl)
    (TopLevelSites.isOrthantRegular_cellsOfSites_compl_lumps hc hfit hLm (fun _ => rfl) 𝓗 hl)
theorem isLocallyOrthantClosed_sdiff {A Bc : Finset (TorusSite m)} (hA : IsLocallyOrthantClosed A 1024)
    (hB : IsLocallyOrthantClosed (Finset.univ \ Bc) 1024)
    (hsep : ∀ z : TorusSite m, (∃ w ∈ Bc, TorusFields.supDist w z ≤ 2048) → ∀ p, TorusFields.supDist p z ≤ 2048 → p ∈ A) :
    IsLocallyOrthantClosed (A \ Bc) 1024 := fun z => by
  have hshift : ∀ (q : TorusSite m) (v : Fin 4 → ℤ), TorusFields.supDist q z ≤ 1024 → (∀ i, |v i| ≤ (1024 : ℕ)) →
      TorusFields.supDist (q + siteOfInt v) z ≤ 2048 := fun q v hq hv => by
    have h1 := TorusFields.supDist_add_le_of_offsetInBox q (h := v) (k := 1024) hv
    have h2 := TorusFields.supDist_triangle_left (q + siteOfInt v) q z; omega
  by_cases hz : ∃ w ∈ Bc, TorusFields.supDist w z ≤ 2048
  · obtain ⟨eps, he, hX⟩ := hB z; refine ⟨eps, he, fun q hq hd v hv hb => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hq
    have h3 := hX q (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩) hd v hv hb
    exact Finset.mem_sdiff.mpr ⟨hsep z hz _ (hshift q v hd hb), (Finset.mem_sdiff.mp h3).2⟩
  · obtain ⟨eps, he, hX⟩ := hA z; refine ⟨eps, he, fun q hq hd v hv hb => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hq
    refine Finset.mem_sdiff.mpr ⟨hX q h1 hd v hv hb, fun hc => hz ⟨_, hc, hshift q v hd hb⟩⟩
end Torus
abbrev pieceLumpSites (s : ChartSetting R n) (K : Finset (TorusSite (n * R.params.side))) :
    Finset (TorusSite (n * R.params.side)) := (s.lumpsInPiece K).biUnion id
abbrev splicedRegion (s : ChartSetting R n) (K : Finset (TorusSite (n * R.params.side))) (S₀ : Finset (TorusSite n)) :
    Finset (TorusSite (n * R.params.side)) :=
  sitesInBlocks R.params.side S₀ \ thickening lumpRange (pieceLumpSites s K)
theorem mem_pieceLumpSites {z : TorusSite (n * R.params.side)} :
    z ∈ pieceLumpSites s K ↔ ∃ l ∈ torusHotLumps R.params s.fine, l ⊆ K ∧ z ∈ l := by
  simp only [pieceLumpSites, ChartSetting.lumpsInPiece, Finset.mem_biUnion, Finset.mem_filter, id, and_assoc]
theorem mem_piece_of_mem_pieceLumpSites {z : TorusSite (n * R.params.side)} (hz : z ∈ pieceLumpSites s K) : z ∈ K := by
  obtain ⟨l, -, h2, h3⟩ := mem_pieceLumpSites.mp hz; exact h2 h3
theorem exists_eq_torusLumpOf_of_hot {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters} (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) {V : TorusField n}
    {l : Finset (TorusSite n)} (hl : l ∈ torusHotLumps ℓ V) : ∃ z, l = torusLumpOf ℓ z := by
  obtain ⟨_, _, _, _, _, z, _, e⟩ := (mem_torusHotLumps_iff ℓ hfit hLn _ _).mp hl
  exact ⟨z, e⟩
theorem isColdOn_settingRegion (hb : NearPieceData s c K D S₀ S g s') (W : TorusField (n * R.params.side))
    (hW : torusHotLumps R.params W = torusHotLumps R.params s.fine) : IsColdOn s.coolRegion R.params.threshold W := by
  refine @fun x μ ν hlt hc => TopLevelSites.cold_off_hotSites hb.sizes.admissible side_dvd_fine ?_ hlt
  rw [torusHotSites, hW]; exact hc x (base_mem_plaquetteVertices x μ ν)
theorem regular_sitesInBlocks (hb : NearPieceData s c K D S₀ S g s') {X : Finset (TorusSite n)}
    (hX : IsLocallyOrthantClosed X 2047) : IsLocallyOrthantClosed (sitesInBlocks R.params.side X) 1024 :=
  SettingRegionFacts.isLocallyOrthantClosed_sitesInBlocks (by norm_num)
    (by have := hb.sizes.admissible.L_ge; omega) (SettingRegionFacts.isLocallyOrthantClosed_mono (by norm_num) hX)
theorem regular_splicedRegion (hc : ComplementOfThickenedLumpsRegular) (hb : NearPieceData s c K D S₀ S g s') :
    IsLocallyOrthantClosed (splicedRegion s K S₀) 1024 := by
  have hK : IsLocallyOrthantClosed (Finset.univ \ thickening lumpRange (pieceLumpSites s K)) 1024 := by
    have h := isLocallyOrthantClosed_compl_lumps hc hb.sizes.admissible side_dvd_fine (s.lumpsInPiece K) fun l hl =>
      exists_eq_torusLumpOf_of_hot hb.sizes.admissible side_dvd_fine (Finset.mem_filter.mp hl).1
    exact SettingRegionFacts.isLocallyOrthantClosed_mono (by norm_num) h
  refine isLocallyOrthantClosed_sdiff (regular_sitesInBlocks hb hb.regular_outer) hK fun z ⟨w, hw, hd⟩ p hp => ?_
  obtain ⟨x, hx, hxw⟩ := (mem_thickening _ _ _).mp hw; have hxK := mem_piece_of_mem_pieceLumpSites hx
  refine mem_sitesInBlocks.mpr (hb.zone_sub _ (subset_thickening_self _ _ (mem_blocksNear.mpr ⟨p, rfl, x, hxK, ?_⟩)))
  have h1 := TorusFields.supDist_triangle p z x
  have h2 := TorusFields.supDist_triangle_left z w x; have h3 := hb.sizes.range_large
  have hr : lumpRange = 2 ^ 12 := rfl; omega
theorem isColdOn_splicedRegion (hb : NearPieceData s c K D S₀ S g s') (hζ : s.InBalls (s.extendByZero _ ζ)) :
    IsColdOn (splicedRegion s K S₀) R.params.threshold (splicedField s K D S ζ) := by
  intro x μ ν hlt hc; by_contra hcon; rw [not_lt] at hcon
  have hz : x ∈ plaquetteVertices x μ ν := by simp [plaquetteVertices]
  have hX : ∀ z ∈ plaquetteVertices x μ ν, z ∈ sitesInBlocks R.params.side S₀ := fun z h => (Finset.mem_sdiff.mp (hc z h)).1
  have hl : torusLumpOf R.params x ∈ s.lumpsInPiece K := by
    rw [← image_splicedLumps ζ hb hζ, CongruentAdmission.frameHotLumpSites_eq_hotLumpsOn]
    exact (mem_hotLumpsOn_iff _ hb.sizes.admissible side_dvd_fine _ _ _).mpr ⟨x, μ, ν, hlt, hcon, hX, x, hz, rfl⟩
  exact (Finset.mem_sdiff.mp (hc x hz)).2
    (subset_thickening_self _ _ (Finset.mem_biUnion.mpr ⟨_, hl, mem_torusLumpOf_self x⟩))
theorem mem_settingRegion_iff_of_near (hb : NearPieceData s c K D S₀ S g s') {z : TorusSite (n * R.params.side)}
    (hz : parentBlock R.params.side z ∈ thickening D (blocksNear R.params.side R.range K)) :
    z ∈ s.coolRegion ↔ z ∈ splicedRegion s K S₀ := by
  have hin : parentBlock R.params.side z ∈ S₀ := hb.zone_sub _ (thickening_mono (by omega) hz)
  have hK : thickening lumpRange (pieceLumpSites s K) ⊆ thickening lumpRange (torusHotSites R.params s.fine) := by
    intro w hw; obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).mp hw
    obtain ⟨l, hl, -, hxl⟩ := mem_pieceLumpSites.mp hx
    exact (mem_thickening _ _ _).mpr ⟨x, TorusLumps.mem_torusHotSites_iff.mpr ⟨l, hl, hxl⟩, hd⟩
  constructor <;> intro h
  · exact Finset.mem_sdiff.mpr ⟨mem_sitesInBlocks.mpr hin, fun h2 => (Finset.mem_sdiff.mp h).2 (hK h2)⟩
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h2 => (Finset.mem_sdiff.mp h).2 ?_⟩
    obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).mp h2
    obtain ⟨l, hl, hxl⟩ := TorusLumps.mem_torusHotSites_iff.mp hx
    obtain ⟨u, hu, hnear⟩ := exists_near_of_mem_thickening hb.sizes (thickening_mono (by omega : D ≤ D + 4) hz)
    have h3 := hnear z rfl; have h4 := TorusFields.supDist_triangle_left x z u
    have h5 := hb.sizes.range_large; have hr : lumpRange = 2 ^ 12 := rfl
    have hsub := lump_subset_piece hb hl hxl hu (by omega)
    exact (mem_thickening _ _ _).mpr ⟨x, mem_pieceLumpSites.mpr ⟨l, hl, hsub, hxl⟩, hd⟩
theorem mem_splicedRegion_iff_of_far (hb : NearPieceData s c K D S₀ S g s') {z : TorusSite (n * R.params.side)}
    (hz : parentBlock R.params.side z ∉ blocksNear R.params.side R.range K) :
    z ∈ splicedRegion s K S₀ ↔ z ∈ sitesInBlocks R.params.side S := by
  constructor <;> intro h
  · exact mem_sitesInBlocks.mpr (hb.rest_sub _ (mem_sitesInBlocks.mp (Finset.mem_sdiff.mp h).1) hz)
  · refine Finset.mem_sdiff.mpr ⟨mem_sitesInBlocks.mpr (hb.cut_sub (mem_sitesInBlocks.mp h)), fun h2 => hz ?_⟩
    obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).mp h2
    exact mem_blocksNear.mpr ⟨z, rfl, x, mem_piece_of_mem_pieceLumpSites hx,
      hd.trans ((le_trans (by decide : lumpRange ≤ 2 ^ 16) hb.sizes.range_large).trans (Nat.le_mul_of_pos_left _ (by decide)))⟩
theorem mem_settingRegion_iff_of_not_stored (hb : NearPieceData s c K D S₀ S g s') {z : TorusSite (n * R.params.side)}
    (hz : parentBlock R.params.side z ∉ s.storedBlockSet c) : z ∈ s.coolRegion ↔ z ∈ sitesInBlocks R.params.side S := by
  have hC : parentBlock R.params.side z ∉ c.core := fun h => hz (Finset.mem_union_left _ h)
  have h1 : z ∉ thickening lumpRange (torusHotSites R.params s.fine) := fun h => by
    obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).mp h
    exact hz ((mem_storedBlockSet s c).mpr ⟨z, rfl, x, mem_pieceSites_of_mem_hotSites hb hx,
      hd.trans ((le_trans (by decide : lumpRange ≤ 2 ^ 16) hb.sizes.range_large).trans (Nat.le_mul_of_pos_left _ (by decide)))⟩)
  constructor <;> intro _
  · exact mem_sitesInBlocks.mpr (hb.mem_cut_of_not_core _ hC)
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
end SharesOnRegions
section BlockCosts
section Shares
variable {m : ℕ} [NeZero m]
theorem levelShare_of_not_mem (a : ℝ) {L : ℕ} (hL : Odd L) (t : ℕ) (X : Finset (TorusSite m)) {y : TorusSite m}
    (hy : y ∉ X) (W : TorusField m) : levelShare a L t X y W = 0 := by
  cases t with
  | zero =>
    simp only [levelShare]; refine Finset.sum_eq_zero fun p hp => ?_
    have h1 := (TorusFields.mem_plaquettesIn.mp hp).2
    have : (plaquetteVertices p.1 p.2.1 p.2.2).count y = 0 := List.count_eq_zero_of_not_mem fun h => hy (h1 y h)
    simp [this]
  | succ t =>
    simp only [levelShare]
    set F := torusFrame L t m with hF; have hFL : Odd F.blockSide := hL
    have hYc := (TopLevelSites.torusSiteInFrame_mem_cellsOfSites_iff
      (F := F) (S := X) (y := y) (fun _ => rfl)).not.mpr hy
    exact BlockAverages.AnalyticCellShares.minimalCellShare_of_not_mem hFL hYc _
end Shares
section Blocks
def halfFitsWithin (X : Finset (TorusSite n)) (f : TorusBond n → ℝ) (Y : TorusSite n) : ℝ :=
  open Classical in
  (1 / 2 : ℝ) * ∑ i : Fin 4,
    ((if Y ∈ X ∧ Y + unitStep n i ∈ X then f (Y, i) else 0) +
      (if Y - unitStep n i ∈ X ∧ Y ∈ X then f (Y - unitStep n i, i) else 0))
theorem sum_halfFitsWithin (X : Finset (TorusSite n)) (f : TorusBond n → ℝ) :
    ∑ Y : TorusSite n, halfFitsWithin X f Y = ∑ e ∈ bondsWithin X, f e := by
  unfold halfFitsWithin bondsWithin; rw [← Finset.mul_sum, Finset.sum_filter]
  have h := FreeBonds.sum_bond_ends
    (fun e : TorusBond n => if e.1 ∈ X ∧ e.1 + unitStep n e.2 ∈ X then f e else 0)
  simp only [sub_add_cancel] at h; rw [h]; ring
end Blocks
theorem sum_le_of_block_bounds {T : Type} [Fintype T] [DecidableEq T] (A B E a err : T → ℝ) (N : Finset T) (P : ℝ)
    (hN : ∀ Y ∈ N, |A Y - E Y| ≤ err Y) (hO : ∀ Y, Y ∉ N → |(A Y - B Y) - (E Y - a Y)| ≤ err Y)
    (hsave : ∑ Y, a Y + P ≤ ∑ Y, E Y) :
    ∑ Y ∈ N, a Y + P - ∑ Y, err Y ≤ ∑ Y ∈ N, A Y + ∑ Y ∈ Finset.univ \ N, (A Y - B Y) := by
  have hsplit (f : T → ℝ) : ∑ Y, f Y = ∑ Y ∈ N, f Y + ∑ Y ∈ Finset.univ \ N, f Y := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ N)]
  have h1 : ∑ Y ∈ N, (E Y - A Y) ≤ ∑ Y ∈ N, err Y := Finset.sum_le_sum fun Y hY => (abs_sub_le_iff.mp (hN Y hY)).2
  have h2 : ∑ Y ∈ Finset.univ \ N, ((E Y - a Y) - (A Y - B Y)) ≤ ∑ Y ∈ Finset.univ \ N, err Y :=
    Finset.sum_le_sum fun Y hY => (abs_sub_le_iff.mp (hO Y (Finset.mem_sdiff.mp hY).2)).2
  rw [hsplit a, hsplit E] at hsave; rw [hsplit err]
  simp only [Finset.sum_sub_distrib] at h1 h2 ⊢; linarith
-- All three costs count a bond at either endpoint with weight one half.
private theorem abs_blockCostParts_sub_le (hA : R.params.Admissible) (Y : TorusSite n)
    {f f' : TorusSite (n * R.params.side) → ℝ} {X X' : Finset (TorusSite n)} {u u' : TorusBond n → ℝ}
    {e κ : ℝ} (he : 0 ≤ e) (hκ : 0 ≤ κ) (hfg : ∀ y, parentBlock R.params.side y = Y → |f y - f' y| ≤ e)
    (hmem : ∀ Z, TorusFields.supDist Z Y ≤ 1 → (Z ∈ X ↔ Z ∈ X'))
    (hfit : ∀ b, TorusFields.supDist b.1 Y ≤ 1 → |u b - u' b| ≤ κ) :
    |(∑ y ∈ sitesInBlocks R.params.side {Y}, f y + R.params.coupling * halfFitsWithin X u Y) -
      (∑ y ∈ sitesInBlocks R.params.side {Y}, f' y + R.params.coupling * halfFitsWithin X' u' Y)| ≤
      (2 * R.params.side + 1) ^ 4 * e + R.params.coupling * (4 * κ) := by
  have ha : 0 ≤ R.params.coupling := zero_le_one.trans hA.a_ge
  rw [add_sub_add_comm, ← mul_sub]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ e
      (fun y hy => hfg y (by simpa using mem_sitesInBlocks.mp hy))).trans ?_)
    rw [nsmul_eq_mul, BlockPlaces.card_sitesInBlocks_singleton_eq]; apply mul_le_mul_of_nonneg_right _ he
    exact_mod_cast Nat.pow_le_pow_left (show R.params.side ≤ 2 * R.params.side + 1 by omega) 4
  rw [abs_mul, abs_of_nonneg ha]; refine mul_le_mul_of_nonneg_left ?_ ha
  have ht (b : TorusBond n) (hb : TorusFields.supDist b.1 Y ≤ 1) {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
      |(if P then u b else 0) - (if Q then u' b else 0)| ≤ κ := by
    by_cases hp : P
    · rw [if_pos hp, if_pos (h.mp hp)]; exact hfit b hb
    · simpa [hp, mt h.mpr hp] using hκ
  unfold halfFitsWithin
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ (2 * κ) ?_)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by simp; linarith)
  intro i _; have h0 : TorusFields.supDist Y Y ≤ 1 := by simp [TorusFields.supDist_self]
  have hp := TorusFields.supDist_add_unitStep_le Y i
  have hm := TorusFields.supDist_add_unitStep_le (Y - unitStep n i) i
  rw [TorusFields.supDist_comm] at hp
  rw [sub_add_cancel] at hm; rw [add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (ht (Y, i) h0 (and_congr (hmem _ h0) (hmem _ hp)))
    (ht (Y - unitStep n i, i) hm (and_congr (hmem _ hm) (hmem _ h0))))
abbrev splicedFit (s : ChartSetting R n) (K : Finset (TorusSite (n * R.params.side))) (D : ℕ) (S₀ S : Finset (TorusSite n))
    (ζ : s.freeNear (blocksNear R.params.side R.range K) → EuclideanSpace ℝ (Fin 3)) : TorusBond n → ℝ :=
  HoleOnTori.bondFit R.params (HoleOnTori.stepHotLumps R.params (sitesInBlocks R.params.side S₀) (splicedField s K D S ζ))
    (splicedField s K D S ζ) s.coarse (splicedBases s (thickening D (blocksNear R.params.side R.range K)))
def splicedCost (s : ChartSetting R n) (K : Finset (TorusSite (n * R.params.side))) (D : ℕ) (S₀ S : Finset (TorusSite n))
    (ζ : s.freeNear (blocksNear R.params.side R.range K) → EuclideanSpace ℝ (Fin 3)) (Y : TorusSite n) : ℝ :=
  ∑ y ∈ sitesInBlocks R.params.side {Y},
      levelShare R.params.coupling R.params.side R.depth (splicedRegion s K S₀) y (splicedField s K D S ζ) +
    R.params.coupling * halfFitsWithin S₀ (splicedFit s K D S₀ S ζ) Y
theorem blockCost_eq (W : TorusField (n * R.params.side)) (hW : torusHotLumps R.params W =
    torusHotLumps R.params s.fine) (Y : TorusSite n) : blockCost R.params R.depth W s.coarse s.bases Y =
    ∑ y ∈ sitesInBlocks R.params.side {Y}, levelShare R.params.coupling R.params.side R.depth s.coolRegion y W +
    R.params.coupling * halfFitsWithin Finset.univ (StepCosts.bondFit R.params W s.coarse s.bases) Y := by
  have e : torusHotSites R.params W = torusHotSites R.params s.fine := by unfold torusHotSites; rw [hW]
  simp only [blockCost, halfFitsWithin, Finset.mem_univ, and_self, if_true, StepSettings.ChartSetting.coolRegion, e]
  ring
def ShareSplitsOn (s : ChartSetting R n) (S : Finset (TorusSite n)) : Prop :=
  ∀ Y, levelShare R.params.coupling R.params.side (R.depth + 1) S Y s.coarse = ∑ y ∈ sitesInBlocks R.params.side {Y},
        levelShare R.params.coupling R.params.side R.depth (sitesInBlocks R.params.side S) y (minimizerOn s S) +
      R.params.coupling * halfFitsWithin S (blockFitAt R.params.side (minimizerOn s S) s.coarse) Y
theorem chartDeviation_of_separated {σ : ℝ} {x f m : ℍ[ℝ]}
    (hfar : 5 * (σ / 64) / 8 ≤ ‖x - f‖) (hgap : ‖f - m‖ ≤ σ / 512) : σ / 128 ≤ ‖x - m‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub x m f; rw [norm_sub_rev m f] at h; linarith
theorem chartCoord_minimizingField (ℓ : TorusLumps.StepParameters) (hL : Odd ℓ.side)
    (h2 : 2 ≤ n) (a ρ : ℝ) (t : ℕ) (S : Finset (TorusSite n)) (V : TorusField n)
    (hw : ∀ b : TorusBond (n * ℓ.side), ‖(minimizerCoord a ρ ℓ.side t S V b : ℍ[ℝ])‖ < Real.pi)
    (b : TorusBond (n * ℓ.side)) (hb : b ∈ StepCosts.chartBonds ℓ.side n) :
    chartCoord ℓ V (minimizingField a ρ ℓ.side t S V) b = minimizerCoord a ρ ℓ.side t S V b := by
  obtain ⟨x, i⟩ := b
  set Wl := minimizingField a ρ ℓ.side t S V with hWl
  have htree (y : TorusSite (n * ℓ.side)) : BlockTrees.blockGauge ℓ.side Wl y = 1 :=
    axialGauge_eq_one_of_blockTree hL h2 Wl y fun b _ ht => by
      have hc : ¬ IsCrossingBond (F := stepBlockFrame ℓ.side n)
          (torusSiteInFrame (stepBlockFrame ℓ.side n) 0 b.1, b.2) := ht.1
      rw [hWl, minimizingField_apply hL h2, if_neg hc, if_pos ht]
  refine (BlockTrees.chartCoord_eq_minimalLog ℓ V Wl (x, i)
    (expUnit (minimizerCoord a ρ ℓ.side t S V (x, i))) ?_).trans (GaugeFixing.minimalLog_expUnit _ (hw (x, i)))
  simp only [htree, inv_one, one_mul, mul_one]; rw [hWl, minimizingField_apply hL h2]
  have ht : ¬ IsAxialTreeBond (F := stepBlockFrame ℓ.side n) (torusSiteInFrame (stepBlockFrame ℓ.side n) 0 x, i) :=
    (Finset.mem_filter.mp hb).2
  rw [if_neg ht]
theorem card_badBlocksOff_le (hb : NearPieceData s c K D S₀ S g s')
    (hbad : ∀ b ∈ c.badBonds, b.1 ∈ K → b ∈ StepCosts.chartBonds R.params.side n ∧
      5 * R.ballRadius / 8 ≤ ‖(frameDeviation R.params R.anchorRadius R.depth R.frameReach s.coarse s.fine b : ℍ[ℝ])‖) :
    (badBlocksOff R.params.side c.badBonds c.core K).card ≤
      (chartDeviationSites R.params (R.params.threshold / 128) S s.coarse (splicedField s K D S ζ) (minimizerOn s S)).card := by
  refine Finset.card_le_card fun Y hY => ?_
  obtain ⟨hY1, hYC⟩ := Finset.mem_sdiff.mp hY; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hY1
  obtain ⟨hu1, huK⟩ := Finset.mem_inter.mp hu; obtain ⟨b, hbb, rfl⟩ := Finset.mem_image.mp hu1
  have hfit := hb.sizes.admissible; have hD := hb.depth_ge
  have hN : parentBlock R.params.side b.1 ∈ blocksNear R.params.side R.range K :=
    mem_blocksNear.mpr ⟨b.1, rfl, b.1, huK, by rw [TorusFields.supDist_self]; omega⟩
  have hnext := _root_.YangMills.Construction.ClusterExpansionOfAStep.ClassNeighbourhood.supDist_parentBlock_add_unitStep_le hb b.1 b.2
  have hz1 : parentBlock R.params.side b.1 ∈ thickening D (blocksNear R.params.side R.range K) := subset_thickening_self _ _ hN
  have hz2 : parentBlock R.params.side (b.1 + unitStep (n * R.params.side) b.2) ∈
      thickening D (blocksNear R.params.side R.range K) :=
    thickening_mono (by omega) (mem_thickening_add (subset_thickening_self _ 0 hN) hnext)
  have hpt : b.1 ∈ pieceSites s c := Finset.mem_union_left _ (Finset.mem_union_left _ hu1)
  have st1 : parentBlock R.params.side b.1 ∈ s.storedBlockSet c :=
    (mem_storedBlockSet s c).mpr ⟨b.1, rfl, b.1, hpt, by simp [TorusFields.supDist_self]⟩
  have st2 : parentBlock R.params.side (b.1 + unitStep (n * R.params.side) b.2) ∈ s.storedBlockSet c :=
    (mem_storedBlockSet s c).mpr ⟨_, rfl, b.1, hpt, by
      have := TorusFields.supDist_add_unitStep_le b.1 b.2; rw [TorusFields.supDist_comm] at this
      have := hb.sizes.range_large
      omega⟩
  refine Finset.mem_filter.mpr ⟨hb.mem_cut_of_not_core _ hYC, b, ?_, rfl, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_sitesInBlocks.mpr (hb.mem_cut_of_not_core _ hYC),
      mem_sitesInBlocks.mpr (hb.mem_cut_of_near_not_core _ hYC _ hnext)⟩
  · obtain ⟨hcb, hfar⟩ := hbad b hbb huK
    have hcoord : chartCoord R.params s.coarse (splicedField s K D S ζ) b = chartCoord R.params s.coarse s.fine b := by
      refine BlockTrees.chartCoord_eq_on_blocks R.params hfit.L_odd (fun Y => Y ∈ thickening D
        (blocksNear R.params.side R.range K) ∧ Y ∈ s.storedBlockSet c) s.coarse ?_ b ⟨hz1, st1⟩ ⟨hz2, st2⟩
      intro x i hx hy
      have hnf : (x, i) ∉ s.free := by
        rw [hb.core.free_eq]; exact fun h => (Finset.mem_filter.mp h).2.2 ⟨hx.2, hy.2⟩
      rw [splicedField_of_mem ζ x i hx.1]; simp only [nearPieceField, ChartSetting.field, dif_neg hnf]
    rw [hcoord]; unfold minimizerOn
    rw [chartCoord_minimizingField R.params hfit.L_odd hb.two_le _ _ _ S s.coarse hb.minimizer_small b hcb]
    refine chartDeviation_of_separated (f := (s.frame b : ℍ[ℝ])) hfar ?_
    have h := hb.gap_le; unfold StepSetup.ballRadius at h
    exact (hb.frames_near b hcb hYC).trans (by linarith)
theorem sum_share_add_le_sum_splicedCost (hSA : SharesSumToAction)
    (hb : NearPieceData s c K D S₀ S g s') (hζ : s.InBalls (s.extendByZero _ ζ)) {cE : ℝ} (hcE : 0 ≤ cE) {m : ℕ}
    (hbadK : ∀ b ∈ c.badBonds, b.1 ∈ K → b ∈ StepCosts.chartBonds R.params.side n ∧
      5 * R.ballRadius / 8 ≤ ‖(frameDeviation R.params R.anchorRadius R.depth R.frameReach s.coarse s.fine b : ℍ[ℝ])‖)
    (hsave : HoleSavingOnTorus R.params cE R.depth S₀ S m s.coarse (splicedField s K D S ζ) (minimizerOn s S)
      (splicedBases s (thickening D (blocksNear R.params.side R.range K)))) :
    ∑ Y : TorusSite n, levelShare R.params.coupling R.params.side (R.depth + 1) S Y s.coarse +
        (6 * R.params.κ * R.params.threshold ^ 2 * m +
          R.params.κ / 4 * R.params.threshold ^ 2 * ((s.lumpsInPiece K).card : ℝ) +
          cE * ((badBlocksOff R.params.side c.badBonds c.core K).card : ℝ) -
          R.params.κ * R.params.threshold ^ 2 * ((s.lumpsInPiece K).card : ℝ)) ≤
      ∑ Y : TorusSite n, splicedCost s K D S₀ S ζ Y := by
  have ha : 0 ≤ R.params.coupling := by have := hb.sizes.admissible.a_ge; linarith
  have hL0 : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne _)
  have h2 := hb.two_le
  have hnL : 2 ≤ n * R.params.side := by nlinarith
  unfold HoleSavingOnTorus at hsave
  let H := HoleOnTori.stepHotLumps R.params (sitesInBlocks R.params.side S₀) (splicedField s K D S ζ)
  have himg : H.image (fun l => l.image (toTorusSite (n * R.params.side))) = s.lumpsInPiece K :=
    image_splicedLumps ζ hb hζ
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ (CoarseFactors.image_toTorusSite_injective R.params)] at hcard
  have hsites : stepLumpSites R.params H = (s.lumpsInPiece K).biUnion id := by
    rw [← himg, Finset.image_biUnion]; rfl
  rw [hcard, hsites] at hsave
  have e1 := StepCosts.sum_levelShare_all_levels hSA ha hL0 h2 (R.depth + 1) S s.coarse
  have e2 := StepCosts.sum_levelShare_all_levels hSA ha hL0 hnL R.depth (splicedRegion s K S₀) (splicedField s K D S ζ)
  have e3 : ∑ Y : TorusSite n, splicedCost s K D S₀ S ζ Y =
      actionAtLevel R.params.coupling R.params.side R.depth (splicedRegion s K S₀) (splicedField s K D S ζ) +
        R.params.coupling * ∑ e ∈ bondsWithin S₀, splicedFit s K D S₀ S ζ e := by
    unfold splicedCost
    rw [Finset.sum_add_distrib, TorusLumps.sum_sitesInBlocks_univ, ← Finset.mul_sum, sum_halfFitsWithin, e2]
  have hbad' : cE * ((badBlocksOff R.params.side c.badBonds c.core K).card : ℝ) ≤
      cE * ((chartDeviationSites R.params (R.params.threshold / 128) S s.coarse (splicedField s K D S ζ)
        (minimizerOn s S)).card : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (card_badBlocksOff_le ζ hb hbadK)) hcE
  rw [e3, e1]; linarith
end BlockCosts
section BlockEstimates
theorem parent_dist_bound (hb : NearPieceData s c K D S₀ S g s') {y z : TorusSite (n * R.params.side)}
    {Y : TorusSite n} (hy : parentBlock R.params.side y = Y) {Dh : ℕ} (hDh : 3 ≤ Dh) (hh : TorusFields.supDist y z ≤
    R.params.side * (Dh - 2) + 1) : TorusFields.supDist (parentBlock R.params.side z) Y ≤ Dh - 1 := by
  have h1 := TorusBalls.supDist_parentBlock_le_div_add_one R.params.side z y; rw [hy] at h1
  rw [TorusFields.supDist_comm] at hh; have h2 := Nat.div_le_div_right (c := R.params.side) hh
  have hL := hb.sizes.admissible.L_ge
  rw [Nat.mul_add_div (by omega : 0 < R.params.side), Nat.div_eq_of_lt (by omega : 1 < R.params.side)] at h2
  omega
section Bounds
variable {A δ s₀ : ℝ} (hSh : ShareLocality R.params.coupling R.params.side s₀ A δ) (hA : 0 ≤ A) (hδ : 0 < δ)
  (hs₀ : R.params.threshold ≤ s₀) (h64 : 64 ≤ n * R.params.side) (hc : ComplementOfThickenedLumpsRegular)
  (hb : NearPieceData s c K D S₀ S g s')
  (hζ : s.InBalls (s.extendByZero _ ζ)) (hsp : ShareSplitsOn s S) {Dh : ℕ} (hD1 : 2 * Dh + 14 ≤ D) (hD2 : 16 ≤ Dh)
theorem four_le_shareRadius {d : ℕ} (h : 16 ≤ d) : 4 ≤ R.params.side * (d - 2) :=
  (by omega : 4 ≤ d - 2).trans (Nat.le_mul_of_pos_left _ (NeZero.pos R.params.side))
include hSh hA hs₀ h64 hc hb hζ hD1 hD2 in
theorem abs_blockCost_sub_splicedCost_le_near {Y : TorusSite n}
    (hY : Y ∈ thickening Dh (blocksNear R.params.side R.range K)) :
    |blockCost R.params R.depth (nearPieceField s _ ζ) s.coarse s.bases Y - splicedCost s K D S₀ S ζ Y| ≤
      (2 * R.params.side + 1) ^ 4 * (A * Real.exp (-(δ * (R.params.side * (Dh - 2) : ℕ)))) := by
  rw [blockCost_eq (s := s) _ (torusHotLumps_nearPieceField ζ hb hζ)]; unfold splicedCost
  have hzone (Z) (hZ : TorusFields.supDist Z Y ≤ 1) : Z ∈ thickening (D - 12) (blocksNear R.params.side R.range K) :=
    thickening_mono (by omega) (mem_thickening_add hY hZ)
  refine (abs_blockCostParts_sub_le (R := R) (κ := 0) (e := A * Real.exp (-(δ * (R.params.side * (Dh - 2) : ℕ))))
    hb.sizes.admissible Y (by positivity) le_rfl ?_ ?_ ?_).trans_eq (by simp)
  · intro y hy
    have hbox (z) (hz : TorusFields.supDist y z ≤ R.params.side * (Dh - 2) + 1) :
        parentBlock R.params.side z ∈ thickening D (blocksNear R.params.side R.range K) :=
      thickening_mono (by omega) (mem_thickening_add hY (parent_dist_bound hb hy (by omega : 3 ≤ Dh) hz))
    exact abs_levelShare_sub_le_of_agreement hSh hA R.depth _ _ _ _ y _ R.params.threshold h64
      hb.sizes.admissible.σ_pos hs₀ (FreeBonds.isRegularRegion_coolRegion hc hb.sizes.admissible s) (regular_splicedRegion hc hb)
      (isColdOn_settingRegion hb _ (torusHotLumps_nearPieceField ζ hb hζ)) (isColdOn_splicedRegion ζ hb hζ)
      (four_le_shareRadius (R := R) hD2) (fun z hz => mem_settingRegion_iff_of_near hb (hbox z hz))
      fun z i hz _ => (splicedField_of_mem ζ _ _ (hbox z hz)).symm
  · exact fun Z hZ => iff_of_true (Finset.mem_univ _) (hb.zone_sub _ (thickening_mono (by omega) (hzone Z hZ)))
  · intro b hb'; rw [bondFit_nearPieceField_eq ζ hb hζ b (hzone _ hb')]; simp
def shareDebt (A δ : ℝ) (ρ₀ : ℕ) : ℝ := A * Real.exp (-(δ * ρ₀))
def movedDebt (A δ g : ℝ) (ρ₀ : ℕ) : ℝ := shareDebt A δ ρ₀ + twistMass δ * (A * (2 * g))
def nearDebt (R : StepSetup) (A δ g : ℝ) (ρ₀ : ℕ) : ℝ := (2 * (R.params.side : ℝ) + 1) ^ 4 * shareDebt A δ ρ₀ +
    ((2 * (R.params.side : ℝ) + 1) ^ 4 * movedDebt A δ g ρ₀ + R.params.coupling * (4 * (10 * R.params.side * (2 * g))))
theorem shareDebt_nonneg (hA : 0 ≤ A) (ρ₀ : ℕ) : 0 ≤ shareDebt A δ ρ₀ := mul_nonneg hA (Real.exp_pos _).le
theorem movedDebt_nonneg (hA : 0 ≤ A) (hg : 0 ≤ g) (ρ₀ : ℕ) : 0 ≤ movedDebt A δ g ρ₀ := by
  unfold movedDebt; positivity [shareDebt_nonneg (δ := δ) hA ρ₀, twistMass_nonneg δ]
-- Away from the modified blocks both fields are close to the minimizer.
-- The same displacement bound controls the shares and the bond fits.
include hSh hA hδ hs₀ h64 hb hsp in
private theorem abs_cost_sub_share_le {Y : TorusSite n} {r : ℝ} (hd : 16 ≤ Dh) (hr : 0 ≤ r) (hrg : r ≤ g)
    (X : Finset (TorusSite n)) (u : TorusBond n → ℝ) (I : Finset (TorusSite (n * R.params.side)))
    (W : TorusField (n * R.params.side)) (hI : IsLocallyOrthantClosed I 1024) (hW : IsColdOn I R.params.threshold W)
    (hmem : ∀ Z, TorusFields.supDist Z Y ≤ 1 → (Z ∈ X ↔ Z ∈ S))
    (hfit : ∀ b, TorusFields.supDist b.1 Y ≤ 1 → u b = blockFitAt R.params.side W s.coarse b)
    (hreg : ∀ z, TorusFields.supDist (parentBlock R.params.side z) Y ≤ Dh - 1 →
      (z ∈ I ↔ z ∈ sitesInBlocks R.params.side S))
    (hclose : ∀ x i, TorusFields.supDist (parentBlock R.params.side x) Y ≤ Dh - 1 →
      TorusFields.supDist (parentBlock R.params.side (x + unitStep (n * R.params.side) i)) Y ≤ Dh - 1 →
      ∃ v : imaginaryQuaternions, ‖(v : ℍ[ℝ])‖ ≤ 2 * r ∧ W x i = expUnit v * minimizerOn s S x i) :
    |(∑ y ∈ sitesInBlocks R.params.side {Y}, levelShare R.params.coupling R.params.side R.depth I y W +
        R.params.coupling * halfFitsWithin X u Y) -
      levelShare R.params.coupling R.params.side (R.depth + 1) S Y s.coarse| ≤
      (2 * R.params.side + 1) ^ 4 * movedDebt A δ r (R.params.side * (Dh - 2)) +
        R.params.coupling * (4 * (10 * R.params.side * (2 * r))) := by
  have hr2 : 0 ≤ 2 * r := by positivity
  rw [hsp Y]
  refine abs_blockCostParts_sub_le (R := R) hb.sizes.admissible Y
    (movedDebt_nonneg (δ := δ) hA hr (R.params.side * (Dh - 2))) (by positivity) ?_ hmem ?_
  · intro y hy; have dist := fun z hz => parent_dist_bound hb (z := z) hy (by omega : 3 ≤ Dh) hz
    refine abs_levelShare_sub_le_of_near hSh hA hδ R.depth _ _ _ _ y (R.params.side * (Dh - 2))
      R.params.threshold s' (2 * r) h64 hb.sizes.admissible.σ_pos hs₀ hr2 hI
      (regular_sitesInBlocks hb hb.regular_cut) hW hb.cold (by linarith [hb.small])
      (four_le_shareRadius (R := R) hd) (fun z hz => hreg z (dist _ hz)) fun z i hz hz' => ?_
    exact hclose z i (dist _ hz) (dist _ hz')
  · intro b hby
    rw [hfit b hby]; refine abs_blockFitAt_sub_le hb _ _ _ b (2 * r) hr2 fun x i hx => ?_
    have := TorusFields.supDist_triangle (parentBlock R.params.side x) b.1 Y
    have hx' := supDist_parentBlock_add_unitStep_le hb x i
    have ht := TorusFields.supDist_triangle (parentBlock R.params.side (x + unitStep (n * R.params.side) i))
      (parentBlock R.params.side x) Y
    obtain ⟨v, hv, e⟩ := hclose x i (by omega) (by omega); exact norm_sub_le_of_eq_mul hv e
include hSh hA hδ hs₀ h64 hc hb hsp in
theorem abs_blockCost_zero_sub_share_le {Y : TorusSite n} (hd : 16 ≤ Dh)
    (hoff : ∀ Z : TorusSite n, TorusFields.supDist Z Y ≤ Dh → Z ∉ s.storedBlockSet c) :
    |blockCost R.params R.depth (s.field 0) s.coarse s.bases Y -
      levelShare R.params.coupling R.params.side (R.depth + 1) S Y s.coarse| ≤
      (2 * R.params.side + 1) ^ 4 * movedDebt A δ g (R.params.side * (Dh - 2)) +
        R.params.coupling * (4 * (10 * R.params.side * (2 * g))) := by
  have hfit := hb.sizes.admissible
  have hW0 := hb.admissible.hotLumps_eq 0 (s.inBalls_zero (R.ballRadius_pos_of_threshold hfit.σ_pos).le)
  rw [blockCost_eq (s := s) _ hW0]
  refine abs_cost_sub_share_le hSh hA hδ hs₀ h64 hb hsp hd hb.gap_nonneg le_rfl Finset.univ
    (StepCosts.bondFit R.params (s.field 0) s.coarse s.bases) s.coolRegion (s.field 0)
    (FreeBonds.isRegularRegion_coolRegion hc hb.sizes.admissible s) (isColdOn_settingRegion hb _ hW0) ?_ ?_ ?_ ?_
  · exact fun Z hZ => iff_of_true (Finset.mem_univ _) (hb.mem_cut_of_not_core Z fun h =>
      hoff Z (by omega) (Finset.mem_union_left _ h))
  · exact fun b hby => bondFit_eq_blockFitAt hb _ hW0 b fun Z hZ => hoff Z
      (by have := TorusFields.supDist_triangle Z b.1 Y; omega)
  · exact fun z hz => mem_settingRegion_iff_of_not_stored hb (hoff _ (by omega))
  · exact fun x i hx hx' => exists_field_zero_eq hfit.L_odd hb.two_le hb.admissible hb.core
      hb.gap_nonneg hb.frames_near x i (hoff _ (by omega)) (hoff _ (by omega))
include hSh hA hδ hs₀ h64 hc hb hζ hsp
theorem abs_block_debt_le_outside {Y : TorusSite n} {r : ℝ} (hDh : 16 ≤ Dh) (hr : 0 ≤ r) (hrg : r ≤ g)
    (hoff : ∀ Z, TorusFields.supDist Z Y ≤ Dh - 1 → Z ∉ blocksNear R.params.side R.range K)
    (hmove : ∀ Z, TorusFields.supDist Z Y ≤ Dh - 1 → Z ∈ thickening D (blocksNear R.params.side R.range K) → r = g) :
    |(blockCost R.params R.depth (nearPieceField s _ ζ) s.coarse s.bases Y -
        blockCost R.params R.depth (s.field 0) s.coarse s.bases Y) -
      (splicedCost s K D S₀ S ζ Y - levelShare R.params.coupling R.params.side (R.depth + 1) S Y s.coarse)| ≤
      nearDebt R A δ r (R.params.side * (Dh - 2)) := by
  have hfit := hb.sizes.admissible
  have hW0 := hb.admissible.hotLumps_eq 0 (s.inBalls_zero (R.ballRadius_pos_of_threshold hfit.σ_pos).le)
  let ρ := R.params.side * (Dh - 2)
  have dist {y z : TorusSite (n * R.params.side)} (hy : parentBlock R.params.side y = Y) (hz : TorusFields.supDist y z ≤ ρ + 1) :
      TorusFields.supDist (parentBlock R.params.side z) Y ≤ Dh - 1 :=
    parent_dist_bound hb hy (by omega : 3 ≤ Dh) hz
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [blockCost_eq (s := s) _ (torusHotLumps_nearPieceField ζ hb hζ), blockCost_eq (s := s) _ hW0]
    refine (abs_blockCostParts_sub_le (R := R) (κ := 0) hfit Y
      (shareDebt_nonneg (δ := δ) hA ρ) le_rfl ?_ (fun _ _ => Iff.rfl) ?_).trans_eq (by simp [ρ])
    · exact @fun y hy => abs_levelShare_sub_le_of_agreement hSh hA R.depth _ _ _ _ y ρ R.params.threshold h64
        hfit.σ_pos hs₀ (FreeBonds.isRegularRegion_coolRegion hc hfit s) (FreeBonds.isRegularRegion_coolRegion hc hfit s)
        (isColdOn_settingRegion hb _ (torusHotLumps_nearPieceField ζ hb hζ)) (isColdOn_settingRegion hb _ hW0)
        (four_le_shareRadius (R := R) hDh) (fun _ _ => Iff.rfl)
        fun z i hz _ => field_extendByZero_of_not_mem (s := s) _ ζ z i (hoff _ (dist hy hz))
    intro b hby
    have ha := CoarseFactors.stepHotLumps_congr R.params ((torusHotLumps_nearPieceField ζ hb hζ).trans hW0.symm)
    unfold StepCosts.bondFit; rw [ha, abs_nonpos_iff, sub_eq_zero]
    refine bondFit_congr hb b (fun _ _ => ⟨rfl, rfl⟩) fun x i hx => ?_
    apply field_extendByZero_of_not_mem (s := s) _ ζ x i; apply hoff
    have h1 := TorusFields.supDist_add_unitStep_le b.1 b.2
    have h2 := TorusFields.supDist_triangle_left (b.1 + unitStep n b.2) b.1 Y
    rcases hx with h | h <;> rw [h] <;> omega
  refine abs_cost_sub_share_le hSh hA hδ hs₀ h64 hb hsp hDh hr hrg S₀ (splicedFit s K D S₀ S ζ) (splicedRegion s K S₀)
    (splicedField s K D S ζ) (regular_splicedRegion hc hb) (isColdOn_splicedRegion ζ hb hζ) ?_ ?_ ?_ ?_
  · exact fun Z hZ => ⟨fun h => hb.rest_sub Z h (hoff Z (by omega)), fun h => hb.cut_sub h⟩
  · intro b hby
    refine bondFit_off_blocks (R := R) (B := blocksNear R.params.side R.range K) hfit.L_odd
      (splicedBases_isBaseChoice ζ hb hζ) (fun y => nearbyLumps_splicedField_of_not_mem (y := y) ζ hb hζ)
      b (fun Z hZ => hoff Z ?_) (splicedField s K D S ζ) s.coarse
    have := TorusFields.supDist_triangle Z b.1 Y; omega
  · exact fun z hz => mem_splicedRegion_iff_of_far hb (hoff _ hz)
  · exact fun x i hx hx' => exists_splicedField_eq ζ hb x i (hoff _ hx) (hoff _ hx') hr (hmove _ hx)
include hD1 hD2 in
theorem abs_block_debt_le_near {Y : TorusSite n} (hYN : Y ∉ blocksNear R.params.side R.range K) :
    |(blockCost R.params R.depth (nearPieceField s _ ζ) s.coarse s.bases Y -
        blockCost R.params R.depth (s.field 0) s.coarse s.bases Y) -
      (splicedCost s K D S₀ S ζ Y - levelShare R.params.coupling R.params.side (R.depth + 1) S Y s.coarse)| ≤
      nearDebt R A δ g (R.params.side * (Dh - 2)) := by
  by_cases hY : Y ∈ thickening Dh (blocksNear R.params.side R.range K)
  · rw [sub_sub_sub_comm]
    have h1 := abs_blockCost_sub_splicedCost_le_near ζ hSh hA hs₀ h64 hc hb hζ hD1 hD2 hY
    have hzs (Z : TorusSite n) (hZ : TorusFields.supDist Z Y ≤ Dh) : Z ∉ s.storedBlockSet c := by
      exact not_mem_storedBlockSet_of_zone hb.sizes hb.piece (thickening_mono (by omega) (mem_thickening_add hY hZ))
        hYN (by omega)
    exact (abs_sub _ _).trans (add_le_add h1 (abs_blockCost_zero_sub_share_le hSh hA hδ hs₀ h64 hc hb hsp hD2 hzs))
  refine abs_block_debt_le_outside ζ hSh hA hδ hs₀ h64 hc hb hζ hsp hD2 hb.gap_nonneg le_rfl ?_ (fun _ _ _ => rfl)
  exact fun Z hZ hin => hY ((mem_thickening _ _ _).mpr ⟨Z, hin, by rw [TorusFields.supDist_comm]; omega⟩)
end Bounds
end BlockEstimates
section CutRegions
theorem isTopLump_of_mem {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters} {V : TorusField n}
    {l : Finset (TorusSite n)} (hl : l ∈ torusHotLumps ℓ V) : IsTopLump ℓ l := by
  unfold torusHotLumps at hl; obtain ⟨l₀, h0, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h0
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨z, rfl⟩
def otherLumps (s : ChartSetting R n) (c : SettingCore R n) (K : Finset (TorusSite (n * R.params.side))) :
    Finset (Finset (TorusSite n)) := open Classical in torusHotLumps R.params s.coarse \ s.coarseLumpsInPiece c K
structure HotCoarseField (s : ChartSetting R n) (c : SettingCore R n) (K : Finset (TorusSite (n * R.params.side)))
    (D : ℕ) : Prop where
  sizes : Sizes R D
  piece : s.IsPiece c K
  side_dvd : R.params.side ∣ n
  region_eq : s.region = Finset.univ \ thickening lumpRange (torusHotSites R.params s.coarse)
  core_eq : c.core = thickening (2 * clusterRange R.nextCoupling) (torusHotSites R.params s.coarse)
  small : 5 * R.range / R.params.side + D + 9 ≤ clusterRange R.nextCoupling / 2
  depth_ge : 2 ^ 13 ≤ D
theorem lt_supDist_of_other (ht : HotCoarseField s c K D) {l : Finset (TorusSite n)} (hl : l ∈ otherLumps s c K)
    {y : TorusSite n} (hy : y ∈ l) {Z : TorusSite n} (hZ : Z ∈ thickening (D + 7) (blocksNear R.params.side R.range K)) :
    clusterRange R.nextCoupling / 2 < TorusFields.supDist Z y := by
  obtain ⟨hl1, hl2⟩ := Finset.mem_sdiff.mp hl
  obtain ⟨Y, hY, hZY⟩ := (mem_thickening _ _ _).mp hZ
  obtain ⟨z₁, rfl, u, hu, hd⟩ := mem_blocksNear.mp hY
  have hyh : y ∈ torusHotSites R.params s.coarse := TorusLumps.mem_torusHotSites_iff.mpr ⟨l, hl1, hy⟩
  have hb1 : TorusFields.supDist (parentBlock R.params.side u) (parentBlock R.params.side z₁) ≤ 5 * R.range / R.params.side + 1 := by
    have h1 := _root_.YangMills.Construction.TorusBalls.supDist_parentBlock_le_div_add_one R.params.side u z₁
    rw [TorusFields.supDist_comm u z₁] at h1
    have := Nat.div_le_div_right (c := R.params.side) hd; omega
  have hmain : clusterRange R.nextCoupling < TorusFields.supDist (parentBlock R.params.side u) y := by
    by_contra hcon; rw [not_lt] at hcon
    have hcore : parentBlock R.params.side u ∈ c.core := ht.core_eq.symm ▸ (mem_thickening _ _ _).mpr ⟨y, hyh, by omega⟩
    have hlC : l ⊆ c.core := fun z hz =>
      ht.core_eq.symm ▸ subset_thickening_self _ _ (TorusLumps.mem_torusHotSites_iff.mpr ⟨l, hl1, hz⟩)
    obtain ⟨w, hw⟩ := exists_parentBlock_eq R.params.side y
    have hwC : parentBlock R.params.side w ∈ c.core := hw.symm ▸ hlC hy
    have hwK := ht.piece.2 u hu hcore w hwC (by rwa [hw])
    refine hl2 (Finset.mem_filter.mpr ⟨hl1, hlC, fun z hz => ?_⟩)
    have hbz : parentBlock R.params.side z ∈ l := mem_sitesInBlocks.mp hz
    refine ht.piece.2 w hwK hwC z (hlC hbz) ?_; rw [hw, StepSetup.nextRange]
    have h3 := TorusLumps.supDist_lt_of_mem_torusHotLumps ht.sizes.admissible ht.side_dvd hl1 hy hbz
    have h4 := ht.sizes.nextRange_large; omega
  have h1 := TorusFields.supDist_triangle (parentBlock R.params.side u) (parentBlock R.params.side z₁) y
  have h2 := TorusFields.supDist_triangle_left (parentBlock R.params.side z₁) Z y
  have h3 := ht.small; omega
abbrev otherCut (s : ChartSetting R n) (c : SettingCore R n) (K : Finset (TorusSite (n * R.params.side))) :
    Finset (TorusSite n) := awayFromLumps (otherLumps s c K)
theorem mem_otherCut_of_zone (ht : HotCoarseField s c K D) {Z : TorusSite n}
    (hZ : Z ∈ thickening (D + 7) (blocksNear R.params.side R.range K)) : Z ∈ otherCut s c K := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
  obtain ⟨y, hy, hd⟩ := (mem_thickening _ _ _).mp h; obtain ⟨l, hl, hyl⟩ := Finset.mem_biUnion.mp hy
  have h1 := lt_supDist_of_other ht hl hyl hZ; have h2 := ht.sizes.nextRange_large
  have hr : lumpRange = 2 ^ 12 := rfl; omega
theorem mem_blocksNear_of_piece_lump (ht : HotCoarseField s c K D) {l : Finset (TorusSite n)}
    (hl : l ∈ s.coarseLumpsInPiece c K) {z Z : TorusSite n} (hz : z ∈ l)
    (hd : TorusFields.supDist Z z ≤ D + 4) : Z ∈ blocksNear R.params.side R.range K := by
  obtain ⟨w, hw⟩ := exists_parentBlock_eq R.params.side Z
  obtain ⟨v, hv⟩ := exists_parentBlock_eq R.params.side z
  have hvK : v ∈ K := (Finset.mem_filter.mp hl).2.2 (mem_sitesInBlocks.mpr (hv ▸ hz))
  have hnear := ht.sizes.near (z := w) (w := v) (by rwa [hw, hv])
  exact mem_blocksNear.mpr ⟨w, hw, v, hvK, hnear.trans (by omega)⟩
theorem topHotLumps_otherCut (ht : HotCoarseField s c K D) :
    topHotLumps R.params (otherCut s c K) s.coarse = s.coarseLumpsInPiece c K := by
  have hfit := ht.sizes.admissible
  ext l; change l ∈ hotLumpsOn R.params (otherCut s c K) s.coarse ↔ _
  rw [mem_hotLumpsOn_iff _ hfit ht.side_dvd]; refine ⟨?_, fun hl => ?_⟩
  · rintro ⟨x, μ, ν, hlt, hs, hX, z, hz, rfl⟩
    have hl : torusLumpOf R.params z ∈ torusHotLumps R.params s.coarse :=
      (mem_torusHotLumps_iff R.params hfit ht.side_dvd _ _).mpr ⟨x, μ, ν, hlt, hs, z, hz, rfl⟩
    by_contra hn; have hother : torusLumpOf R.params z ∈ otherLumps s c K := Finset.mem_sdiff.mpr ⟨hl, hn⟩
    exact (Finset.mem_sdiff.mp (hX z hz)).2
      (subset_thickening_self _ _ (Finset.mem_biUnion.mpr ⟨_, hother, mem_torusLumpOf_self z⟩))
  · have hl1 := (Finset.mem_filter.mp hl).1
    obtain ⟨x, μ, ν, hlt, hs, z, hz, e⟩ := (mem_torusHotLumps_iff R.params hfit ht.side_dvd _ _).mp hl1
    refine ⟨x, μ, ν, hlt, hs, fun z' hz' => mem_otherCut_of_zone ht ?_, z, hz, e⟩
    refine subset_thickening_self _ _ (mem_blocksNear_of_piece_lump ht hl (e ▸ mem_torusLumpOf_self z) ?_)
    exact (TorusLumps.supDist_le_four_of_mem_plaquetteVertices (x, μ, ν) hz' hz).trans (by omega)
theorem thickening_union (r : ℕ) (A B : Finset (TorusSite n)) :
    thickening r (A ∪ B) = thickening r A ∪ thickening r B := by
  ext x; simp only [mem_thickening, Finset.mem_union, or_and_right, exists_or]
theorem otherCut_sdiff_eq_region (ht : HotCoarseField s c K D) :
    otherCut s c K \ thickening lumpRange ((topHotLumps R.params (otherCut s c K) s.coarse).biUnion id) = s.region := by
  have hsub : s.coarseLumpsInPiece c K ⊆ torusHotLumps R.params s.coarse := Finset.filter_subset _ _
  rw [topHotLumps_otherCut ht, ht.region_eq, otherCut, awayFromLumps,
    Finset.sdiff_sdiff_left', ← Finset.sdiff_union_distrib, ← thickening_union,
    ← Finset.union_biUnion, otherLumps, Finset.sdiff_union_of_subset hsub, torusHotSites]
theorem mem_blocksNear_of_thickening (ht : HotCoarseField s c K D) {Z : TorusSite n} (h : Z ∈ thickening lumpRange
    ((topHotLumps R.params (otherCut s c K) s.coarse).biUnion id)) : Z ∈ blocksNear R.params.side R.range K := by
  rw [topHotLumps_otherCut ht] at h; obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).mp h
  obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
  have hr : lumpRange = 2 ^ 12 := rfl; have := ht.depth_ge
  exact mem_blocksNear_of_piece_lump ht hl hxl (hd.trans (by omega))
theorem wall_le_supDist (ht : HotCoarseField s c K D) {y z : TorusSite n}
    (hy : y ∈ thickening lumpRange ((topHotLumps R.params (otherCut s c K) s.coarse).biUnion id))
    (hz : z ∈ thickening lumpRange ((otherLumps s c K).biUnion id)) : 2 * HoleBounds.wallMargin ≤ TorusFields.supDist y z := by
  by_contra! he; have hw : HoleBounds.wallMargin = 5 := rfl
  have := ht.depth_ge; rw [TorusFields.supDist_comm] at he
  have h : z ∈ otherCut s c K := mem_otherCut_of_zone ht
    ((mem_thickening _ _ _).mpr ⟨y, mem_blocksNear_of_thickening ht hy, by omega⟩)
  exact (Finset.mem_sdiff.mp h).2 hz
structure ChainData (R : StepSetup) (δ lam σA cg : ℝ) (N : ℕ → ℝ) : Prop where
  admissible : R.params.Admissible
  constants : ColdChain.ColdChainConstants R.params.coupling δ R.params.side lam R.anchorRadius σA cg N
  threshold_le : 2 * R.params.threshold ≤ σA
variable {δ lam σA cg : ℝ} {N : ℕ → ℝ}
section Least
variable {S C : Finset (TorusSite n)} {sT : ℝ}
theorem norm_minimizerCoord_lt_pi {L t : ℕ} {a ρ : ℝ} {V : TorusField n}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (b : TorusBond (n * L)) : ‖(minimizerCoord a ρ L t S V b : ℍ[ℝ])‖ < Real.pi := by
  have h := minimizingCoordinates_norm_le (a := a) hρ0.le (cellsOfSites (torusFrame L t n) S)
    (readAtLevel (torusFrame L t n) (torusFrame L t n).top V)
    (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).depth b.1, b.2)
  exact h.trans_lt (by linarith [Real.pi_gt_three])
theorem isMinimizingField_readAtLevel {ℓ : TorusLumps.StepParameters} {ρA : ℝ} {r' : ℕ} {V : TorusField n}
    (hfit : ℓ.Admissible) (hch : ColdChain.ColdChainConstants ℓ.coupling δ ℓ.side lam ρA σA cg N)
    (hσ : 2 * ℓ.threshold ≤ σA) (hc : ComplementOfThickenedLumpsRegular)
    (hC : WholeCellCostEqualsMinimalAction) (t : ℕ) (hsit : IsStepSituation ℓ r' V S C sT) :
    IsMinimizingField ℓ.coupling (cellsOfSites (torusFrame ℓ.side t n) S)
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V)
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth
        (minimizingField ℓ.coupling ρA ℓ.side t S V)) := by
  have hl := (StepFrames.minimizer_at_step hfit hch hσ hc t hsit).1
  have ha : 0 ≤ ℓ.coupling := by have := hfit.a_ge; linarith
  intro W'
  have hE := (hC (torusFrame ℓ.side t n) ℓ.coupling (cellsOfSites (torusFrame ℓ.side t n) S) hfit.L_odd ha).2.2
  simpa only [hE, hE, SettingRegionFacts.readAtLevel_minimizingField] using hl.2.2 W'
theorem regular_of_stepSituation (hch : ChainData R δ lam σA cg N) (hc : ComplementOfThickenedLumpsRegular)
    (hsit : IsStepSituation R.params (clusterRange R.nextCoupling) s.coarse S C sT) : IsLocallyOrthantClosed S 2047 := by
  obtain ⟨-, -, -, hall⟩ := stepSituation_regular_and_cold hc hch.admissible hsit
  exact SettingRegionFacts.isLocallyOrthantClosed_of_cells (F := torusFrame R.params.side R.depth n) (fun _ => rfl)
    (hall (torusFrame R.params.side R.depth n) (fun _ => rfl)).1
theorem shareSplitsOn_of_stepSituation (hch : ChainData R δ lam σA cg N) (hc : ComplementOfThickenedLumpsRegular)
    (hS : LevelShareSplits) (hsit : IsStepSituation R.params (clusterRange R.nextCoupling) s.coarse S C sT) :
    ShareSplitsOn s S := by
  obtain ⟨hs0, hs2, h4096, -⟩ := stepSituation_regular_and_cold hc hch.admissible hsit
  have ha : 0 < R.params.coupling := by have := hch.admissible.a_ge; linarith
  intro Y; by_cases hY : Y ∈ S
  · have hreg' : IsLocallyOrthantClosed S 1024 :=
      SettingRegionFacts.isLocallyOrthantClosed_mono (by norm_num) (regular_of_stepSituation hch hc hsit)
    simpa only [halfFitsWithin, halfBlockFits, hY, true_and, and_true] using
      hS R.params.coupling δ R.params.side lam R.anchorRadius σA cg N ha hch.admissible.L_odd hch.constants R.depth n S
        s.coarse sT Y (by omega) hs0 (hs2.trans hch.threshold_le) hreg'
        (fun x μ ν hlt hcn => stepSituation_cold_at hch.admissible hsit (hcn x (base_mem_plaquetteVertices x μ ν)) hlt) hY
  · rw [levelShare_of_not_mem _ hch.admissible.L_odd _ _ hY]
    have hzero : ∑ y ∈ sitesInBlocks R.params.side {Y},
        levelShare R.params.coupling R.params.side R.depth (sitesInBlocks R.params.side S) y (minimizerOn s S) = 0 := by
      refine Finset.sum_eq_zero fun y hy => levelShare_of_not_mem _ hch.admissible.L_odd _ _ (fun h => hY ?_) _
      have hmem := mem_sitesInBlocks.mp h
      rwa [(show parentBlock R.params.side y = Y from by simpa using mem_sitesInBlocks.mp hy)] at hmem
    simp [halfFitsWithin, hzero, hY]
end Least
structure StepSizes (R : StepSetup) (D : ℕ) (g : ℝ) : Prop where
  sizes : Sizes R D
  depth_ge : 2 ^ 13 ≤ D
  small : 5 * R.range / R.params.side + D + 9 ≤ clusterRange R.nextCoupling / 2
  ranges : RangesAdmissible R.range (clusterRange R.nextCoupling)
  gap_nonneg : 0 ≤ g
  gap_small : R.params.threshold / 4 + 8 * g < R.params.threshold
  gap_le : g ≤ R.ballRadius / 8
structure CutPlace (s : ChartSetting R n) (c : SettingCore R n) (K : Finset (TorusSite (n * R.params.side))) (D : ℕ)
    (g cE : ℝ) (S₀ : Finset (TorusSite n)) : Prop where
  near : NearPieceData s c K D S₀ s.region g (R.params.threshold / 4)
  splits : ShareSplitsOn s s.region
  saves : ∀ (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n),
    (∀ e ∈ bondsWithin (sitesInBlocks R.params.side s.region), ∀ z, z ∉ S₀ →
      TorusFields.supDist (parentBlock R.params.side e.1) z ≤ HoleBounds.wallMargin →
      W e.1 e.2 = minimizerOn s s.region e.1 e.2) →
    IsBaseChoice R.params.baseDepth (HoleOnTori.stepHotLumps R.params (sitesInBlocks R.params.side S₀) W) b →
    HoleSavingOnTorus R.params cE R.depth S₀ s.region (s.coarseLumpsInPiece c K).card s.coarse W
      (minimizerOn s s.region) b
theorem exists_cutPlace (hread : ContourMeanReadsTwoBlocks) (hch : ChainData R δ lam σA cg N) (hc : ComplementOfThickenedLumpsRegular)
    (hC : WholeCellCostEqualsMinimalAction) (hS : LevelShareSplits) (hF : StepFrames.FrameNearMinimizer) {cE : ℝ}
    (hsv : HoleSavingBounds R.params cE) {g : ℝ} (hnum : StepSizes R D g)
    (hg : N 0 * (2 * R.params.threshold) * Real.exp (-(δ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) ≤ g)
    (hn₀ : R.params.n₀ ≤ n) (hs : s.IsAdmissible) (hst : s.IsCoreOf c) (hK : s.IsPiece c K) :
    ∃ S₀, CutPlace s c K D g cE S₀ := by
  have hfit := hch.admissible
  have hN0 : 0 < N 0 := hch.constants.2.2.2.2.2.2.2.1 0
  have h4096 : 4096 ≤ n := hfit.n₀_ge.trans hn₀
  have h2 : 2 ≤ n := by omega
  have hr' := hnum.sizes.nextRange_large
  have hsmall := norm_minimizerCoord_lt_pi (V := s.coarse) (t := R.depth) (S := s.region)
    (L := R.params.side) (a := R.params.coupling) hch.constants.2.2.2.1 hch.constants.2.2.2.2.1
  obtain ⟨sT, hsit⟩ := hst.situation
  have hsplit := shareSplitsOn_of_stepSituation hch hc hS hsit
  have hleast := isMinimizingField_readAtLevel hfit hch.constants hch.threshold_le hc hC R.depth hsit
  have near {S₀ : Finset (TorusSite n)} (hzone : ∀ Z ∈ thickening (D + 6) (blocksNear R.params.side R.range K),
    Z ∈ S₀) (hout : ∀ Z ∈ S₀, Z ∉ blocksNear R.params.side R.range K → Z ∈ s.region) (hsub : s.region ⊆ S₀)
    (hreg : IsLocallyOrthantClosed S₀ 2047) : NearPieceData s c K D S₀ s.region g (R.params.threshold / 4) := by
    have hnext (Z) (hZ : Z ∉ c.core) (Z') (hd : TorusFields.supDist Z' Z ≤ 1) : Z' ∈ s.region := by
      apply (TopLevelSites.stepSituation_box_of_not_mem hfit hnum.ranges hsit hZ).1
      rw [TorusFields.supDist_comm]; omega
    have ht := (stepSituation_regular_and_cold hc hfit hsit).2.1
    refine ⟨hnum.sizes, h2, hread, (show 16 ≤ D from le_trans (by norm_num) hnum.depth_ge), hs, hst, hK, hnum.gap_nonneg,
      ?_, ?_, hnum.gap_small,
      hzone, hout, hsub, fun Z hZ => hnext Z hZ Z (by simp [TorusFields.supDist_self]), hnext, hnum.gap_le,
      hsmall, hreg, regular_of_stepSituation hch hc hsit⟩
    · intro b hb hbC
      have hframe := hF R.params δ lam R.anchorRadius σA cg N hfit hch.constants hch.threshold_le
        R.depth R.range (clusterRange R.nextCoupling) n s.coarse s.region c.core sT hnum.ranges hsit b hb hbC
      exact hframe.2.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht hN0.le) (Real.exp_pos _).le).trans hg)
    · intro x μ ν hlt hcn
      linarith [StepFrames.isColdOn_minimizingField hfit hch.constants hch.threshold_le hc R.depth hsit x μ ν hlt hcn]
  have casesStep := hsit
  rcases casesStep with ⟨hB, hreg, hCh, rfl⟩ | ⟨-, hcold, hrest, hCe, -⟩
  · have ht : HotCoarseField s c K D := ⟨hnum.sizes, hK, hB.1, hreg, hCh, hnum.small, hnum.depth_ge⟩
    refine ⟨otherCut s c K, ?_, hsplit, @fun W b hwall hbases => ?_⟩
    · refine near (fun Z hZ => mem_otherCut_of_zone ht (thickening_mono (by omega) hZ))
        (fun Z h1 h3 => by
          rw [← otherCut_sdiff_eq_region ht]
          exact Finset.mem_sdiff.mpr ⟨h1, fun h => h3 (mem_blocksNear_of_thickening ht h)⟩) ?_ ?_
      · rw [← otherCut_sdiff_eq_region ht]; exact fun _ hz => (Finset.mem_sdiff.mp hz).1
      · exact isLocallyOrthantClosed_compl_lumps hc hfit ht.side_dvd _ fun l hl =>
          exists_eq_torusLumpOf_of_hot hfit ht.side_dvd (Finset.mem_sdiff.mp hl).1
    · have hres := hsv.holed R.depth n ht.side_dvd h4096 (otherLumps s c K)
        (fun l hl => isTopLump_of_mem (Finset.mem_sdiff.mp hl).1) s.coarse W (minimizerOn s s.region) b
        (fun y hy z hz => wall_le_supDist ht hy hz) (by rw [otherCut_sdiff_eq_region ht]; exact hleast)
        (fun _ => by
          rw [otherCut_sdiff_eq_region ht]
          exact (StepFrames.minimizer_at_step hfit hch.constants hch.threshold_le hc R.depth hsit).2.1)
        (fun e he z hz hd => by
          rw [otherCut_sdiff_eq_region ht] at he
          exact hwall e he z (fun h => (Finset.mem_sdiff.mp h).2 hz) hd) hbases
      rwa [otherCut_sdiff_eq_region ht, topHotLumps_otherCut ht] at hres
  · refine ⟨Finset.univ, ?_, hsplit, ?_⟩
    · exact near (fun _ _ => Finset.mem_univ _) (fun Z _ _ => by rw [hrest]; exact Finset.mem_univ _)
        (Finset.subset_univ _) (hrest ▸ regular_of_stepSituation hch hc hsit)
    intro W b _ hbases
    have hcount : (s.coarseLumpsInPiece c K).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun l hl => ?_)
      obtain ⟨h1, h3, -⟩ := Finset.mem_filter.mp hl; obtain ⟨z, rfl⟩ := isTopLump_of_mem h1
      have := h3 (Finset.mem_image_of_mem _ (_root_.YangMills.Construction.HoleSites.mem_lumpOf
        hfit.L_odd.pos hfit.L_odd R.params.grid z))
      rw [hCe] at this; simp at this
    rw [hrest] at hleast; rw [hcount, hrest]
    exact hsv.cold R.depth n h4096 s.coarse W (minimizerOn s Finset.univ) b hcold hleast hbases
-- In the absence of marked blocks the estimate holds at every distance, forcing zero error.
private theorem le_blockError_of_distance {B : Finset (TorusSite n)} {W cc a : ℝ} (hW : 0 ≤ W) (hcc : 0 < cc)
    (Y : TorusSite n) (h : ∀ d : ℕ, (∀ Z ∈ B, d ≤ TorusFields.supDist Y Z) → a ≤ W * Real.exp (-cc * d)) :
    a ≤ ExponentialSums.blockError B W cc Y := by
  by_cases hB : B.Nonempty
  · obtain ⟨Z, hz, hmin⟩ := Finset.exists_min_image B (fun Z => TorusFields.supDist Y Z) hB
    exact (h _ hmin).trans (ExponentialSums.single_le_blockError hW Y hz)
  rw [ExponentialSums.blockError, Finset.not_nonempty_iff_eq_empty.mp hB, Finset.sum_empty, mul_zero]
  by_contra! ha
  obtain ⟨d, hd⟩ := BlockActivityMeasurability.exists_exp_tail_le (A := W) (τ := a / 2) hcc (by positivity)
  have hb := h d (fun Z hz => (hB ⟨Z, hz⟩).elim); rw [neg_mul] at hb; linarith [hd d le_rfl]
end CutRegions
def debtConstant (a : ℝ) (L : ℕ) (A δ G : ℝ) : ℝ :=
  (2 * (L : ℝ) + 1) ^ 4 * A + ((2 * (L : ℝ) + 1) ^ 4 * (A + twistMass δ * (A * (2 * G))) + 80 * a * L * G)
theorem nearDebt_le {R : StepSetup} {A δ g G E : ℝ} {ρ : ℕ} (hA : 0 ≤ A) (ha : 0 ≤ R.params.coupling)
    (hs : Real.exp (-(δ * ρ)) ≤ E) (hg : g ≤ G * E) :
    nearDebt R A δ g ρ ≤ debtConstant R.params.coupling R.params.side A δ G * E := by
  have hCb : 0 ≤ (2 * (R.params.side : ℝ) + 1) ^ 4 := by positivity
  have hg2 := mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2 hA) (twistMass_nonneg δ)
  have hs' := mul_le_mul_of_nonneg_left hs hA
  have hcost := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2
    (by positivity : 0 ≤ 10 * (R.params.side : ℝ))) (by norm_num : (0 : ℝ) ≤ 4)) ha
  refine (add_le_add (mul_le_mul_of_nonneg_left hs' hCb)
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hs' hm) hCb) hcost)).trans_eq ?_
  unfold debtConstant; ring
end ClassNeighbourhood
open ClassNeighbourhood in
theorem energyAndFrameBounds_holds (hread : ContourMeanReadsTwoBlocks) (hSR : ShareLocalityExists) (hSC : LevelShareSplits)
    (hFA : StepFrames.FrameNearMinimizer) (hTab : RenormalizationStepParameters.HoleSavingAtFixedParameters) (hSA : SharesSumToAction)
    (hc : ComplementOfThickenedLumpsRegular) (hCost : WholeCellCostEqualsMinimalAction) :
    EnergyAndFrameBounds := fun T hT => by
  have ha0 := zero_lt_one.trans_le hT.a_ge
  obtain ⟨A, hA0, hSh⟩ := hSR T.coupling T.δ₁ T.side T.lam T.ρA T.σA T.cg T.N ha0 hT.L_odd hT.chain
  have hδ : 0 < T.δ₁ := hT.δ₁_pos
  have hN0 : 0 < T.N 0 := hT.chain.2.2.2.2.2.2.2.1 0
  set G : ℝ := T.N 0 * (2 * T.threshold) with hG
  have hσ : 0 < T.threshold := hT.σ_pos
  have hG0 : 0 ≤ G := by positivity
  set cc := T.δ₁ / 65536 with hcc
  set Q := debtConstant T.coupling T.side A T.δ₁ G with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; unfold debtConstant; positivity [twistMass_nonneg T.δ₁]
  have hcc0 : 0 < cc := by positivity
  obtain ⟨m₁, hm₁⟩ := BlockActivityMeasurability.exists_exp_tail_le
    (A := G) (τ := T.threshold / 512) hδ (by positivity)
  set r₀ : ℕ := T.side * 2 ^ 14 + 2 ^ 11 * (m₁ + 2 ^ 5) + 2 ^ 20 with hr₀
  -- The same floor absorbs the summable tail in the piece estimate and
  -- the one-site error for the frame.
  let B := max (Q * ExponentialSums.expLatticeSum cc) (max Q 1)
  have hB : 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨y₁, hfloor⟩ := StepFloors.eventuallyAbove T hT B (T.δ₁ / 8192) (one_pos.trans_le hB) (by positivity)
  refine ⟨max T.floorMin (max ((r₀ : ℝ) ^ 100) (max y₁ 1)), fun y hy R hR => ?_⟩
  have hℓ := hR.params_eq; have hyx := hR.le_coupling
  simp only [max_le_iff] at hy
  obtain ⟨hy1, hy3, hy4, hy5⟩ := hy; have hfit := hR.params_admissible hT hy1
  have hchain := hR.chainConstants hT
  have hch : ChainData R T.δ₁ T.lam T.σA T.cg T.N := ⟨hfit, hchain, by rw [hR.threshold_eq]; exact hT.σ_le⟩
  have hSh' : ShareLocality R.params.coupling R.params.side T.σA A T.δ₁ := by rwa [hR.coupling_eq, hR.side_eq]
  have hsv : HoleSavingBounds R.params T.cE := hℓ.symm ▸ hTab T hT y
  have hcE : 0 ≤ T.cE := hT.cE_pos.le; have hx1 : 1 ≤ R.coupling := hy5.trans hyx
  have hx0 := zero_lt_one.trans_le hx1
  have hr1 : R.range ≤ clusterRange R.nextCoupling + 1 := hR.isStep.2.2
  set r := R.range with hr; have hr0 : r₀ ≤ r := TorusLumps.le_clusterRange_of_nat_pow_le (hy3.trans hyx)
  have hLge : 2 ^ 16 ≤ R.params.side := hfit.L_ge
  have hr0' : R.params.side * 2 ^ 14 + 2 ^ 11 * (m₁ + 2 ^ 5) + 2 ^ 20 ≤ r := by rwa [hR.side_eq]
  -- Take the annulus width as the unit so the inner radius has no rounding error.
  set q := r / (64 * R.params.side) with hq
  set D := 32 * q with hD; set d := q + 2 with hd
  have hq0 : 256 ≤ q := by rw [hq, Nat.le_div_iff_mul_le (by positivity)]; omega
  have hqR : 64 * (R.params.side * q) ≤ r := by rw [← mul_assoc]; exact Nat.mul_div_le _ _
  have hRq : r < 64 * (R.params.side * q) + 64 * R.params.side := by
    rw [← mul_assoc, ← Nat.mul_succ]; exact Nat.lt_mul_div_succ _ (by positivity)
  have hql : 2 ^ 16 * q ≤ R.params.side * q := Nat.mul_le_mul_right _ hLge
  have hlq : R.params.side * 256 ≤ R.params.side * q := Nat.mul_le_mul_left _ hq0
  have hzone : R.params.side * (D + 8) ≤ r := by rw [hD, mul_add, mul_left_comm R.params.side 32]; omega
  have hd₁ : r ≤ 4096 * (R.params.side * (d - 2)) := by rw [hd, Nat.add_sub_cancel]; omega
  have hd₂ : 8 * (R.params.side * d) ≤ r := by rw [hd, Nat.mul_add R.params.side q]; omega
  have div_bound (k : ℕ) : (k * r / R.params.side) * 2 ^ 16 ≤ k * r :=
    (Nat.mul_le_mul_left _ hLge).trans (Nat.div_mul_le_self (k * r) R.params.side)
  set m₀ := r / 2 ^ 11 with hm₀; set g : ℝ := T.N 0 * (2 * T.threshold) * Real.exp (-(T.δ₁ * (m₀ : ℝ))) with hg
  have hg0 : 0 ≤ g := by positivity
  have hg512 : g ≤ T.threshold / 512 := hm₁ m₀ (by omega)
  have hnum : StepSizes R D g := by
    have h5 := div_bound 5; rw [hr] at h5
    refine ⟨⟨hfit, hzone, by omega, by omega⟩, by omega, by omega, ⟨hr1, by omega, by omega⟩, hg0, ?_, ?_⟩
    · exact hR.threshold_eq.symm ▸ (by linarith)
    · unfold StepSetup.ballRadius; exact hR.threshold_eq.symm ▸ (by linarith)
  have hgN : T.N 0 * (2 * R.params.threshold) * Real.exp (-(T.δ₁ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) ≤ g := hR.threshold_eq.symm ▸ le_rfl
  -- Reserve a little decay for summing over the distance to the marked blocks.
  set E := Real.exp (-(T.δ₁ / 8192 * r)) with hE; set W := Q * E with hW
  have hdec (z k : ℕ) (hz : r ≤ 4096 * z) (hk : k ≤ 4 * z) : Real.exp (-(T.δ₁ * z)) ≤ E * Real.exp (-cc * k) := by
    rw [hE, ← Real.exp_add, Real.exp_le_exp, hcc]
    have h1 : (r : ℝ) ≤ 4096 * z := by exact_mod_cast hz
    have h2 : (k : ℝ) ≤ 4 * z := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_left h1 hδ.le, mul_le_mul_of_nonneg_left h2 hδ.le,
      show 0 ≤ T.δ₁ * z by positivity]
  have hdebt {z k : ℕ} {u : ℝ} (hz : r ≤ 4096 * z) (hk : k ≤ 4 * z)
      (hu : u ≤ G * (E * Real.exp (-cc * k))) : nearDebt R A T.δ₁ u z ≤ W * Real.exp (-cc * k) := by
    refine (nearDebt_le (R := R) hA0.le (by rw [hR.coupling_eq]; exact ha0.le) (hdec z k hz hk) hu).trans_eq ?_
    rw [hR.coupling_eq, hR.side_eq, hW, mul_assoc Q, hQ]
  have hnear : nearDebt R A T.δ₁ g (R.params.side * (d - 2)) ≤ W * Real.exp (-cc * (4 * D : ℕ)) :=
    hdebt hd₁ (by rw [hd, Nat.add_sub_cancel]; omega)
      (mul_le_mul_of_nonneg_left (hdec m₀ _ (by omega) (by omega)) hG0)
  have hfar (z : ℕ) (hz : 4 * D < z) : nearDebt R A T.δ₁ 0 (R.params.side * (z - D - 2)) ≤ W * Real.exp (-cc * z) := by
    have h1 := Nat.mul_le_mul_left R.params.side (show d - 2 ≤ z - D - 2 by omega)
    have h2 := Nat.le_mul_of_pos_left (z - D - 2) (show 0 < R.params.side by omega)
    exact hdebt (by omega) (by omega) (by positivity)
  have scaled {b : ℝ} (hb : b ≤ B) : R.coupling * (b * E) ≤ 1 := by
    have h := StepFloors.floor_tail_le_one (hfloor R.coupling (hy4.trans hyx)) hx1 (zero_le_one.trans hB) hb hB le_rfl
    rwa [Real.rpow_one, mul_comm b, mul_assoc] at h
  have bound : R.coupling * (W * ExponentialSums.expLatticeSum cc) ≤ 1 := by
    rw [hW, mul_right_comm Q]; exact scaled (le_max_left _ _)
  have extent (n : ℕ) (hn : R.params.n₀ ≤ n) : 64 ≤ n * R.params.side := by
    have h1 := hfit.n₀_ge
    exact (show 64 ≤ n by omega).trans (Nat.le_mul_of_pos_right n (by omega))
  have hs₀ : R.params.threshold ≤ T.σA := by linarith [hch.threshold_le, hfit.σ_pos]
  constructor
  · intro n _ s st K η hn hs hst hK hball hbad
    obtain ⟨S₀, hp⟩ := exists_cutPlace hread hch hc hCost hSC hFA hsv hnum hgN hn hs hst hK
    -- Compare the original and spliced costs inside and outside the marked blocks.
    have hb := hp.near; have h64 := extent n hn
    have hD1 : 2 * d + 14 ≤ D := by omega
    have hD2 : 16 ≤ d := by omega
    have hW0 : 0 ≤ W := by positivity
    have hρ : 0 ≤ R.ballRadius := div_nonneg hb.sizes.admissible.σ_pos.le (by norm_num)
    set ζ : s.freeNear (blocksNear R.params.side R.range K) → EuclideanSpace ℝ (Fin 3) := fun b => η b.1 with hζdef
    have hζ := extendByZero_inBalls s (blocksNear R.params.side R.range K) ζ hρ fun b => hball b.1
    have hwall : ∀ e ∈ bondsWithin (sitesInBlocks R.params.side s.region), ∀ z, z ∉ S₀ →
        TorusFields.supDist (parentBlock R.params.side e.1) z ≤ HoleBounds.wallMargin →
        splicedField s K D s.region ζ e.1 e.2 = minimizerOn s s.region e.1 e.2 := by
      refine @fun e _ z hz hd => splicedField_of_not_mem ζ _ _ fun h => hz (hb.zone_sub _ ?_)
      have hw : HoleBounds.wallMargin = 5 := rfl
      rw [TorusFields.supDist_comm, hw] at hd; exact thickening_mono (by omega) (mem_thickening_add h hd)
    have hsave := hp.saves _ _ hwall (splicedBases_isBaseChoice ζ hb hζ)
    have hsum := sum_share_add_le_sum_splicedCost ζ hSA hb hζ hcE hbad hsave
    set ρ₀ := R.params.side * (d - 2)
    have inner (d : ℕ) (hd : d ≤ 4 * D) : nearDebt R A T.δ₁ g ρ₀ ≤ W * Real.exp (-cc * d) :=
      hnear.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hd) (neg_nonpos.mpr hcc0.le))) hW0)
    have hN : ∀ Y ∈ blocksNear R.params.side R.range K,
        |blockCost R.params R.depth (nearPieceField s _ ζ) s.coarse s.bases Y - splicedCost s K D S₀ s.region ζ Y| ≤
          ExponentialSums.blockError (blocksNear R.params.side R.range K) W cc Y := fun Y hY => by
      refine le_trans ?_ ((inner (TorusFields.supDist Y Y) (by simp [TorusFields.supDist_self])).trans
        (ExponentialSums.single_le_blockError hW0 Y hY))
      refine (abs_blockCost_sub_splicedCost_le_near ζ hSh' hA0.le hs₀ h64 hc hb hζ hD1 hD2
        (subset_thickening_self _ _ hY)).trans ?_
      unfold nearDebt; have ha : 0 ≤ R.params.coupling := by linarith [hfit.a_ge]
      exact le_add_of_nonneg_right (by positivity [movedDebt_nonneg (δ := T.δ₁) hA0.le hg0 ρ₀])
    have hO : ∀ Y, Y ∉ blocksNear R.params.side R.range K →
        |(blockCost R.params R.depth (nearPieceField s _ ζ) s.coarse s.bases Y -
            blockCost R.params R.depth (s.field 0) s.coarse s.bases Y) -
          (splicedCost s K D S₀ s.region ζ Y -
            levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse)| ≤
          ExponentialSums.blockError (blocksNear R.params.side R.range K) W cc Y := fun Y hY => by
      refine le_blockError_of_distance hW0 hcc0 Y fun d hmin => ?_
      by_cases hd : 4 * D < d
      · have hoff (U) (hU : TorusFields.supDist U Y ≤ d - D - 1) :
            U ∉ thickening D (blocksNear R.params.side R.range K) := fun hu => by
          obtain ⟨V, hv, huv⟩ := (mem_thickening _ _ _).mp hu
          have ht := TorusFields.supDist_triangle_left Y U V
          have hvd := hmin V hv; omega
        refine le_trans ?_ (hfar d hd)
        exact abs_block_debt_le_outside ζ hSh' hA0.le hδ hs₀ h64 hc hb hζ hp.splits (Y := Y) (by omega : 16 ≤ d - D)
          (le_refl 0) hg0 (fun U hU hin => hoff U hU (subset_thickening_self _ _ hin))
          (fun U hU hin => (hoff U hU hin).elim)
      · exact (abs_block_debt_le_near ζ hSh' hA0.le hδ hs₀ h64 hc hb hζ hp.splits hD1 hD2 hY).trans (inner d (le_of_not_gt hd))
    have hall := sum_le_of_block_bounds (fun Y => blockCost R.params R.depth (nearPieceField s _ ζ) s.coarse s.bases Y)
      (fun Y => blockCost R.params R.depth (s.field 0) s.coarse s.bases Y) (splicedCost s K D S₀ s.region ζ)
      (fun Y => levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse)
      (ExponentialSums.blockError (blocksNear R.params.side R.range K) W cc) (blocksNear R.params.side R.range K) _ hN hO hsum
    have herr := ExponentialSums.sum_blockError_le Finset.univ (Nb := blocksNear R.params.side R.range K) hW0 hcc0
    unfold nearPieceField at hall; simp only [ChartSetting.energyNear, ChartSetting.blockCostAt, ← hζdef]
    have hNc : (0 : ℝ) ≤ ((blocksNear R.params.side R.range K).card : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hall hx0.le
    linarith only [hmul, mul_le_mul_of_nonneg_left herr hx0.le, mul_le_mul_of_nonneg_right bound hNc]
  · intro n _ hn s hs st Y hst hoff
    have hK : s.IsPiece st ∅ := ⟨⟨∅, Finset.empty_subset _, by simp⟩, by simp⟩
    obtain ⟨S₀, hp⟩ := exists_cutPlace hread hch hc hCost hSC hFA hsv hnum hgN hn hs hst hK
    have hf := abs_blockCost_zero_sub_share_le hSh' hA0.le hδ hs₀ (extent n hn) hc hp.near hp.splits
      (by omega : 16 ≤ d) (fun Z hZ hz => by
        rw [TorusFields.supDist_comm] at hZ
        exact (hoff Z hz).not_ge ((Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left R.params.side hZ)).trans hd₂))
    have hframe := hf.trans (le_add_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ (2 * (R.params.side : ℝ) + 1) ^ 4)
      (shareDebt_nonneg (δ := T.δ₁) hA0.le (R.params.side * (d - 2)))))
    refine le_trans (mul_le_mul_of_nonneg_left ((hframe.trans hnear).trans
      (mul_le_of_le_one_right (by positivity : 0 ≤ W) ?_)) hx0.le) (scaled ((le_max_left Q 1).trans (le_max_right _ _)))
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcc0.le) (by positivity))
end YangMills.Construction.ClusterExpansionOfAStep
