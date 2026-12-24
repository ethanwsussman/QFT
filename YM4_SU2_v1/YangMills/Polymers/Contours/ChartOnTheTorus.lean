import YangMills.Polymers.Contours.AttachedClustersOfAStep
import YangMills.Polymers.Contours.StepAtFixedParameters
import YangMills.Polymers.Contours.TopFieldOffTheHull
import YangMills.Polymers.Contours.TopFrameOfATorus
open scoped Classical
namespace YangMills.Construction.ClusterExpansionOfAStep
open scoped Quaternion
open BlockAverages LumpContours TopLevelSites TorusFields TorusLumps TorusShares TorusFrame TorusBalls
  StepSettings RenormalizationStepParameters StepMarks StepCosts ColdChain
namespace SettingRegionFacts
section OnTheTorus
variable {m : ℕ} [NeZero m]
theorem isLocallyOrthantClosed_of_cells {F : BlockFrame} (hn : ∀ i, F.extent i = m)
    {X : Finset (TorusSite m)} {k : ℕ} (h : IsOrthantRegular (cellsOfSites F X) k) :
    IsLocallyOrthantClosed X k := fun z => by
  obtain ⟨eps, he, hX⟩ := h (torusSiteInFrame F F.top z); refine ⟨eps, he, fun q hq hd v hv hb => ?_⟩
  have hp := period_top_of_extent hn
  have hm (u : TorusSite m) := torusSiteInFrame_mem_cellsOfSites_iff (S := X) (y := u) hn
  refine (hm _).mp ?_; rw [torusSiteInFrame_add hp, torusSiteInFrame_siteOfInt hp]
  exact hX _ ((hm q).mpr hq) ((TorusChain.cellSupDist_torusSiteInFrame hp q z).trans_le hd) v hv hb
omit [NeZero m] in
theorem isLocallyOrthantClosed_mono {X : Finset (TorusSite m)} {k k' : ℕ} (hk : k' ≤ k)
    (h : IsLocallyOrthantClosed X k) : IsLocallyOrthantClosed X k' := fun z => by
  obtain ⟨eps, he, hX⟩ := h z
  exact ⟨eps, he, fun q hq hd v hv hb => hX q hq (hd.trans hk) v hv fun i => (hb i).trans (by exact_mod_cast hk)⟩
end OnTheTorus
section FinerLevel
variable {n L : ℕ} [NeZero n] [NeZero L]
omit [NeZero n] in
theorem parentBlock_add_siteOfInt (q : TorusSite (n * L)) (h : Fin 4 → ℤ) :
    parentBlock L (q + siteOfInt h) = parentBlock L q + siteOfInt fun i =>
      (((q i).cast : ℤ) + ((L : ℤ) - 1) / 2 + h i) / (L : ℤ) - (((q i).cast : ℤ) + ((L : ℤ) - 1) / 2) / (L : ℤ) := by
  funext i; rw [parentBlock_apply_intCast _ i (((q i).cast : ℤ) + h i) (by simp [siteOfInt]), add_right_comm]
  simp [parentBlock, siteOfInt]
theorem isLocallyOrthantClosed_sitesInBlocks {S : Finset (TorusSite n)} {k : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L)
    (h : IsLocallyOrthantClosed S k) : IsLocallyOrthantClosed (sitesInBlocks L S) k := fun z => by
  obtain ⟨eps, he, hS⟩ := h (parentBlock L z); refine ⟨eps, he, fun q hq hd v hv hb => ?_⟩
  rw [mem_sitesInBlocks, parentBlock_add_siteOfInt]
  have hLz : (0 : ℤ) < L := by exact_mod_cast (by omega : 0 < L)
  have hdiv : k / L + 1 ≤ k := by
    have : k / L ≤ k / 2 := Nat.div_le_div_left hL (by norm_num); omega
  have h1 : supDist (parentBlock L q) (parentBlock L z) ≤ k := by
    have := supDist_parentBlock_le_div_add_one (n := n) L q z
    have h2 : supDist q z / L ≤ k / L := Nat.div_le_div_right hd; omega
  refine hS _ ((mem_sitesInBlocks).mp hq) h1 _ (fun i => ?_) (fun i => ?_)
  · set A : ℤ := ((q i).cast : ℤ) + ((L : ℤ) - 1) / 2 with hA
    rcases he i with e | e
    · rw [e, one_mul]; have hvi : 0 ≤ v i := by simpa [e] using hv i
      have := Int.ediv_le_ediv hLz (by omega : A ≤ A + v i); omega
    · have hvi : v i ≤ 0 := by
        have := hv i; rw [e] at this; omega
      have := Int.ediv_le_ediv hLz (by omega : A + v i ≤ A)
      exact e.symm ▸ (by omega)
  · set A : ℤ := ((q i).cast : ℤ) + ((L : ℤ) - 1) / 2 with hA
    have h3 := natAbs_ediv_sub_ediv_add_le L (by omega) A (v i)
    have h4 : (v i).natAbs ≤ k := by
      have := hb i; have h5 : |v i| = ((v i).natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [h5] at this; exact_mod_cast this
    have h6 : (v i).natAbs / L ≤ k / L := Nat.div_le_div_right h4
    have h7 : |(A + v i) / (L : ℤ) - A / (L : ℤ)| = ((A / (L : ℤ) - (A + v i) / (L : ℤ)).natAbs : ℤ) := by
      rw [abs_sub_comm]; exact Int.abs_eq_natAbs _
    rw [h7]; exact_mod_cast (show (A / (L : ℤ) - (A + v i) / (L : ℤ)).natAbs ≤ k by omega)
end FinerLevel
variable {n : ℕ} [NeZero n]
section AtTheTop
variable {L t : ℕ} [NeZero L]
omit [NeZero n] [NeZero L] in
theorem period_depth_torusFrame (i : Fin 4) : (torusFrame L t n).period (torusFrame L t n).depth i = n * L :=
  period_depth _
theorem readAtLevel_minimizingField (a ρ : ℝ) (S : Finset (TorusSite n)) (V : TorusField n) :
    readAtLevel (torusFrame L t n) (torusFrame L t n).depth (minimizingField a ρ L t S V) =
      chartedField (minimizingCoordinates a (cellsOfSites (torusFrame L t n) S)
          (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) ρ)
        (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) := funext fun x => funext fun i => by
  show minimizingField a ρ L t S V (toTorusSite (n * L) x) i = _
  rw [minimizingField, torusSiteInFrame_toTorusSite period_depth_torusFrame]
end AtTheTop
end SettingRegionFacts
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction
open scoped Quaternion
open BlockAverages LumpContours ColdStepAtMirrorFrames TopLevelSites TorusFields TorusLumps StepCosts
noncomputable section
open StepSettings
namespace TorusCharts
variable {n : ℕ} [NeZero n]
def IsBlockEndBond (L : ℕ) {m : ℕ} (x : TorusSite m) (i : Fin 4) : Prop :=
  offsetFromCentre L ((x i).cast : ℤ) = halfWidth L
def IsBlockTreeBond (L : ℕ) {m : ℕ} (x : TorusSite m) (i : Fin 4) : Prop :=
  IsTreeOffset L ((fun l => offsetFromCentre L ((x l).cast : ℤ)), i)
def torusChart (L : ℕ) (w : TorusBond (n * L) → imaginaryQuaternions) (V : TorusField n) :
    TorusField (n * L) := fun x i =>
  if IsBlockEndBond L x i then expUnit (w (x, i)) * V (parentBlock L x) i
  else if IsBlockTreeBond L x i then 1 else expUnit (w (x, i))
theorem norm_torusChart_sub_le {L : ℕ} (w w' : TorusBond (n * L) → imaginaryQuaternions)
    (V : TorusField n) (x : TorusSite (n * L)) (i : Fin 4) :
    ‖(torusChart L w V x i : ℍ[ℝ]) - torusChart L w' V x i‖ ≤ ‖(w (x, i) : ℍ[ℝ]) - w' (x, i)‖ := by
  unfold torusChart; split_ifs
  · rw [Submonoid.coe_mul, Submonoid.coe_mul, ← sub_mul, norm_mul, BlockAverages.norm_coe_unitQuaternion, mul_one]
    exact norm_expUnit_sub_le _ _
  · rw [sub_self, norm_zero]; exact norm_nonneg _
  · exact norm_expUnit_sub_le _ _
theorem torusChart_congr {L : ℕ} {w w' : TorusBond (n * L) → imaginaryQuaternions} (V : TorusField n)
    {x : TorusSite (n * L)} {i : Fin 4}
    (h : w (x, i) = w' (x, i)) : torusChart L w V x i = torusChart L w' V x i := by unfold torusChart; rw [h]
variable {F : BlockFrame}
theorem chartedField_readAtLevel (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) (h2 : 2 ≤ n)
    [NeZero (n * F.blockSide)] (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : TorusField n) (x : TorusSite
    (n * F.blockSide)) (i : Fin 4) : chartedField w (readAtLevel F F.top V) (torusSiteInFrame F F.depth x) i =
    torusChart F.blockSide (fun b => w (torusSiteInFrame F F.depth b.1) b.2) V x i := by
  unfold chartedField torusChart; by_cases h1 : IsCrossingBond (torusSiteInFrame F F.depth x, i)
  · have h1' : IsBlockEndBond F.blockSide x i := (isCrossingBond_torusSiteInFrame_iff hn hL h2 x i).mp h1
    rw [if_pos h1, if_pos h1', enclosingCell_torusSiteInFrame hn,
      readAtLevel_torusSiteInFrame (period_top_of_extent hn)]
  · have h1' : ¬ IsBlockEndBond F.blockSide x i :=
      fun h => h1 ((isCrossingBond_torusSiteInFrame_iff hn hL h2 x i).mpr h)
    rw [if_neg h1, if_neg h1']; by_cases h3 : IsAxialTreeBond (torusSiteInFrame F F.depth x, i)
    · have h3' : IsBlockTreeBond F.blockSide x i := (isAxialTreeBond_torusSiteInFrame_iff hn hL h2 x i).mp h3
      rw [if_pos h3, if_pos h3']
    · have h3' : ¬ IsBlockTreeBond F.blockSide x i :=
        fun h => h3 ((isAxialTreeBond_torusSiteInFrame_iff hn hL h2 x i).mpr h)
      rw [if_neg h3, if_neg h3']
variable {R : StepSetup}
theorem stepBlockFrame_extent (L n : ℕ) (i : Fin 4) : (stepBlockFrame L n).extent i = n := rfl
theorem gaugeTransform_axialGauge_eq_torusChart (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) (h2 : 2 ≤ n) [NeZero
    (n * F.blockSide)] (W : TorusField (n * F.blockSide)) (V : TorusField n) : TorusFields.gaugeTransform (fun x =>
    axialGauge 1 (readAtLevel F F.depth W) (torusSiteInFrame F F.depth x)) W = torusChart F.blockSide (fun b =>
    bondCoordinate 1 (readAtLevel F F.top V) (readAtLevel F F.depth W) (torusSiteInFrame F F.depth b.1, b.2)) V := by
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by rw [hn]; exact h2
  funext x i
  have h := axialGauge_eq_chartedField hL hs (readAtLevel F F.top V) (readAtLevel F F.depth W)
    (torusSiteInFrame F F.depth x) i
  have e := chartedField_readAtLevel hn hL h2
    (fun x i => bondCoordinate 1 (readAtLevel F F.top V) (readAtLevel F F.depth W) (x, i)) V x i
  have hnext := (torusSiteInFrame_step (period_depth_of_extent hn) x i).symm
  have hread := readAtLevel_torusSiteInFrame (period_depth_of_extent hn) W x i
  unfold BlockAverages.gaugeTransform at h; rw [hread, hnext] at h; exact h.trans e
end TorusCharts
namespace StepSettings.ChartSetting
open TorusCharts
variable {R : StepSetup} {n : ℕ} [NeZero n]
def coordinates (s : ChartSetting R n) (η : FreeCoords s.free) (b : TorusBond (n * R.params.side)) :
    imaginaryQuaternions :=
  open Classical in
  if h : b ∈ s.free then s.frame b + toImaginary (η ⟨b, h⟩) else chartCoord R.params s.coarse s.fine b
theorem gaugeTransform_field_eq_torusChart [NeZero (n * R.params.side)] (hL : Odd R.params.side) (h2 : 2 ≤ n)
    (s : ChartSetting R n) (hs : s.free ⊆ chartBonds R.params.side n) (η : FreeCoords s.free) :
    TorusFields.gaugeTransform (gaugeAt (R := R) s.fine) (s.field η) =
      torusChart R.params.side (s.coordinates η) s.coarse := by
  have hn := stepBlockFrame_extent R.params.side n
  funext x i; by_cases hf : (x, i) ∈ s.free
  · have hnt : ¬ IsAxialTreeBond (F := stepBlockFrame R.params.side n)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i) := (Finset.mem_filter.mp (hs hf)).2
    have hnt' : ¬ IsBlockTreeBond R.params.side x i :=
      fun h => hnt ((isAxialTreeBond_torusSiteInFrame_iff hn hL h2 x i).mpr h)
    have hv : s.coordinates η (x, i) = s.frame (x, i) + toImaginary (η ⟨(x, i), hf⟩) := by
      rw [ChartSetting.coordinates, dif_pos hf]
    unfold TorusFields.gaugeTransform ChartSetting.field torusChart
    rw [dif_pos hf, hv]; unfold chartLink
    by_cases hc : IsCrossingBond (F := stepBlockFrame R.params.side n)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i)
    · have hc' : IsBlockEndBond R.params.side x i := (isCrossingBond_torusSiteInFrame_iff hn hL h2 x i).mp hc
      rw [if_pos hc, if_pos hc']; group
    · have hc' : ¬ IsBlockEndBond R.params.side x i :=
        fun h => hc ((isCrossingBond_torusSiteInFrame_iff hn hL h2 x i).mpr h)
      rw [if_neg hc, if_neg hc', if_neg hnt']; group
  · have hv : s.coordinates η (x, i) = chartCoord R.params s.coarse s.fine (x, i) := by
      rw [ChartSetting.coordinates, dif_neg hf]
    rw [torusChart_congr s.coarse hv]; simp only [TorusFields.gaugeTransform, ChartSetting.field, dif_neg hf]
    exact congrFun (congrFun (gaugeTransform_axialGauge_eq_torusChart hn hL h2 s.fine s.coarse) x) i
end StepSettings.ChartSetting
end

open StepMarks
namespace StepFrames
open TorusMirror in
theorem frameNearMinimizer_holds (hc : ComplementOfThickenedLumpsRegular) : FrameNearMinimizer := by
  rintro ℓ δ lam ρA σA cg N hfit ⟨δpos, _, _, ρpos, ρle, _, _, Npos, hbody⟩ hσ
  have hπ : ρA < Real.pi := lt_of_le_of_lt ρle (by linarith [Real.pi_gt_three])
  intro t r r' n _ V S C s hr hsit b hb hy
  obtain ⟨spos, sle, n4096, hF⟩ := stepSituation_regular_and_cold hc hfit hsit
  have hradius : 0 ≤ min ρA (N 0 * s) := le_min ρpos.le (mul_nonneg (Npos 0).le spos.le)
  have hn : ∀ i, (torusFrame ℓ.side t n).extent i = n := fun _ => rfl
  obtain ⟨hreg, hcold⟩ := hF (torusFrame ℓ.side t n) hn
  have hodd : Odd (torusFrame ℓ.side t n).blockSide := hfit.L_odd
  have hs2 : ∀ i, 2 ≤ (torusFrame ℓ.side t n).extent i := fun i => by rw [hn]; omega
  have h2 : 2 ≤ n := by omega
  have hamb : IsAdmissibleAmbient (torusFrame ℓ.side t n) := Or.inr fun i => by rw [hn]; omega
  have hcell : enclosingCell (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth b.1) =
      torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top (parentBlock ℓ.side b.1) :=
    enclosingCell_torusSiteInFrame hn b.1
  have hb0 := hbody (torusFrame ℓ.side t n) 2047 (cellsOfSites (torusFrame ℓ.side t n) S) rfl hamb (by norm_num)
    hreg s (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V) spos (sle.trans hσ) hcold
  obtain ⟨one, _, _, _, two⟩ := hb0; have hnt := not_tree_of_chartBond t hfit.L_odd h2 hb
  set m := r / 2 ^ 11 with hm; have hm16 : 16 ≤ m := hr.frame_radius
  have hlarge := hr.large; have hnear := hr.le_succ
  by_cases hbig : 4 * m + 5 < n
  · obtain ⟨hbox, hboxcold⟩ := stepSituation_box_of_not_mem hfit hr hsit hy
    have hagree := agreeOnBall_reflectedField (F := torusFrame ℓ.side t n) hn (m := m) (by omega) (by omega)
      (S := S) V (parentBlock ℓ.side b.1) (fun h hh =>
        hbox _ ((supDist_add_le_of_offsetInBox _ hh).trans (by omega)))
    have hcold' := isCold_reflectedField (F := torusFrame ℓ.side t n) hn (m := m) (by omega) spos V
      (parentBlock ℓ.side b.1) hboxcold
    have hs' (i) : 2 ≤ (reflectedFrame (torusFrame ℓ.side t n) m).extent i := show 2 ≤ 4 * m by omega
    have hamb' : IsAdmissibleAmbient (reflectedFrame (torusFrame ℓ.side t n) m) := Or.inr fun i => by
      change 64 ≤ 4 * m; omega
    have hreg' := isOrthantRegular_finiteCells (F := reflectedFrame (torusFrame ℓ.side t n) m)
      (fun i => by have := hs' i; omega) 2047
    have hloc := (two (reflectedFrame (torusFrame ℓ.side t n) m) _ _ _ 0 m rfl rfl hamb' hreg' hcold' hagree).2
    have one' := (hbody (reflectedFrame (torusFrame ℓ.side t n) m) 2047 _ rfl hamb' (by norm_num) hreg' s _
      spos (sle.trans hσ) hcold').1
    have hw := (minimizingCoordinates_cold hfit.L_odd hπ le_rfl one').1
    have hfr := frameCoord_on_reflected_box ℓ ρA t hbig V b; refine ⟨?_, ?_⟩
    · rw [hfr]
      exact (hw.norm_coordinate_le hradius (reflectedBond (F := torusFrame ℓ.side t n) m
        (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth b.1, b.2))).trans (min_le_right _ _)
    · have hy0 := hbox (parentBlock ℓ.side b.1) (by rw [TorusFields.supDist_self]; omega)
      have hy1 : parentBlock ℓ.side (b.1 + TorusFields.unitStep (n * ℓ.side) b.2) ∈ S := by
        refine hbox _ ((TorusBalls.supDist_parentBlock_le_div_add_one ℓ.side _ _).trans ?_)
        exact (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans
          ((Nat.add_le_add_right (TorusFields.supDist_add_unitStep_le b.1 b.2) 1).trans (by omega))
      have hmem := mem_chordBonds_of_parentBlock (F := torusFrame ℓ.side t n) hn hodd h2 (S := S) b.1 b.2 hnt hy0 hy1
      obtain ⟨hc', he⟩ := centre_cellOffset hfit.L_odd hs2
        (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth b.1)
      have hlow : fineBondAt
          (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top (parentBlock ℓ.side b.1)) 0
          (cellOffset (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth b.1)) b.2 =
          (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth b.1, b.2) :=
        hcell ▸ fineBondAt_enclosingCell_cellOffset hfit.L_odd hs2 _ _
      have hne' (i) : NeZero ((reflectedFrame (torusFrame ℓ.side t n) m).period
          (reflectedFrame (torusFrame ℓ.side t n) m).top i) := ⟨by rw [period_top]; have := hs' i; omega⟩
      have hl := hloc 0
        (cellOffset (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth b.1)) b.2 hc'
        (by rw [hlow]; exact hmem) (fun i => by simp)
        (by rw [hlow]; simp only; rw [← hcell]
            exact (LumpContours.BlockLevels.cellSupDist_enclosingCell_step_le (Nat.le_succ _) hodd _ _).trans (by omega))
      rw [hlow] at hl; have hl1 := hl.1
      simp only [hcell, BlockLines.cellSupDist_self, fineBondAt, siteOfCoords_zero, add_zero,
        cellCentre_zero hne', zero_add, Nat.cast_zero, sub_zero, neg_mul] at hl1
      rw [hfr, norm_sub_rev]; exact hl1
  · have hS := stepSituation_eq_univ_of_small hfit hr hsit hy hbig
    subst hS; rw [cellsOfSites_univ hn] at one
    have hw := (minimizingCoordinates_cold hfit.L_odd hπ le_rfl one).1
    rw [frameCoord_of_small V b hbig]
    unfold minimizerCoord minimizingBondCoordinate; rw [cellsOfSites_univ hn]
    refine ⟨(hw.norm_coordinate_le hradius (torusSiteInFrame (torusFrame ℓ.side t n)
      (torusFrame ℓ.side t n).depth b.1, b.2)).trans (min_le_right _ _), ?_⟩
    rw [sub_self, norm_zero]; positivity [Npos 0]
section Minimizer
open ClusterExpansionOfAStep
variable {ℓ : TorusLumps.StepParameters} {δ lam ρA σA cg : ℝ} {N : ℕ → ℝ}
  {r' n : ℕ} [NeZero n] {V : TorusField n} {S C : Finset (TorusSite n)} {s : ℝ}
  (hfit : ℓ.Admissible) (hch : ColdChain.ColdChainConstants ℓ.coupling δ ℓ.side lam ρA σA cg N)
  (hσ : 2 * ℓ.threshold ≤ σA) (hc : ComplementOfThickenedLumpsRegular) (t : ℕ) (hsit : IsStepSituation ℓ r' V S C s)
include hfit hch hσ hc t hsit
theorem minimizer_at_step :
    let F := torusFrame ℓ.side t n
    let U := readAtLevel F F.top V; let A := cellsOfSites F S
    IsMinimizingChart ℓ.coupling A U (min ρA (N 0 * s)) (minimizingCoordinates ℓ.coupling A U ρA) ∧
      BlockAverages.IsCold A F.depth (s / 8) (readAtLevel F F.depth (minimizingField ℓ.coupling ρA ℓ.side t S V)) ∧
      HasCoerciveHessian ℓ.coupling lam ρA σA A U := by
  obtain ⟨hs0, hs2, h4096, hall⟩ := stepSituation_regular_and_cold hc hfit hsit
  let F := torusFrame ℓ.side t n
  obtain ⟨hreg, hcold⟩ := hall F (fun _ => rfl)
  obtain ⟨_, _, _, _, hρ1, _, _, _, hmain⟩ := hch
  have hamb : IsAdmissibleAmbient F := Or.inr fun i => show 64 ≤ n by omega
  obtain ⟨hone, hH, -⟩ := hmain F 2047 _ rfl hamb (by norm_num) hreg s _ hs0 (hs2.trans hσ) hcold
  obtain ⟨hw, hcw, -⟩ := minimizingCoordinates_cold hfit.L_odd
    (show ρA < Real.pi by linarith [Real.pi_gt_three]) le_rfl hone
  dsimp only
  rw [SettingRegionFacts.readAtLevel_minimizingField]; exact ⟨hw, hcw, hH⟩
theorem isColdOn_minimizingField :
    TorusShares.IsColdOn (sitesInBlocks ℓ.side S) (s / 8) (minimizingField ℓ.coupling ρA ℓ.side t S V) := by
  have hcold := (minimizer_at_step hfit hch hσ hc t hsit).2.1
  have h4096 := (stepSituation_regular_and_cold hc hfit hsit).2.2.1
  let F := torusFrame ℓ.side t n
  have hp : ∀ i, F.period F.depth i = n * ℓ.side :=
    SettingRegionFacts.period_depth_torusFrame (L := ℓ.side) (n := n) (t := t)
  haveI : NeZero F.blockSide := inferInstanceAs (NeZero ℓ.side)
  haveI : NeZero (n * F.blockSide) := inferInstanceAs (NeZero (n * ℓ.side))
  have hsite : ∀ u : TorusSite (n * ℓ.side), u ∈ sitesInBlocks ℓ.side S →
      torusSiteInFrame F F.depth u ∈ sitesOfCells (cellsOfSites F S) F.depth :=
    fun u hu => torusSiteInFrame_mem_sitesOfCells (F := F) (n := n) (fun _ => rfl) hfit.L_odd (by omega)
      u (mem_sitesInBlocks.mp hu)
  intro x μ ν hlt hcn
  have hmem := TopLevelSites.mem_innerPlaquettes_of_mem_torusPlaquettes hp hsite
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hcn⟩ : (x, μ, ν) ∈ plaquettesIn (sitesInBlocks ℓ.side S))
  have hx := hcold _ hmem
  erw [plaquetteDefect_readAtLevel_eq hp, toTorusSite_torusSiteInFrame hp] at hx; exact hx
end Minimizer
theorem curvature_lt_of_frame_error (hc : ComplementOfThickenedLumpsRegular)
    (ℓ : TorusLumps.StepParameters) (δ lam ρA σA cg : ℝ) (N : ℕ → ℝ) (hfit : ℓ.Admissible)
    (hch : ColdChain.ColdChainConstants ℓ.coupling δ ℓ.side lam ρA σA cg N) (hσ : 2 * ℓ.threshold ≤ σA)
    (t r r' n : ℕ) [NeZero n] (V : TorusField n) (S C : Finset (TorusSite n)) (s : ℝ) (hr : RangesAdmissible r r')
    (hsit : IsStepSituation ℓ r' V S C s)
    (hfr : ∀ b ∈ chartBonds ℓ.side n, parentBlock ℓ.side b.1 ∉ C → ‖(frameCoord ℓ ρA t (r / 2 ^ 11) V b : ℍ[ℝ]) -
        (minimizerCoord ℓ.coupling ρA ℓ.side t S V b : ℍ[ℝ])‖ ≤ ℓ.threshold / 128)
    (W : TorusField (n * ℓ.side)) (x : TorusSite (n * ℓ.side)) (μ ν : Fin 4) (hlt : μ < ν)
    (hoff : ∀ z ∈ plaquetteVertices x μ ν, parentBlock ℓ.side z ∉ C) (hgood : ∀ b ∈ StepCosts.chartBonds ℓ.side n,
      (∃ z ∈ plaquetteVertices x μ ν, parentBlock ℓ.side b.1 = parentBlock ℓ.side z) →
      ‖(YangMills.Construction.StepMarks.frameDeviation ℓ ρA t (r / 2 ^ 11) V W b : ℍ[ℝ])‖ ≤ ℓ.threshold / 64) :
    curvature W x μ ν < ℓ.threshold / 4 := by
  have n4096 := (stepSituation_regular_and_cold hc hfit hsit).2.2.1
  have hn : ∀ i, (torusFrame ℓ.side t n).extent i = n := fun _ => rfl
  have hn₀ : ∀ i, (stepBlockFrame ℓ.side n).extent i = n := fun _ => rfl
  have hodd : Odd (torusFrame ℓ.side t n).blockSide := hfit.L_odd
  have hodd₀ : Odd (stepBlockFrame ℓ.side n).blockSide := hfit.L_odd
  have h2 : 2 ≤ n := by omega
  let G := TorusCharts.torusChart ℓ.side (chartCoord ℓ V W) V
  let Ws := ClusterExpansionOfAStep.minimizingField ℓ.coupling ρA ℓ.side t S V
  have hG : curvature G x μ ν = curvature W x μ ν :=
    (congrArg (fun U => curvature U x μ ν)
      (TorusCharts.gaugeTransform_axialGauge_eq_torusChart hn₀ hodd₀ h2 W V).symm).trans (curvature_gaugeTransform _ W x μ ν)
  have hmemS (z) (hz : z ∈ plaquetteVertices x μ ν) : parentBlock ℓ.side z ∈ S := by
    exact (stepSituation_box_of_not_mem hfit hr hsit (hoff z hz)).1 _ (by rw [TorusFields.supDist_self]; omega)
  have hWs : curvature Ws x μ ν < s / 8 := isColdOn_minimizingField hfit hch hσ hc t hsit x μ ν hlt
      (fun z hz => ClusterExpansionOfAStep.mem_sitesInBlocks.mpr (hmemS z hz))
  have hbond (z : TorusSite (n * ℓ.side)) (i : Fin 4) (hz : z ∈ plaquetteVertices x μ ν) :
      ‖(G z i : ℍ[ℝ]) - Ws z i‖ ≤ ℓ.threshold / 64 + ℓ.threshold / 128 := by
    have hσpos := hfit.σ_pos
    let wc := minimizerCoord ℓ.coupling ρA ℓ.side t S V
    have ew : Ws z i = TorusCharts.torusChart ℓ.side wc V z i := TorusCharts.chartedField_readAtLevel hn hodd h2
        (minimizingCoordinates ℓ.coupling (cellsOfSites (torusFrame ℓ.side t n) S)
          (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V) ρA) V z i
    rw [ew]; by_cases ht : TorusCharts.IsBlockTreeBond ℓ.side z i
    · unfold G TorusCharts.torusChart; have he : ¬ TorusCharts.IsBlockEndBond ℓ.side z i := ht.1
      rw [if_neg he, if_neg he, if_pos ht, if_pos ht, sub_self, norm_zero]; positivity
    · have hb : (z, i) ∈ chartBonds ℓ.side n := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => ht ((isAxialTreeBond_torusSiteInFrame_iff hn₀ hodd₀ h2 z i).mp h)⟩
      have hgm := hgood (z, i) hb ⟨z, hz, rfl⟩; have hnz := hfr (z, i) hb (hoff z hz)
      have hdist : ‖(chartCoord ℓ V W (z, i) : ℍ[ℝ]) - wc (z, i)‖ ≤ ℓ.threshold / 64 + ℓ.threshold / 128 :=
        (norm_sub_le_norm_sub_add_norm_sub _ (frameCoord ℓ ρA t (r / 2 ^ 11) V (z, i) : ℍ[ℝ]) _).trans (add_le_add hgm hnz)
      exact (TorusCharts.norm_torusChart_sub_le (chartCoord ℓ V W) wc V z i).trans hdist
  have hmain := TorusFields.curvature_le_add_of_close_on_vertices
    (W := G) (W' := Ws) (ε := ℓ.threshold / 64 + ℓ.threshold / 128)
    (x := x) (μ := μ) (ν := ν) (P := fun z => z ∈ plaquetteVertices x μ ν) (fun z i hz _ => hbond z i hz) (fun _ h => h)
  rw [hG] at hmain
  suffices hs98 : s ≤ 9 / 8 * ℓ.threshold by linarith [hfit.σ_pos]
  · have hσp := hfit.σ_pos
    rcases hsit with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> linarith

theorem coldPlaquette_of_small_frameDeviation_holds (hc : ComplementOfThickenedLumpsRegular)
    (hnear : FrameNearMinimizer) : coldPlaquette_of_small_frameDeviation := by
  intro ℓ δ lam ρA σA cg N hfit hch hσ t r r' n _ V S C s hr hsit hgap W x μ ν hlt hoff hgood
  have hnr := (hnear ℓ δ lam ρA σA cg N hfit hch hσ) t r r' n V S C s hr hsit
  exact curvature_lt_of_frame_error hc ℓ δ lam ρA σA cg N hfit hch hσ t r r' n V S C s hr hsit
    (fun b hb hy => (hnr b hb hy).2.trans hgap) W x μ ν hlt hoff hgood
end StepFrames
end YangMills.Construction
