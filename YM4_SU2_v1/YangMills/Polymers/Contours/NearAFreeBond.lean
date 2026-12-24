import YangMills.Polymers.Contours.WeightOfTheGasIsBorelProof
import YangMills.Polymers.Contours.AllowedStatesReadTheirBoxProof
import YangMills.Polymers.Defects.EnergyInTheChart
namespace YangMills.Construction.FreeBondNeighborhood
open scoped Quaternion
open MeasureTheory
open BlockAverages LumpContours HoleSites GaugeFixing ColdStepAtMirrorFrames BlockTrees BlockZones TorusFields
  TorusLumps StepSettings StepCosts StepMarks StepGas RenormalizationStepParameters StepFrames ColdChain
variable {R : StepSetup} {n : ℕ} [NeZero n]
structure StepHypotheses (R : StepSetup) (δ lam σA cg : ℝ) (N : ℕ → ℝ) (G : GasGround R n)
    (s₀ : ℝ) : Prop where
  admissible : R.params.Admissible
  hasExpansions : R.HasExpansions
  chainConstants : ColdChainConstants R.params.coupling δ R.params.side lam R.anchorRadius σA cg N
  two_threshold_le : 2 * R.params.threshold ≤ σA
  rangesAdmissible : RangesAdmissible R.range R.nextRange
  situation : IsStepSituation R.params R.nextRange G.coarse G.region G.cut s₀
  decay_gap : N 0 * s₀ * Real.exp (-(δ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) ≤ R.params.threshold / 128
  side_le_range : 2 ^ 40 * R.params.side ≤ R.range
  size_bound : 16 * (R.params.side : ℝ) * (N 0 * s₀ + R.ballRadius) ≤ 1
  s₀_pos : 0 < s₀
  two_le : 2 ≤ n
  admissibleGround : G.IsCanonicalGround
variable {δ lam σA cg : ℝ} {N : ℕ → ℝ} {G : GasGround R n} {γ : GasFamily R n} {s₀ : ℝ}
alias fine_eq_field_zero := _root_.YangMills.Construction.InBoxTransfer.fine_eq_field_zero
alias supDist_le_two_of_mem_plaquetteVertices := _root_.YangMills.Construction.InBoxTransfer.supDist_le_two_of_mem_plaquetteVertices
theorem deviation_lt_of_bondMark_ne_zero {V : TorusField n} {W : TorusField (n * R.params.side)}
    {b : TorusBond (n * R.params.side)} (h : bondMark R V W b ≠ 0) :
    ‖((chartCoord R.params V W b : imaginaryQuaternions) : ℍ[ℝ]) -
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach V b : imaginaryQuaternions) : ℍ[ℝ])‖ <
        R.ballRadius := Decidable.byContradiction fun hn => by
  apply h; unfold StepSettings.bondMark cutoffFactor; rw [if_neg hn]
alias supDist_le_of_parentBlock := _root_.YangMills.Construction.InBoxTransfer.supDist_le_parentBlock
/-- The chart deviation on a free bond is the assigned coordinate, including at the empty family. -/
theorem deviation_eq_of_mem_free (hL : Odd R.params.side) (hn : 2 ≤ n)
    (hchain : ColdChainConstants R.params.coupling δ R.params.side lam R.anchorRadius σA cg N)
    (η : FreeCoords (G.settingOf γ).free) (b : (G.settingOf γ).free) (hη : coordNorm (η b) ≤ 1) :
    ‖(frameDeviation R.params R.anchorRadius R.depth R.frameReach G.coarse
      ((G.settingOf γ).field η) b.1 : ℍ[ℝ])‖ = coordNorm (η b) := by
  obtain ⟨_, _, _, hp, ha, _⟩ := hchain
  have hfr := (StepCosts.frameCoord_norm_le R.params hp.le R.depth R.frameReach G.coarse b.1).trans ha
  have hsum := (norm_add_le ((G.settingOf γ).frame b.1 : ℍ[ℝ]) (toImaginary (η b) : ℍ[ℝ])).trans (add_le_add hfr hη)
  change ‖((chartCoord R.params (G.settingOf γ).coarse ((G.settingOf γ).field η) b.1 -
    (G.settingOf γ).frame b.1 : imaginaryQuaternions) : ℍ[ℝ])‖ = ‖(toImaginary (η b) : ℍ[ℝ])‖
  rw [chartCoord_field_of_mem_free (s := G.settingOf γ) InBoxTransfer.free_subset_chartBonds hL hn η b
    (hsum.trans_lt (by linarith only [Real.pi_gt_three])), add_sub_cancel_left]
section Requirements
variable (hS : StepHypotheses R δ lam σA cg N G s₀) {η : FreeCoords (G.settingOf γ).free}
include hS
theorem StepHypotheses.markedZone :
    IsRetainedZone G (storedBlocks R.params.side R.range G.recordedBad G.groundSetting.support G.cut) :=
  canonical_ground_zone hS.admissibleGround
theorem one_le_side : 1 ≤ R.params.side := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
theorem ballRadius_le_one : R.ballRadius ≤ 1 := by
  have h := hS.size_bound; have h1 : (1 : ℝ) ≤ R.params.side := by exact_mod_cast one_le_side hS
  have h2 : 0 < N 0 :=
    match hS.chainConstants with | ⟨_, _, _, _, _, _, _, h3, _⟩ => h3 0
  nlinarith [hS.s₀_pos, mul_nonneg h2.le hS.s₀_pos.le]
theorem deviation_le_of_mem_free (η' : FreeCoords (G.settingOf γ).free) (hη' : (G.settingOf γ).InBalls η')
    (b : (G.settingOf γ).free) :
    ‖((chartCoord R.params G.coarse ((G.settingOf γ).field η') b.1 : imaginaryQuaternions) : ℍ[ℝ]) -
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach G.coarse b.1 : imaginaryQuaternions) : ℍ[ℝ])‖ ≤
        R.ballRadius := by
  exact (deviation_eq_of_mem_free (G := G) (γ := γ) hS.admissible.L_odd hS.two_le hS.chainConstants
    η' b ((hη' b).trans (ballRadius_le_one hS))).trans_le (hη' b)
theorem deviation_le_of_near_free (hw : G.HasWeightAt γ η) (η' : FreeCoords (G.settingOf γ).free)
    (hη' : (G.settingOf γ).InBalls η') {b b' : TorusBond (n * R.params.side)} (hb : b ∈ (G.settingOf γ).free)
    (hc : b' ∈ chartBonds R.params.side n) (hd : _root_.YangMills.Construction.TorusFields.supDist b.1 b'.1 + R.params.side + 1 < 4 * R.range) :
    ‖((chartCoord R.params G.coarse ((G.settingOf γ).field η') b' : imaginaryQuaternions) : ℍ[ℝ]) -
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach G.coarse b' : imaginaryQuaternions) : ℍ[ℝ])‖ ≤
        R.ballRadius := by
  if hf : b' ∈ (G.settingOf γ).free then exact deviation_le_of_mem_free (γ := γ) hS η' hη' ⟨b', hf⟩ else ?neg
  · have hbad : b' ∉ (G.settingOf γ).bad := fun h => by
      have := far_of_mem_bad hS.markedZone hb h; omega
    have he (ξ : FreeCoords (G.settingOf γ).free) : chartCoord R.params G.coarse ((G.settingOf γ).field ξ) b' =
          chartCoord R.params G.coarse (G.settingOf γ).fine b' :=
      chartCoord_field_of_not_mem_free (s := G.settingOf γ) InBoxTransfer.free_subset_chartBonds hS.admissible.L_odd hS.two_le ξ hf
    rw [(he η').trans (he η).symm]
    exact (deviation_lt_of_bondMark_ne_zero (hw.bondMark_ne_zero b' hc hf hbad)).le
theorem curvature_lt_of_near_free (hGood : coldPlaquette_of_small_frameDeviation) (hw : G.HasWeightAt γ η)
    (η' : FreeCoords (G.settingOf γ).free) (hη' : (G.settingOf γ).InBalls η') {b : TorusBond (n * R.params.side)}
    (hb : b ∈ (G.settingOf γ).free) (x : TorusSite (n * R.params.side)) (μ ν : Fin 4) (hμ : μ < ν)
    (hd : _root_.YangMills.Construction.TorusFields.supDist x b.1 ≤ 3 * R.range) :
    curvature ((G.settingOf γ).field η') x μ ν < R.params.threshold / 4 := by
  have hfar := hS.side_le_range; have hL1 := one_le_side hS
  refine hGood R.params δ lam R.anchorRadius σA cg N hS.admissible hS.chainConstants hS.two_threshold_le R.depth
    R.range R.nextRange n G.coarse G.region G.cut s₀ hS.rangesAdmissible hS.situation hS.decay_gap _ x μ ν hμ ?_ ?_
  · intro z hz hzC; have h1 := far_of_parentBlock_mem_cut hS.markedZone hb hzC
    have h2 := supDist_le_two_of_mem_plaquetteVertices hz
    have h3 := supDist_triangle_left b.1 x z; omega
  · rintro b' hc ⟨z, hz, hbz⟩; have h1 := BlockPlaces.sameParent_supDist_le hbz
    have h2 := supDist_le_two_of_mem_plaquetteVertices hz
    have h3 := supDist_triangle_left b.1 x z; have h4 := TorusFields.supDist_triangle_right b.1 z b'.1
    exact deviation_le_of_near_free hS hw η' hη' hb hc (by omega)
theorem side_dvd : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
theorem torusHotLumps_field_eq (hGood : coldPlaquette_of_small_frameDeviation) (hw : G.HasWeightAt γ η)
    (η' η'' : FreeCoords (G.settingOf γ).free) (h' : (G.settingOf γ).InBalls η') (h'' : (G.settingOf γ).InBalls η'') :
    torusHotLumps R.params ((G.settingOf γ).field η') = torusHotLumps R.params ((G.settingOf γ).field η'') := by
  apply torusHotLumps_eq_of_cold_changes hS.admissible (side_dvd hS); intro x μ ν hμ z hz i hne
  have hb : (z, i) ∈ (G.settingOf γ).free := by
    by_contra hn
    exact hne ((BlockZones.field_of_not_mem_free (s := G.settingOf γ) (η := η') hn).trans
      (BlockZones.field_of_not_mem_free (s := G.settingOf γ) (η := η'') hn).symm)
  have hd : TorusFields.supDist x z ≤ 3 * R.range :=
    (supDist_le_two_of_mem_plaquetteVertices hz).trans (by
      have := hS.side_le_range; have := one_le_side hS
      omega)
  have hlt : R.params.threshold / 4 < R.params.threshold := by linarith [hS.admissible.σ_pos]
  exact ⟨(curvature_lt_of_near_free hS hGood hw η' h' hb x μ ν hμ hd).trans hlt,
    (curvature_lt_of_near_free hS hGood hw η'' h'' hb x μ ν hμ hd).trans hlt⟩
end Requirements
theorem exists_stepHypotheses_of_admissible (T : ParameterAssignment) (hT : T.Admissible) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → ∀ (n : ℕ) [NeZero n]
    (G : GasGround R n), G.IsCanonicalGround → ∃ s₀ : ℝ, StepHypotheses R T.δ₁ T.lam T.σA T.cg T.N G s₀ := by
  classical
  obtain ⟨hδ, _⟩ := hT.chain
  have hNpos : 0 < T.N 0 :=
    match hT.chain with | ⟨_, _, _, _, _, _, _, h3, _⟩ => h3 0
  obtain ⟨m₁, hm₁⟩ := ClusterExpansionOfAStep.BlockActivityMeasurability.exists_exp_tail_le
    (A := T.N 0 * (2 * T.threshold)) (τ := T.threshold / 128) hδ (by have := hT.σ_pos; positivity)
  set A : ℕ := max (2 ^ 16 + 1) (max (2 ^ 11 * (max 16 m₁ + 1)) (2 ^ 40 * T.side)) with hA
  refine ⟨max T.floorMin ((A : ℝ) ^ 100), fun y hy R hOn n _ G hG => ?_⟩
  obtain ⟨hy1, hy2⟩ := max_le_iff.mp hy; have hfit : R.params.Admissible := hOn.params_admissible hT hy1
  have hσ : 0 < T.threshold := hT.σ_pos
  have hr : A ≤ R.range := TorusLumps.le_clusterRange_of_nat_pow_le (hy2.trans hOn.le_coupling)
  obtain ⟨hr1, ⟨hr2, hr3⟩⟩ := (max_le_iff.mp hr).imp id max_le_iff.mp; have hstep := hOn.isStep
  have hm : max 16 m₁ ≤ R.range / 2 ^ 11 := by
    rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hr2
  have hranges : RangesAdmissible R.range R.nextRange :=
    ⟨hstep.2.2, by have := hstep.2.2; omega, le_trans (le_max_left _ _) hm⟩
  have hchain := hOn.chainConstants hT
  have hn₂ := (by norm_num : 2 ≤ 4096).trans (hfit.n₀_ge.trans (GasGround.canonical_side_le hG))
  obtain ⟨s₀, hsit⟩ := hG.situation
  have hbounds : 0 < s₀ ∧ s₀ ≤ 2 * T.threshold := by
    rcases hsit with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;> rw [hOn.threshold_eq] <;> constructor <;> linarith
  obtain ⟨hs₀, hs₂⟩ := hbounds
  have hgap : T.N 0 * s₀ * Real.exp (-(T.δ₁ * ((R.range / 2 ^ 11 : ℕ) : ℝ))) ≤ R.params.threshold / 128 := by
    rw [hOn.threshold_eq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₂ hNpos.le)
      (Real.exp_pos _).le).trans (hm₁ _ ((le_max_right _ _).trans hm))
  have hsize : 16 * (R.params.side : ℝ) * (T.N 0 * s₀ + R.ballRadius) ≤ 1 := by
    have h1 := hT.σ_L
    rw [hOn.side_eq, show R.ballRadius = T.threshold / 64 from hOn.step_ballRadius_eq]
    have hLp : (0 : ℝ) < T.side := by exact_mod_cast hT.L_odd.pos
    have h2 : T.N 0 * s₀ + T.threshold / 64 ≤ 2 * (T.N 0 + 1) * T.threshold := by
      linarith only [mul_le_mul_of_nonneg_left hs₂ hNpos.le, hσ]
    suffices h3 : 16 * (T.side : ℝ) * (T.N 0 * s₀ + T.threshold / 64) ≤
        16 * (T.side : ℝ) * (2 * (T.N 0 + 1) * T.threshold) by linarith only [h1, h3]
    · exact mul_le_mul_of_nonneg_left h2 (by positivity)
  exact ⟨s₀,
    { admissible := hfit, hasExpansions := hstep.1, chainConstants := hchain,
      two_threshold_le := by rw [hOn.threshold_eq]; exact hT.σ_le, rangesAdmissible := hranges, situation := hsit,
      decay_gap := hgap, side_le_range := by rw [hOn.side_eq]; exact hr3, size_bound := hsize, s₀_pos := hs₀,
      two_le := hn₂, admissibleGround := hG }⟩
end YangMills.Construction.FreeBondNeighborhood

namespace YangMills.Construction.ClusterExpansionOfAStep
open scoped Quaternion
open MeasureTheory
open BlockAverages TorusFields TorusLumps StepSettings StepGas StepCosts RenormalizationStepParameters StepFrames
  FreeBondNeighborhood BlockTrees BlockZones LumpContours ColdStepAtMirrorFrames
namespace SettingOfWeight
open scoped Classical
variable {R : StepSetup} {n : ℕ} [NeZero n]
variable {δ lam σA cg : ℝ} {N : ℕ → ℝ} {G : GasGround R n} {γ : GasFamily R n} {s₀ : ℝ}
-- Requirements
variable (hS : StepHypotheses R δ lam σA cg N G s₀) {η : FreeCoords (G.settingOf γ).free}
include hS
theorem inBalls_of_hasWeightAt (hw : G.HasWeightAt γ η) : (G.settingOf γ).InBalls η := fun b => (hw.coordNorm_lt b).le
theorem isBaseChoice_of_weight (hGood : coldPlaquette_of_small_frameDeviation) (hw : G.HasWeightAt γ η)
    (η' : FreeCoords (G.settingOf γ).free) (h' : (G.settingOf γ).InBalls η') :
    IsBaseChoice R.params.baseDepth (stepHotLumps R.params ((G.settingOf γ).field η')) (G.settingOf γ).bases := by
  rw [ClusterExpansionOfAStep.CoarseFactors.stepHotLumps_congr R.params
    (torusHotLumps_field_eq hS hGood hw η' η h' (inBalls_of_hasWeightAt hS hw))]
  exact InBoxTransfer.baseLaw_ne_zero_iff.mp hw.baseLaw_ne_zero
theorem nearbyLumps_eq_empty (hGood : coldPlaquette_of_small_frameDeviation) (hw : G.HasWeightAt γ η)
    (η' : FreeCoords (G.settingOf γ).free) (h' : (G.settingOf γ).InBalls η') {b : TorusBond (n * R.params.side)}
    (hb : b ∈ (G.settingOf γ).free) (c₀ : TorusSite n) (hd : _root_.YangMills.Construction.TorusFields.supDist
    (parentBlock R.params.side b.1) c₀ ≤ 18) : nearbyLumps (stepHotLumps R.params ((G.settingOf γ).field η'))
    (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c₀) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
  obtain ⟨_, x₁, _, hdist, p₁, μ, ν, hμν, hhot', hcorner⟩ := InBoxTransfer.exists_site_of_nearbyLump hS.admissible hl
  have hfar := hS.side_le_range; have hL1 := one_le_side hS
  have d1 := _root_.YangMills.Construction.TorusFields.supDist_triangle (parentBlock R.params.side b.1) c₀ (parentBlock R.params.side x₁)
  have d2 := _root_.YangMills.Construction.FreeBondNeighborhood.supDist_le_of_parentBlock b.1 x₁
  have d3 := _root_.YangMills.Construction.FreeBondNeighborhood.supDist_le_two_of_mem_plaquetteVertices hcorner
  have d4 := TorusFields.supDist_triangle_right p₁ x₁ b.1
  have d5 : R.params.side * (_root_.YangMills.Construction.TorusFields.supDist (parentBlock R.params.side b.1) (parentBlock R.params.side x₁) + 2) ≤
      R.params.side * 22 :=
    Nat.mul_le_mul_left _ (by omega)
  linarith [curvature_lt_of_near_free hS hGood hw η' h' hb p₁ μ ν hμν (by omega), hS.admissible.σ_pos]
theorem half_le_meanNorm (hGood : coldPlaquette_of_small_frameDeviation) (hFrame : FrameNearMinimizer)
    (hContour : ChartedFieldContourBound) (hw : G.HasWeightAt γ η)
    (η' : FreeCoords (G.settingOf γ).free) (h' : (G.settingOf γ).InBalls η') {b : TorusBond (n * R.params.side)}
    (hb : b ∈ (G.settingOf γ).free) (c : TorusBond n) (hd : _root_.YangMills.Construction.TorusFields.supDist (parentBlock R.params.side b.1) c.1 ≤ 16) :
    1 / 2 ≤ meanNorm R.params ((G.settingOf γ).field η') (G.settingOf γ).bases c := by
  have hodd' : Odd (stepBlockFrame R.params.side n).blockSide := hS.admissible.L_odd
  have hs2 : ∀ i, 2 ≤ (stepBlockFrame R.params.side n).extent i := fun _ => hS.two_le
  have hs0 : ∀ i, 0 < (stepBlockFrame R.params.side n).extent i := fun i => by have := hs2 i; omega
  have hfar := hS.side_le_range; have hL1 := one_le_side hS
  set Wr : (stepBlockFrame R.params.side n).GaugeField (stepBlockFrame R.params.side n).depth :=
    readAtLevel (stepBlockFrame R.params.side n) 0 ((G.settingOf γ).field η') with hWr
  set Vr : (stepBlockFrame R.params.side n).GaugeField (stepBlockFrame R.params.side n).top :=
    readAtLevel (stepBlockFrame R.params.side n) 1 G.coarse with hVr
  set y : (stepBlockFrame R.params.side n).Cell := torusSiteInFrame (stepBlockFrame R.params.side n) 1 c.1 with hy
  set i := c.2 with hi
  have hy' : y + BlockAverages.unitStep 1 i =
      torusSiteInFrame (stepBlockFrame R.params.side n) 1 (c.1 + TorusFields.unitStep n i) :=
    (SettingFits.torusSiteInFrame_add_unitStep (SettingFits.stepBlockFrame_extent R n) c.1 i).symm
  have hstep := (_root_.YangMills.Construction.TorusFields.supDist_triangle
    (parentBlock R.params.side b.1) c.1 (c.1 + TorusFields.unitStep n i)).trans
      (Nat.add_le_add hd (_root_.YangMills.Construction.TorusFields.supDist_add_unitStep_le c.1 i))
  have h1 := nearbyLumps_eq_empty hS hGood hw η' h' hb c.1 (by omega)
  have h2 : nearbyLumps (stepHotLumps R.params ((G.settingOf γ).field η')) (y + BlockAverages.unitStep 1 i) = ∅ := by
    erw [hy']; exact nearbyLumps_eq_empty hS hGood hw η' h' hb _ (hstep.trans (by decide))
  have hbase := isBaseChoice_of_weight hS hGood hw η' h'
  have hmean := TorusLumps.AwayFromLumps.contourMean_eq_contourAverage (F := stepBlockFrame R.params.side n)
    (J₀ := R.params.baseDepth) (b := (G.settingOf γ).bases) (y := y) (i := i) hodd'.pos hodd' Wr h1 h2
    ((hbase y).1 (Or.inl h1)) ((hbase _).1 (Or.inl h2))
  show (1 : ℝ) / 2 ≤ ‖contourMean R.params.baseDepth (stepHotLumps R.params ((G.settingOf γ).field η'))
    (G.settingOf γ).bases Wr (y, i)‖
  rw [hmean]; set τ := axialGauge 1 Wr
  have hg : ‖BlockAverages.contourAverage (gaugeTransform τ Wr) (y, i)‖ = ‖BlockAverages.contourAverage Wr (y, i)‖ := by
    rw [GaugeCovariance.contourAverage_gaugeTransform _ (Nat.lt_succ_self _)]
    simp only [norm_mul, BlockAverages.norm_coe_unitQuaternion, one_mul, mul_one]
  set S₂ : Finset (stepBlockFrame R.params.side n).Cell := {y, y + BlockAverages.unitStep 1 i} with hS₂
  set w := GaugeFixing.lexicographicChart S₂ Vr Wr with hw'
  have hbond : (y, i) ∈ innerBonds S₂ (stepBlockFrame R.params.side n).top := by
    simp only [innerBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨mem_sitesOfCells_top.2 (Finset.mem_insert_self _ _),
      mem_sitesOfCells_top.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hcc := GaugeFixing.contourAverage_congr hs0 hodd' S₂ (gaugeTransform τ Wr) (chartedField w Vr)
    (fun b' hb' => (GaugeFixing.chartedField_lexicographicChart_eq hs2 hodd' S₂ Vr Wr b' hb').symm) (y, i) hbond
  set ε := N 0 * s₀ + R.ballRadius with hε
  have hN : 0 ≤ N 0 * s₀ :=
    match hS.chainConstants with | ⟨_, _, _, _, _, _, _, h3, _⟩ => mul_nonneg (h3 0).le hS.s₀_pos.le
  have hε0 : 0 ≤ ε := add_nonneg hN (R.ballRadius_pos_of_threshold hS.admissible.σ_pos).le
  have hbound : ∀ b' ∈ chordBonds (finiteCells (stepBlockFrame R.params.side n)), ‖w b'.1 b'.2‖ ≤ ε := by
    rintro ⟨x', i'⟩ _
    obtain ⟨x₁, rfl⟩ := torusSiteInFrame_surjective (stepBlockFrame R.params.side n) 0 stepBlockFrame_period_zero x'
    show ‖GaugeFixing.lexicographicChart S₂ Vr Wr (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x₁) i'‖ ≤ ε
    unfold GaugeFixing.lexicographicChart; split_ifs with hm
    · have hm1 := Finset.mem_filter.mp hm; have hbd := hm1.1
      have hsite : torusSiteInFrame (stepBlockFrame R.params.side n) 0 x₁ ∈
          sitesOfCells S₂ (stepBlockFrame R.params.side n).depth := by
        simp only [innerBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hbd
        exact hbd.1
      have hblk := (LumpContours.BlockLevels.mem_sitesOfCells_iff (Nat.le_succ _) hodd').mp hsite
      erw [enclosingCell_torusSiteInFrame] at hblk
      have hin := torusSiteInFrame_injective (m := n) (stepBlockFrame R.params.side n) 1 stepBlockFrame_period_one
      have hdb : _root_.YangMills.Construction.TorusFields.supDist (parentBlock R.params.side b.1) (parentBlock R.params.side x₁) ≤ 17 := by
        rw [hS₂] at hblk; rcases Finset.mem_insert.mp hblk with hblk | hblk
        · rw [hin hblk]; omega
        · rw [hin ((Finset.mem_singleton.mp hblk).trans hy')]; exact hstep
      have d2 := _root_.YangMills.Construction.FreeBondNeighborhood.supDist_le_of_parentBlock b.1 x₁
      have d5 : R.params.side * (_root_.YangMills.Construction.TorusFields.supDist (parentBlock R.params.side b.1) (parentBlock R.params.side x₁) + 2) ≤
          R.params.side * 19 :=
        Nat.mul_le_mul_left _ (by omega)
      have hc : (x₁, i') ∈ chartBonds R.params.side n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1.2⟩
      have hC : parentBlock R.params.side x₁ ∉ G.cut := fun hC => by
        have := far_of_parentBlock_mem_cut hS.markedZone hb hC; omega
      have g1 := deviation_le_of_near_free hS hw η' h' hb hc
        (show _root_.YangMills.Construction.TorusFields.supDist b.1 x₁ + R.params.side + 1 < 4 * R.range by omega)
      have g2 := ((hFrame R.params δ lam R.anchorRadius σA cg N hS.admissible hS.chainConstants
        hS.two_threshold_le) R.depth R.range R.nextRange n G.coarse G.region G.cut s₀ hS.rangesAdmissible
        hS.situation (x₁, i') hc hC).1
      have g3 := norm_sub_norm_le
        ((chartCoord R.params G.coarse ((G.settingOf γ).field η') (x₁, i') : imaginaryQuaternions) : ℍ[ℝ])
        ((frameCoord R.params R.anchorRadius R.depth R.frameReach G.coarse (x₁, i') : imaginaryQuaternions) : ℍ[ℝ])
      show ‖((chartCoord R.params G.coarse ((G.settingOf γ).field η') (x₁, i') : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ ε
      exact (sub_le_iff_le_add'.mp (g3.trans g1)).trans (add_le_add g2 le_rfl)
    · simpa using hε0
  have hcon := hContour (stepBlockFrame R.params.side n) w Vr ε hodd' hs2 hε0 hbound (y, i)
  have hfin := (_root_.YangMills.Construction.BlockAverages.NearBlockMean.norm_contour_bounds hodd' (chartedField w Vr)
    (y, i) (Vr y i) (r := 5 * ((stepBlockFrame R.params.side n).blockSide : ℝ) * ε)
    (fun u hu π => hcon u π hu)).1
  have hsz := hS.size_bound
  have hLe : ((stepBlockFrame R.params.side n).blockSide : ℝ) = R.params.side := rfl; rw [hLe] at hfin
  rw [← hg, hcc]; nlinarith
theorem isAdmissible_settingOf (hGood : coldPlaquette_of_small_frameDeviation) (hFrame : FrameNearMinimizer)
    (hContour : ChartedFieldContourBound) (hw : G.HasWeightAt γ η)
    (hside : IsBlockTorusSide R.params (n * R.params.side)) : (G.settingOf γ).IsAdmissible := by
  have hη := inBalls_of_hasWeightAt hS hw
  have h0 := (G.settingOf γ).inBalls_zero (R.ballRadius_pos_of_threshold hS.admissible.σ_pos).le
  have hL := hS.admissible.L_odd; have hn := hS.two_le
  have hbase : (G.settingOf γ).fine = (G.settingOf γ).field 0 := fine_eq_field_zero hL hn
  have hh : ∀ η', (G.settingOf γ).InBalls η' → torusHotLumps R.params ((G.settingOf γ).field η') =
    torusHotLumps R.params ((G.settingOf γ).field η) := fun η' h' => torusHotLumps_field_eq hS hGood hw η' η h' hη
  have hsites (η') (h' : (G.settingOf γ).InBalls η') :
      torusHotSites R.params ((G.settingOf γ).field η') = torusHotSites R.params ((G.settingOf γ).field η) := by
      unfold torusHotSites; rw [hh η' h']
  have hfar := hS.side_le_range; have hL1 := one_le_side hS
  have hnb : ∀ {b b' : TorusBond (n * R.params.side)}, b ∈ (G.settingOf γ).free → _root_.YangMills.Construction.TorusFields.supDist b.1 b'.1 ≤ 3 * R.range →
      b' ∉ (G.settingOf γ).bad := fun hb hd hbad => by
    have := far_of_mem_bad hS.markedZone hb hbad; omega
  have hco : ∀ {b : TorusBond (n * R.params.side)}, b ∉ (G.settingOf γ).free →
      chartCoord R.params G.coarse ((G.settingOf γ).field η) b = chartCoord R.params G.coarse (G.settingOf γ).fine b :=
    fun hb => chartCoord_field_of_not_mem_free (s := G.settingOf γ) InBoxTransfer.free_subset_chartBonds hL hn η hb
  refine ⟨InBoxTransfer.free_subset_chartBonds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro η' h'; unfold IsHullState; simpa only [hsites η' h', hh η' h'] using! hw.isHull
  · intro η' h'; rw [hh η' h', hbase]; exact (hh 0 h0).symm
  · intro η' h' X hX
    suffices e : R.clusterFactor (n * R.params.side) ((G.settingOf γ).field η') (G.settingOf γ).support
        (G.settingOf γ).labelling X =
        R.clusterFactor (n * R.params.side) ((G.settingOf γ).field η) (G.settingOf γ).support
          (G.settingOf γ).labelling X from e.symm ▸ hw.factor_ne_zero X hX
    refine hS.hasExpansions.2.reads_class (n * R.params.side) hside _ _ _ _ _ _ X
      (subset_of_mem_chainComponents hX) (subset_of_mem_chainComponents hX) ?_ (fun _ _ _ _ => rfl)
    intro c hc _
    have hnf : c ∉ (G.settingOf γ).free := fun hf => by
      have := far_of_mem_support hS.markedZone hf (subset_of_mem_chainComponents hX hc)
      rw [_root_.YangMills.Construction.TorusFields.supDist_self] at this; omega
    rw [field_of_not_mem_free hnf, field_of_not_mem_free hnf]
  · intro b hb z hz; rcases Finset.mem_union.mp hz with h | h
    · exact far_of_mem_support hS.markedZone hb h
    · rw [hbase, hsites 0 h0] at h; refine far_of_mem_support hS.markedZone hb (hw.isHull.1 ?_)
      exact (mem_thickening _ _ _).mpr ⟨z, h, by rw [_root_.YangMills.Construction.TorusFields.supDist_self]; exact Nat.zero_le _⟩
  · exact fun η' h' b hb x μ ν hμ hd => curvature_lt_of_near_free hS hGood hw η' h' hb x μ ν hμ hd
  · rcases hS.admissibleGround with hc | hc
    · exact Or.inl ⟨hc.region_eq, hc.coarse_cold⟩
    · refine Or.inr ⟨hc.isBlockSide, hc.region_eq, fun b hb z hz => far_of_parentBlock_mem_cut hS.markedZone hb ?_⟩
      exact hc.cut_eq.symm ▸ hz
  · intro b hb b' hc hnf hd
    have h := deviation_lt_of_bondMark_ne_zero (hw.bondMark_ne_zero b' hc hnf (hnb hb hd))
    rw [hco hnf] at h; exact h.le
  · have hb := isBaseChoice_of_weight hS hGood hw 0 h0
    exact Eq.mpr (congrArg (fun W => IsBaseChoice (F := stepBlockFrame R.params.side n) R.params.baseDepth
      (stepHotLumps R.params W) (G.settingOf γ).bases) hbase) hb
  · intro b hc hnf nb; have h := hw.bondMark_ne_zero b hc hnf nb
    unfold bondMark at h; rwa [hco hnf] at h
  · exact fun η' h' b hb c hd => half_le_meanNorm hS hGood hFrame hContour hw η' h' hb c hd
end SettingOfWeight
end YangMills.Construction.ClusterExpansionOfAStep
