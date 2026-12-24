import YangMills.Foundations.LinearAlgebra.ExponentialDecayOfInverseBySchurTest
import YangMills.Polymers.Contours.MeanOfTheGainProof
import YangMills.Polymers.Contours.WeightOfTheGasIsBorelProof
namespace YangMills.Construction.ClusterExpansionOfAStep
open scoped Quaternion Classical
open BlockAverages StepSettings TorusFields TorusLumps TorusContours WideCharts FreeBondMoves
variable {R : StepSetup} {n : ℕ} [NeZero n] {s : ChartSetting R n} {δ lam σA cg : ℝ} {N : ℕ → ℝ}
variable {CA Cm Kf : ℝ}
namespace FrameSlope
variable {σ' : ℝ} {w : WideCharts.FrameCoords R n}
noncomputable def shiftToMinimizer (s : ChartSetting R n) (w : WideCharts.FrameCoords R n) : FreeCoords s.free :=
  fun b => toCoords (minimizerOnTorus R n w b.1 - s.frame b.1)
theorem coordinates_shiftToMinimizer (b : s.free) :
    s.coordinates (shiftToMinimizer s w) b.1 = minimizerOnTorus R n w b.1 := by
  unfold ChartSetting.coordinates shiftToMinimizer
  rw [dif_pos b.2, BlockTrees.toImaginary_toCoords]; abel
theorem norm_shiftToMinimizer_le {ε : ℝ} (h : ∀ b ∈ s.free, ‖((s.frame b : imaginaryQuaternions) : ℍ[ℝ]) -
    ((w (topSite R n b.1) b.2 : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ ε) (b : s.free) : ‖shiftToMinimizer s w b‖ ≤ ε := by
  unfold shiftToMinimizer; rw [← BlockTrees.norm_toImaginary, BlockTrees.toImaginary_toCoords]
  unfold minimizerOnTorus; push_cast
  rw [norm_sub_rev]; exact h b.1 b.2
theorem isColdOn_minimizerChart (c : s.ChainContext δ lam σA cg N) (d : s.MinimizerData lam σA (N 0) σ' w) :
    LevelAction.IsColdOn σA s.sitesUnderRegion
      (TorusCharts.torusChart R.params.side (minimizerOnTorus R n w) s.coarse) := fun _ hp => by
  have hP := topFrame_period R n
  have h := d.cold _ (WideChartFloor.mem_innerPlaquettes_of_mem_plaquettesIn c hp)
  rw [WideChartFloor.chartedField_minimizer_eq c w, TopLevelSites.plaquetteDefect_readAtLevel_eq hP,
    TopLevelSites.toTorusSite_torusSiteInFrame hP] at h
  linarith [c.params_admissible.σ_pos, d.le_two_mul, c.threshold_le]
theorem leftMovesAt_zero (W : TorusField (n * R.params.side)) :
    leftMovesAt s.free (0 : s.free → imaginaryQuaternions) W = W := funext fun x => funext fun i => by
  unfold leftMovesAt
  split_ifs <;> simp [expUnit_zero]
theorem abs_fderiv_costSum_le_of_minimizer_chart (hS : StepCosts.SharesSumToAction)
    (hC : LumpContours.WholeCellCostEqualsMinimalAction) (hA : LumpContours.ActionAtLevelIsCutAction)
    (c : s.ChainContext δ lam σA cg N)
    (hF : CostDerivatives.ActionDerivativeBounds R.params.coupling δ σA CA R.params.side)
    (hCA : 0 ≤ CA) (d : s.MinimizerData lam σA (N 0) σ' w) (hM : ChartTranslateBounds Cm)
    {η : FreeCoords s.free} (hη : s.InBalls η) (b : s.free) (X : QuaternionLogarithm.ImaginaryCoord) (hX : ‖X‖ = 1)
    {m : ℕ} (hm4 : 4 ≤ m) (hm10 : 10 * R.params.side ≤ 2 * m) (hmr : m ≤ R.range)
    (hbox : ∀ y i, _root_.YangMills.Construction.TorusFields.supDist y b.1.1 ≤ 2 * m →
      s.chartedFieldAt η y i = TorusCharts.torusChart R.params.side (minimizerOnTorus R n w) s.coarse y i) :
    |fderiv ℝ s.costSum η (Pi.single b X)| ≤ CA * ((m : ℝ) + 1) ^ 4 * Real.exp (-δ * m / 8) * Cm := by
  set Wl := TorusCharts.torusChart R.params.side (minimizerOnTorus R n w) s.coarse with hWl
  obtain ⟨x, hx1, he⟩ := exists_fderiv_costSum_single hS c hF d hM hη b X hX; rw [he]
  have h3 := (contDiffAt_nearFitMoves c hη).differentiableAt (by norm_num)
  have hreg := FreeBonds.isRegularRegion_sitesUnderRegion c.params_admissible s (topFrame_extent R n) d.regular
  have hc3 : ContDiffThreeAt (actionAtLevel R.params.coupling R.params.side R.depth s.sitesUnderRegion) Wl :=
    (hF R.depth (n * R.params.side) c.sixtyFour_le_mul_side s.sitesUnderRegion _ hreg (isColdOn_minimizerChart c d)).1
  have hd3 := (contDiffAt_alongMoves s.free hc3).differentiableAt (by norm_num)
  set T₁ := fderiv ℝ (s.regionActionMoves η) 0 with hT₁
  set T₃ := fderiv ℝ (alongMoves s.free (actionAtLevel R.params.coupling R.params.side R.depth s.sitesUnderRegion) Wl) 0
    with hT₃
  set Tf := fderiv ℝ (s.nearFitMoves η) 0 with hTf
  have hcrit : T₃ (Pi.single b x) + Tf (Pi.single b x) = 0 := by
    set v : s.free → imaginaryQuaternions := Pi.single b x with hv; have dact := hd3.hasFDerivAt.hasLineDerivAt v
    have dfit := h3.hasFDerivAt.hasLineDerivAt v; simp only [HasLineDerivAt, zero_add] at dact dfit
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (dact.add dfit)
    refine Filter.Eventually.of_forall fun τ => ?_
    have h := d.isMinimizing.2.2 (readAtLevel (topFrame R n) (topFrame R n).depth (leftMovesAt s.free (τ • v) Wl))
    obtain ⟨K, hK⟩ := StepCostLocality.blockEnergy_moves hC hA c Wl (s.chartedFieldAt η)
    have hτ := hK (τ • v) fun b' hb' y i hy => by
      have he : b' = b := by
        by_contra hne; exact hb' (by simp [v, hne])
      subst b'; exact hbox _ _ (by omega)
    have h0 := hK 0 fun _ h => False.elim (h rfl); rw [leftMovesAt_zero, leftMovesAt_zero] at h0
    rw [WideChartFloor.chartedField_minimizer_eq c w, ← hWl, hτ, h0] at h
    simp only [Pi.add_apply, ChartSetting.nearFitMoves, alongMoves, zero_smul, leftMovesAt_zero]
    exact le_of_add_le_add_left h
  rw [eq_neg_of_add_eq_zero_right hcrit, ← sub_eq_add_neg]
  refine (UnitSphereBounds.abs_linear_single_le (T₁ - T₃) b (M := CA * ((m : ℝ) + 1) ^ 4 *
    Real.exp (-δ * m / 8)) (fun u hu => ?_) x).trans (mul_le_mul_of_nonneg_left hx1 (by positivity))
  rw [_root_.sub_apply, hT₁, hT₃,
    fderiv_alongMoves (CostDerivatives.contDiffThreeAt_action_coolRegion c hF hη), fderiv_alongMoves hc3]
  exact abs_mixedDeriv_sub_of_agree c hF hCA hη hreg (isColdOn_minimizerChart c d) b hm4 hmr
    hbox 1 ![(b : TorusBond (n * R.params.side))] ![u]
    le_rfl (by norm_num) (areUnitVectors_single hu) (fun l => by
      fin_cases l
      simp only [Fin.zero_eta, Matrix.cons_val_zero, TorusFields.supDist_self]
      omega)
theorem chartedFieldAt_shiftToMinimizer (c : s.ChainContext δ lam σA cg N) {st : SettingCore R n} {Y : TorusSite n}
    (hst : s.IsCoreOf st) (hoff : s.AwayFromCore st Y) (b : s.free) {m : ℕ}
    (hgeom : 8 * (R.params.side * (supDist Y (parentBlock R.params.side b.1.1) + 1) + 2 * m) ≤ R.range)
    (y : TorusSite (n * R.params.side)) (i : Fin 4) (hy : _root_.YangMills.Construction.TorusFields.supDist y b.1.1 ≤ 2 * m) :
    s.chartedFieldAt (shiftToMinimizer s w) y i =
      TorusCharts.torusChart R.params.side (minimizerOnTorus R n w) s.coarse y i := by
  show TorusCharts.torusChart R.params.side (s.coordinates (shiftToMinimizer s w)) s.coarse y i =
    TorusCharts.torusChart R.params.side (minimizerOnTorus R n w) s.coarse y i
  by_cases ht : TorusCharts.IsBlockTreeBond R.params.side y i
  · have hc : ¬ TorusCharts.IsBlockEndBond R.params.side y i := fun h => ht.1 h
    unfold TorusCharts.torusChart; rw [if_neg hc, if_neg hc, if_pos ht, if_pos ht]
  · refine TorusCharts.torusChart_congr s.coarse ?_
    have hnot : parentBlock R.params.side y ∉ s.storedBlockSet st := fun hz => by
      have hd := Nat.mul_le_mul_left R.params.side
        (TorusFields.supDist_triangle Y (parentBlock R.params.side b.1.1) (parentBlock R.params.side y))
      have hnear := TorusBlocks.mul_supDist_parentBlock_le c.params_admissible.L_odd y b.1.1
      rw [TorusFields.supDist_comm] at hnear
      rw [Nat.mul_add] at hd
      rw [Nat.mul_add R.params.side, Nat.mul_one] at hgeom
      have := hoff _ hz; omega
    suffices hfree : (y, i) ∈ s.free from coordinates_shiftToMinimizer (s := s) (w := w) ⟨(y, i), hfree⟩
    rw [hst.free_eq]
    refine Finset.mem_filter.mpr ⟨(mem_chartBonds_iff c _).mpr ht, fun h => hnot ?_, fun h => hnot h.1⟩
    exact Finset.mem_union_left _ h
end FrameSlope
noncomputable def costRowBound (a δ CA Cm Kf : ℝ) (L : ℕ) : ℝ :=
  costDecayConstant a δ CA Cm Kf L * ((8 / δ) * Real.exp 1) * (4 * (2 / (1 - Real.exp (-(δ / 4) / 4))) ^ 4)
theorem exp_neg_mul_exp_sub_one_le {δ rt : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hrt0 : 0 ≤ rt) (hrt : 2 * rt ≤ δ / 2) {D : ℝ} (hD : 0 ≤ D) :
    Real.exp (-δ * D) * (Real.exp (2 * rt * (D + 1)) - 1) ≤ rt * ((8 / δ) * Real.exp 1) * Real.exp (-(δ / 4) * D) := by
  have hx : 0 ≤ D + 1 := by linarith
  have h := LinearAlgebra.DecayingInverse.exp_increment (a := 2 * rt) (b := δ / 4)
    (x := D + 1) (w := -δ * D) (z := 1 + -(δ / 4) * D) (by positivity) (by positivity) hx
    (by nlinarith [mul_le_mul_of_nonneg_right hrt hx])
  rw [Real.exp_add, show 2 * rt / (δ / 4) = rt * (8 / δ) by field_simp <;> ring] at h
  convert h using 1 <;> ring
theorem sum_costEntryBound_mul_exp_sub_one_le (c : s.ChainContext δ lam σA cg N) (hCA : 0 ≤ CA) (hKf : 0 ≤ Kf) (hCm : 0 ≤ Cm)
    (hrt1 : 2 * R.params.rt ≤ δ / 2) (b : s.free) : ∑ b' : s.free, costEntryBound s δ CA Cm Kf b b' *
      (Real.exp (2 * R.params.rt * StepSettings.bondBlockDist (R := R) (n := n) b.1 b'.1) - 1) ≤
      R.params.rt * costRowBound R.params.coupling δ CA Cm Kf R.params.side := by
  have hδ : 0 < δ := c.chain.1
  have hδ8 : δ ≤ 1 / 8 := c.chain.2.1
  have hrt0 : 0 < R.params.rt := c.params_admissible.rt_pos
  have ha : 0 ≤ R.params.coupling := by linarith [c.params_admissible.a_ge]
  set rt := R.params.rt with hrt
  set E := costDecayConstant R.params.coupling δ CA Cm Kf R.params.side with hE
  have hE0 : 0 ≤ E := by unfold E costDecayConstant; positivity
  have hterm (b' : s.free) : costEntryBound s δ CA Cm Kf b b' *
      (Real.exp (2 * rt * StepSettings.bondBlockDist (R := R) (n := n) b.1 b'.1) - 1) ≤
      E * (rt * ((8 / δ) * Real.exp 1)) * Real.exp (-(δ / 4) * TorusFields.supDist b.1.1 b'.1.1) := by
    set d := TorusFields.supDist b.1.1 b'.1.1 with hd
    set dc := StepSettings.bondBlockDist (R := R) (n := n) b.1 b'.1 with hdc
    have hdcd : dc ≤ d + 1 := TorusBlocks.supDist_parentBlock_le c.params_admissible.L_odd b.1.1 b'.1.1
    have hdcR : (dc : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdcd
    have hg0 : 0 ≤ Real.exp (2 * rt * dc) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hgD : Real.exp (2 * rt * dc) - 1 ≤ Real.exp (2 * rt * ((d : ℝ) + 1)) - 1 :=
      sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdcR (by positivity))) le_rfl
    refine (mul_le_mul (costEntryBound_le s hδ ha hCA hKf hCm b b') hgD hg0 ?_).trans ?_
    · exact mul_nonneg hE0 (Real.exp_pos _).le
    · rw [mul_assoc, mul_assoc E (rt * _)]
      exact mul_le_mul_of_nonneg_left (exp_neg_mul_exp_sub_one_le hδ hδ8 hrt0.le hrt1 (by positivity)) hE0
  refine (Finset.sum_le_sum fun b' _ => hterm b').trans ?_; rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_neg_mul_supDist_subtype_le (β := δ / 4)
    (by positivity) b.1.1 s.free) (by positivity : 0 ≤ E * (rt * ((8 / δ) * Real.exp 1)))).trans (le_of_eq ?_)
  unfold costRowBound; rw [hE, hrt]; ring
open FrameSlope in
theorem costHessianFloor_of_parts (hS : StepCosts.SharesSumToAction) (hC : LumpContours.WholeCellCostEqualsMinimalAction)
    (hA : LumpContours.ActionAtLevelIsCutAction) (hAct : LevelAction.ActionSmoothAlongMoves)
    (hReg : LumpContours.ComplementOfThickenedLumpsRegular) (hFr : StepFrames.FrameNearMinimizer) :
    CostHessianFloor := by
  obtain ⟨Cm₀, hCm₀, hm⟩ := BondCoordinates.exists_bound_deriv_bondLogMove
  have hM₀ : ChartTranslateBounds Cm₀ := fun w hw => hm w 1 ((show ‖w‖ ≤ 1 from hw).trans (by norm_num))
  have key (c : RenormalizationStepParameters.ChainParameters) : ∃ r : ℝ, 0 < r ∧ ((1 ≤ c.coupling ∧ Odd c.side ∧
      ColdChain.ColdChainConstants c.coupling c.δ₁ c.side c.lam c.ρA c.σA c.cg c.N) →
      ∃ CA Kf : ℝ, 0 < CA ∧ 0 ≤ Kf ∧ CostDerivatives.ActionDerivativeBounds c.coupling c.δ₁ c.σA CA c.side ∧
        CostDerivatives.AlignmentDerivativeBounds c.side Kf ∧ 2 * r ≤ c.δ₁ / 2 ∧
        r * costRowBound c.coupling c.δ₁ CA Cm₀ Kf c.side ≤ c.lam / 16) := by
    by_cases h : 1 ≤ c.coupling ∧ Odd c.side ∧
        ColdChain.ColdChainConstants c.coupling c.δ₁ c.side c.lam c.ρA c.σA c.cg c.N
    · obtain ⟨h1, h2, h3⟩ := h; have hδ : 0 < c.δ₁ := h3.1
      have hlam : 0 < c.lam := h3.2.2.1
      obtain ⟨CA, hCA, hF⟩ := hAct c.coupling c.δ₁ c.side c.lam c.ρA c.σA c.cg c.N (by linarith) h2 h3
      obtain ⟨Kf, hKf, hK⟩ := PlainAlignment.exists_mixedDeriv_plainAlignmentDefect_bound h2
      have hR0 : 0 ≤ costRowBound c.coupling c.δ₁ CA Cm₀ Kf c.side := by
        have ha0 : 0 ≤ c.coupling := zero_le_one.trans h1
        unfold costRowBound costDecayConstant; positivity
      set B := costRowBound c.coupling c.δ₁ CA Cm₀ Kf c.side with hB
      set r := min (c.δ₁ / 4) (c.lam / (16 * (B + 1))) with hr
      have hr0 : 0 < r := lt_min (by positivity) (by positivity)
      refine ⟨r, hr0, fun _ => ⟨CA, Kf, hCA, hKf, hF, hK, ?_, ?_⟩⟩
      · have : r ≤ c.δ₁ / 4 := min_le_left _ _; linarith
      · have h4 : r ≤ c.lam / (16 * (B + 1)) := min_le_right _ _
        have h5 : (0 : ℝ) < 16 * (B + 1) := by positivity
        rw [le_div_iff₀ h5] at h4; nlinarith
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose rt₀ hpos hgood using key
  refine ⟨rt₀, hpos, fun T hT hrt => ?_⟩
  obtain ⟨CA, Kf, hCA, hKf, hF, hK, hr1, hr3⟩ := hgood T.toChainParameters ⟨hT.a_ge, hT.L_odd, hT.chain⟩
  have hchain := hT.chain; have hδ : 0 < T.δ₁ := hchain.1
  have hlam : 0 < T.lam := hchain.2.2.1
  have hσ := hT.σ_pos; have hN0 := hchain.2.2.2.2.2.2.2.1 0
  have ha0 := zero_le_one.trans hT.a_ge
  set E := costDecayConstant T.coupling T.δ₁ CA Cm₀ Kf T.side with hE
  have hE0 : 0 ≤ E := by unfold E costDecayConstant; positivity
  let B₀ := E * (4 * (2 / (1 - Real.exp (-T.δ₁ / 4))) ^ 4) * (T.N 0 * (2 * T.threshold))
  let A₀ := B₀ + CA * Cm₀
  obtain ⟨x₀, htail⟩ := Filter.eventually_atTop.mp
    (StepFloors.eventually_exp_boxRadius_le (A₀ * 3 ^ 4) (5 : ℕ) T.δ₁ 1 (by positivity) hδ one_pos)
  set Z := 4 * (2 / (1 - Real.exp (-(T.δ₁ / 4) / 4)) : ℝ) ^ 4 * Cm₀ ^ 2 + Cm₀ with hZ
  obtain ⟨r₁, hr₁⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt 4
    (2 * CA * Z) 1 (b := T.δ₁ / 16) (τ := T.lam / 2) (by positivity) (by positivity)
  obtain ⟨q₀, hq₀⟩ := BlockActivityMeasurability.exists_exp_tail_le (δ := T.δ₁) (A := T.N 0 * (2 * T.threshold)) (τ := T.threshold / 64) hδ
    (by positivity)
  set r₀ : ℕ := r₁ + 2 ^ 11 * q₀ + 2 ^ 12 * T.side + 2 ^ 16 with hr₀
  refine ⟨E + 1, max T.floorMin (max ((r₀ : ℝ) ^ 100) (max x₀ 1)), by positivity, fun y hy R hR n _ hn s hs => ?_⟩
  · obtain ⟨hyT, hyr, htail₀, hy1⟩ := (show T.floorMin ≤ y ∧ (r₀ : ℝ) ^ 100 ≤ y ∧ x₀ ≤ y ∧ 1 ≤ y by
      simpa only [max_le_iff] using hy)
    have hrr : r₀ ≤ R.range := TorusLumps.le_clusterRange_of_nat_pow_le (hyr.trans hR.le_coupling)
    have hx1 := hy1.trans hR.le_coupling; have hx0 := zero_le_one.trans hx1
    have hctx : s.ChainContext T.δ₁ T.lam T.σA T.cg T.N :=
      { admissible := hs
        params_admissible := hR.params_admissible hT hyT
        large_range := ⟨by rw [hR.side_eq]; omega, hR.isStep.2.2⟩
        n₀_le := by rw [hR.params_eq]; exact hn
        chain := hR.chainConstants hT
        threshold_le := by rw [hR.threshold_eq]; exact hT.σ_le
        anchor_ge := by simpa only [hR.anchorRadius_eq, hR.step_ballRadius_eq, hR.threshold_eq] using hT.ρ_le
        ballRadius_ge := by
          rw [hR.step_ballRadius_eq, hR.threshold_eq]
          exact hq₀ _ ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega))
        complement_regular := hReg
        frame_near := hFr }
    have hF' : CostDerivatives.ActionDerivativeBounds R.params.coupling T.δ₁ T.σA CA R.params.side := by
      simpa only [hR.coupling_eq, hR.side_eq] using hF
    have hK' : CostDerivatives.AlignmentDerivativeBounds R.params.side Kf := hR.side_eq.symm ▸ hK
    have hfl : 2 * CA * ((R.range : ℝ) + 1) ^ 4 * Real.exp (-T.δ₁ * R.range / 16) * Z ≤ T.lam / 2 := by
      refine le_trans (le_of_eq ?_) (hr₁ R.range (by omega)).le
      rw [show -(T.δ₁ / 16 * R.range) = -T.δ₁ * R.range / 16 by ring]; ring
    -- Use one minimizer and one Hessian estimate for both the slope and the row bounds.
    obtain ⟨σ', w, d, htight⟩ := hctx.exists_minimizerData_frame_close
    have ha := zero_le_one.trans hctx.params_admissible.a_ge
    have hsmooth (η) (hη : s.InBalls η) := contDiffAt_costSum hS hctx hF' hη
    have hsecond (η) (hη : s.InBalls η) := abs_second_fderiv_costSum_single_le hS hctx hF' hCA.le hK' hKf d hM₀ hη
    have hentry (b b' : s.free) : costEntryBound s T.δ₁ CA Cm₀ Kf b b' ≤
        E * Real.exp (-T.δ₁ * TorusFields.supDist b.1.1 b'.1.1) := by
      simpa only [hR.coupling_eq, hR.side_eq, ← hE] using costEntryBound_le s hδ ha hCA.le hKf hCm₀.le b b'
    have hslope : s.HasFrameSlope := by
      intro st Y hst hoff b X hX hbY
      set q : ℕ := R.range / 2 ^ 11 with hq; set m : ℕ := 8 * q with hm
      have hLr : 2 ^ 12 * R.params.side + 2 ^ 16 ≤ R.range := hR.side_eq.symm ▸ (by omega)
      have hm4 : 4 ≤ m := by omega
      have hm10 : 10 * R.params.side ≤ 2 * m := by omega
      have hdY : 16 * (R.params.side * TorusFields.supDist Y (parentBlock R.params.side b.1.1)) ≤ R.range := by
        have h1 : (16 * R.params.side : ℝ) * TorusFields.supDist (parentBlock R.params.side b.1.1) Y ≤ R.range := hbY
        rw [TorusFields.supDist_comm (parentBlock R.params.side b.1.1) Y] at h1
        rw [← mul_assoc]; exact_mod_cast h1
      have hgeom : 8 * (R.params.side * (TorusFields.supDist Y (parentBlock R.params.side b.1.1) + 1) + 2 * m) ≤
          R.range := by
        rw [Nat.mul_succ]; omega
      have hmr : m ≤ R.range := by omega
      let ε₁ := T.N 0 * (2 * R.params.threshold) * Real.exp (-(T.δ₁ * (q : ℝ)))
      have hε₁0 : 0 ≤ ε₁ := (norm_nonneg _).trans (htight b.1 b.2)
      let η := shiftToMinimizer s w; have hsize (b') : ‖η b'‖ ≤ ε₁ := norm_shiftToMinimizer_le htight b'
      have hin : s.InBalls η := fun b' => by
        rw [ClusterExpansionOfAStep.coordNorm_eq_norm]; exact (hsize b').trans hctx.ballRadius_ge
      have h1 := GainMean.abs_fderiv_sub_le s
        (M := fun b b' : s.free => E * Real.exp (-T.δ₁ * TorusFields.supDist b.1.1 b'.1.1))
        (fun ξ hξ => (hsmooth ξ hξ).of_le (by norm_num))
        (fun ξ hξ b₁ b₂ u v hu hv => (hsecond ξ hξ b₁ b₂ u v hu hv).trans (hentry b₁ b₂))
        (ζ := η) hin b X
      rw [hX, mul_one, abs_sub_comm] at h1
      have h2 := abs_fderiv_costSum_le_of_minimizer_chart hS hC hA hctx hF' hCA.le d hM₀ hin b X hX hm4 hm10 hmr
        (chartedFieldAt_shiftToMinimizer hctx hst hoff b hgeom)
      have hcore : |fderiv ℝ s.costSum 0 (Pi.single b X)| ≤ E * (4 * (2 / (1 - Real.exp (-T.δ₁ / 4))) ^ 4) * ε₁ +
          CA * ((R.range : ℝ) + 1) ^ 4 * Real.exp (-T.δ₁ * m / 8) * Cm₀ := by
        have hsum := sum_exp_neg_mul_supDist_subtype_le (β := T.δ₁) hδ b.1.1 s.free
        refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h1)).trans (add_le_add ?_ (h2.trans ?_))
        · refine (Finset.sum_le_sum fun b' _ => mul_le_mul_of_nonneg_left (hsize b') (by positivity)).trans ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hE0) hε₁0
        have hmr' : (m : ℝ) ≤ R.range := by exact_mod_cast hmr
        gcongr
      unfold ε₁ at hcore; rw [hR.threshold_eq] at hcore
      -- Only four powers of the range occur. The box-radius tail absorbs
      -- these and the extra coupling factor in the slope.
      have hxr : (R.range : ℝ) + 1 ≤ 3 * R.coupling := by
        have hr : (R.range : ℝ) ≤ R.coupling ^ ((1 : ℝ) / 100) + 1 := clusterRange_le_rpow_hundredth_add_one hx0
        linarith only [hr, hx1, Real.rpow_le_self_of_one_le hx1 (by norm_num : (1 : ℝ) / 100 ≤ 1)]
      have hP : 1 ≤ (3 * R.coupling) ^ 4 := one_le_pow₀ (by linarith)
      have hfin := htail R.coupling (htail₀.trans hR.le_coupling); rw [Real.rpow_natCast] at hfin
      rw [show -T.δ₁ * (m : ℝ) / 8 = -(T.δ₁ * (q : ℝ)) by rw [hm]; push_cast; ring] at hcore
      refine (mul_le_mul_of_nonneg_left hcore hx0).trans (le_trans ?_ hfin)
      have hbound : B₀ + CA * Cm₀ * ((R.range : ℝ) + 1) ^ 4 ≤ A₀ * (3 * R.coupling) ^ 4 := by
        rw [show A₀ = B₀ + CA * Cm₀ from rfl, add_mul]
        exact add_le_add (le_mul_of_one_le_right (by positivity) hP)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxr 4) (by positivity))
      have hval := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-(T.δ₁ * (q : ℝ)))).le) hx0
      rw [show RenormalizationStepParameters.boxRadius R.coupling = q from rfl]; simp only [A₀, B₀, hq] at hval ⊢
      convert hval using 1 <;> ring
    refine ⟨⟨hsmooth, fun η hη v => hessian_costSum_ge hS hC hA hctx hF' hCA.le d hM₀ hCm₀.le hη le_rfl hfl v,
      ⟨costEntryBound s T.δ₁ CA Cm₀ Kf, hsecond, fun b b' => ?_, fun b => ?_⟩, fun η hη b X hX => ?_⟩, hslope⟩
    · exact (hentry b b').trans ((mul_le_of_le_one_right hE0 (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg _)))).trans
          (le_add_of_nonneg_right zero_le_one))
    · have hrt1 : 2 * R.params.rt ≤ T.δ₁ / 2 := by
        rw [hR.rt_eq]; exact (mul_le_mul_of_nonneg_left hrt (by norm_num)).trans hr1
      refine (sum_costEntryBound_mul_exp_sub_one_le hctx hCA.le hKf hCm₀.le hrt1 b).trans ?_
      rw [hR.rt_eq, hR.coupling_eq, hR.side_eq]; refine (mul_le_mul_of_nonneg_right hrt ?_).trans hr3
      unfold costRowBound costDecayConstant; positivity
    · have h3 := abs_fderiv_costSum_single_le hS hctx hF' hCA.le hK' hKf d hM₀ hη b X hX
      rw [hE, ← hR.coupling_eq, ← hR.side_eq]; unfold costDecayConstant
      exact h3.trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one))
end YangMills.Construction.ClusterExpansionOfAStep
