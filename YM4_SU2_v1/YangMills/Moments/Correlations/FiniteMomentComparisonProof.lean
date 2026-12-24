import YangMills.Moments.Correlations.JointCumulantThroughMoments
import YangMills.Moments.Correlations.MomentsOfTheResponsesInALimitFieldProof
section

open MeasureTheory Filter
namespace YangMills.Construction.MomentLaw
open TorusFields WeightedResponses LevelTestFunctions
-- Wilson
variable {m : ℕ} [NeZero m]
theorem _root_.YangMills.SharedProofs.isBoundedRealRV_curvatureObservable (h : PlaquetteWeight m) :
    Probability.IsBoundedRealRV (curvatureObservable h) := by
  have hc := StateLaws.continuous_curvatureObservable h
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.measurable, C, fun W => by simpa using hC W (Set.mem_univ _)⟩
end YangMills.Construction.MomentLaw
end
namespace YangMills.Construction.MomentLaw
section
open TorusLumps WeightedResponses LevelTestFunctions
private theorem one_lt_y₁ {ℓ : StepParameters} (hf : ℓ.Admissible) : 1 < ℓ.y₁ := Decidable.byContradiction fun h => by
  have h1 : ℓ.y₁ = 1 := le_antisymm (not_lt.mp h) hf.y₁_ge
  have h2 := h1 ▸ hf.range_ge; simp [clusterRange] at h2
theorem farLevelNearScale_of_bounds : farLevelNearScaleStatement := by
  unfold farLevelNearScaleStatement ForAllPoints
  refine forAllParameters_iff.mpr (eventually_momentConditions.mono fun Λ cond => ?_)
  let ℓ := Λ.stepParams; have hf : ℓ.Admissible := cond.table.fits _ cond.floor
  let c := Λ.separationRate
  have hc : 0 < c := lt_min (div_pos cond.d_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hf.L_odd.pos))) one_pos
  have hB := hf.B_pos
  have hLr : (2 : ℝ) ≤ ℓ.side := by exact_mod_cast (le_trans (by norm_num) hf.L_ge : 2 ≤ ℓ.side)
  have hy1 := one_lt_y₁ hf; have hlg : 0 < Real.log ℓ.y₁ := Real.log_pos hy1
  have hlL : 0 < Real.log ℓ.side := Real.log_pos (by linarith)
  obtain ⟨C₂, hC₂, hlin⟩ := MomentLaw.linear_le_eps_pow_add ℓ.side (by linarith) (c / 2) (2 ^ 10)
    (by positivity) (by positivity)
  let C₄ := max 1 ((2 ^ 10 + 14 + C₂) / (c / 2)); have hC₄ : 1 ≤ C₄ := le_max_left _ _
  let C₅ := (|Real.log (2 * C₄)| / Real.log ℓ.y₁ + 1) / Real.log ℓ.side
  refine ⟨fun _ => max C₄ (2 * ℓ.B * C₅), 1, Λ.floor, one_pos, le_rfl, fun S => ?_⟩
  let x := S.scaleCoupling
  have hts := S.lastSeparated_le_scaleLevel; have hsK := S.supAdmissible.scaleLevel_le
  have hxy : ℓ.y₁ ≤ x := S.floor_le_coupling _ hsK; have hx1 : 1 < x := hy1.trans_le hxy
  have hlogx : Real.log ℓ.y₁ ≤ Real.log x := Real.log_le_log (by linarith) hxy
  have hlogpos : 0 < Real.log x := by linarith
  have hr1 : 1 ≤ (clusterRange x : ℝ) := Nat.one_le_cast.mpr (clusterRange_pos_of_pos (by linarith))
  let m := S.data.scaleLevel - S.lastSeparated
  have hd1 := S.abs_coupling_sub_le S.lastSeparated S.data.scaleLevel hts hsK
  rw [← Nat.cast_sub hts, abs_sub_comm] at hd1
  have hLm : 0 < (ℓ.side : ℝ) ^ m := by positivity
  have hpow : (ℓ.side : ℝ) ^ m ≤ C₄ * (clusterRange x : ℝ) := by
    by_cases htK : S.lastSeparated < S.data.scaleLevel
    · have hfail : S.supportGap S.lastSeparated ≤ 2 ^ 10 * ((S.range : ℝ) + (m : ℝ)) + 9 := by
        by_contra! h; apply S.not_separatedBelow_succ htK
        intro u hu; rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h₁ | rfl
        · exact S.separatedBelow_lastSeparated _ h₁
        · exact h.le
      change c * (ℓ.side : ℝ) ^ m - 5 ≤ 2 ^ 10 * ((clusterRange x : ℝ) + (m : ℝ)) + 9 at hfail
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
      rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hc)]
      linarith only [hfail, hlin m, le_mul_of_one_le_right (show 0 ≤ (14 : ℝ) + C₂ by positivity) hr1]
    · rw [show m = 0 by unfold m; omega, pow_zero]
      exact one_le_mul_of_one_le_of_one_le hC₄ hr1
  refine ⟨hpow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)), ?_⟩
  have hrx : (clusterRange x : ℝ) ≤ 2 * x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1 : ℝ) / 100 ≤ 1)
    rw [Real.rpow_one] at h; exact (clusterRange_le_two_mul_rpow_hundredth hx1.le).trans (by linarith)
  have hpow' : (ℓ.side : ℝ) ^ m ≤ 2 * C₄ * x :=
    hpow.trans ((mul_le_mul_of_nonneg_left hrx (zero_le_one.trans hC₄)).trans_eq (by ring))
  have hlog := Real.log_le_log hLm hpow'; rw [Real.log_pow, Real.log_mul (by positivity) (by linarith)] at hlog
  have hmle : (m : ℝ) ≤ C₅ * Real.log x := by
    unfold C₅; rw [div_mul_eq_mul_div, le_div_iff₀ hlL]
    have hscale := mul_le_mul_of_nonneg_left hlogx (div_nonneg (abs_nonneg (Real.log (2 * C₄))) hlg.le)
    rw [div_mul_cancel₀ _ hlg.ne'] at hscale; linarith only [hlog, hscale, le_abs_self (Real.log (2 * C₄))]
  refine hd1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogpos.le))
  rw [mul_assoc _ C₅]; exact mul_le_mul_of_nonneg_left hmle (by positivity)
end
open MeasureTheory WeightedResponses ResponseInTheExpansion

/-- The marked bottom field has the Wilson law, and centring preserves its cumulant. -/
private theorem MomentPoint.torusCumulant_eq_bottom {Λ : MomentParameters} (S : MomentPoint Λ)
    (hfit : MomentConditions Λ) (hTwo : MarkedChainFacts) :
    let m := fineSide Λ.stepParams.side S.lastSeparated (S.levelSide S.lastSeparated)
    let q := bottomField Λ.stepParams S.lastSeparated (S.levelSide S.lastSeparated)
    S.torusCumulant = ((jointCumulant (S.stageLaw S.lastSeparated)
      (fun i w => curvatureObservable (S.weight i m) (q w) - S.kappaAtLast i) : ℝ) : ℂ) := by
  classical
  intro m q
  let n := S.data.period Λ.stepParams.side
  let P := S.stageLaw S.lastSeparated; let Q := wilsonLaw S.β m
  let X (i : Fin Λ.k) := curvatureObservable (S.weight i m)
  let c := S.kappaAtLast; let Y i w := X i w - c i
  have hf := hfit.table.fits Λ.floor hfit.floor
  have hLaw := hTwo Λ.stepParams hf hfit.table.L_gt S.tower S.isCutoff S.marksMeasurable S.β
    S.coeff S.lastSeparated (S.levelSide S.lastSeparated)
  have hq : MeasurePreserving (bottomField Λ.stepParams S.lastSeparated (S.levelSide S.lastSeparated)) P (wilsonLaw S.β m) :=
    ⟨MarkedSample.measurable_bottomField _ _ _, hLaw.2.2⟩
  have : IsProbabilityMeasure P := hLaw.1
  have := QuaternionWilson.wilsonLaw_isProbabilityMeasure (n := m) S.β
  have hb (i) : Probability.IsBoundedRealRV (X i) := SharedProofs.isBoundedRealRV_curvatureObservable (S.weight i m)
  have hbY (i) : Probability.IsBoundedRealRV (Y i) := (hb i).sub_const (c i)
  have hYeq : Cumulants.shiftTuple X (fun i => -c i) = Y := by funext i w; exact (sub_eq_add_neg _ _).symm
  have hshift := Cumulants.MomentCumulantFormulas.mixedCumulant_shiftTuple Q hfit.min_order X hb (fun i => -c i)
  have hside : fineSide Λ.stepParams.side S.data.windowLevel n = m := by
    dsimp only [m, levelSide, LevelTestFunctions.LevelData.sideAt]
    rw [fineSide_eq, fineSide_eq, mul_assoc, ← pow_add, Nat.sub_add_cancel S.lastSeparated_le]
  have hs (j : ℕ) [NeZero j] (e : fineSide Λ.stepParams.side S.data.windowLevel n = j) :
      S.torusCumulant = connectedCurvature S.β j (fun i => S.weight i j) := by
    subst j; rfl
  rw [hs m hside]; change Cumulants.mixedCumulant Q X = _
  rw [← hshift, hYeq, Cumulants.MomentCumulantFormulas.mixedCumulant_eq_joint Q (by have := hfit.min_order; omega) Y hbY]
  have hmap : P.map q = Q := hq.map_eq
  rw [← hmap, SharedProofs.jointCumulant_map hq.measurable (fun i => (hbY i).measurable)]

theorem finiteMomentComparison_of_finiteMoments (hR : finiteBottomMomentComparisonStatement)
    (hGauss : chainBuiltDownwardStatement) (hA : levelCumulantApproxStatement)
    (hF : freeCumulantValueStatement) (hTwo : MarkedChainFacts) : finiteMomentComparisonStatement := by
  unfold finiteMomentComparisonStatement ForAllHullPoints
  refine forAllHullParameters_iff.mpr ?_
  filter_upwards [eventually_hullMomentConditions, ForAllHullPoints.eventually hR,
    ForAllPoints.onHull hA, ForAllPoints.onHull hF, eventually_hullFamily hGauss] with
    Λ hfit ⟨CR, _, XR, _, hfR, HR⟩
    ⟨CA, c, XCA, hc, _, HA⟩ ⟨CF, _, XF, _, _, HF⟩ hDown
  have hf := hfit.table.fits Λ.floor hfit.floor
  obtain ⟨XA, HX⟩ := Filter.eventually_atTop.mp (LocalChainFloorsAux.eventually_mul_exp_neg_le_rpow_of_radius
    (by norm_num : (0 : ℝ) < 1 / 100) hc one_pos 1 (1 / 100))
  let X := max XR (max XF (max XCA (max XA 1)))
  let M := |CR 0| + |CR 1|
  let C₁ := partitionConstant Λ.k M + |CA 0| + |CF 0|
  refine ⟨fun i => if i = 0 then C₁ else |CF 0|, c, X, hc,
    hfR.trans (le_max_left _ _), ?_⟩
  intro S hk hx; have hXs : max XR (max XF (max XCA (max XA 1))) ≤ S.scaleCoupling := hx
  simp only [max_le_iff] at hXs; obtain ⟨hxR, hxF, hxCA, hxA, hx₁⟩ := hXs
  let x := S.scaleCoupling; let d := S.data.windowLevel - S.lastSeparated
  let n := S.data.period Λ.stepParams.side
  let m := fineSide Λ.stepParams.side S.lastSeparated (S.levelSide S.lastSeparated)
  let P := S.stageLaw S.lastSeparated
  have hd : S.lastSeparated + d = S.data.windowLevel := Nat.add_sub_of_le S.lastSeparated_le
  have hn : 64 ≤ n := (show 64 ≤ Λ.stepParams.side * Λ.stepParams.n₀ by
    nlinarith [hf.L_ge, hf.n₀_ge]).trans S.side_le
  obtain ⟨G, hG, hdown⟩ := hDown.2 (S.lastSeparated + d) n hn; have hblock := HR S hk hxR d hd G hG hdown
  have hrw : x ^ ((1 : ℝ) / 100) ≤ (S.range : ℝ) := Nat.le_ceil _
  have htail : Real.exp (-(c * (S.range : ℝ))) ≤ x ^ (-(1 / 100 : ℝ)) := by
    simpa only [one_mul] using HX x hxA (S.range : ℝ) (by rw [one_mul]; linarith)
  have hA' : _ ≤ |CA 0| * x ^ (-(1 / 100 : ℝ)) := (HA S hxCA d hd G hG hdown).trans
    (mul_le_mul (le_abs_self _) htail (by positivity) (abs_nonneg _))
  let q := bottomField Λ.stepParams S.lastSeparated (S.levelSide S.lastSeparated)
  let m₁ B := ∫ w, bottomProduct S.kappaAtLast B S w ∂P
  let m₂ B := ∫ w, ∏ i ∈ B, S.halfForm d n i w ∂G
  let U (B : Finset (Fin Λ.k)) := M * (S.range : ℝ) ^ (4 * B.card)
  have hGau (B : Finset (Fin Λ.k)) : |m₂ B| ≤ |CR 1| * (S.range : ℝ) ^ (4 * B.card) :=
    (hblock B).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have herr (B : Finset (Fin Λ.k)) :
      |x ^ B.card * m₁ B - m₂ B| ≤ x ^ (-(34 / 100 : ℝ)) * (|CR 0| * (S.range : ℝ) ^ (4 * B.card)) :=
    (hblock B).1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans_eq (by ring))
  have h₁ (B : Finset (Fin Λ.k)) : |x ^ B.card * m₁ B| ≤ U B := by
    unfold U M; rw [add_mul]
    refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (herr B))).trans ?_
    exact add_le_add (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hx₁ (by norm_num))) (hGau B)
  have h₂ (B : Finset (Fin Λ.k)) : |m₂ B| ≤ U B := (hGau B).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity))
  have hdiff (B : Finset (Fin Λ.k)) : |x ^ B.card * m₁ B - m₂ B| ≤ x ^ (-(34 / 100 : ℝ)) * U B :=
    (herr B).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)) (by positivity))
  have hmom := (FiniteProductEstimates.abs_scaled_finiteCumulant_sub_le m₁ m₂ x U
    (x ^ (-(34 / 100 : ℝ))) h₁ h₂ hdiff).trans
      (finiteBlock_productError_rate (r := S.range) hk hx₁ (show 0 ≤ M by unfold M; positivity)
        (Nat.cast_nonneg _) (TorusLumps.clusterRange_le_two_mul_rpow_hundredth hx₁))
  let u := jointCumulant P (fun i w => curvatureObservable (S.weight i m) (q w) - S.kappaAtLast i)
  let v := jointCumulant G (fun i => S.halfForm d n i)
  let z := jointCumulant G (fun i => S.observableAt (S.lastSeparated + d) n i)
  change |x ^ Λ.k * u - v| ≤ _ at hmom
  have hfree := HF S hxF hx₁ _ hd G hG
  simp only [ite_true, ite_eq_right (show (1 : ℕ) ≠ 0 by decide)]
  rw [S.torusCumulant_eq_bottom hfit hTwo, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_sub_le _ z _).trans ((add_le_add ((abs_sub_le _ v _).trans (add_le_add hmom hA')) hfree).trans_eq ?_)
  dsimp only [C₁, x]; ring

end YangMills.Construction.MomentLaw
