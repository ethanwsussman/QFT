import YangMills.Assembly.GreenFunctions
open scoped Quaternion
namespace YangMills.GoodTerminal
open Construction TorusLumps TorusFields WeightedResponses ResponseInTheExpansion
open ColdStepAtMirrorFrames.BlockOffsets (distFromOne)
open BlockAverages (imaginaryQuaternions AreUnitVectors)
open StepCosts ShareFamilies FreeEnergies
open TheStatementsProvedTogether (level_shares_uniform weights_close_to_block_means axial_gauge_path_bounds)
open scoped Classical

private theorem axialLogSmall (p : StepParameters) {n r : ℕ} [NeZero n] (z : TorusSite n)
    (W : TorusField n) {t : ℝ} (hn : 2 * (r + 1) + 2 < n) (ht : 0 ≤ t) (hW : ∀ y μ ν, curvature W y μ ν ≤ t) :
    ∀ b : TorusBond n, supDist b.1 z ≤ r →
      ‖(LumpContours.minimalLog (gaugeTransform (axialGaugeAt p W z) W b) : Quaternion ℝ)‖ ≤ 6 * ((r : ℝ) + 1) * t := by
  intro b hb
  have hy := (BoxGaussian.supDist_add_unitStep_le_succ b.1 z b.2).trans (Nat.add_le_add_right hb 1)
  have h := axial_gauge_path_bounds.2.1 p n z W (r+1) t hn ht (fun y μ ν _ _ _ _ _ => hW y μ ν) b (by omega) hy
  push_cast at h
  calc _ ≤ 2 * distFromOne (gaugeTransform (axialGaugeAt p W z) W b) := GaugeFixing.norm_minimalLog_le _
       _ ≤ _ := by linarith

attribute [local irreducible] TorusLumps.StepParameters.weight in
private theorem cut_response {R : StepSettings.StepSetup} (A : ResponseSetup R) (hA : A.HasControl)
    (hfit : R.params.Admissible) (hx : 1 ≤ R.coupling) {Ca : ℝ} (hCa : 0 ≤ Ca)
    (hsh : IsCurvatureFamily R.params Ca (levelShareFamily R.params.coupling R.params.side R.depth))
    {n : ℕ} [NeZero n] (hn : R.params.n₀ ≤ n) (z : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side R.depth n)) (hh : weightNorm R.params.side R.depth h ≤ 1)
    {ξ : TorusBond n → imaginaryQuaternions} {t : ℝ} (hξ : ∑ b, ‖ξ b‖ ≤ Real.sqrt t)
    (hpath : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → IsCold R.params.threshold (MomentLaw.expField v ξ)) :
    |centeredResponse A.cold n z (MomentLaw.expField 1 ξ) h| ≤
      (A.responseParams.Kc + 2 * Ca + A.responseParams.Ka) * Real.sqrt t := by
  let C := A.responseParams.Kc + 2 * Ca + A.responseParams.Ka
  have hC : 0 ≤ C := add_nonneg
    (add_nonneg (zero_le_one.trans hA.params_admissible.Kc_ge) (by positivity)) hA.params_admissible.Ka_nonneg
  have hd := MomentLaw.response_derivative TorusFields.coldNear weights_close_to_block_means A hA hfit.L_odd hx
    hsh hn z h (k := 1) le_rfl (by decide)
  refine (MomentLaw.abs_expField_sub_trivial_le_of_deriv (G := fun V => A.cold n z V h) (B := ξ) (E := C)
    (fun v h₀ h₁ => (hd _ (hpath v h₀ h₁)).1) (@fun v h₀ h₁ b X hX => ?_)).trans (mul_le_mul_of_nonneg_left hξ hC)
  have he := (hd _ (hpath v h₀ h₁)).2 b X hX; simp only [show (1 : ℕ) ≠ 3 by decide, if_false, div_one] at he
  have hrate : 0 < R.params.weightRate := div_pos hfit.rt_pos (by norm_num)
  refine he.trans ((div_le_div_of_nonneg_right (mul_le_of_le_one_right hC hh)
    (AbelianSecondOrder.stepWeight_pos _).le).trans (div_le_self hC ?_))
  exact (Real.one_le_exp (by positivity)).trans (AbelianSecondOrder.exp_le_weight _)

/-- On an empty hull the fitted insertion equals the admissible cold response.
Truncating the axial gauge then costs one locality error. -/
theorem fittedSuppression :
    HoldsOnParameterFamilies fun Tb y => let p := Tb.stepParameters y
      ∀ Kr : ResponseParameters, ∃ C : ℝ, ∀ (β : ℝ) (k n r : ℕ) [NeZero n] (T : StageTower p) (S : ScoredStageTower T)
        (f : FinePlaquetteFunction) (W : TorusField n) (ω : (∅ : Finset (TorusSite n)) → (T.stage k).labels.Ω) (t : ℝ),
        S.ControlledFlow β k → 1 ≤ flowCouplings p β k → S.params = Kr →
        IsBlockTorusSide p n → IsCold p.threshold W → 0 < p.threshold →
        IsLiveState p (T.stage k).coupling (T.stage k).labelWeight W ∅ ω →
        (clusterRange (T.stage k).coupling : ℝ) / 64 ≤ r → 1 ≤ r → 4*r+4 ≤ n →
        0 ≤ t → 6 * ((r:ℝ) + 1) * t ≤ p.threshold / 16 → ((4 * (n : ℝ) ^ 4) * (6 * ((r : ℝ) + 1) * t)) ^ 2 ≤ t →
        (∀ y μ ν, curvature W y μ ν ≤ t) → weightNorm p.side k (fineWeight f (fineSide p.side k n)) ≤ 1 →
        |fittedResponse S f k n (W,⟨∅,ω⟩)| ≤ ((functionSites p.side f k n).card : ℝ) *
          (|C| * Real.sqrt t + Real.exp (-(p.decayRate*r))) := by
  intro a ha; obtain ⟨l,rt,cb,hpos,H⟩ := level_shares_uniform a ha
  refine ⟨l,rt,cb,hpos,?_⟩; intro L odd hL Tb hTa hTL had hC hO hrt hder
  obtain ⟨q,Hq⟩ := H L odd hL Tb hTa hTL had hC hO hrt hder
  refine ⟨max q Tb.floorMin, fun y hy hrtn hWils => ?_⟩
  obtain ⟨Ca,hCa,Hsh⟩ := Hq y ((le_max_left ..).trans hy) hrtn hWils
  have hfit := had.fits y ((le_max_right ..).trans hy); let p := Tb.stepParameters y
  dsimp only
  intro Kr; let C := Kr.Kc + 2 * Ca + Kr.Ka; refine ⟨C, ?_⟩
  intro β k n r _ T S f W ω t hS hx hK hside hW hthr hlive hrng hr hn' ht hσ hmass hcurv hweight
  have hn := hside.coarse_floor; have hA := hS.isAdmissible k le_rfl
  have hx' : 1 ≤ (T.stage k).coupling := hx.trans_eq (hS.isFlowStep k le_rfl).coupling_eq.symm
  have hd : (T.stage k).depth = k := (hS.isFlowStep k le_rfl).depth_eq
  have hnorm :  weightNorm p.side (T.stage k).depth
      (fineWeight f (fineSide p.side (T.stage k).depth n)) ≤ 1 := by
    exact (congrArg (fun v => weightNorm p.side v (fineWeight f (fineSide p.side v n))) hd).le.trans hweight
  have hsite (z : TorusSite n) : |centeredHullResponse (S.setup k).cold (S.setup k).hull n z W ∅ ω (fineWeight f _)| ≤
        |C| * Real.sqrt t + Real.exp (-(p.decayRate*r)) := by
    let g := axialGaugeAt p W z
    let δ := 6 * ((r : ℝ) + 1) * t
    let ξ (b : TorusBond n) : imaginaryQuaternions :=
      if supDist b.1 z ≤ r then LumpContours.minimalLog (TorusFields.gaugeTransform g W b.1 b.2) else 0
    have hξ (b : TorusBond n) : ‖(ξ b : ℍ[ℝ])‖ ≤ δ := by
      by_cases hb : supDist b.1 z ≤ r
      · simp only [ξ, if_pos hb]; exact axialLogSmall p z W (r := r) (by omega) ht hcurv b hb
      · simp [ξ, hb, δ]; positivity
    have hsum : ∑ b, ‖ξ b‖ ≤ Real.sqrt t := by
      refine (Finset.sum_le_sum (g := fun _ => δ) fun b _ => hξ b).trans ?_
      have hcard : Fintype.card (TorusBond n) = 4 * n ^ 4 := by
        simp [TorusBond, TorusSite, Fintype.card_pi, Fintype.card_fin, ZMod.card, mul_comm]
      simpa [δ, hcard] using (Real.le_sqrt (by positivity) ht).2 hmass
    have hpath (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) : IsCold p.threshold (MomentLaw.expField v ξ) := by
      intro x μ ν _
      have hclose (x i) : ‖((MomentLaw.expField v ξ x i : BlockAverages.UnitQuaternion) : ℍ[ℝ]) -
          trivialField n x i‖ ≤ δ := by
        refine (BlockAverages.norm_exp_sub_one_le (q := (v • ξ (x,i)).val)
          (v • ξ (x,i)).2).trans ?_
        rw [Submodule.coe_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv]
        exact (mul_le_of_le_one_left (norm_nonneg _) hv').trans (hξ _)
      have h0 : curvature (trivialField n) x μ ν = 0 := by simp [curvature, holonomy_trivialField]
      refine (FieldMoves.curvature_le_add_of_close hclose x μ ν).trans_lt ?_
      unfold δ; linarith only [h0,hσ,hthr]
    have hGauge : IsCold p.threshold (TorusFields.gaugeTransform g W) := fun x μ ν h => by
      simpa only [TorusFields.curvature_gaugeTransform] using hW x μ ν h
    have hagree : FieldsAgreeNear (TorusFields.gaugeTransform g W) (MomentLaw.expField 1 ξ) z z r := fun b hb => by
      have hdist : supDist (bondFrom z b).1 z ≤ r := by
        change supDist (z + siteOfInt b.1) z ≤ r
        rw [TorusFields.supDist_comm]; apply TorusFields.supDist_add_siteOfInt_le; intro i
        have hi := hb.1 i; rw [Int.abs_eq_natAbs] at hi; exact_mod_cast hi
      simp only [MomentLaw.expField, ξ, hdist, ite_true, one_smul, GaugeFixing.expUnit_minimalLog]
    have hcmp := hA.bounds.forget_both_cold n n hn hn _ _ z z r (fineWeight f _) (fineWeight f _)
      hGauge (hpath 1 zero_le_one le_rfl) hrng (by omega) (by omega) hagree (fun _ _ _ _ _ => rfl)
    rw [centeredHullResponse, hA.bounds.empty n hside z W ω hlive]
    rw [centeredResponse,hA.bounds.cold_gauge n hn z g W hW,neg_mul] at hcmp
    have hloc := hcmp.trans (mul_le_of_le_one_right (Real.exp_pos _).le hnorm)
    have hcut := cut_response (S.setup k) hA hfit hx' hCa (Hsh _).1 hn z _ hnorm hsum hpath
    rw [(hS.params_eq k).trans hK] at hcut
    exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hloc)).trans
      (add_le_add (hcut.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))) le_rfl)
  unfold fittedResponse; rw [← nsmul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun z _ => hsite z)
open Filter
open scoped Topology

/-- The support has at most (side·q)⁴ sites, with t = q⁻¹⁶ and cut radius q. -/
theorem goodEnvelope_vanishes (side C δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun q : ℝ => (side*q)^4 * (|C| * Real.sqrt ((q^16)⁻¹) + Real.exp (-(δ * q)))) atTop (𝓝 0) := by
  have hpow : Tendsto (fun q : ℝ => (q^4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (n := 4) (by decide))
  have hex : Tendsto (fun q : ℝ => q^4 * Real.exp (-(δ * q))) atTop (𝓝 0) := by
    simpa only [neg_mul, Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4 : ℕ) : ℝ) δ hδ
  have h' := ((hpow.const_mul |C|).add hex).const_mul (side^4)
  simp only [zero_add, mul_zero] at h'; apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  have hsqrt : Real.sqrt ((q ^ 16)⁻¹) = (q ^ 8)⁻¹ := by
    rw [Real.sqrt_inv, show q ^ 16 = (q ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt]; field_simp
end YangMills.GoodTerminal
