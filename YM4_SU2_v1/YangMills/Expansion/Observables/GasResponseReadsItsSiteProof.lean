import YangMills.Expansion.Observables.FarSpinsMoveAVariableProof
namespace YangMills.Construction.WeightedResponses
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Set YangMills.Construction.StepSettings
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps BlockOffsets StepCosts RenormalizationStepParameters StepGas
open YangMills.Construction.ClusterExpansionOfAStep
section Settings
open scoped Classical
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
variable (A : ResponseSetup R)
private noncomputable def liveHullResponse (s : ChartSetting R n) (y : TorusSite (n * R.params.side))
    (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side)))
    (W : TorusField (n * R.params.side)) : ℝ :=
  open Classical in
  (if IsLiveState R.params R.coupling R.labelWeight W s.support s.labelling then
      A.hull (n * R.params.side) y W s.support s.labelling h else 0) -
    A.cold (n * R.params.side) y (trivialField (n * R.params.side)) h
private theorem measurable_liveHullResponse
    (hA : ResponseControl R.params A.responseParams R.depth R.coupling A.coeff R.labels R.labelWeight A.score
      A.cold A.hull A.siteRemainder A.totalRemainder)
    (hbs : IsBlockTorusSide R.params (n * R.params.side)) (s : ChartSetting R n)
    (y : TorusSite (n * R.params.side)) (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))) :
    Measurable (liveHullResponse A s y h) := by
  have h1 := hA.hull_borel (n * R.params.side) hbs y s.support h
  suffices h2 : Measurable fun W : TorusField (n * R.params.side) => (W, s.labelling) from (h1.comp h2).sub_const _
  · exact measurable_id.prodMk measurable_const
private theorem liveHullResponse_eq {s : ChartSetting R n} {y : TorusSite (n * R.params.side)}
    {h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))} {W : TorusField (n * R.params.side)}
    (hl : IsLiveState R.params R.coupling R.labelWeight W s.support s.labelling) :
    liveHullResponse A s y h W = centeredHullResponse A.cold A.hull (n * R.params.side) y W s.support s.labelling h := by
  unfold liveHullResponse centeredHullResponse; rw [if_pos hl]
private theorem exp_bound_two_charts {rt f m m₂ C : ℝ} (hrt : 0 < rt) (hC : 0 ≤ C) (hf : rt * m / 16 ≤ f * m₂)
    (hbig : 2 + 2 * C ≤ rt * m / 32) :
    2 * Real.exp (-f * m₂) + 2 * C * Real.exp (-(rt * m / 2 ^ 3)) ≤ Real.exp (-(rt * m / 2 ^ 5)) := by
  have e₁ := Real.exp_le_exp.mpr (show -f * m₂ ≤ -(rt * m / 16) by linarith)
  have e₂ := Real.exp_le_exp.mpr (show -(rt * m / 2 ^ 3) ≤ -(rt * m / 16) by linarith)
  refine (add_le_add (mul_le_mul_of_nonneg_left e₁ (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left e₂ (by positivity : 0 ≤ 2 * C))).trans ?_
  rw [← add_mul]
  have e : 2 + 2 * C ≤ Real.exp (rt * m / 32) := by linarith [Real.add_one_le_exp (rt * m / 32)]
  refine (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans_eq ?_; rw [← Real.exp_add]
  congr 1; ring
end Settings
private theorem weighted_error_bound {K sy S E₁ E₂ E₃ : ℝ} (hK1 : 1 ≤ K) (hsy : 0 ≤ sy) (hS : 0 ≤ S) (hE₃ : 0 < E₃)
    (hnm : 2 * E₂ + 2 * K * E₃ ≤ E₁) : 2 * ((1 + sy) * E₂ * S) + 2 * ((K + sy) * S) * E₃ ≤ (1 + sy) * S * E₁ := by
  have h0 : 0 ≤ (1 + sy) * S := mul_nonneg (by linarith) hS
  have h1 := mul_le_mul_of_nonneg_left hnm h0
  suffices h2 : 0 ≤ (K - 1) * sy * S * E₃ by nlinarith only [h1, h2]
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hsy) hS) hE₃.le
theorem lawDensity_partPotential_one {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n) :
    s.lawDensity (s.partPotential 1) = chartDensity s := funext fun η => by
  simp only [ChartSetting.lawDensity, chartDensity, ChartSetting.partPotential, ChartSetting.potential, one_mul]
private theorem radius_decay {Lr r m k rt Cc : ℝ} (hL40 : (2 : ℝ) ^ 40 ≤ Lr) (hrt : 0 < rt)
    (hr3 : 2 ^ 7 * Lr * (2 + 2 * Cc) / rt ≤ r) (hrM : r ≤ 4 * Lr * m) (hm0 : 0 ≤ m) (hkge : m / 16 ≤ k - 2) :
    rt * m / 16 ≤ rt / 2 ^ 12 * (Lr * k - 2 * Lr) ∧ 2 + 2 * Cc ≤ rt * m / 32 := by
  have hL0 : 0 < Lr := lt_of_lt_of_le (by positivity) hL40
  constructor
  · rw [show Lr * k - 2 * Lr = Lr * (k - 2) by ring]
    have h3 : (2 : ℝ) ^ 8 * m ≤ Lr * (k - 2) := by
      refine le_trans ?_ (mul_le_mul hL40 hkge (by positivity) hL0.le); linarith only [hm0]
    linarith only [mul_le_mul_of_nonneg_left h3 hrt.le]
  · have h1 : 2 ^ 7 * Lr * (2 + 2 * Cc) ≤ r * rt := by rwa [div_le_iff₀ hrt] at hr3
    have h2 : r * rt ≤ 4 * Lr * m * rt := mul_le_mul_of_nonneg_right hrM hrt.le
    suffices h3 : 2 ^ 7 * Lr * (2 + 2 * Cc) ≤ 2 ^ 7 * Lr * (rt * m / 32) from le_of_mul_le_mul_left h3 (by positivity)
    · rw [show 2 ^ 7 * Lr * (rt * m / 32) = 4 * Lr * m * rt by ring]; linarith only [h1, h2]
open DeepCutoff (extendByIndex coordsAgreeNear_extendByIndex extendByIndex_inBalls measurable_extendByIndex extendByIndex_congr)
theorem chartResponseComparison_holds (h3 : LocalMeansClose) (hfr : _root_.YangMills.Construction.FrameLocality.FrameCoordLocal)
    (hms : SettingMassEqIntegral) (hsc : BondScoresAgreeNearBlocks)
    (hsb : BondScoreProperties) : ChartResponseComparison := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and h3 hms) ?_; rintro T hD ⟨⟨y₁, L3⟩, ⟨y₂, Ms⟩⟩ K
  have hrtpos := hD.rt_pos; have hL40 : (2 : ℝ) ^ 40 ≤ T.side := by exact_mod_cast hD.L_ge
  have hL0 : (0 : ℝ) < T.side := by linarith [show (0 : ℝ) < 2 ^ 40 by positivity]
  let Cc := max 2 K.C₀; have hCc2 : 2 ≤ Cc := le_max_left _ _
  let C₀ := max ((2 : ℝ) ^ 21 * T.side) (2 ^ 7 * (T.side : ℝ) * (2 + 2 * Cc) / T.rt)
  obtain ⟨yF, hF⟩ := StepFloors.eventuallyAbove T hD C₀ 1 (lt_max_of_lt_left (by positivity)) one_pos
  refine ⟨max T.floorMin (max y₁ (max y₂ yF)), fun y hy R A hK hAt => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hy0, hyL, hyM, hyF⟩ := hy
  have hR := hAt.onFamily; have hfit := hR.params_admissible hD hy0
  have hρ : 0 < R.ballRadius := R.ballRadius_pos_of_threshold (by have := hfit.σ_pos; positivity)
  have hrow : R.HasExpansions := hR.isStep.1
  obtain ⟨hr2, hr3⟩ := max_le_iff.mp (hF R.coupling (hyF.trans hR.le_coupling)).range_ge
  have hAr := hAt.admissible; have hA := hAr.bounds
  have hK1 := hAr.params_admissible.one_le_C₀ hfit.a_ge
  have hKC : A.responseParams.C₀ ≤ Cc := by rw [hK]; exact le_max_right _ _
  have hsnn : ∀ w, 0 ≤ A.score w := hAr.price.nonneg; refine ⟨?_, ?_⟩
  · intro n _ s hn hs y h
    refine StepSettings.WeightedMean.abs_le
      (mul_nonneg (add_nonneg (by linarith) (_root_.YangMills.Construction.StateLaws.siteScore_nonneg hsnn _ _ _)) (weightNorm_nonneg _ _ _))
      (ResponseInTheExpansion.FarSpin.chartDensity_nonneg s) fun η hη => ?_
    exact hA.size_hull (n * R.params.side) (IsBlockTorusSide.of_coarse_floor hn) y _ _ _
      (isLiveState_chartField hrow hfit hn hs (SharedProofs.inBalls_of_chartDensity_ne_zero s hη)) h
  · intro n n' _ _ s s' Y Y' m hn hn' hs hs'; obtain ⟨hdI, -, -⟩ := Ms y hyM R hR n (hR.n₀_eq ▸ hn) s hs
    obtain ⟨hdI', -, -⟩ := Ms y hyM R hR n' (hR.n₀_eq ▸ hn') s' hs'
    have key (m : ℕ) (hrm : (R.range : ℝ) / (4 * R.params.side) ≤ m) (hag : SettingsAgreeNear s s' Y Y' m) :
        ChartResponsesClose A s s' Y Y' (Real.exp (-(R.params.rt * m / 2 ^ 5))) := by
      have hrmT : (R.range : ℝ) / (4 * T.side) ≤ m := by rwa [hR.side_eq] at hrm
      let k := m / 8
      obtain ⟨-, hk5, hkm, hkq, hkge, -, hrM, hW₂cast, hW₂⟩ :=
        DeepCutoff.activity_window_bounds (k := k) hR.side_eq hL0 hr2 hrmT rfl
      obtain ⟨hf', hbigm⟩ := radius_decay hL40 hrtpos hr3 hrM (Nat.cast_nonneg m) hkge
      have hfo : R.params.decayRate = T.rt / 2 ^ 12 := by
        unfold _root_.YangMills.Construction.TorusLumps.StepParameters.decayRate; rw [hR.rt_eq]
      have hf : T.rt * m / 16 ≤ R.params.decayRate * ((R.params.side * k - 2 * R.params.side : ℕ) : ℝ) := by
        rwa [hfo, hW₂cast]
      -- The same decay bound pays for the truncated site response and the bond score.
      have hnum := exp_bound_two_charts hrtpos (by linarith only [hCc2] : 0 ≤ Cc) hf hbigm
      have hL3 := L3 y hyL R hR n n' (hR.n₀_eq ▸ hn) (hR.n₀_eq ▸ hn') s s' Y Y' m hs hs' hag
        hrmT _ _ (AlikePotentials.part_potential 1 zero_le_one le_rfl)
      simp only [lawDensity_partPotential_one, ← hR.side_eq] at hL3; rw [hR.rt_eq]
      have hodd : Odd R.params.side := hfit.L_odd
      have hself := DeepCutoff.settingsAgreeNear_refl s hs Y hag.lt_extent
      refine ⟨fun o ho h h' hw => ?_, fun c hc => ?_⟩
      · have hbs : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
        let yy := fineSite R.params.side Y 0 o; let sy := siteScore A.score s.support s.labelling yy
        let S := weightNorm R.params.side R.depth h
        let E₂ := Real.exp (-R.params.decayRate * ((R.params.side * k - 2 * R.params.side : ℕ) : ℝ))
        have hsy0 : 0 ≤ sy := _root_.YangMills.Construction.StateLaws.siteScore_nonneg hsnn _ _ _
        have hS0 : 0 ≤ S := weightNorm_nonneg _ _ _
        have he0 : 0 ≤ (1 + sy) * E₂ * S := mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hS0
        have hliv : ∀ η, s.InBalls η → IsLiveState R.params R.coupling R.labelWeight
          (s.field η) s.support s.labelling := fun η hη => isLiveState_chartField hrow hfit hn hs hη
        have hHm := measurable_liveHullResponse A hA hbs s yy h
        have hfm := _root_.YangMills.Construction.ClusterExpansionOfAStep.ChartSetting.measurable_field s
        have hHb (η) (hη : s.InBalls η) : |liveHullResponse A s yy h (s.field η)| ≤ (A.responseParams.C₀ + sy) * S := by
          rw [liveHullResponse_eq A (hliv η hη)]
          exact hA.size_hull (n * R.params.side) hbs yy _ _ _ (hliv η hη) h
        have hFb : ∀ z, CoordsInBalls R z →
            |liveHullResponse A s yy h (s.field (extendByIndex s Y k z))| ≤ (A.responseParams.C₀ + sy) * S :=
          fun z hz => hHb _ (extendByIndex_inBalls s Y k hρ.le hz)
        obtain ⟨hFm, hFr, hFo⟩ := DeepCutoff.local_test s Y hkq hρ.le (hHm.comp hfm)
          (B := 2 * ((A.responseParams.C₀ + sy) * S)) (fun a b ha hb =>
            (abs_sub _ _).trans (by simpa only [Function.comp_apply, two_mul] using add_le_add (hHb a ha) (hHb b hb)))
        have hB := hL3 _ _ hFm hFr hFo
        -- Use the same truncated observable as an approximation on either side.
        have approx {p : ℕ} [NeZero p] {u : ChartSetting R p} {Z : TorusSite p}
            (hp : R.params.n₀ ≤ p) (hu : u.IsAdmissible) (ha : SettingsAgreeNear s u Y Z m)
            (hi : Integrable (chartDensity u))
            {g : PlaquetteWeight (fineSide R.params.side R.depth (p * R.params.side))}
            (hg : WeightsAgreeAt R.params.side R.depth yy (fineSite R.params.side Z 0 o) h g) :
            |chartResponse A u (fineSite R.params.side Z 0 o) g -
              weightedMean (chartDensity u) (fun η =>
                liveHullResponse A s yy h (s.field (extendByIndex s Y k (u.coordsByIndex Z η))))| ≤
                (1 + sy) * E₂ * S := by
          let z := fineSite R.params.side Z 0 o
          have hbp : IsBlockTorusSide R.params (p * R.params.side) := IsBlockTorusSide.of_coarse_floor hp
          have hd := ResponseInTheExpansion.FarSpin.chartDensity_nonneg u
          have hb {η} (hh : chartDensity u η ≠ 0) := SharedProofs.inBalls_of_chartDensity_ne_zero u hh
          have live {η} (hh : chartDensity u η ≠ 0) := isLiveState_chartField hrow hfit hp hu (hb hh)
          have e : chartResponse A u z g = weightedMean (chartDensity u) (fun η => liveHullResponse A u z g
            (u.field η)) := StepSettings.WeightedMean.congr_support fun η hh => (liveHullResponse_eq A (live hh)).symm
          have hi1 := StepSettings.WeightedMean.integrable_mul_of_bound hi hd
            (G := fun η => liveHullResponse A u z g (u.field η))
            (M := (A.responseParams.C₀ + siteScore A.score u.support u.labelling z) * weightNorm R.params.side R.depth g)
            ((measurable_liveHullResponse A hA hbp u z g).comp
              (_root_.YangMills.Construction.ClusterExpansionOfAStep.ChartSetting.measurable_field u)) fun η hh => by
                rw [liveHullResponse_eq A (live hh)]; exact hA.size_hull _ hbp z _ _ _ (live hh) g
          have hi2 := StepSettings.WeightedMean.integrable_mul_of_bound hi hd
            (G := fun η => liveHullResponse A s yy h (s.field (extendByIndex s Y k (u.coordsByIndex Z η))))
            (hFm.comp (DeepCutoff.measurable_coordsByIndex u Z)) fun η hh =>
              hFb _ (DeepCutoff.coordsByIndex_inBalls u Z hρ.le (hb hh))
          rw [e, ← StepSettings.WeightedMean.sub hi1 hi2]
          refine StepSettings.WeightedMean.abs_le he0 hd fun η hh => ?_
          have hz := extendByIndex_inBalls s Y k hρ.le (DeepCutoff.coordsByIndex_inBalls u Z hρ.le (hb hh))
          rw [liveHullResponse_eq A (live hh), liveHullResponse_eq A (hliv _ hz), abs_sub_comm]
          refine hA.forget _ _ hbs hbp _ _ _ _ _ _ _ _ (R.params.side * k - 2 * R.params.side) h g (hliv _ hz) (live hh) hW₂ ?_ hg
          have hfloor := hfit.n₀_ge
          exact statesAgreeNear_of_chartSettings hodd (by omega) (by omega) hs.subset_chart ha (by omega)
            hkm (coordsAgreeNear_extendByIndex hodd ha.lt_extent ha.free_iff hkm η) ho (by omega)
        have main := DeepCutoff.compare_local_means
          (approx hn hs hself hdI (g := h) (fun _ _ _ _ _ => rfl)) (approx hn' hs' hag hdI' hw) hB
        have hcut := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKC (show (0 : ℝ) ≤ 2 by norm_num))
          (Real.exp_pos (-(T.rt * m / 2 ^ 3))).le
        have hfin := weighted_error_bound hK1 hsy0 hS0 (Real.exp_pos _) ((add_le_add le_rfl hcut).trans hnum)
        exact (main.trans hfin).trans_eq (mul_right_comm _ _ _)
      · have hn16 : 16 ≤ R.params.n₀ := le_trans (by decide) hfit.n₀_ge
        have hbox : OffsetInBox 1 c.1 ∧ OffsetInBox 1 (c.1 + Pi.single c.2 1) := by
          constructor <;> intro l <;> rcases hc with e | e <;>
            by_cases hl : l = c.2 <;> simp [e, hl]
        have hsbs := hsb R.params hfit R.coupling n s.bases (bondFrom Y c)
        have hm : Measurable (fun η => bondScore R.params R.coupling (s.field η) s.coarse s.bases (bondFrom Y c)) := by
          have hp : Measurable fun η => (s.field η, s.coarse) :=
            (_root_.YangMills.Construction.ClusterExpansionOfAStep.ChartSetting.measurable_field s).prodMk measurable_const
          have hm := hsbs.2.2.2.comp hp
          exact hm
        obtain ⟨hFm, hFr, hFo⟩ := DeepCutoff.local_test s Y hkq hρ.le hm (B := 4)
          (fun a b _ _ => (abs_sub _ _).trans (by
            linarith only [hsbs.2.2.1 (s.field a) s.coarse, hsbs.2.2.1 (s.field b) s.coarse]))
        have hB := hL3 _ _ hFm hFr hFo
        have eq {p : ℕ} [NeZero p] {u : ChartSetting R p} {Z : TorusSite p}
            (hp : R.params.n₀ ≤ p) (ha : SettingsAgreeNear s u Y Z m) :
            (fun η => bondScore R.params R.coupling (u.field η) u.coarse u.bases (bondFrom Z c)) =
              fun η => bondScore R.params R.coupling (s.field (extendByIndex s Y k (u.coordsByIndex Z η))) s.coarse s.bases
                (bondFrom Y c) := funext fun η =>
          (hsc R n p s u Y Z m k _ η c.1 c.2 hfit (hn16.trans hn) (hn16.trans hp) hs.subset_chart ha hk5 hkm
            (coordsAgreeNear_extendByIndex hodd ha.lt_extent ha.free_iff hkm η) hbox.1 hbox.2).symm
        unfold chartBondScore; rw [eq hn hself, eq hn' hag]
        refine hB.trans (le_trans ?_ hnum)
        linarith only [Real.exp_pos (-R.params.decayRate * ((R.params.side * k - 2 * R.params.side : ℕ) : ℝ)),
          mul_le_mul_of_nonneg_right hCc2 (Real.exp_pos (-(T.rt * m / 2 ^ 3))).le]
    refine ⟨fun hag hrm => key m hrm hag, fun hoff hm₀ => ?_⟩
    obtain ⟨hag', hrm'⟩ := hoff.shrunkFrameWindow hfr hfit
      (by exact_mod_cast (show (2 : ℝ) ^ 11 ≤ clusterRange R.coupling by linarith only [hr2, hL40])) hm₀
    obtain ⟨k₁, k₂⟩ := key _ hrm' hag'
    have h15 : 15 / 16 * (m : ℝ) ≤ ((m - R.frameReach : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : R.frameReach ≤ m)]
      linarith [(show (16 : ℝ) * R.frameReach ≤ m by exact_mod_cast hm₀)]
    have hexp : Real.exp (-(R.params.rt * ((m - R.frameReach : ℕ) : ℝ) / 2 ^ 5)) ≤
        Real.exp (-(15 / 16 * R.params.rt * m / 2 ^ 5)) :=
      Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h15 hfit.rt_pos.le])
    refine ⟨fun o ho h h' hw => (k₁ o ho h h' hw).trans ?_, fun c hc => (k₂ c hc).trans hexp⟩
    have hsy0 : 0 ≤ chartSiteScore A s (fineSite R.params.side Y 0 o) := _root_.YangMills.Construction.StateLaws.siteScore_nonneg hsnn _ _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by linarith)) (weightNorm_nonneg _ _ _)
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory
open Dobrushin StepSettings StepGas RenormalizationStepParameters TorusLumps TorusFields WeightedResponses BlockAverages LumpContours
  ColdStepAtMirrorFrames
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem _root_.YangMills.SharedProofs.configSetting_allVacant (G : GasGround R n) : configSetting G G.allVacant = G.groundSetting := by
  unfold configSetting GasGround.groundSetting; rw [G.familyOf_allVacant]
end YangMills.Construction.ResponseInTheExpansion
