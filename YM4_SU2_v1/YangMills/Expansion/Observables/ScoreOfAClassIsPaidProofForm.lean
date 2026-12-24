import YangMills.Expansion.Observables.PartsOfTheGasAreColdMeansProof
open scoped Classical
namespace YangMills.Construction.ResponseInTheExpansion
section
set_option linter.unusedSectionVars false
open MeasureTheory
open Dobrushin StepGas StepSettings RenormalizationStepParameters TorusFields TorusLumps CoreColumns WeightedResponses
  BlockAverages BlockOffsets SettingShifts ClusterExpansionOfAStep
open FarSpin in
theorem gasResponseBounds_of_components (hObs : gasObservableBoundsStatement)
    (hAB : ChartResponseComparison) (hPaid : clusterScoreIntegralBound) (hBor : FreeEnergies.settingMeanMeasurableStatement)
    (hExt : agreeingWeightExtensionStatement) (hConf : GasConfigIsAdmissibleSetting)
    (hScore : BondScoreProperties) (hmass : SettingMassEqIntegral) : GasResponseBounds := by
  have setup := withFarSpinSetup hAB hScore hConf hmass hBor
  refine AtSmallStepRate.mono (AtSmallStepRate.and hObs (atEveryControlledStep_and setup hPaid)) ?_
  rintro T hT ⟨h₁, h₂⟩ K; obtain ⟨y₁, hy₁⟩ := h₁ K.C₀; obtain ⟨y₂, hy₂⟩ := h₂ K
  refine ⟨max y₁ (max y₂ (max T.floorMin (200 * T.B))), fun y hy R A hK hAt => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨a₁, a₂, a₉, a₁₁⟩ := hy
  have hR := hAt.onFamily; have hx' := hAt.nextCoupling_le (a₁₁.trans (hR.le_coupling : y ≤ R.coupling))
  have hfit : R.params.Admissible := hR.params_admissible hT a₉
  have hodd : Odd R.params.side := hfit.L_odd; have hresp := hAt.admissible
  obtain ⟨setup, hpaid⟩ := hy₂ y a₂ R A hK hAt; obtain ⟨hrange, hOb⟩ := hy₁ y a₁ R hR hx'
  have hr : R.params.side ≤ 2 * R.range := by omega
  rw [← hK] at hOb; refine ⟨@fun n _ G hG => ?_, ?_⟩
  · refine ⟨fun y' h => ?_, fun c => ?_⟩
    · obtain ⟨o, ho, e⟩ := exists_fineSite_of_parentBlock hodd (parentBlock R.params.side y') y' rfl
      have hsz : 0 ≤ weightNorm R.params.side R.depth h := weightNorm_nonneg _ _ h
      have ob := (setup n G hG).responseObservable (c := T.gasRate) (hpaid n G hG)
        (parentBlock R.params.side y') o ho h h (fun _ _ => rfl) le_rfl hsz
      rw [← e] at ob; unfold gasResponseShift
      rw [← SharedProofs.configSetting_allVacant G]; exact hOb.1 n G (parentBlock R.params.side y') _ _ _ _ hG ob
    · have hc : bondFrom c.1 ((0 : Fin 4 → ℤ), c.2) = c := by simp [bondFrom, siteOfInt_zero_offset]
      have ob := (setup n G hG).scoreObservable T.gasRate c.1 (0, c.2) (Or.inl rfl); rw [hc] at ob
      have b := (hOb.1 n G c.1 _ _ _ _ hG ob).1; simp only [add_zero, one_mul, mul_one] at b
      unfold gasBondScoreShift; rw [← SharedProofs.configSetting_allVacant G]
      have hzero := (setup n G hG).abs_bondScoreMean_le G.allVacant c
      exact ⟨b, (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans b)).trans
        ((add_le_add le_rfl hzero).trans_eq (add_comm _ _))⟩
  · intro n n' _ _ G G' Y Y' m hG hG' hAg hm; have hn₀ := GasGround.canonical_side_le hG
    have hab := (setup n G hG).comparison; have hn₀' := GasGround.canonical_side_le hG'
    obtain ⟨g, hg⟩ := hOb.2 n n' G G' Y Y' m hG hG' hm hAg
    have agree (τ : g.Config) (hτ : G.pairConstraint.IsAdmissible (g.extendFirst τ)) :=
      SharedGasSettings.settingsAgree_of_shared hodd hAg hr g (SharedGasSettings.isCompatible_of_admissible g hτ)
    have compare (τ : g.Config) (hτ : G.pairConstraint.IsAdmissible (g.extendFirst τ))
      (hτ' : G'.pairConstraint.IsAdmissible (g.extendSecond τ)) := (hab.2 n n' _ _ Y Y' m hn₀ hn₀'
      ((setup n G hG).setting_admissible _ hτ) ((setup n' G' hG').setting_admissible _ hτ')).2 (agree τ hτ) hm
    refine ⟨fun o ho h h' hW => ?_, fun c hc => ?_⟩
    · have h₀ : 4096 ≤ R.params.n₀ := hfit.n₀_ge
      have hn8 : 8 ≤ n * R.params.side := (show 8 ≤ n by omega).trans (Nat.le_mul_of_pos_right _ (NeZero.pos _))
      have hn8' : 8 ≤ n' * R.params.side := (show 8 ≤ n' by omega).trans (Nat.le_mul_of_pos_right _ (NeZero.pos _))
      obtain ⟨h'', e'', hle⟩ := hExt R.params.side R.depth (n * R.params.side) (n' * R.params.side) _ _ h h'
        hodd hn8 hn8' hW
      have hsz : 0 ≤ weightNorm R.params.side R.depth h := weightNorm_nonneg _ _ h
      have ob := (setup n G hG).responseObservable (c := T.gasRate) (hpaid n G hG) Y o ho h h (fun _ _ => rfl) le_rfl hsz
      have read (s : ChartSetting R n') (hs : s.IsAdmissible) : chartResponse A s (fineSite R.params.side Y' 0 o) h' =
            chartResponse A s (fineSite R.params.side Y' 0 o) h'' := by
        have hb := IsBlockTorusSide.of_coarse_floor (p := R.params) hn₀'
        have live := isLiveState_empty_of_cold hT hR hn₀' (isCold_trivialField_of_pos hfit.σ_pos _) (emptyLabeling R)
        have hc := hresp.bounds.hull_reads _ hb (fineSite R.params.side Y' 0 o) _ _ _ live h'' h' e''
        rw [hresp.bounds.empty _ hb _ _ _ live, hresp.bounds.empty _ hb _ _ _ live] at hc
        refine StepSettings.WeightedMean.congr_support fun η hη => ?_
        have hl := isLiveState_chartField hR.isStep.1 hfit hn₀' hs (SharedProofs.inBalls_of_chartDensity_ne_zero _ hη)
        unfold centeredHullResponse; rw [hresp.bounds.hull_reads _ hb _ _ _ _ hl h'' h' e'', hc]
      have ob' := (setup n' G' hG').responseObservable (c := T.gasRate) (hpaid n' G' hG') Y' o ho h' h'' read hle hsz
      have hs₀ : recordedSiteScore A G' (fineSite R.params.side Y' 0 o) =
          recordedSiteScore A G (fineSite R.params.side Y 0 o) := by
        rw [recordedSiteScore_eq_label, recordedSiteScore_eq_label]; unfold CoarseState.labelAt
        rw [parentBlock_fineSite hodd Y 0 o ho, parentBlock_fineSite hodd Y' 0 o ho,
          hAg.marking_eq 0 (fun _ => by simp), InnerSupports.siteOffset_fineSite_eq (R := R) Y Y' 0 o]
      rw [hs₀] at ob'; have res := hg _ _ _ _ _ _ ob ob' (fun τ hτ hτ' => ?_)
      · unfold gasResponseShift
        rw [← SharedProofs.configSetting_allVacant G, ← SharedProofs.configSetting_allVacant G', hR.rt_eq]
        exact res
      · refine ⟨chartSiteScore_eq A (agree τ hτ) ho, ?_⟩
        simpa only [← hR.rt_eq] using! (compare τ hτ hτ').1 o ho h h' hW
    · have ob := (setup n G hG).scoreObservable T.gasRate Y c hc
      have res := hg _ _ _ _ _ _ ob ((setup n' G' hG').scoreObservable T.gasRate Y' c hc) (fun τ hτ hτ' => ?_)
      · unfold gasBondScoreShift
        rw [← SharedProofs.configSetting_allVacant G, ← SharedProofs.configSetting_allVacant G', hR.rt_eq]
        simpa using res
      · refine ⟨rfl, ?_⟩; rw [← hR.rt_eq]; simpa using (compare τ hτ hτ').2 c hc
end
open MeasureTheory
open StepGas StepSettings StepCosts RenormalizationStepParameters StepFloors TorusFields TorusLumps Dobrushin WeightedResponses
  BlockAverages LumpContours ColdStepAtMirrorFrames
theorem clusterScoreIntegralBound_holds (hS : ClusterExpansionOfAStep.InsertClassMassBound) (hMass : SettingMassEqIntegral)
    (hFac : ActivityIsMeasurable) (hAllow : ClusterExpansionOfAStep.AllowedStatesMeasurable)
    (hCfg : ClusterExpansionOfAStep.GasConfigIsAdmissibleSetting) : clusterScoreIntegralBound := by
  obtain ⟨rt, hrt, H⟩ := StepGas.clusterIntegralWithLabelWeight_holds hS hMass hFac hAllow hCfg
  refine ⟨rt, hrt, fun T hT hsmall K => ?_⟩
  obtain ⟨y₀, H⟩ := H T hT hsmall; refine ⟨max y₀ (200 * T.B), fun y hy R A _ hA n _ G hG i σ hadm0 => ?_⟩
  have hR := hA.onFamily; have hxx := hA.nextCoupling_le (((le_max_right _ _).trans hy).trans hR.le_coupling)
  refine ClusterExpansionOfAStep.GasActivity.lintegral_compl_vacant_le_of G (c := T.gasRate)
    (fun j => j.1.Touches ∅) i σ hadm0 (fun v => ENNReal.ofReal (Real.exp (WeightedResponses.spinScore A i v))) ?_
  exact @fun τ hadm hτi hap => H y ((le_max_left _ _).trans hy) R hR hxx n G τ i hG hadm hτi hap
    (fun ν => ENNReal.ofReal (Real.exp (∑ z : i.1.2, A.score (ν z))))
    fun _ hside hfar a => G.ofReal_exp_supportPrice_mul_scored_le_one hA.admissible.price hside hfar a
end YangMills.Construction.ResponseInTheExpansion
