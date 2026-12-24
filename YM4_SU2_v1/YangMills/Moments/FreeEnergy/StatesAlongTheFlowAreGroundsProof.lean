import YangMills.Moments.Correlations.CopiesAtTheLevelOfTheirRadiusProof
namespace YangMills.Construction.FreeEnergies
private theorem sum_exp_le_one {c lam X : ℝ} (hc : 0 < c) {n : ℕ} {x : ℕ → ℝ} (hx : ∀ u < n, X + lam * ((n : ℝ) - u) ≤
    x u) (hX : Real.exp (-(c * X)) ≤ Real.exp (c * lam) - 1) : ∑ u ∈ Finset.range n, Real.exp (-(c * x u)) ≤ 1 := by
  let b (u : ℕ) := Real.exp (-(c * lam * ((n : ℝ) - u)))
  calc
    _ ≤ ∑ u ∈ Finset.range n, (b (u+1) - b u) := Finset.sum_le_sum fun u hu => by
      have h : b (u+1) = Real.exp (c * lam) * b u := by
        unfold b; rw [← Real.exp_add]
        push_cast; congr 1; ring
      rw [h, ← sub_one_mul]; refine le_trans ?_ (mul_le_mul_of_nonneg_right hX (Real.exp_pos _).le)
      unfold b; rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (hx u (Finset.mem_range.mp hu)) hc.le]
    _ ≤ _ := by
      rw [Finset.sum_range_sub, show b n = 1 by simp [b]]; exact sub_le_self _ (Real.exp_pos _).le
theorem levelSumBound (hS : WeightedResponses.FlowDescendsAtSelectedParameters) : levelSumBoundStatement := by
  intro a ha; obtain ⟨L₀, rt₀, hrt₀, hL⟩ := hS a ha
  refine ⟨L₀, rt₀, 0, hrt₀, ?_⟩; intro L hodd hLL T hTa hTL hD _ hOn hrt _ _
  obtain ⟨lam, c₅, hlam, hT⟩ := hL L hodd hLL; obtain ⟨y₁, hy₁⟩ := hT T hTa hTL hD hOn hrt
  have hch := StepFloors.gasRate_pos hD; have h7 : 0 < 7 * T.gasRate := by linarith
  have hpos : 0 < Real.exp (7 * T.gasRate * lam) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos h7 hlam))
  obtain ⟨Y, hY⟩ := (Filter.eventually_atTop.1
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Filter.tendsto_id.atTop_mul_const (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_atTop h7)).eventually
        (gt_mem_nhds hpos)))
  refine ⟨max Y (max y₁ (2 * c₅)), fun y hy hR β tp hflow => ?_⟩
  obtain ⟨hy7, hyy₁, hyc⟩ := (max_le_iff.mp hy).imp_right max_le_iff.mp
  have hslope := hy₁ y hyy₁ hR.returns_at (fun β hβ => hR.wilson_expansion β hβ)
  have hβ : (T.stepParameters y).y₁ ≤ β := hflow 0 (Nat.zero_le _)
  have hline : ∀ u < tp, y / 2 + lam * ((tp : ℝ) - u) ≤ ClusterExpansionOfAStep.flowCoupling (T.stepParameters y) β u := fun u hu => by
    have h1 := hslope β hβ tp (fun k hk => hflow k hk.le) u hu.le
    have h2 : y ≤ ClusterExpansionOfAStep.flowCoupling (T.stepParameters y) β tp := hflow tp le_rfl
    have h3 : lam * ((tp : ℝ) - u) - c₅ ≤
        ClusterExpansionOfAStep.flowCoupling (T.stepParameters y) β u - ClusterExpansionOfAStep.flowCoupling (T.stepParameters y) β tp := h1
    linarith
  exact sum_exp_le_one h7 hline (by simpa [Function.comp_apply, div_eq_mul_inv] using (hY y hy7).le)
open RenormalizationStepParameters TorusLumps WeightedResponses ClusterExpansionOfAStep ResponseInTheExpansion

theorem scoredTowerExists (hCor : responseAlongFlowStatement) (hLab : CoarseLabelsStandard)
    (hMarks : MarkLawMeasurable) : scoredTowerExistsStatement := by
  intro a ha; obtain ⟨L₀, rt₀, C₀, hrt, h⟩ := hCor a ha
  refine ⟨L₀, rt₀, C₀, hrt, fun L hodd hL Tb hTa hTL hT hcs hOn hrt' hC => ?_⟩
  obtain ⟨Kr, -, -, -, -, _, y₀, h₀⟩ := h L hodd hL Tb hTa hTL hT hcs hOn hrt' hC 0
  obtain ⟨yF, hyF⟩ := StepFloors.eventuallyAbove Tb hT ((2 : ℝ) ^ 40 + 1) 1 (by norm_num) one_pos
  refine ⟨Kr, max y₀ (max yF Tb.floorMin), fun y hy hR β k hflow => ?_⟩
  obtain ⟨hy₀, hFy, hmin⟩ := by simpa only [max_le_iff] using hy
  have h₂ : 2 ≤ (Tb.stepParameters y).side := by have := (hT.fits y hmin).L_ge; omega
  let hLf := fun c : ChainStage (Tb.stepParameters y) => hLab c.toStepSetup h₂
  obtain ⟨z₀, hz, hs⟩ := h₀ y hy₀ hR.returns_at hR.wilson_expansion β hLf (hflow 0 (Nat.zero_le k))
  have hst : StagesOnFlowUpTo Tb Kr y β hLf z₀ k := fun t ht => (hs t fun j hj => hflow j (by omega)).1
  obtain ⟨T, S, hKr, hS, himg, -⟩ := canonical_flow_has_scored_tower hLab h₂ hT hmin hMarks
    hz.toIsInitialStage hz.singleton hst (fun j hj => by
      exact_mod_cast (hyF _ (hFy.trans (hflow j hj))).range_ge)
  exact ⟨T, S, hKr, hS, himg⟩
end YangMills.Construction.FreeEnergies
open MeasureTheory
namespace YangMills.Construction.FreeEnergies
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps RenormalizationStepParameters StepSettings StepGas StepFloors
  ClusterExpansionOfAStep ResponseInTheExpansion WeightedResponses StageDensity
theorem flowStatesAreGroundsStatement_holds
    (hDen : stageStateDensityStatement) (hGr : HullStateIsHotCase) (hZero : CoarseWeightZeroOfFactorZero)
    (hLaw : ChainIsProbabilityLaw) (hSt : StageStatesMeasurableStatement) : flowStatesAreGroundsStatement := by
  intro a ha; obtain ⟨L₀, rt₀, hrt₀, hDen'⟩ := hDen a ha
  refine ⟨L₀, rt₀, 0, hrt₀, fun L hodd hL Tb hTa hTL hAdm _ _ hrt _ K => ?_⟩
  obtain ⟨yD, hyD⟩ := hDen' L hodd hL Tb hTa hTL hAdm hrt
  obtain ⟨yG, hyG⟩ := hGr Tb hAdm; obtain ⟨yF, hStep⟩ := StateMass.eventually_wellPosed hAdm
  refine ⟨max (max yD yG) (max yF Tb.floorMin), fun y hy hstand β T S tp _ hOn _ => ?_⟩
  obtain ⟨⟨hyD', hyG'⟩, hyF', hy₀'⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp
  have hfit : (Tb.stepParameters y).Admissible := hAdm.fits y hy₀'
  have hforms (u) (hu : u < tp) : (T.stage u).toStepSetup.IsWellPosed := by
    have st := hOn.stageOnFlow u hu.le
    exact hStep hyF' st.onFamily.onFamily st.onFamily.abs_sub_le st.isSymmetricWeight
  refine ⟨hforms, fun n _ hn => ?_⟩
  have hstands (w) (hw : w ≤ tp) : IsTowerAtParameters Tb y T β w := hOn.towerAtCutoff hw
  have hlive (w) (hw : w ≤ tp) : ∀ᵐ d ∂(markedSampleLaw T β w n), IsLiveState (Tb.stepParameters y) (T.stage w).coupling
      (T.stage w).labelWeight (stageState T w n d).1 (stageState T w n d).2.1 (stageState T w n d).2.2 := by
    exact CellWindows.ae_live_of_stage_density T β w n hn (hOn.isFlowStep w hw).onFamily.isStep.1.2
      (hSt _ hfit T w n) (hLaw _ hfit hfit.depth_lt β (fun _ => 0) w n).1 (hyD y hyD' hstand.returns_at
      (fun β hβ => hstand.wilson_expansion β hβ) T β w n (hstands w hw) hOn.marksMeasurable hn)
  refine ⟨hlive, fun u hu => ?_⟩; filter_upwards [hlive (u + 1) hu] with d hd
  obtain ⟨hH, hpos⟩ := hd; have hF := hforms u hu
  refine Or.inr (hyG y hyG' (T.stage u).toStepSetup (hOn.isFlowStep u hu.le).onFamily hF n hn d.2.2.1 _ hH ?_)
  intro X hX h0
  change 0 < coarseWeightExpansion (T.stage u).toStepSetup n
    (stageState T (u + 1) n d).1 (stageState T (u + 1) n d).2.1 (stageState T (u + 1) n d).2.2 at hpos
  simp only [coarseWeightExpansion, NeZero.ne n, dite_false] at hpos
  exact absurd (hZero (T.stage u).toStepSetup hF n hn d.2.2.1 _ hH ⟨X, hX, h0⟩) hpos.ne'
end YangMills.Construction.FreeEnergies
