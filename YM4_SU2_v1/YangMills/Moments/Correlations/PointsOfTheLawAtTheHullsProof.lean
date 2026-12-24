import YangMills.Moments.Correlations.CopiesAtTheLevelOfTheirRadiusProof
import YangMills.Expansion.FreeEnergy.LevelsFromAnExpansionWhereTheResponseReturns
import YangMills.Response.Observables.WilsonWeightAtOneLabel
open MeasureTheory
namespace YangMills.Construction
open RenormalizationStepParameters StepSettings TorusLumps TorusFields WeightedResponses ResponseInTheExpansion HullTrees LevelTestFunctions
  ColdStepAtMirrorFrames ClusterExpansionOfAStep StepFloors
namespace MomentLaw
theorem momentPointsExist (hR : stagesFromReturningExpansionStatement) (hW : wilsonWeightSingleLabelStatement)
    (hCo : MarkLawMeasurable) (hLab : CoarseLabelsStandard) : momentPointsExistStatement := by
  classical
  obtain ⟨C₀, hW⟩ := hW
  intro a ha; obtain ⟨L₀, rt₀, hrt₀, hR⟩ := hR a ha
  refine ⟨L₀, rt₀, C₀, hrt₀, fun L hLo hL Tb hTa hTL hT hCS hOn hrt hC => ?_⟩
  obtain ⟨M, hR⟩ := hR L hLo hL Tb hTa hTL hT hCS hOn hrt; refine ⟨M, fun K hM _ hN hFit hReturns => ?_⟩
  obtain ⟨C, y₁, hR⟩ := hR K hM hN hFit hReturns
  obtain ⟨yF, hyF⟩ := StepFloors.eventuallyAbove Tb hT ((2 : ℝ) ^ 40 + 1) 1 (by norm_num) one_pos
  obtain ⟨yP, hyP⟩ := StateMass.eventually_wellPosed hT
  -- Absorb the coefficient constant into the common lower threshold.
  refine ⟨max (max y₁ yF) (max (max Tb.floorMin C) yP),
    fun y hy hRet hRow g _ _ k _ hk2 hk8 R d hd P β hpage hside hflow => ?_⟩
  obtain ⟨⟨e₁, e₂⟩, ⟨e₄, eP⟩⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨e₃, eC⟩ := max_le_iff.mp e₄; have hfit : (Tb.stepParameters y).Admissible := hT.fits y e₃
  have h2 : 2 ≤ (Tb.stepParameters y).side := le_trans (by norm_num) hfit.L_ge
  let hLf (c : ChainStage (Tb.stepParameters y)) : CoarseLabelFacts c.toStepSetup := hLab c.toStepSetup h2
  have hab := hflow.1; have hyβ : y ≤ β := hab 0 (Nat.zero_le _)
  obtain ⟨Λ, pt, Dq, Φ, hone, hmass, hden, hc0, hh0⟩ := hW (Tb.stepParameters y) hfit hC β hyβ
  let z₀ : StageWithResponse (Tb.stepParameters y) := initialStage Tb y β K (fun _ _ _ => 0) Λ Dq Φ (fun _ _ _ _ _ => 0)
  have hfirst : IsInitialStage Tb y β z₀ := ⟨⟨K, _, Λ, Dq, Φ, _, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  have hrow : z₀.1.toStepSetup.HasExpansions := ⟨hc0, hh0⟩
  have hst := hR y e₁ hRet hRow β hLf z₀ hyβ hfirst rfl hrow
  have hstand : StagesOnFlowUpTo Tb K y β hLf z₀ P.windowLevel := fun j hj => (hst j fun i hi => hab i (by omega)).1
  obtain ⟨Tw, S, hSK, hS, him, hPair⟩ := canonical_flow_has_scored_tower hLab h2 hT e₃ hCo hfirst
    ⟨pt, hone, hmass, hden⟩ hstand (fun j hj => by exact_mod_cast (hyF _ (e₂.trans (hab j hj))).range_ge)
  have hbase : (⟨Tw.stage 0, S.setup 0⟩ : StageWithResponse (Tb.stepParameters y)) = z₀ := hPair 0 (Nat.zero_le _)
  refine ⟨⟨P, β, Tw, S.setup, hpage, hside, hflow, ?_, ?_, ?_, him, ?_⟩, rfl, rfl⟩
  · intro j hj; have st := hS.stageOnFlow j hj
    exact hyP eP st.onFamily.onFamily st.onFamily.abs_sub_le st.isSymmetricWeight
  · intro t ht; have e := congrArg (fun z : StageWithResponse (Tb.stepParameters y) => z.2.coeff) (hPair t ht)
    have hx : 0 ≤ couplingsAlongFlow (Tb.stepParameters y) β t := (zero_le_one.trans hfit.y₁_ge).trans (hab t ht)
    exact (congrArg (fun z : ℝ => |z - 1|) e).le.trans
      ((hst t fun i hi => hab i (by omega)).2.trans (mul_le_mul_of_nonneg_right eC (Real.rpow_nonneg hx _)))
  · change (⟨K, S.setup⟩ : FreeEnergies.ScoredStageTower Tw).ControlledFlow β P.windowLevel; rwa [← hSK]
  · change (fun z : StageWithResponse (Tb.stepParameters y) =>
      ∀ (n : ℕ) [NeZero n] (x : TorusSite n) (W : TorusField n) (h : PlaquetteWeight n)
        (h' : PlaquetteWeight (fineSide Tb.side z.1.depth n)), HEq h h' →
          z.2.cold n x W h' = siteResponse x W h) ⟨Tw.stage 0, S.setup 0⟩
    rw [hbase]; intro n _ x W h h' hh
    have e : h = h' := eq_of_heq hh; subst e; rfl
end MomentLaw
end YangMills.Construction
