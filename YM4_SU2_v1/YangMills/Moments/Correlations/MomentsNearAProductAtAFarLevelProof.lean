import YangMills.Moments.Correlations.GoodStatesInALimitFieldProof
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
open scoped Classical
variable {Λ : MomentParameters} (S : MomentPoint Λ)
theorem separatedAlongTower_of_separatedBelow (hodd : Odd Λ.stepParams.side)
    {p : ℕ} (idx : Fin p → Fin Λ.k) (hidx : Function.Injective idx) {N : ℕ} [NeZero N]
    (hN : N = S.levelSide S.lastSeparated) : TransfersOffTheWalk.SeparatedAlongTower Λ.stepParams
    (ClusterExpansionOfAStep.flowCoupling Λ.stepParams S.β) S.supportGap S.lastSeparated N
    (fun j => FreeEnergies.fineWeight (barycentreFunction S (idx j)) _) := by
  subst N
  refine ResponseInTheExpansion.separatedAlongTower_of_weights (ℓ := Λ.stepParams) (k := S.lastSeparated)
    (M := S.levelSide S.lastSeparated) (g := barycentreFunction S) (D := S.supportGap)
    ?_ idx hidx (ClusterExpansionOfAStep.flowCoupling Λ.stepParams S.β) ?_ _ le_rfl _ rfl
  · intro u hu N _ hN i j hij y hy z hz; have he := S.eq_levelSide_of_fineSide_eq hu hN
    subst N; have hts := hu.trans_le S.lastSeparated_le_scaleLevel
    have h := LevelTestFunctions.supportSites_dist hodd S.supAdmissible (t := u + 1) hts i j hij y hy z hz
    have hL : (0 : ℝ) < Λ.stepParams.side := by exact_mod_cast hodd.pos
    have hr : Λ.separationRate * Λ.stepParams.side ≤ Λ.d / 2 := by
      rw [← le_div_iff₀ hL, div_div]; exact min_le_left _ _
    unfold MomentPoint.supportGap
    rw [show S.data.scaleLevel - u = S.data.scaleLevel - (u + 1) + 1 by omega, pow_succ, mul_comm _ (Λ.stepParams.side : ℝ), ← mul_assoc]
    linarith only [h, mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (Λ.stepParams.side : ℝ) ^
      (S.data.scaleLevel - (u + 1)))]
  · intro u hu
    have hstep (v : ℕ) (hv : v < S.data.scaleLevel) :
        TorusLumps.clusterRange (S.coupling v) ≤ TorusLumps.clusterRange (S.coupling (v + 1)) + 1 := by
      have hs := S.controlled.isFlowStep v (hv.le.trans S.supAdmissible.scaleLevel_le)
      have h := hs.onFamily.isStep.2.2
      change TorusLumps.clusterRange (S.tower.stage v).toStepSetup.coupling ≤
        TorusLumps.clusterRange (S.tower.stage v).toStepSetup.nextCoupling + 1 at h
      rwa [hs.coupling_eq, hs.nextCoupling_eq] at h
    have hrange : TorusLumps.clusterRange (S.coupling u) ≤ S.range + (S.data.scaleLevel - u) := by
      have hle := hu.le.trans S.lastSeparated_le_scaleLevel
      clear hu
      induction hle using Nat.decreasingInduction with
      | self => exact Nat.le_add_right ..
      | of_succ u h ih => have := hstep u h; omega
    have hr : (TorusLumps.clusterRange (S.coupling u) : ℝ) ≤ (S.range : ℝ) + ((S.data.scaleLevel - u : ℕ) : ℝ) :=
      by exact_mod_cast hrange
    change 2 ^ 10 * (TorusLumps.clusterRange (S.coupling u) : ℝ) ≤ S.supportGap u ∧ 8 < S.supportGap u
    constructor <;> linarith only [S.separatedBelow_lastSeparated _ hu, hr,
      (Nat.cast_nonneg (TorusLumps.clusterRange (S.coupling u)) : (0 : ℝ) ≤ _)]

private theorem fittedResponse_eq (i : Fin Λ.k) (u n : ℕ) [NeZero n] (q : WeightedResponses.StageState S.tower u n) :
    FreeEnergies.fittedResponse (scoredTower S) (barycentreFunction S i) u n q = S.supportTotal u n i q :=
  Finset.sum_congr (congrArg (fun t => FreeEnergies.functionSites Λ.stepParams.side
    (barycentreFunction S i) t n) (S.stage_depth u).symm) fun _ _ => rfl
private theorem product_bound_of_separated (hf : Λ.stepParams.Admissible)
    (hSep : ResponseInTheExpansion.separatedMarkedMomentsStatement)
    (hTwo : ResponseInTheExpansion.MarkedChainFacts) {Cp : ℝ} (B : Finset (Fin Λ.k))
    (M : TransfersOffTheWalk.separatedProductsAt Λ.table Λ.response Λ.floor B.card Cp)
    (hsz : ∀ i : Fin Λ.k, WeightedResponses.weightNorm Λ.stepParams.side S.lastSeparated
      (S.weight i (WeightedResponses.fineSide Λ.stepParams.side S.lastSeparated (S.levelSide S.lastSeparated))) ≤ 1) :
    ∃ idx : Fin B.card → Fin Λ.k, separatedBlock S B (lastSeparationError S idx Cp) := by
  let t' := S.lastSeparated
  have ht' := S.lastSeparated_le
  have hn : 3 ≤ Λ.stepParams.n₀ := le_trans (by norm_num) hf.n₀_ge
  let e : Fin B.card ≃ {i // i ∈ B} := B.equivFin.symm
  let idx : Fin B.card → Fin Λ.k := fun j => (e j).1
  have hidx : Function.Injective idx := fun a b h => e.injective (Subtype.ext h)
  have hprod (g : Fin Λ.k → ℝ) : ∏ i ∈ B, g i = ∏ j, g (idx j) := by
    rw [← Finset.prod_coe_sort B g]; exact (Equiv.prod_comp e fun i : {i // i ∈ B} => g i.1).symm
  have hblock : TorusLumps.IsBlockTorusSide Λ.stepParams (S.levelSide t') := S.blockSide_mul_pow hn _
  have hfar := separatedAlongTower_of_separatedBelow S hf.L_odd idx hidx rfl
  refine ⟨idx, ?_, ?_⟩
  · obtain ⟨hprob, hle, -⟩ := hTwo _ hf hf.depth_lt S.tower S.isCutoff S.marksMeasurable S.β S.coeff t' (S.levelSide t')
    haveI := hprob
    unfold bottomProduct MomentPoint.stageLaw MomentPoint.law WeightedResponses.conditionalCenteredProduct
    rw [integral_condExp hle]; simp_rw [hprod]
    exact hSep _ hf S.tower S.isCutoff S.marksMeasurable B.card t' (S.levelSide t') S.β S.coeff
      (fun j => S.kappaAtLast (idx j)) _ _ _ hfar
  have hae := M S.tower (scoredTower S) S.β t' (S.levelSide t') S.supportGap
    (fun j => barycentreFunction S (idx j)) rfl (S.controlled.restrictStages ht') (fun j hj => S.floor_le_coupling j (hj.trans ht'))
    hblock (fun j => hsz (idx j)) hfar
  -- Reindex the conditional, response and score products together.
  -- Only the fitted response needs the stage-depth identification.
  simp only [FreeEnergies.conditionalProduct, fittedResponse_eq S] at hae
  simp only [WeightedResponses.conditionalCenteredProduct, responseProduct, hprod]; exact hae

theorem productApproxAtLastSeparated_holds (hM : TransfersOffTheWalk.separatedProductsStatement)
    (hSep : ResponseInTheExpansion.separatedMarkedMomentsStatement) (hTwo : ResponseInTheExpansion.MarkedChainFacts)
    (hS : weightsSitesBelowScaleStatement) : productApproxAtLastSeparatedStatement := by
  unfold productApproxAtLastSeparatedStatement ForAllPoints
  refine forAllParameters_iff.mpr ?_
  filter_upwards [eventually_momentConditions, forAllParameters_iff.mp (ForAllParameters.of_response hM),
    ForAllPoints.eventually hS] with Λ cond hm ⟨C₂, _, _, _, _, hs⟩
  choose C hC H using hm
  obtain ⟨X, hX, hErr⟩ := separationError_lastSeparated cond C C₂ hC hs
  refine ⟨C, 1, X, one_pos, hX, fun S B => ?_⟩
  obtain ⟨idx, hblock⟩ := product_bound_of_separated S (cond.table.fits Λ.floor cond.floor) hSep hTwo B (H B.card)
    (fun i => (hs S S.lastSeparated S.lastSeparated_le_scaleLevel i).1)
  exact ⟨_, hblock, hErr S B idx⟩
end YangMills.Construction.MomentLaw
