import YangMills.Expansion.FreeEnergy.MassOfTheFlow
import YangMills.Expansion.FreeEnergy.LocalHullOfAChain
import YangMills.Expansion.DensityOfTheStateAlongTheFlow
import YangMills.Response.Observables.WhatTheChainReadsIsBorel
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory
namespace YangMills.Construction.HullTrees
open TorusLumps RenormalizationStepParameters WeightedResponses TorusFields
theorem topFieldDensity_of_state {Tb : ParameterAssignment} {y β : ℝ}
    {T : StageTower (Tb.stepParameters y)} {u n : ℕ} [NeZero n]
    (h : StageDensity.stageStateDensityAt Tb y) (htower : ResponseInTheExpansion.IsTowerAtParameters Tb y T β u)
    (hm : T.MarksMeasurable) (hside : IsBlockTorusSide (Tb.stepParameters y) n) :
    topFieldDensity T β (FreeEnergies.torusPartition (Tb.stepParameters y) β u n) u n := by
  intro G hG hfin; have hden := h T β u n htower hm hside (fun q => G q.1) (hG.comp measurable_fst)
  simp only [MarkedSample.stageState_fst] at hden
  refine hden.trans (lintegral_congr fun W => ?_); simp_rw [lintegral_const_mul' _ _ (hfin W)]
  rw [← Finset.mul_sum, ((htower.onFamily u le_rfl).isStep.1).2.sum n hside W]
end YangMills.Construction.HullTrees

namespace YangMills.Construction.HullsInEveryVolume
open TorusFields TorusLumps RenormalizationStepParameters WeightedResponses LumpContours FreeEnergies
  HullTrees ClusterExpansionOfAStep ResponseInTheExpansion
section Field
variable {ℓ : TorusLumps.StepParameters}
structure StageFacts (T : StageTower ℓ) (β Z Cm : ℝ) (u n : ℕ) [NeZero n] : Prop where
  admissible : ℓ.Admissible
  blockSide : IsBlockTorusSide ℓ n
  expansions : (T.stage u).toStepSetup.HasExpansions
  one_le_coupling : 1 ≤ (T.stage u).coupling
  range_ge : 4 * ℓ.n₀ + 2 ^ 16 ≤ clusterRange (T.stage u).coupling
  partition_pos : 0 < Z
  partition_lower : Real.log ((T.stage u).functional n (trivialField n)) - Cm * (n : ℝ) ^ 4 ≤ Real.log Z
  states : topFieldDensity T β Z u n
variable {T : StageTower ℓ} {β Z Cm : ℝ} {u n : ℕ} [NeZero n]
theorem card_torusSite (n : ℕ) [NeZero n] : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 4 := by simp [ZMod.card]
theorem lintegral_topField_le (hPay : functionalBoundByLumpPrice) (hL : StageFacts T β Z Cm u n)
    (G : TorusField n → ENNReal) (hG : Measurable G) (Kb : ℝ) (hKb : 0 ≤ Kb)
    (he : ∀ W, G W * ENNReal.ofReal (Real.exp (-((T.stage u).coupling * actionAtLevel ℓ.coupling ℓ.side (T.stage u).depth
        (Finset.univ \ thickening lumpRange (torusHotSites ℓ W)) W) -
        (T.stage u).coupling * ℓ.κ * ℓ.threshold ^ 2 * ((torusHotLumps ℓ W).card : ℝ))) ≤ ENNReal.ofReal Kb) :
    ∫⁻ w, G (topField ℓ u n w) ∂(markedSampleLaw T β u n) ≤
      ENNReal.ofReal (Real.exp ((Real.log 2 + 2 * ℓ.E + Cm) * (n : ℝ) ^ 4) * Kb) := by
  have hfit := hL.admissible; have hC := hL.expansions.1
  have hx0 : 0 < (T.stage u).coupling := by linarith [hL.one_le_coupling]
  have hE := hfit.E_ge; have hs := hL.blockSide
  have hflat := TorusFields.isCold_trivialField_of_pos hfit.σ_pos n
  have hD1 : 0 < (T.stage u).functional n (trivialField n) := hC.positive n hs.coarse_floor _ hflat
  set D1 := (T.stage u).functional n (trivialField n) with hD1def
  set N : ℝ := (Fintype.card (TorusSite n) : ℝ) with hN
  have hNn : N = (n : ℝ) ^ 4 := card_torusSite n
  set c₁ : ℝ := (2 : ℝ) ^ Fintype.card (TorusSite n) * (D1 * Real.exp (2 * ℓ.E * N)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hpt (W) : G W * ENNReal.ofReal ((T.stage u).functional n W) ≤ ENNReal.ofReal (c₁ * Kb) := by
    have hbd := hPay _ _ _ _ _ _ _ _ _ hfit hE hx0 hL.range_ge hC hL.expansions.2 n hs W
    have hsplit (a p q : ℝ) : Real.exp (a - p - q) = Real.exp a * Real.exp (-p - q) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc D1, ← mul_assoc] at hbd; rw [ENNReal.ofReal_mul hc₁0.le]
    refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hbd) (zero_le : 0 ≤ G W)).trans ?_
    rw [ENNReal.ofReal_mul hc₁0.le, mul_left_comm]; exact mul_le_mul_of_nonneg_left (he W) zero_le
  have hfin (W) : G W ≠ ⊤ := fun htop => by
    have hh := he W; rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hh
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hh)
  have hint : ENNReal.ofReal Z * ∫⁻ w, G (topField ℓ u n w) ∂(markedSampleLaw T β u n) ≤ ENNReal.ofReal (c₁ * Kb) :=
    (hL.states G hG hfin).trans_le ((lintegral_mono (g := fun _ => ENNReal.ofReal (c₁ * Kb)) hpt).trans (by simp))
  have hZ := hL.partition_pos
  have hlow : Real.log D1 - Cm * (n : ℝ) ^ 4 ≤ Real.log Z := hL.partition_lower
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top).mp (hint.trans ?_)
  rw [← ENNReal.ofReal_mul hZ.le, ← mul_assoc]; apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_right ((Real.log_le_log_iff hc₁0 (mul_pos hZ (Real.exp_pos _))).mp ?_) hKb
  rw [hc₁, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hD1.ne' (by positivity), Real.log_exp, Real.log_mul hZ.ne' (by positivity), Real.log_exp,
    ← hN, hNn]
  linarith only [hlow]
theorem stageFacts_of {Tb : ParameterAssignment} {y C : ℝ} {j n : ℕ} [NeZero n]
    {T : StageTower (Tb.stepParameters y)} (hfit : (Tb.stepParameters y).Admissible) (hM : flowFunctionalIntegral)
    (hT : IsTowerAtParameters Tb y T β j) (hside : IsBlockTorusSide (Tb.stepParameters y) n)
    (hx : 1 ≤ (T.stage j).coupling) (hr : 4 * Tb.n₀ + 2 ^ 16 ≤ clusterRange (T.stage j).coupling)
    (hmass : CouplingsAboveFloor (Tb.stepParameters y) β j →
      Real.log (flowFunctionalAtTrivial (Tb.stepParameters y) β j n) -
          (C + 6 * Real.log (flowCoupling (Tb.stepParameters y) β j)) * (n : ℝ) ^ 4 ≤
        Real.log (torusPartition (Tb.stepParameters y) β j n))
    (hst : topFieldDensity T β (torusPartition (Tb.stepParameters y) β j n) j n) :
    StageFacts T β (torusPartition (Tb.stepParameters y) β j n)
      (C + 6 * Real.log (T.stage j).coupling) j n := by
  obtain ⟨-, -, -, hZ⟩ := hM _ hfit β j n
  refine ⟨hfit, hside, (hT.onFamily j le_rfl).isStep.1, hx, hr, hZ, ?_, hst⟩
  rw [hT.coupling_eq j (Nat.le_succ _), hT.stage_functional_eq j (Nat.le_succ _)]
  exact hmass fun i hi => hT.le_flowCouplings hi
theorem StageFacts.event_le (hL : StageFacts T β Z Cm u n) (hPay : functionalBoundByLumpPrice)
    {S : Set (TorusField n)} (hSm : MeasurableSet S) {cost : ℝ}
    (hc : ∀ W ∈ S, cost ≤ actionAtLevel ℓ.coupling ℓ.side (T.stage u).depth
        (Finset.univ \ thickening lumpRange (torusHotSites ℓ W)) W +
        ℓ.κ * ℓ.threshold ^ 2 * ((torusHotLumps ℓ W).card : ℝ)) :
    (markedSampleLaw T β u n).real {w | topField ℓ u n w ∈ S} ≤
      Real.exp ((Real.log 2 + 2 * ℓ.E + Cm) * (n : ℝ) ^ 4 - (T.stage u).coupling * cost) := by
  have hx0 : 0 ≤ (T.stage u).coupling := by linarith [hL.one_le_coupling]
  have h1 := lintegral_topField_le hPay hL (S.indicator 1) (measurable_one.indicator hSm)
    (Real.exp (-((T.stage u).coupling * cost))) (Real.exp_pos _).le
    (fun W => by
      by_cases hW : W ∈ S
      · rw [Set.indicator_of_mem hW, Pi.one_apply, one_mul]; apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr; linarith only [mul_le_mul_of_nonneg_left (hc W hW) hx0]
      · rw [Set.indicator_of_notMem hW, zero_mul]
        exact zero_le)
  have e1 : (fun w => S.indicator (1 : TorusField n → ENNReal) (topField ℓ u n w)) =
      (topField ℓ u n ⁻¹' S).indicator 1 := rfl
  have hmeas := hSm.preimage (MarkedSample.measurable_topField ℓ u n)
  rw [e1, lintegral_indicator_one hmeas, ← Real.exp_add, ← sub_eq_add_neg] at h1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
end Field
end YangMills.Construction.HullsInEveryVolume
