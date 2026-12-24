import YangMills.Response.Observables.CardinalityOfTorusBalls
import YangMills.Response.Observables.WhatTheChainReadsIsBorel
import YangMills.Response.Observables.ProductsAlongTheChain
import YangMills.Response.Observables.TheChainIsALawProof
open MeasureTheory Filter
namespace YangMills.Construction.StateLaws
open TorusLumps TorusFields RenormalizationStepParameters StepReturn WeightedResponses ResponseInTheExpansion FreeEnergies
section Response
variable {ℓ : StepParameters}
lemma siteScore_nonneg {Ω : Type} {s : Ω → ℝ} (hs : ∀ w, 0 ≤ s w) {n : ℕ} (Y : Finset (TorusSite n))
    (ω : Y → Ω) (y : TorusSite n) : 0 ≤ siteScore s Y ω y := WeightedResponses.siteScore_nonneg_of_nonneg hs Y ω y
alias SharedEstimates.siteScore_nonneg := siteScore_nonneg
lemma sum_mul_sum_bond_ends {n : ℕ} [NeZero n] (h : TorusSite n → ℝ) (A : TorusBond n → ℝ) :
    ∑ Y : TorusSite n, h Y * ∑ i : Fin 4, (A (Y, i) + A (Y - unitStep n i, i)) =
      ∑ c : TorusBond n, (h c.1 + h (c.1 + unitStep n c.2)) * A c := by
  have e : ∀ i : Fin 4, ∑ Y : TorusSite n, h Y * A (Y - unitStep n i, i) =
      ∑ Y : TorusSite n, h (Y + unitStep n i) * A (Y, i) := fun i => by
    rw [← Equiv.sum_comp (Equiv.addRight (unitStep n i))]; exact Finset.sum_congr rfl fun Y _ => by simp
  rw [Fintype.sum_prod_type]
  calc ∑ Y : TorusSite n, h Y * ∑ i : Fin 4, (A (Y, i) + A (Y - unitStep n i, i))
      = ∑ Y : TorusSite n, ∑ i : Fin 4, h Y * A (Y, i) +
          ∑ Y : TorusSite n, ∑ i : Fin 4, h Y * A (Y - unitStep n i, i) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    _ = ∑ Y : TorusSite n, ∑ i : Fin 4, h Y * A (Y, i) +
          ∑ Y : TorusSite n, ∑ i : Fin 4, h (Y + unitStep n i) * A (Y, i) := by
        congr 1; rw [Finset.sum_comm]
        simp only [e]; rw [Finset.sum_comm]
    _ = ∑ Y : TorusSite n, ∑ i : Fin 4, (h Y + h (Y + unitStep n i)) * A (Y, i) := by
        simp only [add_mul, Finset.sum_add_distrib]
variable {T : StageTower ℓ}
lemma abs_fittedResponse_le (S : ScoredStageTower T) (F : FinePlaquetteFunction) (k n : ℕ) [NeZero n] {C₀ : ℝ}
    (hC : 0 ≤ C₀) (hs0 : ∀ w, 0 ≤ (S.setup k).score w) (q : StageState T k n)
    (hh : ∀ z, |centeredHullResponse (S.setup k).cold (S.setup k).hull n z q.1 q.2.1 q.2.2 (fineWeight F _)| ≤
      C₀ + siteScore (S.setup k).score q.2.1 q.2.2 z) :
    |fittedResponse S F k n q| ≤ (C₀ + 1) * ((functionSites ℓ.side F k n).card : ℝ) *
      meanSiteScore (S.setup k).score (functionSites ℓ.side F k n) q.2.1 q.2.2 := by
  unfold meanSiteScore
  have h1 : |fittedResponse S F k n q| ≤
      ∑ z ∈ functionSites ℓ.side F k n, (C₀ + siteScore (S.setup k).score q.2.1 q.2.2 z) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => hh z)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  have hS : 0 ≤ ∑ z ∈ functionSites ℓ.side F k n, siteScore (S.setup k).score q.2.1 q.2.2 z :=
    Finset.sum_nonneg fun z _ => siteScore_nonneg hs0 _ _ _
  rcases Nat.eq_zero_or_pos (functionSites ℓ.side F k n).card with h0 | h0
  · rw [Finset.card_eq_zero.mp h0] at h1 ⊢; simpa using h1
  · have hc : (0 : ℝ) < (functionSites ℓ.side F k n).card := by exact_mod_cast h0
    rw [mul_assoc, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, mul_add]; nlinarith
end Response
end YangMills.Construction.StateLaws
namespace YangMills.Construction.StateLaws
open TorusFields TorusLumps WeightedResponses RenormalizationStepParameters StepCosts FreeEnergies TransfersOffTheWalk
open ResponseInTheExpansion ClusterExpansionOfAStep
theorem mem_weightSupportSites_of_blockMean_ne_zero (L : ℕ) [NeZero L] : ∀ (t n : ℕ) [NeZero n] (y : TorusSite n)
    (h : PlaquetteWeight (fineSide L t n)), blockMean L t n y h ≠ 0 → y ∈ weightSupportSites L t n h := by
  intro t n _ y h hne
  simpa only [weightSupportSites, Finset.mem_filter, Finset.mem_univ, true_and] using
    WeightedResponses.exists_plaquette_of_blockMean_ne_zero t n y h hne
theorem supDist_unitStep_le_one {n : ℕ} [NeZero n] (c : TorusBond n) : supDist c.1 (c.1 + unitStep n c.2) ≤ 1 := by
  have h : unitStep n c.2 = siteOfInt (Pi.single c.2 1) := funext fun a => by
    if ha : a = c.2 then ?pos else simp [unitStep, siteOfInt, Pi.single_apply, ha]
    · subst ha; simp [unitStep, siteOfInt]
  refine h.symm ▸ supDist_add_siteOfInt_le _ _ _ fun a => ?_
  if ha : a = c.2 then ?positiveBranch100 else simp [Pi.single_apply, ha]
  · subst ha; simp
section Chain
variable {ℓ : StepParameters}
theorem continuous_curvatureObservable {m : ℕ} [NeZero m] (h : PlaquetteWeight m) :
    Continuous (curvatureObservable h) := by
  exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_plaquetteEnergy p.1 p.2.1 p.2.2)
theorem measurable_bottomField (s n : ℕ) : Measurable (bottomField ℓ s n) :=
  WeightedResponses.MarkedSample.measurable_bottomField ℓ s n
end Chain
theorem clusterRange_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (clusterRange x : ℝ) ≤ 2 * x := by
  have hroot : x ^ ((1 : ℝ) / 100) ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 : ℝ) / 100 ≤ 1)
  exact (clusterRange_le_two_mul_rpow_hundredth hx).trans (mul_le_mul_of_nonneg_left hroot (by norm_num))
end YangMills.Construction.StateLaws
