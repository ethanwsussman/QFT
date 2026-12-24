import YangMills.Moments.FreeEnergy.ExponentialMomentOfTheSizesProof
import YangMills.Moments.Correlations.MeanOfTheScoresOfTheCopies
import YangMills.Moments.Correlations.MeanScoresInALimitFieldProof


namespace YangMills.Construction.HullTrees
open TorusLumps TorusFields WeightedResponses StepSettings ResponseInTheExpansion
  RenormalizationStepParameters

theorem siteSize_scaled {ℓ : StepParameters} (T : StageTower ℓ) (c s₁ : ℝ) (u : ℕ) : ∀ (n : ℕ) [NeZero n]
    (w : MarkedSample ℓ u n) (z : TorusSite n), siteSize T (c * s₁) u n w z = c * siteSize T s₁ u n w z := by
  induction u with
  | zero => intros; simp [siteSize, siteScore, labelSize]
  | succ i ih =>
      intro n _ w z; simp only [siteSize_step, ih, mul_ite, mul_zero, mul_add, Finset.mul_sum]

end YangMills.Construction.HullTrees


namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory WeightedResponses TorusLumps RenormalizationStepParameters TorusFields FreeEnergies
  ClusterExpansionOfAStep

open SmallTorusCopies

theorem scoreMeanBound_holds (hSite : HullTrees.uniformSiteSizeMomentStatement) (hRet : responseReturnsStatement)
    (hTwo : MarkedChainFacts) : scoreMeanBoundStatement := by
  have hWide := HullTrees.hullFamily_has_response hSite hRet
  intro a ha; obtain ⟨L₀, rt₀, C₀, hrt, h⟩ := hWide a ha
  refine ⟨L₀, rt₀, C₀, hrt, fun L hodd hL Tb hTa hTL hD hcs hOn hrt' hC Kr => ?_⟩
  obtain ⟨y₀, hy₀⟩ := h L hodd hL Tb hTa hTL hD hcs hOn hrt' hC; refine ⟨max y₀ Tb.floorMin, fun y hy hR => ?_⟩
  have hfit := hD.fits y ((le_max_right _ _).trans hy)
  obtain ⟨K, hK, C₁, hC₁, hSites⟩ := hy₀ y ((le_max_left _ _).trans hy) hR.returns_at hR.wilson_expansion
  let s₀ := K.s₁; have hs₀ : 0 < s₀ := hK.s₁_pos hfit.a_ge
  intro P hP; let B := (|Kr.s₁| / s₀) ^ P * C₁ P
  have hB : 0 ≤ B := by dsimp [B]; positivity [hC₁ P]
  refine ⟨1 + 2 ^ P * (1 + B), le_add_of_nonneg_right (by positivity), ?_⟩
  intro T S β k m n _ f hKr hS hImage hn hN
  have hAt : HullTrees.HullChainAtLevel Tb y 1 β k m T k n :=
    ⟨⟨hN.trans_eq hn, hS.isCutoff_bottom, hS.marksMeasurable, hImage⟩, le_rfl,
      by simpa only [HullTrees.torusSideAtLevel, Nat.sub_self, fineSide] using hn⟩
  have hresp := hS.isAdmissible k le_rfl
  have hparams : (S.setup k).responseParams = Kr := (hS.params_eq k).trans hKr
  have hKrfit : Kr.Admissible (Tb.stepParameters y) := hparams ▸ hresp.params_admissible
  have hs := (hKrfit.s₁_pos hfit.a_ge).le
  have hscore : ∀ j ≤ k, (S.setup j).score = HullTrees.labelSize T Kr.s₁ j := fun j => by
    induction j with
    | zero => exact fun _ => funext hS.score_zero
    | succ j ih =>
        intro hj; rw [hS.score_succ j (by omega), hKr, ih (by omega)]; rfl
  obtain ⟨hprob, -⟩ := hTwo (Tb.stepParameters y) hfit hfit.depth_lt T hS.isCutoff_bottom hS.marksMeasurable β S.coeffs k n
  letI : IsProbabilityMeasure (markedSampleLaw T β k n) := hprob
  have scale (w : MarkedSample (Tb.stepParameters y) k n) (z : TorusSite n) :
      HullTrees.siteSize T Kr.s₁ k n w z = (Kr.s₁ / s₀) * HullTrees.siteSize T s₀ k n w z := by
    simpa only [div_mul_cancel₀ _ hs₀.ne'] using HullTrees.siteSize_scaled T (Kr.s₁ / s₀) s₀ k n w z
  have hSite' (z : TorusSite n) : Integrable (fun u => HullTrees.siteSize T Kr.s₁ k n u z ^ P)
    (markedSampleLaw T β k n) ∧ ∫ u, HullTrees.siteSize T Kr.s₁ k n u z ^ P ∂(markedSampleLaw T β k n) ≤ B := by
    obtain ⟨hInt, hBd⟩ := hSites β k m T k n hAt z P hP; simp_rw [scale, mul_pow]
    refine ⟨hInt.const_mul _, ?_⟩; unfold B
    rw [integral_const_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hBd (by positivity)
  have hmeas (z : TorusSite n) :
      AEStronglyMeasurable (fun w => HullTrees.siteSize T Kr.s₁ k n w z) (markedSampleLaw T β k n) := by
    simp_rw [scale]
    simpa only [pow_one] using ((hSites β k m T k n hAt z 1 le_rfl).1.const_mul (Kr.s₁ / s₀)).aestronglyMeasurable
  have hnonneg (z : TorusSite n) (u : MarkedSample (Tb.stepParameters y) k n) :
    0 ≤ HullTrees.siteSize T Kr.s₁ k n u z := MomentLaw.siteSize_nonneg T hs k n u z
  have hprod := MomentLaw.integrable_prod_means_and_integral_le
    (fun z u => HullTrees.siteSize T Kr.s₁ k n u z) hnonneg hmeas hP hB (fun z => (hSite' z).1) (fun z => (hSite' z).2)
    (fun i => functionSites (Tb.stepParameters y).side (f i) k n)
  simpa only [scoreMeanOver, meanSiteScore, hscore k le_rfl, HullTrees.siteSize] using hprod

end YangMills.Construction.ResponseInTheExpansion
