import YangMills.Moments.Correlations.CoordinatesOfTheGaussianChainProof
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Filter
namespace YangMills.Construction.MomentLaw
open TorusFields WeightedResponses
namespace ClosedFormAnnihilation
open RecursionLemmas
section LevelZero
variable {L : ℕ} [NeZero L]
private def IsWilsonResponse {u₀ : ℕ} (P : ColdResponse L u₀) : Prop :=
  ∀ (n : ℕ) [NeZero n] (y : TorusSite n) (W : TorusField n) (h : PlaquetteWeight n)
    (h' : PlaquetteWeight (fineSide L u₀ n)), HEq h h' → P n y W h' = siteResponse y W h
private theorem responseRemainder_eq (P : ColdResponse L 0) (hz : IsWilsonResponse P) (n : ℕ) [NeZero n]
    (y : TorusSite n) (h : PlaquetteWeight n) (W : TorusField n) : responseRemainder P n y h W = ∑ p ∈
    plaquettesIn Finset.univ, (vertexMultiplicity y p / 4 * (h p - blockMean L 0 n y h)) * plaquetteEnergyOf W p := by
  unfold responseRemainder
  rw [hz n y W h h HEq.rfl, hz n y W (constOneWeight n) (constOneWeight _) HEq.rfl]
  simp only [siteResponse, constOneWeight, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring
private theorem remainder_annihilates {u₀ : ℕ} (hu : u₀ = 0) (P : ColdResponse L u₀) (hz : IsWilsonResponse P)
    (n : ℕ) [NeZero n] (y : TorusSite n) (h : PlaquetteWeight (fineSide L u₀ n)) :
    AnnihilatesClosedForms (hessianAtIdentity (responseRemainder P n y h)) := by
  subst hu
  have e : responseRemainder P n y h = fun W => ∑ p ∈ plaquettesIn Finset.univ,
      (vertexMultiplicity y p / 4 * (h p - blockMean L 0 n y h)) * plaquetteEnergyOf W p :=
    funext (responseRemainder_eq P hz n y h)
  exact e.symm ▸ plaquetteSum_annihilates _
private theorem remainder_eq_zero {u₀ : ℕ} (hu : u₀ = 0) (P : ColdResponse L u₀) (hz : IsWilsonResponse P)
    (n : ℕ) [NeZero n] (y : TorusSite n) (h : PlaquetteWeight (fineSide L u₀ n)) (hh : ∀ p, IsPlaquetteAt L u₀ y p → h p = 0) :
    responseRemainder P n y h = fun _ => 0 := by
  subst hu; funext W
  rw [responseRemainder_eq P hz n y h W, blockMean_eq_zero_of_zero_on_support L 0 n y h hh]
  refine Finset.sum_eq_zero fun p hp => ?_; by_cases hc : vertexMultiplicity y p = 0
  · simp [hc]
  · rw [hh p (isPlaquetteAt_of_ne_zero_vertexMultiplicity y p hp hc)]; simp
end LevelZero
section Tower
variable {Λ : MomentParameters} (S : MomentPoint Λ)
private theorem remainder_properties
    (hM : ∀ (u n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ B : TorusBond n → ℝ, (∀ p, curl B p = 0) →
      ∀ p, curl (responseMap Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side u B) p = 0)
    (hS : ∀ (u n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ y : TorusSite n,
      AnnihilatesClosedForms (shareHessian Λ.stepParams.coupling Λ.stepParams.side u y)) :
    ∀ (t n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ (h : PlaquetteWeight
      (fineSide Λ.stepParams.side (S.tower.stage t).depth n)) (y : TorusSite n),
      AnnihilatesClosedForms (classicalRemainder S.tower S.resp t n h y) ∧
      ((∀ p, IsPlaquetteAt Λ.stepParams.side (S.tower.stage t).depth y p → h p = 0) →
        classicalRemainder S.tower S.resp t n h y = 0) := fun t => by
  induction t with
  | zero =>
    intro n _ _ h y; have hu := S.stage_depth 0
    have hz : IsWilsonResponse (S.resp 0).cold := S.cold_zero
    refine ⟨remainder_annihilates hu (S.resp 0).cold hz n y h, fun hh => ?_⟩
    show hessianAtIdentity (responseRemainder (S.resp 0).cold n y h) = 0
    rw [remainder_eq_zero hu (S.resp 0).cold hz n y h hh]
    funext b b'; simp [hessianAtIdentity, mixedDeriv]
  | succ t ih =>
    intro n _ hn h Y; have hn' := hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos Λ.stepParams.side))
    have recY := ih (n * Λ.stepParams.side) hn' h
    rw [classicalRemainder]; refine ⟨@fun B hB B' => ?_, ?_⟩
    · have hMB : ∀ p, curl (responseMap Λ.stepParams.coupling (S.tower.stage t).anchorRadius
          Λ.stepParams.side (S.tower.stage t).depth B) p = 0 := by
        rw [S.stage_anchorRadius t]; exact hM _ n hn B hB
      constructor <;> rw [bilinearEval_sum] <;> refine Finset.sum_eq_zero fun y _ => ?_
      · rw [bilinearEval_pullback, bilinearEval_smul_add, (hS _ _ hn' y _ hMB _).1,
          ((recY y).1 _ hMB _).1, mul_zero, add_zero]
      · rw [bilinearEval_pullback, bilinearEval_smul_add, (hS _ _ hn' y _ hMB _).2,
          ((recY y).1 _ hMB _).2, mul_zero, add_zero]
    · intro hh; funext c c'; refine Finset.sum_eq_zero fun y hy => ?_
      have hy' : ∀ p, IsPlaquetteAt Λ.stepParams.side (S.tower.stage t).depth y p → h p = 0 :=
        fun p hp => hh p (isPlaquetteAt_succ_of_mem_sitesInBlocks hy hp)
      rw [blockMean_eq_zero_of_zero_on_support Λ.stepParams.side (S.tower.stage t).depth (n * Λ.stepParams.side) y h hy',
        blockMean_eq_zero_of_zero_on_support Λ.stepParams.side ((S.tower.stage t).depth + 1) n Y h hh, (recY y).2 hy']
      simp [pullbackForm]
end Tower
end ClosedFormAnnihilation
-- Point
open ClosedFormAnnihilation RecursionLemmas in
theorem classicalFormsAnnihilateClosed (hSp : ClusterExpansionOfAStep.LevelShareSplits)
    (hS : ShareFamilies.LevelSharesFormCurvatureFamily) : classicalFormsAnnihilateClosedStatement := by
  unfold classicalFormsAnnihilateClosedStatement ForAllPoints
  refine forAllParameters_iff.mpr (eventually_momentConditions.mono fun Λ hΛ => ?_)
  have h64 : 64 ≤ Λ.table.n₀ := (by decide : 64 ≤ 4096).trans hΛ.table.n₀_ge
  have hM := fun (u n : ℕ) [NeZero n] (hn : Λ.table.n₀ ≤ n) => response_of_closed hΛ.table u n (h64.trans hn)
  refine ⟨fun _ => 0, 1, Λ.floor, one_pos, le_rfl, fun S t _ n _ hn y h => ?_⟩
  have hKS : ∀ (u n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ y : TorusSite n,
      AnnihilatesClosedForms (shareHessian Λ.stepParams.coupling Λ.stepParams.side u y) :=
    RecursionLemmas.shareHessian_annihilates hSp hS Λ.table hΛ.table hM
  obtain ⟨hKR, hzero⟩ := remainder_properties S (fun u m _ hm B hB => (hM u m hm B hB).1) hKS t n hn h y
  refine ⟨fun φ B => hKR _ (ResponseInTheExpansion.curl_latticeGradient φ) B, ?_, fun hh => ?_⟩
  · intro B hB B'; unfold classicalQuadratic
    rw [bilinearEval_smul_add, bilinearEval_smul_add, (hKS _ n hn y B hB B').1, (hKS _ n hn y B hB B').2,
      (hKR B hB B').1, (hKR B hB B').2]
    simp
  · unfold classicalQuadratic; rw [hzero hh, blockMean_eq_zero_of_zero_on_support Λ.stepParams.side _ n y h hh]
    funext b b'; simp
end YangMills.Construction.MomentLaw
