import Solution.Polymers.Observables.CurvatureOnTheBareTorus  import Solution.Polymers.Defects.CostOnWholeCellsIsTheLeastAction  set_option autoImplicit false
namespace YangMills.Construction.ResponseInTheExpansion  open YangMills.Construction.WeightedResponses YangMills.Construction.TorusFields  variable {n : ℕ} [NeZero n]
noncomputable def meanSiteScore {Ω : Type} (s : Ω → ℝ) (B Y : Finset (TorusSite n)) (ω : Y → Ω) : ℝ := 1 + (B.card : ℝ)⁻¹ * ∑ y ∈ B, siteScore s Y ω y
omit [NeZero n] in
theorem one_le_meanSiteScore_of_nonneg {Ω : Type} {s : Ω → ℝ} (hs : ∀ w, 0 ≤ s w) (B Y : Finset (TorusSite n)) (ω : Y → Ω) : 1 ≤ meanSiteScore s B Y ω := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun y _ => WeightedResponses.siteScore_nonneg_of_nonneg hs Y ω y))
open Classical in
noncomputable def weightSupportSites (L t : ℕ) [NeZero L] (n : ℕ) [NeZero n] (h : PlaquetteWeight (fineSide L t n)) : Finset (TorusSite n) := Finset.univ.filter fun y => ∃ p, IsPlaquetteAt L t y p ∧ h p ≠ 0
