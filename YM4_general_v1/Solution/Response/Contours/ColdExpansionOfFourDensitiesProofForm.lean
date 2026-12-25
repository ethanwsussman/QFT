import Solution.Polymers.Bounds.ReferenceAtParameters  import Solution.Response.Contours.NumbersOfTheStepAreFiniteProof  import Solution.Response.Coupling.DensityOfTheStepOnTwoToriAtParametersProof  import Solution.Response.Observables.SubtractingACurvatureFamily  set_option autoImplicit false
namespace YangMills.Construction.TorusLumps.DensityExpansion  open YangMills.Construction.TorusLumps
-- Weight
theorem weight_eq_expansionWeight (ℓ : StepParameters) (m : ℕ) : ℓ.weight m = expansionWeight ℓ.rt ℓ.n₁ m := by simp only [StepParameters.weight, StepParameters.weightRate, expansionWeight]
attribute [local irreducible] StepParameters.weight expansionWeight
theorem exp_le_weightGrowthSup_div (ℓ : StepParameters) (hrt : 0 < ℓ.rt) (hn : 0 < ℓ.n₁) (m : ℕ) (κ : ℝ) (hκ : 2 * (ℓ.rt / 2 ^ 10) ≤ κ) : Real.exp (-(κ * m)) ≤ weightGrowthSup ℓ.rt ℓ.n₁ / ℓ.weight m := by obtain ⟨_, _, _, bound, _⟩ := PotentialSums.potentialSumsFinite ℓ.rt ℓ.n₁ hrt hn; have hpos := WilsonExpansion.weight_pos ℓ m; rw [le_div_iff₀ hpos, mul_comm, weight_eq_expansionWeight]; rw [weight_eq_expansionWeight] at hpos; refine le_trans (mul_le_mul_of_nonneg_left ?_ hpos.le) (bound m); rw [Real.exp_le_exp, neg_le_neg_iff]; exact mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)
variable {ℓ : StepParameters}
theorem mul_exp_bound (hf : ℓ.Admissible) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 2 * (ℓ.rt / 2 ^ 10) ≤ κ) (m : ℕ) : B * Real.exp (-(κ * m)) ≤ weightGrowthSup ℓ.rt ℓ.n₁ * B / ℓ.weight m := by rw [mul_comm _ B, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (exp_le_weightGrowthSup_div ℓ hf.rt_pos hf.n₁_pos m κ hκ) hB
-- Main
