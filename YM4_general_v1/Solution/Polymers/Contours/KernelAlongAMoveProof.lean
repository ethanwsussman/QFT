import Solution.Polymers.Contours.JetsOfAMarkedFamilyProof  import Solution.Polymers.Chains.SecondVariationOfTheWilsonActionProof  import Solution.Polymers.Contours.StatesOfGivenShapes  set_option autoImplicit false
namespace YangMills.Construction  open scoped Quaternion Nat  open MeasureTheory  namespace KernelCumulants
theorem norm_iteratedFDeriv_exp_zero_le {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [Algebra ℚ 𝔸] [CompleteSpace 𝔸] {i : ℕ} (hi : 1 ≤ i) : ‖iteratedFDeriv ℝ i (NormedSpace.exp : 𝔸 → 𝔸) 0‖ ≤ 1 := ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => by
  rw [(NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℝ) (𝔸 := 𝔸)).iteratedFDeriv_eq_sum_of_completeSpace, one_mul]; have hp (v : Fin i → 𝔸) : ‖NormedSpace.expSeries ℝ 𝔸 i v‖ ≤ (i ! : ℝ)⁻¹ * ∏ l, ‖v l‖ := by have hn : ‖NormedSpace.expSeries ℝ 𝔸 i‖ ≤ (i ! : ℝ)⁻¹ := (by unfold NormedSpace.expSeries; have := ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos (𝕜 := ℝ) (A := 𝔸) (n := i) hi; refine (norm_smul_le ((i ! : ℝ)⁻¹) (ContinuousMultilinearMap.mkPiAlgebraFin ℝ i 𝔸)).trans ?_; rw [norm_inv, Real.norm_natCast]; exact le_of_le_of_eq (b := (i ! : ℝ)⁻¹ * 1) (by gcongr) (mul_one _)); refine ((NormedSpace.expSeries ℝ 𝔸 i).le_opNorm v).trans ?_; gcongr
  exact (norm_sum_le_of_le (Finset.univ : Finset (Equiv.Perm (Fin i))) (n := fun _ => (i ! : ℝ)⁻¹ * ∏ l, ‖m l‖) (fun σ _ => (hp (fun l => m (σ l))).trans_eq (congrArg ((i ! : ℝ)⁻¹ * ·) (Equiv.prod_comp σ fun l => ‖m l‖)))).trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; have : (i ! : ℝ) ≠ 0 := (by exact_mod_cast i.factorial_ne_zero); field_simp)
theorem factorial_le_two_pow {i : ℕ} (hi : i ≤ 3) : (i.factorial : ℝ) ≤ 2 ^ i := by
  interval_cases i <;> norm_num [Nat.factorial]
-- Through order three the derivative norms of log at one are 0, 1, 1, 2.
theorem log_bound {k : ℕ} (hk : 1 ≤ k) (hk3 : k ≤ 3) {a : ℝ} (ha : 0 ≤ a) : k ! * (∑ i ∈ Finset.range (k + 1), ‖iteratedFDerivWithin ℝ i Real.log (Set.Ioi 0) 1‖) * (18 * a) ^ k ≤ (60 * a) ^ k := by
  rw [mul_pow, mul_pow, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp_rw [(fun (i : ℕ) => show ‖iteratedFDerivWithin ℝ i Real.log (Set.Ioi 0) 1‖ = if i = 0 then (0 : ℝ) else ((i - 1).factorial : ℝ) by
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (Set.mem_Ioi.mpr zero_lt_one), norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    cases i with
    | zero => simp
    | succ i =>
      rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv]; simp [norm_mul, norm_pow])]
  interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.factorial]
