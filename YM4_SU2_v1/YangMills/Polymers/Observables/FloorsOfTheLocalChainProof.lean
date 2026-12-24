import Mathlib
open Filter
namespace YangMills.Construction.ResponseInTheExpansion.LocalChainFloorsAux
theorem eventually_mul_log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ k ≤ x ^ ε := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop k hε).const_mul_left K).eventuallyLE,
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
  exact (le_abs_self _).trans hx
theorem eventually_mul_rpow_le_rpow {a b : ℝ} (hab : a < b) (K : ℝ) : ∀ᶠ x : ℝ in atTop, K * x ^ a ≤ x ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.2 hab)).eventually (eventually_ge_atTop K)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  simpa only [← Real.rpow_add hx0, sub_add_cancel] using mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le a)
theorem eventually_mul_rpow_le_mul_rpow {a b : ℝ} (hab : a < b) (A : ℝ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, A * x ^ a ≤ C * x ^ b := by
  filter_upwards [eventually_mul_rpow_le_rpow hab (A / C)] with x hx
  rwa [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C] at hx

theorem eventually_log_polynomial_le_rpow (n : ℕ) {r s a : ℝ} (hr : r < a) (hs : s < a)
    (ha : 0 < a) (Q A B C : ℝ) : ∀ᶠ x : ℝ in atTop, Q + A * x ^ r + B * Real.log x ^ n + C * x ^ s ≤ x ^ a := by
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop (4 * Q),
    eventually_mul_rpow_le_rpow hr (4 * A), eventually_mul_log_pow_le_rpow n ha (4 * B),
    eventually_mul_rpow_le_rpow hs (4 * C)] with x hQ hA hB hC
  linarith

theorem eventually_mul_exp_neg_le_rpow_of_radius {a c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hM : 0 < M) (K p : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ R : ℝ, x ^ a ≤ M * (R + 1) → K * Real.exp (-(c * R)) ≤ x ^ (-p) := by
  have h := eventually_log_polynomial_le_rpow 1 ha ha ha ((|K| + c) * (M / c)) 0 ((M / c) * p) 0
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hl hx R hR
  have hlin : M / c * (|K| + c + p * Real.log x) ≤ x ^ a := by
    simp only [zero_mul, add_zero, pow_one] at hl; linarith
  have habs : |K| + c + p * Real.log x ≤ c * (R + 1) := by
    have hbound := hlin.trans hR
    rwa [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc, mul_le_mul_iff_right₀ hM, mul_comm _ c] at hbound
  have hK : K ≤ Real.exp |K| := by linarith [le_abs_self K, Real.add_one_le_exp |K|]
  calc K * Real.exp (-(c * R)) ≤ Real.exp |K| * Real.exp (-(c * R)) :=
        mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ = Real.exp (|K| + -(c * R)) := (Real.exp_add _ _).symm
    _ ≤ x ^ (-p) := by rw [Real.rpow_def_of_pos hx]; apply Real.exp_le_exp.mpr; linarith
end YangMills.Construction.ResponseInTheExpansion.LocalChainFloorsAux
