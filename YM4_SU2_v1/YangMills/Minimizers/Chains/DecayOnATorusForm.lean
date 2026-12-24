import YangMills.Foundations.Analysis.ExponentialPowerBounds
import YangMills.Minimizers.Chains.PropertiesOfTheColdChainForm
namespace YangMills.Construction.BlockAverages
noncomputable def torusDecayFactor (L : ℕ) (δ x : ℝ) : ℝ := max 1 ((x / (L : ℝ) ^ (1 / 640 : ℝ)) ^ 16000) * Real.exp (δ * x)
theorem torusDecayFactor_positive (L : ℕ) (δ x : ℝ) : 0 < torusDecayFactor L δ x :=
  by
    unfold torusDecayFactor
    generalize (16000 : ℕ) = n; exact mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (Real.exp_pos _)
theorem one_le_torusDecayFactor_of_nonneg (L : ℕ) {δ x : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) : 1 ≤ torusDecayFactor L δ x :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (mul_nonneg hδ hx))
theorem torusDecayFactor_mono_of_nonneg (L : ℕ) {δ x y : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    torusDecayFactor L δ x ≤ torusDecayFactor L δ y := by
  unfold torusDecayFactor; have hscale : 0 ≤ (L : ℝ) ^ (1 / 640 : ℝ) := by positivity
  refine mul_le_mul (max_le_max le_rfl ?_) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hδ))
    (Real.exp_pos _).le (zero_le_one.trans (le_max_left _ _))
  exact pow_le_pow_left₀ (div_nonneg hx hscale) (div_le_div_of_nonneg_right hxy hscale) _
theorem torusDecayFactor_le_exp_growth {L : ℕ} (hL : 1 ≤ L) {δ ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    torusDecayFactor L δ x ≤ max 1 ((16000 : ℕ).factorial / ε ^ 16000) * Real.exp ((δ + ε) * x) := by
  have hscale : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 640 : ℝ) := Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)
  unfold torusDecayFactor; rw [add_mul, Real.exp_add, mul_comm (Real.exp (δ * x)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ExponentialPowerBounds.max_one_pow_le_exp 16000 hε
    (div_nonneg hx (zero_le_one.trans hscale)) (div_le_self hx hscale)) (Real.exp_pos _).le

theorem torusDecayFactor_div_le_exp (L : ℕ) {δ x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    torusDecayFactor L δ x / torusDecayFactor L δ y ≤ Real.exp (δ * (x - y)) := by
  have hscale : 0 ≤ (L : ℝ) ^ (1 / 640 : ℝ) := by positivity
  have hp := pow_le_pow_left₀ (div_nonneg hx hscale) (div_le_div_of_nonneg_right hxy hscale) 16000
  unfold torusDecayFactor; generalize (16000 : ℕ) = n at hp ⊢
  rw [div_le_iff₀ (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (Real.exp_pos _))]
  have he : Real.exp (δ * (x - y)) * Real.exp (δ * y) = Real.exp (δ * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_left_comm (Real.exp (δ * (x - y))), he]
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl hp) (Real.exp_pos _).le

open Filter Topology in
private theorem decay_bound (p : ℕ) (w A : ℝ) {δ c ε : ℝ} (hc : δ < c) (hε : 0 < ε) : ∃ n : ℕ, ∀ r : ℕ, n ≤ r →
      A * Real.exp (-(c * r)) * (max 1 (((r : ℝ) / w) ^ p) * Real.exp (δ * r)) ≤ ε := by
  let D (x : ℝ) := max 1 ((x / w) ^ p) * Real.exp (δ * x)
  have hlim := ((ExponentialPowerBounds.tendsto_weighted_pow_mul_exp_neg p w hc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A
  rw [mul_zero] at hlim
  have hnat : Tendsto (fun r : ℕ => A * Real.exp (-(c * r)) * D r) atTop (𝓝 0) := hlim.congr fun r => by
    change A * (D r * Real.exp (-(c * r))) = _; rw [mul_comm (D r), mul_assoc]
  exact eventually_atTop.mp (hnat.eventually (ge_mem_nhds hε))

open Filter Topology in
theorem eventually_const_mul_exp_neg_mul_torusDecayFactor_le (L : ℕ) (A : ℝ) {δ c ε : ℝ}
    (hc : δ < c) (hε : 0 < ε) : ∃ n : ℕ, ∀ r : ℕ, n ≤ r → A * Real.exp (-(c * r)) * torusDecayFactor L δ r ≤ ε :=
  decay_bound 16000 ((L : ℝ) ^ (1 / 640 : ℝ)) A hc hε

def IsLargeCubicTorus (F : BlockFrame) : Prop := ∃ n : ℕ, 64 ≤ n ∧ ∀ i, F.extent i = n
end YangMills.Construction.BlockAverages
