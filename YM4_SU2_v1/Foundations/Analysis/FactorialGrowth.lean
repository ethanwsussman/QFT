import Mathlib


namespace YangMills.Construction.FactorialGrowth

theorem scaled_pow_le (C V : ℝ) {d : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hd : 0 < d) (n p : ℕ) :
    (C * V * ((n : ℝ) / d) ^ p) ^ n ≤ (Real.exp p * C * d ^ (-(p : ℤ)) * V) ^ n * (n.factorial : ℝ) ^ p := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hnn := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
  have hexp : Real.exp (n : ℝ) ^ p = Real.exp (p : ℝ) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm]
  let A := C * d ^ (-(p : ℤ)) * V
  have hbase : C * V * ((n : ℝ) / d) ^ p = A * (n : ℝ) ^ p := by
    dsimp only [A]; rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  rw [hbase, mul_pow, ← pow_mul, Nat.mul_comm p n, pow_mul]
  calc _ ≤ A ^ n * (Real.exp (n : ℝ) * n.factorial) ^ p := by gcongr
       _ = _ := by
         rw [show Real.exp (p : ℝ) * C * d ^ (-(p : ℤ)) * V = Real.exp (p : ℝ) * A by
           dsimp only [A]; ring, mul_pow (Real.exp (p : ℝ)), mul_pow (Real.exp (n : ℝ)), hexp]
         ring

theorem truncated_zpow_neg (d : ℝ) (hd : 0 < d) (p : ℕ) : min d 1 ^ (-(p : ℤ)) = max 1 (d ^ (-(p : ℤ))) := by
  have hp : -(p : ℤ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
  rcases le_total d 1 with h | h
  · rw [min_eq_left h, max_eq_right (one_le_zpow_of_nonpos₀ hd h hp)]
  · rw [min_eq_right h, max_eq_left (zpow_le_one_of_nonpos₀ h hp), one_zpow]

end YangMills.Construction.FactorialGrowth
