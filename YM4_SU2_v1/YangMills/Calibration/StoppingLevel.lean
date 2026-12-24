import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace YangMills.ReferenceCalibration
set_option maxRecDepth 2048 in

/-- Round the terminal value minus the descent error down to a power of L^92.
At this predetermined distance from the endpoint, the total drift costs at most B · u. -/
theorem exists_reference_scale {L K : ℕ} {x : ℕ → ℝ} {B c : ℝ} (hL : 1 < L) (hB : 0 ≤ B)
    (htop : 1 ≤ x K - c) (hinit : x 0 < ((L : ℝ) ^ K) ^ 92) (hlo : ∀ k ≤ K, x K - c ≤ x k)
    (hstep : ∀ k ≤ K, |x K - x k| ≤ B * ((K - k : ℕ) : ℝ)) :
    ∃ u ≤ K, let q := ((L : ℝ) ^ u) ^ 92
      q ≤ x (K-u) ∧ x (K-u) ≤ ((L:ℝ)^92 + |c| + B) * q := by
  have h : 1 < (L:ℝ)^92 := one_lt_pow₀ (by exact_mod_cast hL) (by decide)
  obtain ⟨u,hu,hu'⟩ := exists_nat_pow_near htop h; rw [pow_right_comm] at hinit
  have hK := ((pow_lt_pow_iff_right₀ h).mp (hu.trans_lt ((hlo 0 (Nat.zero_le _)).trans_lt hinit))).le
  refine ⟨u,hK,?_⟩; dsimp only; rw [pow_right_comm]
  refine ⟨hu.trans (hlo _ (Nat.sub_le ..)),?_⟩
  have hd := (abs_le.mp (hstep (K-u) (Nat.sub_le ..))).1; rw [Nat.sub_sub_self hK] at hd
  rw [pow_succ'] at hu'
  have hp : (u:ℝ) ≤ ((L:ℝ)^92)^u := by
    exact_mod_cast (Nat.lt_pow_self (n:=u) (one_lt_pow₀ hL (by decide : 92 ≠ 0))).le
  linarith only [hd, hu', le_abs_self c, mul_le_mul_of_nonneg_left hp hB,
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=u) h.le) (abs_nonneg c)]

end YangMills.ReferenceCalibration
