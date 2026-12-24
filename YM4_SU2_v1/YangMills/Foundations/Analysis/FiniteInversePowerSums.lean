import Mathlib


namespace YangMills.Construction.FiniteInversePowerSums

theorem rpow_neg_half_eq_inv_sqrt {u : ℝ} (hu : 0 < u) : u ^ (-(1 / 2) : ℝ) = (Real.sqrt u)⁻¹ := by
  rw [Real.rpow_neg hu.le, Real.sqrt_eq_rpow]

theorem rpow_neg_three_halves_eq_inv_mul_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2) : ℝ) = x⁻¹ * (Real.sqrt x)⁻¹ := by
  rw [show (-(3 / 2) : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add hx,
    Real.rpow_neg_one, rpow_neg_half_eq_inv_sqrt hx]

theorem sub_mul_rpow_le_rpow_sub_rpow {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / 2 * v ^ (-(3 / 2) : ℝ) ≤ u ^ (-(1 / 2) : ℝ) - v ^ (-(1 / 2) : ℝ) := by
  have hv := hu.trans_le huv
  rw [rpow_neg_three_halves_eq_inv_mul_inv_sqrt hv, rpow_neg_half_eq_inv_sqrt hu, rpow_neg_half_eq_inv_sqrt hv]
  -- Clearing denominators leaves the square of the difference of the roots.
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (Real.sqrt v - Real.sqrt u))
    (show 0 ≤ 2 * Real.sqrt v + Real.sqrt u by positivity),
    congrArg (· * Real.sqrt u) (Real.sq_sqrt hu.le),
    congrArg (· * Real.sqrt u) (Real.sq_sqrt hv.le),
    congrArg (· * Real.sqrt v) (Real.sq_sqrt hv.le)]
theorem sum_rpow_neg_three_halves_le {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A) (t : ℕ) : ∑ i ∈ Finset.range t,
    (A + lam * ((i : ℝ) + 1)) ^ (-(3 / 2) : ℝ) ≤ 2 / lam * (A ^ (-(1 / 2) : ℝ) - (A + lam * t) ^ (-(1 / 2) : ℝ)) := by
  have hsum := Finset.sum_range_sub' (fun i : ℕ => (A + lam * i) ^ (-(1 / 2) : ℝ)) t
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, mul_zero, add_zero] at hsum
  rw [← hsum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  have h := sub_mul_rpow_le_rpow_sub_rpow (by positivity : 0 < A + lam * i)
    (show A + lam * i ≤ A + lam * ((i : ℝ) + 1) by linarith)
  rw [show A + lam * ((i : ℝ) + 1) - (A + lam * i) = lam by ring] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith only [h]

theorem sum_rpow_le_of_linear_descent {x : ℕ → ℝ} {lam c₅ : ℝ} {t : ℕ} (hlam : 0 < lam) (hx : 0 < x t)
    (hc : 2 * c₅ ≤ x t) (hs : ∀ i ≤ t, lam * ((t : ℝ) - i) - c₅ ≤ x i - x t) :
    ∑ j ∈ Finset.range t, x j ^ (-(3 / 2) : ℝ) ≤ 6 / lam * x t ^ (-(1 / 2) : ℝ) := by
  -- Absorb the offset into the starting point of the comparison progression.
  -- The factor nine gives the desired factor three after taking square roots.
  let A := x t / 9
  have hA : 0 < A := by unfold A; positivity
  rw [← Finset.sum_range_reflect (fun j => x j ^ (-(3 / 2) : ℝ)) t]
  refine le_trans (b := ∑ i ∈ Finset.range t, (A + lam * ((i : ℝ) + 1)) ^ (-(3 / 2) : ℝ)) (Finset.sum_le_sum ?_) ?_
  · intro i hi; have hi' := Finset.mem_range.mp hi
    have h := hs (t - 1 - i) (by omega)
    rw [Nat.cast_sub (by omega : i ≤ t - 1), Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at h
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by unfold A; linarith) (by norm_num)
  refine (sum_rpow_neg_three_halves_le hlam hA t).trans ?_
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans ?_
  rw [rpow_neg_half_eq_inv_sqrt hA, rpow_neg_half_eq_inv_sqrt hx]; unfold A
  rw [Real.sqrt_div hx.le, show Real.sqrt 9 = 3 by norm_num, inv_div]; exact le_of_eq (by ring)

theorem mul_rpow_neg_reciprocal_le_of_pow_le {m : ℕ} (hm : 0 < m) {a x b : ℝ}
    (ha : 0 ≤ a) (hx : 0 < x) (hb : 0 < b) (h : (a / b) ^ m ≤ x) : a * x ^ (-(1 / (m : ℝ))) ≤ b := by
  have hr : a / b ≤ x ^ ((m : ℝ)⁻¹) := (Real.le_rpow_inv_iff_of_pos (div_nonneg ha hb.le) hx.le (Nat.cast_pos.2 hm)).2
      (by simpa only [Real.rpow_natCast] using h)
  rw [one_div, Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
  simpa only [mul_comm] using (div_le_iff₀ hb).1 hr

theorem mul_rpow_neg_half_le_quarter {x Cs lam : ℝ} (hCs : 0 ≤ Cs) (hlam : 0 < lam) (hx0 : 0 < x)
    (hx : (24 * Cs / lam) ^ 2 ≤ x) : Cs * (6 / lam * x ^ (-(1 / 2) : ℝ)) ≤ 1 / 4 := by
  have h : (Cs * (6 / lam) / (1 / 4)) ^ 2 ≤ x := by convert hx using 2 <;> ring
  simpa only [Nat.cast_ofNat, mul_assoc] using
    mul_rpow_neg_reciprocal_le_of_pow_le (m := 2) (by decide) (by positivity) hx0 (by norm_num) h

end YangMills.Construction.FiniteInversePowerSums
