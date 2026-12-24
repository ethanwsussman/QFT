import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral


namespace YangMills.Construction.LaplacePowerMoments
open MeasureTheory Set

theorem exp_neg_mul_Ioi (a : ℝ) (ha : 0 < a) (b : ℝ) : IntegrableOn (fun x : ℝ => Real.exp (-(a * x))) (Ioi b) ∧
      ∫ x in Ioi b, Real.exp (-(a * x)) = Real.exp (-(a * b)) / a := by
  refine ⟨by simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) b, ?_⟩
  simpa only [neg_mul, neg_div_neg_eq] using integral_exp_mul_Ioi (neg_lt_zero.mpr ha) b

theorem pow_mul_exp_neg_mul (a : ℝ) (ha : 0 < a) (n : ℕ) : IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-(a * x)))
    (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(a * x)) = (n.factorial : ℝ) / a ^ (n + 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := a)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos ha
  refine ⟨by simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using h, ?_⟩
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := a) (by positivity) ha
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast, one_div] at h
  rw [inv_pow, mul_comm ((a ^ n.succ)⁻¹)] at h
  simpa only [Real.rpow_natCast, Nat.succ_eq_add_one, div_eq_mul_inv] using h

theorem rpow_substitution (a : ℝ) (ha : 0 < a) (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    IntegrableOn (fun x : ℝ => x ^ (p * ((n : ℝ) + 1) - 1) * Real.exp (-(a * x ^ p))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ (p * ((n : ℝ) + 1) - 1) * Real.exp (-(a * x ^ p)) =
        (n.factorial : ℝ) / (|p| * a ^ (n + 1)) := by
  let f (x : ℝ) := x ^ n * Real.exp (-(a * x))
  let g (x : ℝ) := x ^ (p * ((n : ℝ) + 1) - 1) * Real.exp (-(a * x ^ p))
  have hgf (x : ℝ) (hx : x ∈ Ioi 0) : x ^ (p - 1) • f (x ^ p) = g x := by
    have hx' : 0 < x := hx
    simp only [f, g, smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hx'.le, ← Real.rpow_add hx']
    rw [show p - 1 + p * (n : ℝ) = p * ((n : ℝ) + 1) - 1 by ring]
  obtain ⟨hint, hval⟩ := pow_mul_exp_neg_mul a ha n; change IntegrableOn g (Ioi 0) ∧ _
  refine ⟨((integrableOn_Ioi_comp_rpow_iff' f hp).2 hint).congr_fun hgf measurableSet_Ioi, ?_⟩
  have hcomp := integral_comp_rpow_Ioi f hp; simp only [mul_smul] at hcomp
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => congrArg (|p| • ·) (hgf x hx))] at hcomp
  simp only [smul_eq_mul, integral_const_mul] at hcomp; change (∫ x in Ioi (0 : ℝ), g x) = _
  rwa [div_mul_eq_div_div_swap, eq_div_iff (abs_pos.mpr hp).ne', mul_comm, hcomp]

end YangMills.Construction.LaplacePowerMoments
