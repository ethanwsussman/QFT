import Mathlib.Analysis.Calculus.ContDiff.Operations  import Mathlib.Analysis.SpecialFunctions.Pow.Real  import Mathlib.Analysis.SpecialFunctions.Exp  import Mathlib.Tactic.Linarith  import Mathlib.Tactic.NormNum  import Mathlib.Tactic.Ring
/-! Scale conversion for derivatives through order three. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.ResponseStage
theorem force_price_scale {m : ℕ} {x D C B r : ℝ} (hx : 1 ≤ x) (hD : 0 ≤ D) (hC : 0 ≤ C) (hB : 0 ≤ B) (hr : 0 < r) : D * (B / r^m + B^(1-(m:ℝ)/4) * ((3:ℝ)^4*(x*C))^((m:ℝ)/4)) ≤ (D * (B / r^m + B^(1-(m:ℝ)/4) * ((3:ℝ)^4*C)^((m:ℝ)/4))) * x^((m:ℝ)/4) := by have hx' := zero_le_one.trans hx; rw [show (3:ℝ)^4*(x*C) = 3^4*C*x by ring,Real.mul_rpow (by positivity) hx', mul_assoc D,add_mul,←mul_assoc (B^(1-(m:ℝ)/4))]; exact mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx (by positivity))) _) hD
end YangMills.GaugeGroups.SimpleModel.RG.ResponseStage  /-! Recover spatial decay from an interpolated size estimate and the original fast spatial bound. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.ResponseStage.ForcePort
theorem combine {x y D C A r : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hD : 0 ≤ D) (hC : 0 ≤ C) (hr : 0 ≤ r) (hslow : x*A ≤ y*y*D) (hfast : A ≤ x*(C*Real.exp (-(15*r)))) : A ≤ y * (D+C) * Real.exp (-(4*r)) := by
  have hx' := zero_lt_one.trans_le hx; have hy' := zero_le_one.trans hy; by_cases hb : y ≤ x * Real.exp (-(4*r))
  · refine le_of_mul_le_mul_left (hslow.trans ?_) hx'
    calc
      _ ≤ y*(x*Real.exp (-(4*r)))*(D+C) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb hy') (le_add_of_nonneg_right hC) hD (by positivity)
      _ = _ := by ring
  refine hfast.trans ?_
  calc
    _ ≤ x*((D+C)*(Real.exp (-(4*r))*Real.exp (-(4*r)))) := by rw [←Real.exp_add]; exact mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_left hD) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)) hx'.le
    _ = (x*Real.exp (-(4*r)))*((D+C)*Real.exp (-(4*r))) := by ring
    _ ≤ y*((D+C)*Real.exp (-(4*r))) := mul_le_mul_of_nonneg_right (le_of_not_ge hb) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm
