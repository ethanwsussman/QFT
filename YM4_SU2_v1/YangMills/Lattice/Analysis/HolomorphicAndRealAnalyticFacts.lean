import Mathlib
open Filter Set Metric MeasureTheory
open scoped NNReal
namespace YangMills.Construction.ComplexAnalysis
open Complex in
/-- Shift a Fourier integral through a rectangle. The two vertical sides
cancel by periodicity, for both the heat kernel and angular harmonics. -/
theorem integral_shift_of_periodic {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a b s : ℝ) (hp : ∀ z : ℂ,
    g (z + ((b - a : ℝ) : ℂ)) = g z) : (∫ t : ℝ in a..b, g t) = ∫ t : ℝ in a..b, g ((t : ℂ) + s * I) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g a ((b : ℂ) + s * I) hg.differentiableOn
  have side : (∫ y : ℝ in (0 : ℝ)..s, g ((b : ℂ) + y * I)) = ∫ y : ℝ in (0 : ℝ)..s, g ((a : ℂ) + y * I) := by
    refine intervalIntegral.integral_congr fun y _ => ?_; rw [← hp ((a : ℂ) + y * I), Complex.ofReal_sub]
    congr 1; ring
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_zero, zero_mul, neg_zero, add_zero, zero_add] at h
  rw [side, add_sub_cancel_right] at h; exact sub_eq_zero.mp h

end YangMills.Construction.ComplexAnalysis
