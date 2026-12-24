import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace YangMills.Construction.WickMoments

variable {ι : Type} [Fintype ι]

def IsCenteredGaussian (C : ι → ι → ℝ) (μ : Measure (ι → ℝ)) : Prop := IsProbabilityMeasure μ ∧ ∀ t : ι → ℝ,
    ∫ ξ, Complex.exp (Complex.I * ((∑ i, t i * ξ i : ℝ) : ℂ)) ∂μ =
      Complex.exp ((-(1 / 2) * ∑ i, ∑ j, t i * C i j * t j : ℝ) : ℂ)
open Matrix in
theorem posSemidef_of_covariance {C : ι → ι → ℝ} (hs : ∀ i j, C i j = C j i)
    (hp : ∀ t : ι → ℝ, 0 ≤ ∑ i, ∑ j, t i * C i j * t j) : (Matrix.of C).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; simp [hs i j]
  · simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hp x

open Matrix in
theorem IsCenteredGaussian.map_toLp {C : Matrix ι ι ℝ} [DecidableEq ι] {μ : Measure (ι → ℝ)}
    (h : IsCenteredGaussian C μ) (hC : C.PosSemidef) : μ.map (WithLp.toLp 2) = multivariateGaussian 0 C := by
  haveI := h.1
  have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  apply Measure.ext_of_charFun; funext t
  rw [charFun_multivariateGaussian hC, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have hi (x : ι → ℝ) : inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ ι) t = ∑ i, t i * x i := by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [hi, mul_comm _ Complex.I, h.2]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]; congr 1
  have eq : t.ofLp ⬝ᵥ C *ᵥ t.ofLp = ∑ i, ∑ j, t i * C i j * t j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [eq]; push_cast; ring

end YangMills.Construction.WickMoments
