import YangMills.Continuum.Spectrum.PropertiesOfThePlaneKernel

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open MeasureTheory Filter Topology Set
namespace YangMills.Construction.TwoPoints.EntireAngleContinuationProof
theorem eqOn_of_eventuallyEq_ofReal {U : Set ℂ} (hU : IsOpen U) (hpc : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {c : ℝ}
    (hc : (c : ℂ) ∈ U) (h : ∀ᶠ x : ℝ in 𝓝 c, f x = g x) : EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hpc hc ?_
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto c).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
  exact ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently
theorem eq_of_forall_ofReal_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, f x = g x) : f = g :=
  funext fun z => eqOn_of_eventuallyEq_ofReal isOpen_univ isPreconnected_univ hf.differentiableOn
    hg.differentiableOn (c := 0) (mem_univ _) (Eventually.of_forall h) (mem_univ z)
end YangMills.Construction.TwoPoints.EntireAngleContinuationProof

open Finset Filter Asymptotics
open scoped BigOperators Topology

namespace YangMills.Construction.TwoPoints

theorem PositiveDefinite.re_zero {f : ℝ → ℂ} (hf : PositiveDefinite f) : 0 ≤ (f 0).re := by
  simpa using (hf.gram_nonneg (ι := Unit) (fun _ => 0) (fun _ => 1))

def centeredDifference (h : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ := 2 * f s - f (s + h) - f (s - h)

theorem PositiveDefinite.centered {f : ℝ → ℂ} (hf : PositiveDefinite f) (a : ℝ) :
    PositiveDefinite (centeredDifference a f) := by
  constructor; intro ι i x c
  let x' (j : ι × Bool) := x j.1 + (if j.2 then a else 0)
  let c' (j : ι × Bool) := if j.2 then c j.1 else -c j.1
  have h := hf.gram_nonneg x' c'
  suffices he : (∑ p : ι × Bool, ∑ q : ι × Bool,
      (starRingEnd ℂ) (c' p) * c' q * f (x' q - x' p)) =
      ∑ p, ∑ q, (starRingEnd ℂ) (c p) * c q * centeredDifference a f (x q - x p) by rwa [he] at h
  rw [Fintype.sum_prod_type]; refine sum_congr rfl fun p _ => ?_
  simp only [Fintype.sum_bool, Fintype.sum_prod_type, ← sum_add_distrib]; refine sum_congr rfl fun q _ => ?_
  simp only [x', c', Bool.false_eq_true, if_true, if_false, add_zero, map_neg]
  rw [show x q + a - (x p + a) = x q - x p by ring,
    show x q + a - x p = (x q - x p) + a by ring,
    show x q - (x p + a) = (x q - x p) - a by ring]
  unfold centeredDifference; ring

private theorem centered_limit {g : ℂ → ℂ} {x : ℝ} (hg : AnalyticAt ℂ g (x : ℂ)) : Tendsto
    (fun s : ℝ => centeredDifference s (fun t : ℝ => g t) x / (s ^ 2 : ℝ)) (𝓝[≠] 0) (𝓝 (-deriv (deriv g) x)) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n g x / n.factorial)
  have h : Tendsto (fun z : ℂ => (g (x + z) - p.partialSum 3 z) / z ^ 2) (𝓝 0) (𝓝 0) := by
    apply IsLittleO.tendsto_div_nhds_zero; rw [← isLittleO_norm_right]; simp only [norm_pow]
    exact (hg.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3).trans_isLittleO
      (isLittleO_norm_pow_norm_pow (by decide : 2 < 3))
  have hu : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hv : Tendsto (fun s : ℝ => -(s : ℂ)) (𝓝[≠] 0) (𝓝 0) := by simpa using hu.neg
  have hl := ((h.comp hu).add (h.comp hv)).neg.sub_const (deriv (deriv g) x)
  simp only [add_zero, neg_zero, zero_sub] at hl; refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have h₂ : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  norm_num [centeredDifference, Function.comp_apply, p, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
    Finset.sum_range_succ, Nat.factorial, smul_eq_mul, h₂, sub_eq_add_neg]
  field_simp; ring

/-- A centered difference is a Gram form on two translates of the same list.
Passing to the limit preserves positivity and gives the negative second derivative. -/
theorem PositiveDefinite.neg_second {g : ℂ → ℂ} (hx : PositiveDefinite (fun t : ℝ => g t))
    (hg : ∀ t : ℝ, AnalyticAt ℂ g t) : PositiveDefinite (fun t : ℝ => -deriv (deriv g) t) := by
  constructor; intro ι _ x c
  have hl := tendsto_finsetSum (univ : Finset ι) fun i _ =>
    tendsto_finsetSum (univ : Finset ι) fun j _ =>
      (centered_limit (hg (x j - x i))).const_mul ((starRingEnd ℂ) (c i) * c j)
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hl)
  refine Eventually.of_forall fun s => ?_
  simp only [Function.comp_apply, ← mul_div_assoc, ← Finset.sum_div, Complex.div_ofReal_re]
  exact div_nonneg ((hx.centered s).gram_nonneg x c) (sq_nonneg s)

private theorem even_deriv_nonneg {g : ℂ → ℂ} (hg : ∀ t : ℝ, AnalyticAt ℂ g t)
    (hx : PositiveDefinite (fun t : ℝ => g t)) (n : ℕ) : 0 ≤ ((-1 : ℂ) ^ n * iteratedDeriv (2*n) g 0).re := by
  induction n generalizing g with
  | zero => simpa using hx.re_zero
  | succ n ih =>
    have h := ih (g := -deriv (deriv g)) (fun t => (hg t).deriv.deriv.neg) (hx.neg_second hg)
    rw [Nat.mul_succ, show 2*n+2 = 2*n+1+1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ', pow_succ]
    simpa only [iteratedDeriv_neg, mul_neg, mul_one, neg_mul] using h

theorem positiveDefinite_imaginaryAverage {g : ℂ → ℂ} {T a : ℝ}
    (hg : DifferentiableOn ℂ g {z | |z.im| < T}) (hx : PositiveDefinite (fun s : ℝ => g s))
    (ha : |a| < T) : 0 ≤ ((1 / 2 : ℂ) * (g (Complex.I * a) + g (-(Complex.I * a)))).re := by
  have han : ∀ t : ℝ, AnalyticAt ℂ g t := fun t =>
    hg.analyticOnNhd (isOpen_lt Complex.continuous_im.abs continuous_const) (t : ℂ)
      (by simpa using (abs_nonneg a).trans_lt ha)
  have hd : DifferentiableOn ℂ g (Metric.ball 0 T) := hg.mono fun z hz =>
    (Complex.abs_im_le_norm z).trans_lt (by simpa using hz)
  let z := Complex.I * a
  have hz : z ∈ Metric.ball (0 : ℂ) T := by simpa [z, norm_mul] using ha
  have hn : -z ∈ Metric.ball (0 : ℂ) T := by simpa using hz
  let H (n : ℕ) := (1/2 : ℂ) * ((n.factorial : ℂ)⁻¹ * (z^n * iteratedDeriv n g 0) +
      (n.factorial : ℂ)⁻¹ * ((-z)^n * iteratedDeriv n g 0))
  have hs : HasSum H ((1/2 : ℂ) * (g z + g (-z))) := by
    simpa only [H, sub_zero, smul_eq_mul] using ((Complex.hasSum_taylorSeries_on_ball hd hz).add
        (Complex.hasSum_taylorSeries_on_ball hd hn)).mul_left (1/2 : ℂ)
  apply (Complex.reCLM.hasSum hs).nonneg; intro n; change 0 ≤ (H n).re
  obtain ⟨k, heven | hodd⟩ := Nat.even_or_odd' n
  · have hPow : z^(2*k) = (-1:ℂ)^k * Complex.ofReal (a^(2*k)) := by
      dsimp only [z]; rw [pow_mul, mul_pow, Complex.I_sq, mul_pow, ← pow_mul, Complex.ofReal_pow]
    have he : H (2*k) = ↑(((2*k).factorial : ℝ)⁻¹ * a^(2*k)) * ((-1:ℂ)^k * iteratedDeriv (2*k) g 0) := by
      simp only [H, (even_two_mul k).neg_pow z, hPow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      ring
    rw [heven, he, Complex.re_ofReal_mul]
    exact mul_nonneg (mul_nonneg (by positivity) ((even_two_mul k).pow_nonneg a)) (even_deriv_nonneg han hx k)
  · suffices he : H (2*k+1) = 0 by rw [hodd, he, Complex.zero_re]
    simp only [H, (odd_two_mul_add_one k).neg_pow z]; ring

end YangMills.Construction.TwoPoints
