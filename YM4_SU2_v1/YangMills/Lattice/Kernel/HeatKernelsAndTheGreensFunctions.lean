import YangMills.Lattice.Kernel.KernelsAndAbbreviationsInFourDimensions
import YangMills.Foundations.Analysis.LaplacePowerMoments
import YangMills.Lattice.Analysis.FiniteProductEstimates
import YangMills.Foundations.Analysis.LatticeSums
noncomputable section
namespace YangMills.Construction.FreeKernel
open Complex LatticeKernel MeasureTheory
theorem hasDerivAt_gaussianHeatKernel {t : ℝ} (ht : 0 < t) (ξ : ℝ) : HasDerivAt (LatticeKernel.gaussianHeatKernel t)
      (LatticeKernel.gaussianHeatKernel t ξ * (-ξ / (2 * t))) ξ := by
  have h := ((hasDerivAt_pow 2 ξ).neg.div_const (4 * t)).exp.div_const (Real.sqrt (4 * Real.pi * t))
  refine h.congr_deriv ?_; simp only [LatticeKernel.gaussianHeatKernel, Pi.neg_apply]
  field_simp; ring
theorem deriv_gaussianHeatKernel {t : ℝ} (ht : 0 < t) :
    deriv (LatticeKernel.gaussianHeatKernel t) = fun ξ => LatticeKernel.gaussianHeatKernel t ξ * (-ξ / (2 * t)) :=
  funext fun ξ => (hasDerivAt_gaussianHeatKernel ht ξ).deriv
theorem gaussianHeatKernelDeriv_two {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    iteratedDeriv 2 (LatticeKernel.gaussianHeatKernel t) ξ =
      LatticeKernel.gaussianHeatKernel t ξ * (ξ ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_gaussianHeatKernel ht]
  have h1 : HasDerivAt (fun x : ℝ => -x / (2 * t)) (-1 / (2 * t)) ξ := ((hasDerivAt_id ξ).neg).div_const (2 * t)
  change deriv (LatticeKernel.gaussianHeatKernel t * (fun x : ℝ => -x / (2 * t))) ξ = _
  rw [((hasDerivAt_gaussianHeatKernel ht ξ).mul h1).deriv]; field_simp; ring

namespace Comparison
private lemma symbol_error (x : ℝ) : laplacianSymbol x ≤ x ^ 2 ∧ x ^ 2 - laplacianSymbol x ≤ |x| ^ 4 := by
  constructor
  · unfold laplacianSymbol; linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have h : x ^ 2 - laplacianSymbol x = 4 * (x / 2 - Real.sin (x / 2)) * (x / 2 + Real.sin (x / 2)) := by
    rw [laplacianSymbol_eq_four_sin_sq]; ring
  refine h.symm ▸ (le_abs_self _).trans ?_; rw [abs_mul, abs_mul, Nat.abs_ofNat]
  have h₁ := Real.abs_sub_sin_le (x / 2)
  have h₂ := (abs_add_le (x / 2) (Real.sin (x / 2))).trans (add_le_add le_rfl Real.abs_sin_le_abs)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 4)) h₂
    (by positivity) (by positivity)).trans ?_
  rw [abs_div, Nat.abs_ofNat]; linarith [show 0 ≤ |x| ^ 4 by positivity]

/-- Remove the half-Laplacian term from one-sided differences, making them centered. -/
def offset : DiffKind → ℂ
  | .forward => 1 / 2
  | .backward => -1 / 2
  | _ => 0

private lemma centered_error (a : DiffKind) (x : ℝ) : ‖diffMultiplier a x - offset a * diffMultiplier .laplacian x -
      (I * (x : ℂ)) ^ diffOrder a‖ ≤ |x| ^ (diffOrder a + 2) := by
  have h : ‖(Real.sin x : ℂ) * I - I * (x : ℂ)‖ ≤ |x| ^ 3 := by
    rw [mul_comm I, ← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm]
    linarith [Real.abs_sub_sin_le x, show 0 ≤ |x| ^ 3 by positivity]
  cases a
  case identity => simp [diffMultiplier, offset, diffOrder, sq_nonneg]
  case laplacian =>
    simp only [diffMultiplier, offset, diffOrder, zero_mul, sub_zero, mul_pow, I_sq]
    rw [show -(laplacianSymbol x : ℂ) - -1 * (x : ℂ) ^ 2 = ((x ^ 2 - laplacianSymbol x : ℝ) : ℂ)
      by push_cast; ring, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (symbol_error x).1)]
    exact (symbol_error x).2
  all_goals
    refine le_trans ?_ h; apply le_of_eq
    apply congrArg (fun z : ℂ => ‖z‖)
    simp only [diffMultiplier, offset, laplacianSymbol, diffOrder, pow_one, mul_comm I,
      ← neg_mul, exp_mul_I, cos_neg, sin_neg]
    push_cast; ring

private lemma exp_error {x t : ℝ} (ht : 0 < t) :
    ‖(Real.exp (-t * laplacianSymbol x) : ℂ) - (Real.exp (-t * x ^ 2) : ℂ)‖ ≤
      t * |x| ^ 4 * Real.exp (-t * laplacianSymbol x) := by
  obtain ⟨hl, hu⟩ := symbol_error x
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr ht.le))
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
  have hb := Real.add_one_le_exp (-t * x ^ 2 - (-t * laplacianSymbol x))
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hb
  linarith only [hb, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ht.le)
    (Real.exp_pos (-t * laplacianSymbol x)).le]

def integrand (a : DiffKind) (t : ℝ) (j : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (I * (j : ℂ) * (x : ℂ)) * diffMultiplier a x * (Real.exp (-t * laplacianSymbol x) : ℂ)

def centered (a : DiffKind) (t : ℝ) (j : ℤ) (x : ℝ) : ℂ := integrand a t j x - offset a * integrand .laplacian t j x

private lemma integrand_error (a : DiffKind) {t : ℝ} (ht : 0 < t) (j : ℤ) (x : ℝ) :
    ‖(Set.Ioc (-Real.pi) Real.pi).indicator (centered a t j) x - gaussFourierIntegrand (diffOrder a) t j x‖ ≤
      (|x| ^ (diffOrder a + 2) + t * |x| ^ (diffOrder a + 4)) * Real.exp (-(4 / Real.pi ^ 2) * t * x ^ 2) := by
  by_cases hx : x ∈ Set.Ioc (-Real.pi) Real.pi
  · rw [Set.indicator_of_mem hx]
    have hx' := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hx.1.le, hx.2⟩)
    have hω : 4 / Real.pi ^ 2 * x ^ 2 ≤ laplacianSymbol x := by unfold laplacianSymbol; linear_combination 2 * hx'
    let z := Complex.exp (I * (j : ℂ) * (x : ℂ)); have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
    let d := (I * (x : ℂ)) ^ diffOrder a
    let m := diffMultiplier a x - offset a * diffMultiplier .laplacian x
    let E : ℂ := Real.exp (-t * laplacianSymbol x); let G : ℂ := Real.exp (-t * x ^ 2)
    have e : centered a t j x - gaussFourierIntegrand (diffOrder a) t j x = z * ((m - d) * E + d * (E - G)) := by
      simp only [centered, integrand, gaussFourierIntegrand, z, m, d, E, G, Complex.ofReal_intCast]; ring
    rw [e, norm_mul, hz, one_mul]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, show ‖d‖ = |x| ^ diffOrder a by simp [d],
      show ‖E‖ = Real.exp (-t * laplacianSymbol x) by unfold E; rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]]
    refine (add_le_add (mul_le_mul_of_nonneg_right (centered_error a x)
      (Real.exp_pos (-t * laplacianSymbol x)).le) (mul_le_mul_of_nonneg_left
      (exp_error (x := x) ht) (by positivity : 0 ≤ |x| ^ diffOrder a))).trans ?_
    calc _ = (|x| ^ (diffOrder a + 2) + t * |x| ^ (diffOrder a + 4)) *
          Real.exp (-t * laplacianSymbol x) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hω ht.le])
  · rw [Set.indicator_of_notMem hx, zero_sub, norm_neg, norm_gaussFourierIntegrand]
    have hx' : 1 ≤ |x| := by
      by_contra! h
      exact hx ⟨by linarith [(abs_lt.mp h).1, Real.pi_gt_three], by linarith [(abs_lt.mp h).2, Real.pi_gt_three]⟩
    refine mul_le_mul ((pow_le_pow_right₀ hx' (Nat.le_add_right _ 2)).trans
      (le_add_of_nonneg_right (by positivity))) (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
    have h : 4 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ t * x ^ 2 by positivity)]

def profile (d : ℕ) (x : ℝ) : ℝ := (|x| ^ (d + 2) + |x| ^ (d + 4)) * Real.exp (-(4 / Real.pi ^ 2) * x ^ 2)

private lemma profile_integrable (d : ℕ) : Integrable (profile d) := by
  have hp : 0 < 4 / Real.pi ^ 2 := by positivity
  unfold profile; simp only [add_mul]
  exact (integrable_abs_pow_mul_exp_neg_mul_sq hp (d + 2)).add (integrable_abs_pow_mul_exp_neg_mul_sq hp (d + 4))

private lemma continuous_integrand (t : ℝ) (j : ℤ) (b : DiffKind) : Continuous (integrand b t j) := by
  have hd : Continuous fun x => diffMultiplier b x := by
    cases b <;> simp only [diffMultiplier, laplacianSymbol] <;> fun_prop
  exact (Continuous.mul (by fun_prop) hd).mul (continuous_heatSymbolFactor t)

private lemma centered_integral (a : DiffKind) (t : ℝ) (j : ℤ) :
    diffOp a (discreteHeatKernel t) j - offset a * diffOp .laplacian (discreteHeatKernel t) j =
      (1 / (2 * (Real.pi : ℂ))) * ∫ x, (Set.Ioc (-Real.pi) Real.pi).indicator (centered a t j) x := by
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  unfold centered
  rw [intervalIntegral.integral_sub ((continuous_integrand t j a).intervalIntegrable _ _)
    (((continuous_integrand t j .laplacian).const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    diffOp_discreteHeatKernel, diffOp_discreteHeatKernel]
  unfold integrand; ring

lemma unweighted (a : DiffKind) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (e : t * s ^ 2 = 1) (j : ℤ) :
    ‖diffOp a (discreteHeatKernel t) j - offset a * diffOp .laplacian (discreteHeatKernel t) j -
      ((iteratedDeriv (diffOrder a) (gaussianHeatKernel t) (j : ℝ) : ℝ) : ℂ)‖ ≤
      (∫ x, profile (diffOrder a) x) * s ^ (diffOrder a + 3) := by
  let d := diffOrder a
  let f := (Set.Ioc (-Real.pi) Real.pi).indicator (centered a t j)
  have hi : Integrable f := by
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (((continuous_integrand t j a).sub ((continuous_integrand t j .laplacian).const_mul _)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [centered_integral, iteratedDeriv_gaussianHeatKernel_eq_fourierIntegral ht, ← mul_sub,
    ← integral_sub hi (integrable_gaussFourierIntegrand ht _ _), norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) norm_inv_two_pi_le_one).trans ?_
  have hg := ((profile_integrable d).comp_div hs.ne').const_mul (s ^ (d + 2))
  refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun x =>
    (integrand_error a ht j x).trans ?_)).trans_eq ?_
  · unfold profile; have ht' : t = (s ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left e
    rw [abs_div, abs_of_pos hs, div_pow, div_pow, div_pow, ht']
    apply le_of_eq
    have he : -(4 / Real.pi ^ 2) * (s ^ 2)⁻¹ * x ^ 2 = -(4 / Real.pi ^ 2) * (x ^ 2 / s ^ 2) := by ring
    rw [he]; unfold d; simp only [pow_add]; field_simp <;> ring
  · rw [integral_const_mul, Measure.integral_comp_div (profile d) s, abs_of_pos hs, smul_eq_mul]
    unfold d; ring

lemma gaussianHeatKernel_rescale {t : ℝ} (ht : 0 < t) :
    gaussianHeatKernel t = fun ξ => (Real.sqrt t)⁻¹ * gaussianHeatKernel 1 ((Real.sqrt t)⁻¹ * ξ) := by
  funext ξ
  have hq : Real.sqrt (4 * Real.pi * t) = Real.sqrt (4 * Real.pi) * Real.sqrt t := Real.sqrt_mul (by positivity) t
  have hexp : -ξ ^ 2 / (4 * t) = -((Real.sqrt t)⁻¹ * ξ) ^ 2 / (4 * 1) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt ht.le]; field_simp
  unfold gaussianHeatKernel
  rw [hq, hexp, mul_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring_nf
lemma gaussianHeatKernelDeriv_rescale {t : ℝ} (ht : 0 < t) (k : ℕ) (ξ : ℝ) :
    iteratedDeriv k (gaussianHeatKernel t) ξ = (Real.sqrt t)⁻¹ * (((Real.sqrt t)⁻¹) ^ k *
        iteratedDeriv k (gaussianHeatKernel 1) ((Real.sqrt t)⁻¹ * ξ)) := by
  have hd : ContDiff ℝ k (gaussianHeatKernel 1) := by unfold gaussianHeatKernel; fun_prop
  rw [gaussianHeatKernel_rescale ht, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hd]

/-- Both the lattice exponential and the rescaled Gaussian absorb
polynomial weights using the same majorant. -/
def envelope (n : ℕ) : ℝ := (n.factorial : ℝ) / (1/4)^n * Real.exp 1

private lemma weighted_exp (n : ℕ) {y t : ℝ} (hy : 0 ≤ y) (ht : 1/4 * (1+y) + t ≤ 1) :
    (1+y)^n * Real.exp t ≤ envelope n :=
  (ExponentialPowerBounds.pow_mul_exp_le n (by norm_num : (0:ℝ) < 1/4) (by positivity : 0 ≤ 1+y) t).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by positivity))

private lemma gaussian_one (n : ℕ) (a : DiffKind) (x : ℝ) :
    |iteratedDeriv (diffOrder a) (gaussianHeatKernel 1) x| * (1 + |x|) ^ n ≤ envelope (n+2) := by
  have hf : |gaussianHeatKernel 1 x| ≤ Real.exp (-(1 / 4 * |x| ^ 2)) := by
    unfold gaussianHeatKernel
    rw [sq_abs, show -(1 / 4 * x ^ 2) = -x ^ 2 / (4 * 1) by ring, abs_of_pos (by positivity)]
    exact div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  have h₀ : 1 ≤ (1 + |x|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg x])
  have h₁ : |-x / (2 * 1)| ≤ (1 + |x|) ^ 2 := by
    rw [abs_div, abs_neg, mul_one, Nat.abs_ofNat]; nlinarith [abs_nonneg x]
  have h₂ : |x ^ 2 / (4 * 1 ^ 2) - 1 / (2 * 1)| ≤ (1 + |x|) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_abs x, abs_nonneg x]
  have h : |iteratedDeriv (diffOrder a) (gaussianHeatKernel 1) x| ≤ Real.exp (-(1 / 4 * |x| ^ 2)) * (1 + |x|) ^ 2 := by
    cases a <;> simp only [diffOrder, iteratedDeriv_zero, iteratedDeriv_one, deriv_gaussianHeatKernel one_pos,
      gaussianHeatKernelDeriv_two one_pos, abs_mul]
    · exact hf.trans (le_mul_of_one_le_right (Real.exp_pos _).le h₀)
    all_goals exact mul_le_mul hf (by assumption) (abs_nonneg _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1 + |x|) ^ n)).trans ?_
  rw [mul_assoc, mul_comm (_ ^ 2), ← pow_add, mul_comm]
  exact weighted_exp (n+2) (abs_nonneg x) (by nlinarith [sq_nonneg (|x| - 1/2)])

lemma gaussian_weighted (n : ℕ) (a : DiffKind) {t s : ℝ} (hs : s = (Real.sqrt t)⁻¹) (ht : 0 < t) (j : ℤ) :
    ‖((iteratedDeriv (diffOrder a) (gaussianHeatKernel t) (j : ℝ) : ℝ) : ℂ)‖ * (1 + |(j : ℝ)| * s) ^ n ≤
      envelope (n+2) * s ^ (diffOrder a + 1) := by
  have hs0 : 0 < s := by rw [hs]; positivity
  rw [norm_real, Real.norm_eq_abs, gaussianHeatKernelDeriv_rescale ht, ← hs, abs_mul, abs_mul, abs_pow, abs_of_pos hs0]
  have h := gaussian_one n a (s * (j : ℝ)); rw [abs_mul, abs_of_pos hs0, mul_comm s |(j : ℝ)|] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ s ^ (diffOrder a + 1)))
  apply le_of_eq; ring

lemma discrete_weighted {c : ℝ} (hc : 0 ≤ c) (hI : ∀ T : ℝ, 0 ≤ T → ∀ a : DiffKind, ∀ j : ℤ,
      let s := (Real.sqrt (max T 1))⁻¹
      ‖diffOp a (discreteHeatKernel T) j‖ ≤ c * s ^ (diffOrder a + 1) * Real.exp (-(|(j : ℝ)| * s)))
    (n : ℕ) (a : DiffKind) {t s : ℝ} (hs : s = (Real.sqrt (max t 1))⁻¹) (ht0 : 0 < t) (j : ℤ) :
    ‖diffOp a (discreteHeatKernel t) j‖ * (1 + |(j : ℝ)| * s) ^ n ≤ c * envelope n * s ^ (diffOrder a + 1) := by
  have hs0 : 0 < s := by rw [hs]; positivity
  have hb : ‖diffOp a (discreteHeatKernel t) j‖ ≤
      c * s ^ (diffOrder a + 1) * Real.exp (-(|(j : ℝ)| * s)) := hs.symm ▸ hI t ht0.le a j
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (1 + |(j : ℝ)| * s) ^ n)).trans ?_
  rw [mul_assoc, mul_comm (Real.exp _), mul_right_comm c (s ^ _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weighted_exp n ?_ ?_) hc) (by positivity)
  · positivity
  · linarith [show 0 ≤ |(j:ℝ)| * s by positivity]

/-- Interpolate the centered error between an unweighted second order estimate and
a spatially weighted size estimate, then restore the one-sided correction. -/
private lemma interpolate {D G L : ℂ} {s w M : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hw : 0 < w) (hw' : w ≤ 1) (hM : 0 ≤ M) (hD : ‖D‖ ≤ M * w ^ 2) (hG : ‖G‖ ≤ M * w ^ 2)
    (hL : ‖L‖ ≤ M * w ^ 2 * s) (hE : ‖D - L - G‖ ≤ M * s ^ 2) : ‖D - G‖ ≤ 3 * M * w * s := by
  have h := mul_le_mul_of_nonneg_left (sq_le hw.le hw') hM
  have he : ‖D - L - G‖ ≤ 3 * M * w ^ 2 := by
    linarith only [hD, hG, hL, norm_sub_le D L, norm_sub_le (D - L) G,
      mul_le_of_le_one_right (show 0 ≤ M * w ^ 2 by positivity) hs']
  have hp : ‖D - L - G‖ ≤ 2 * M * w * s := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq]; refine (mul_le_mul he hE (norm_nonneg _) (by positivity)).trans ?_
    linarith only [show 0 ≤ M ^ 2 * w ^ 2 * s ^ 2 by positivity]
  rw [show D - G = D - L - G + L by ring]
  linarith only [norm_add_le (D - L - G) L, hp, hL, mul_le_mul_of_nonneg_right h hs.le]

theorem axisEstimate_exists (n : ℕ) : ∃ C, AxisEstimate n C := by
  obtain ⟨c, hc, hi⟩ := IntegerDecay.integerHeatKernelDecayBound_holds
  let F := fun k => ∫ x, profile k x
  let C := max (c * envelope (2 * n)) (max (envelope (2 * n + 2)) (max (F 0) (max (F 1) (F 2))))
  have hd : c * envelope (2 * n) ≤ C := le_max_left _ _
  have hg : envelope (2 * n + 2) ≤ C := le_max_of_le_right (le_max_left _ _)
  have hf (a : DiffKind) : F (diffOrder a) ≤ C := by
    apply le_max_of_le_right; apply le_max_of_le_right
    cases a <;> simp [diffOrder]
  have hC : 0 ≤ C := le_trans (by unfold envelope; positivity) hd
  refine ⟨3 * C, by positivity, fun t ht0 a j => ?_⟩; let s := (Real.sqrt t)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hbound {r : ℝ} (hr : 0 < r) {z : ℂ} {k : ℕ} {A : ℝ} (hA : A ≤ C)
      (h : ‖z‖ * (1 + |(j : ℝ)| * r) ^ (2 * n) ≤ A * r ^ (k + 1)) :
      ‖z‖ ≤ C * r ^ (k + 1) * (((1 + |(j : ℝ)| * r) ^ n)⁻¹) ^ 2 := by
    rw [inv_pow ((1 + |(j : ℝ)| * r) ^ n) 2, ← pow_mul, mul_comm n, le_mul_inv_iff₀ (by positivity)]
    exact h.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have hD (b : DiffKind) := hbound (r := (Real.sqrt (max t 1))⁻¹) (by positivity) hd
    (discrete_weighted hc hi (2 * n) b rfl ht0 j)
  have hG := hbound hs hg (gaussian_weighted (2 * n) a rfl ht0 j)
  have weaken {r : ℝ} (hr : 0 < r) :
      C * r ^ (diffOrder a + 1) * (((1 + |(j : ℝ)| * r) ^ n)⁻¹) ^ 2 ≤ axisWeight n (3 * C) r a j := by
    have h : ((1 + |(j : ℝ)| * r) ^ n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    unfold axisWeight
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (sq_le (by positivity) h) (by positivity) (by positivity)
  refine ⟨(hD a).trans (weaken (by positivity)), hG.trans (weaken hs), fun ht => ?_⟩; rw [max_eq_left ht] at hD
  have hs' : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ht)
  let w := ((1 + |(j : ℝ)| * s) ^ n)⁻¹
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have discrete (b : DiffKind) : ‖diffOp b (discreteHeatKernel t) j‖ ≤ C * s ^ (diffOrder b + 1) * w ^ 2 := hD b
  have hL : ‖offset a * diffOp .laplacian (discreteHeatKernel t) j‖ ≤ C * s ^ (diffOrder a + 1) * w ^ 2 * s := by
    have h : ‖diffOp .laplacian (discreteHeatKernel t) j‖ ≤ C * s ^ (1 + 1) * w ^ 2 * s :=
      (discrete .laplacian).trans_eq (by rw [diffOrder]; ring)
    cases a <;> simp only [offset, diffOrder, zero_mul, norm_zero, norm_mul, norm_div, norm_one,
      norm_neg, Complex.norm_ofNat]
    all_goals first | positivity | exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans h
  have e : t * s ^ 2 = 1 := by unfold s; rw [inv_pow, Real.sq_sqrt ht0.le, mul_inv_cancel₀ ht0.ne']
  have hE := (unweighted a ht0 hs e j).trans (mul_le_mul_of_nonneg_right (hf a) (by positivity))
  unfold axisWeight; rw [mul_assoc 3 C]
  exact interpolate hs hs' hw hw' (by positivity) (discrete a) hG hL (hE.trans_eq (by ring))
end Comparison
end YangMills.Construction.FreeKernel
namespace YangMills.Construction.FreeKernel.HeatKernelGreen
open MeasureTheory YangMills.Construction.FourDimKernel
open YangMills.Construction.PeriodicLattice.ShortDistanceTwoPoint
open YangMills.Construction.PeriodicLattice.VectorClasses
open scoped ComplexOrder
abbrev castVec (x : Fin 4 → ℤ) : Fin 4 → ℝ := fun i => (x i : ℝ)
def PeriodicSummation (L : ℕ) : Prop := ∀ s : ℝ, 0 < s →
    ∀ x : Fin 4 → ℤ, HasSum (fun w : Fin 4 → ℤ => latticeHeatKernel4 s (x + (L : ℤ) • w)) (torusHeatKernel L s x)
def TorusTimeIntegrals (L : ℕ) (μ μ' : Fin 4) : Prop := ∀ x : Fin 4 → ℤ,
    (IntegrableOn (fun s : ℝ => mixedSecondDiff μ μ' (torusHeatKernel L s) x) (Set.Ioi 0) ∧
      mixedSecondDiff μ μ' (greenOnVectors L) x = ∫ s in Set.Ioi (0 : ℝ), mixedSecondDiff μ μ' (torusHeatKernel L s) x)
def greenHessian (x : Fin 4 → ℝ) (r : ℝ) (i j : Fin 4) : ℝ :=
  -(1 / (2 * Real.pi ^ 2 * r ^ 4)) * ((if i = j then 1 else 0) - 4 * x i * x j / r ^ 2)
def heatHessian (i j : Fin 4) (t : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  gaussianHeatKernel4 t u * (u i * u j / (4 * t ^ 2) - FourVector.kronecker i j / (2 * t))
def ContinuumTimeIntegrals (μ μ' : Fin 4) : Prop := ∀ y : Fin 4 → ℝ, y ≠ 0 →
    IntegrableOn (fun s : ℝ => heatHessian μ μ' s y) (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), heatHessian μ μ' s y = greenHessian y (realVecNorm y) μ μ'
namespace Periodize
theorem hasSum_latticeHeatKernel_fourier {t : ℝ} (ht : 0 < t) (k : Fin 4 → ℝ) : HasSum
    (fun z : Fin 4 → ℤ => latticeHeatKernel4 t z * Complex.exp (-(Complex.I * (wavePairing k z : ℝ))))
    ((Real.exp (-t * laplacianSymbol k) : ℝ) : ℂ) := by
  have hS (μ : Fin 4) := HeatKernelSeries.discreteHeatKernelSeries_holds t ht (k μ)
  have h := (LatticeProductSums.hasSum_pi_prod_fintype (ι := Fin 4)
    (fun μ j => LatticeKernel.discreteHeatKernel t j * Complex.exp (-(Complex.I * (j : ℂ) * ((k μ : ℝ) : ℂ))))
    (fun μ => (hS μ).summable.norm)).2
  simp only [funext (fun μ => (hS μ).tsum_eq)] at h
  have hval : (∏ μ, ((Real.exp (-t * LatticeKernel.laplacianSymbol (k μ)) : ℝ) : ℂ)) =
      ((Real.exp (-t * laplacianSymbol k) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, laplacianSymbol_eq_sum k, Finset.mul_sum]
  rw [hval] at h; refine h.congr_fun fun z => ?_
  symm; rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2; simp only [wavePairing]; push_cast
  rw [Finset.sum_neg_distrib, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
/-- Sum over the momentum box first. Orthogonality retains exactly the translates
of the observation point, with no choice of representatives. -/
theorem periodicSummation_holds (hT : PeriodicLattice.VectorClasses.FourierFactsAndGreenIdentities.Statement)
    (n : ℕ) (hn : 2 ≤ n) : PeriodicSummation n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨-, hC, -⟩ := hT n hn
  intro t ht z
  let f (x : Fin 4 → ℤ) := if zmodClass n x = zmodClass n z then latticeHeatKernel4 t x else 0
  have hf : HasSum f (torusHeatKernel n t z) := by
    let hfin := momentumSet_finite (NeZero.ne n)
    have hsum := (hasSum_sum (s := hfin.toFinset) fun k _ =>
      (hasSum_latticeHeatKernel_fourier ht k).mul_left (expWave k z)).mul_left (1 / (n:ℂ)^4)
    rw [torusHeatKernel, finsum_mem_eq_finite_toFinset_sum _ hfin]; refine hsum.congr_fun fun x => ?_
    have h := hC z x; rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
    simp_rw [mul_left_comm (expWave _ z) (latticeHeatKernel4 t x)]
    rw [← Finset.mul_sum, h]; unfold f
    split_ifs <;> simp
    field_simp
  let g := fun w : Fin 4 → ℤ => z + (n : ℤ) • w
  have hi : Function.Injective g := fun {a b} hab => by
    have e : (n : ℤ) • a = (n : ℤ) • b := add_left_cancel hab
    exact funext fun i => mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast NeZero.ne n) (congrFun e i)
  have hzero (x) (hx : x ∉ Set.range g) : f x = 0 := by
    refine if_neg fun e => hx ?_
    obtain ⟨w, hw⟩ := (zmodClass_eq_zmodClass_iff z x).mp e.symm; exact ⟨w, hw.symm⟩
  refine ((hi.hasSum_iff hzero).mpr hf).congr_fun fun w => ?_
  exact (if_pos ((zmodClass_eq_zmodClass_iff (n := n) z (g w)).mpr ⟨w,rfl⟩).symm).symm
end Periodize
namespace TorusTime
theorem integral_const_mul_exp (w : ℂ) {ω : ℝ} (hω : 0 < ω) :
    IntegrableOn (fun t : ℝ => w * ((Real.exp (-t * ω) : ℝ) : ℂ)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), w * ((Real.exp (-t * ω) : ℝ) : ℂ) = w / (ω : ℂ) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-t * ω)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * ω)) = 1 / ω := by
    simpa [neg_mul, mul_comm ω] using LaplacePowerMoments.exp_neg_mul_Ioi ω hω 0
  refine ⟨(Integrable.ofReal h.1).const_mul w, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, h.2, Complex.ofReal_div, Complex.ofReal_one]
  ring
/-- The mixed difference kills the constant Fourier mode before integration. -/
theorem torusTimeIntegrals_holds (n : ℕ) (hn : 2 ≤ n) (ν ν' : Fin 4) : TorusTimeIntegrals n ν ν' := by
  have : NeZero n := ⟨by omega⟩
  intro z; let K := (momentumSet_finite (NeZero.ne n)).toFinset
  let S := K.erase 0; let a k := mixedSecondDiff ν ν' (expWave k) z
  have hs : (S : Set (Fin 4 → ℝ)) = momentumSet n \ {0} := by simp [S,K]
  have hpos (k) (hk : k ∈ S) : 0 < laplacianSymbol k :=
    laplacianSymbol_pos (show k ∈ momentumSet n \ {0} by rw [← hs]; exact hk)
  have hm (k) (hk : k ∈ S) := integral_const_mul_exp (a k) (hpos k hk)
  have hheat (t : ℝ) : mixedSecondDiff ν ν' (torusHeatKernel n t) z =
      (1/(n:ℂ)^4) * ∑ k ∈ S, a k * (Real.exp (-t * laplacianSymbol k) : ℂ) := by
    have e : ∑ k ∈ S, a k * (Real.exp (-t * laplacianSymbol k) : ℂ) =
        ∑ k ∈ K, a k * (Real.exp (-t * laplacianSymbol k) : ℂ) := by
      refine Finset.sum_erase K (f := fun k => a k * (Real.exp (-t * laplacianSymbol k) : ℂ)) (a := 0) ?_
      simp [a, mixedSecondDiff, forwardDiff, backwardDiff, expWave, wavePairing]
    rw [e]
    simp only [mixedSecondDiff,forwardDiff,backwardDiff,torusHeatKernel,a,K,
      finsum_mem_eq_finite_toFinset_sum _ (momentumSet_finite (NeZero.ne n)), sub_mul,Finset.sum_sub_distrib,mul_sub]
  simp only [hheat]
  have hI (k) (hk : k ∈ S) := (hm k hk).1; refine ⟨(integrable_finsetSum S hI).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum S hI, Finset.sum_congr rfl (fun k hk => (hm k hk).2)]
  simp only [mixedSecondDiff,forwardDiff,backwardDiff,a,greenOnVectors_apply,← hs,
    finsum_mem_coe_finset,sub_div,Finset.sum_sub_distrib,mul_sub]
end TorusTime
namespace Continuum
theorem integral_inv_pow_mul_exp (a : ℝ) (ha : 0 < a) (κ : ℕ) :
    IntegrableOn (fun t : ℝ => (t⁻¹) ^ (κ + 2) * Real.exp (-(a * t⁻¹))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (t⁻¹) ^ (κ + 2) * Real.exp (-(a * t⁻¹)) = (κ.factorial : ℝ) / a ^ (κ + 1) := by
  have hcomp (t : ℝ) (ht : t ∈ Set.Ioi 0) : t ^ ((-1 : ℝ) * ((κ : ℝ) + 1) - 1) * Real.exp (-(a * t ^ (-1 : ℝ))) =
        (t⁻¹) ^ (κ + 2) * Real.exp (-(a * t⁻¹)) := by
    have ht' : 0 < t := ht
    rw [show (-1 : ℝ) * ((κ : ℝ) + 1) - 1 = -((κ + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg ht'.le, Real.rpow_natCast, ← inv_pow, Real.rpow_neg_one]
  obtain ⟨hi, hv⟩ := LaplacePowerMoments.rpow_substitution a ha κ (by norm_num : (-1 : ℝ) ≠ 0)
  exact ⟨hi.congr_fun hcomp measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi hcomp).symm.trans (by simpa using hv)⟩
theorem sqSum_pos {u : Fin 4 → ℝ} (hu : u ≠ 0) : 0 < sqSum u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
theorem continuumTimeIntegrals_holds (ν ν' : Fin 4) :
    ContinuumTimeIntegrals ν ν' := fun u hu => by
  have hS := sqSum_pos hu
  have ha : 0 < sqSum u / 4 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  obtain ⟨i1, v1⟩ := integral_inv_pow_mul_exp _ ha 1
  obtain ⟨i2, v2⟩ := integral_inv_pow_mul_exp _ ha 2
  have c2 (t) (ht : t ∈ Set.Ioi (0 : ℝ)) : 1 / (16 * Real.pi ^ 2) * (u ν * u ν' / 4) *
    ((t⁻¹) ^ (2 + 2) * Real.exp (-(sqSum u / 4 * t⁻¹))) - 1 / (16 * Real.pi ^ 2) *
    (FourVector.kronecker ν ν' / 2) * ((t⁻¹) ^ (1 + 2) * Real.exp (-(sqSum u / 4 * t⁻¹))) = heatHessian ν ν' t u := by
    have ht' : 0 < t := ht
    have e : -sqSum u / (4 * t) = -(sqSum u / 4 * t⁻¹) := by field_simp
    rw [heatHessian, gaussianHeatKernel4_eq t u ht', realVecNorm_sq, e, zpow_neg]
    norm_cast; simp only [inv_pow]
    field_simp; ring
  have j2 := i2.const_mul (1 / (16 * Real.pi ^ 2) * (u ν * u ν' / 4))
  have j1 := i1.const_mul (1 / (16 * Real.pi ^ 2) * (FourVector.kronecker ν ν' / 2))
  have hlen : FourVector.euclidNorm u ^ 2 = sqSum u := realVecNorm_sq u
  refine ⟨IntegrableOn.congr_fun (j2.sub j1) c2 measurableSet_Ioi, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Ioi c2, integral_sub j2 j1, integral_const_mul,
      integral_const_mul, v1, v2]
    have h4 : FourVector.euclidNorm u ^ 4 = sqSum u ^ 2 := by rw [← hlen]; ring
    rw [greenHessian, realVecNorm, h4, hlen]; simp only [FourVector.kronecker, FourVector.propIndicator]
    simp only [Nat.factorial]; push_cast
    field_simp; ring
end Continuum
namespace LargeTime
def axisDiffKind (ν ν' μ : Fin 4) : LatticeKernel.DiffKind :=
  if ν = ν' then (if μ = ν then .laplacian else .identity)
  else if μ = ν then .forward else if μ = ν' then .backward else .identity
theorem sum_diffOrder_axisDiffKind (ν ν' : Fin 4) : ∑ μ, LatticeKernel.diffOrder (axisDiffKind ν ν' μ) = 2 := by
  fin_cases ν <;> fin_cases ν' <;>
    simp [Fin.sum_univ_four, axisDiffKind, LatticeKernel.diffOrder]
/-- Compute the mixed difference in the four product coordinates, including
the diagonal case where both differences act on the same factor. -/
theorem mixedSecondDiff_latticeHeatKernel4 (ν ν' : Fin 4) (t : ℝ) (z : Fin 4 → ℤ) :
    mixedSecondDiff ν ν' (latticeHeatKernel4 t) z = ∏ μ, LatticeKernel.diffOp (axisDiffKind ν ν' μ)
        (LatticeKernel.discreteHeatKernel t) (z μ) := by
  fin_cases ν <;> fin_cases ν' <;>
    simp [mixedSecondDiff, forwardDiff, backwardDiff, unitVector, Pi.single_apply,
      latticeHeatKernel4, Fin.prod_univ_four, axisDiffKind, LatticeKernel.diffOp,
      LatticeKernel.fwdDiff, LatticeKernel.bwdDiff] <;> ring
theorem heatHessian_eq_prod (ν ν' : Fin 4) {t : ℝ} (ht : 0 < t) (u : Fin 4 → ℝ) : heatHessian ν ν' t u = ∏ μ,
    iteratedDeriv (LatticeKernel.diffOrder (axisDiffKind ν ν' μ)) (LatticeKernel.gaussianHeatKernel t) (u μ) := by
  rw [heatHessian, gaussianHeatKernel4]; have h2t : t ≠ 0 := ht.ne'
  fin_cases ν <;> fin_cases ν' <;>
    simp [Fin.prod_univ_four, axisDiffKind, LatticeKernel.diffOrder,
      iteratedDeriv_zero, iteratedDeriv_one, deriv_gaussianHeatKernel ht,
      gaussianHeatKernelDeriv_two ht, FourVector.kronecker,
      FourVector.propIndicator] <;> field_simp <;> ring
private theorem halfNormWeight_le_prod (z : Fin 4 → ℤ) {r : ℝ} (hr : 0 ≤ r) :
    1 + intVecNorm z / 2 * r ≤ ∏ i, (1 + |(z i : ℝ)| * r) := by
  obtain ⟨μ, hi⟩ := FourVector.exists_coordinate_sq_ge_average (fun j => (z j : ℝ))
  have hμ : intVecNorm z / 2 ≤ |(z μ : ℝ)| := by
    rw [intVecNorm, FourVector.euclidNorm, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      Real.sqrt_le_left (by positivity)]
    simp only [FourVector.inner4, ← pow_two, mul_pow, sq_abs]; linarith only [hi]
  refine (add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_right hμ hr)).trans ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ)]
  exact le_mul_of_one_le_right (by positivity)
    (Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (by positivity))
/-- Four kernel factors and two derivatives give precisely six powers of
the scale. This lets us combine temporal and spatial decay in one denominator. -/
private theorem product_weight_le (ν ν' : Fin 4) (z : Fin 4 → ℤ) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∏ μ, LatticeKernel.axisWeight 6 C r⁻¹ (axisDiffKind ν ν' μ) (z μ) ≤ C ^ 4 * ((r + intVecNorm z / 2) ^ 6)⁻¹ := by
  have hz : 0 ≤ intVecNorm z := Real.sqrt_nonneg _; unfold LatticeKernel.axisWeight
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.sum_add_distrib, sum_diffOrder_axisDiffKind, Finset.prod_inv_distrib, Finset.prod_pow]
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [show 2 + 4 = 6 from rfl, mul_assoc, inv_pow r, ← mul_inv, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 6)) (by positivity)
  calc
    _ = r * (1 + intVecNorm z / 2 * r⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (halfNormWeight_le_prod z (by positivity)) hr.le

theorem heatKernelComparison : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν ν' : Fin 4) (z : Fin 4 → ℤ) (t : ℝ), 0 < t →
    let W := ((Real.sqrt t + intVecNorm z / 2) ^ 6)⁻¹
    let D := mixedSecondDiff ν ν' (latticeHeatKernel4 t) z
    let G := heatHessian ν ν' t (castVec z)
    ‖D‖ ≤ C * W ∧ |G| ≤ C * W ∧ ‖D - (G : ℂ)‖ ≤ 2 * C * ((Real.sqrt t)⁻¹ * W) := by
  obtain ⟨C, hC, axis⟩ := Comparison.axisEstimate_exists 6
  refine ⟨2 * C ^ 4, by positivity, fun ν ν' z t ht => ?_⟩
  let a := fun μ => LatticeKernel.diffOp (axisDiffKind ν ν' μ) (LatticeKernel.discreteHeatKernel t) (z μ)
  let b := fun μ => ((iteratedDeriv (LatticeKernel.diffOrder (axisDiffKind ν ν' μ))
    (LatticeKernel.gaussianHeatKernel t) (z μ : ℝ) : ℝ) : ℂ)
  let w := fun (r : ℝ) μ => LatticeKernel.axisWeight 6 C r⁻¹ (axisDiffKind ν ν' μ) (z μ)
  let W := ((Real.sqrt t + intVecNorm z / 2) ^ 6)⁻¹
  have hz : 0 ≤ intVecNorm z := Real.sqrt_nonneg _
  have hW : 0 ≤ W := by unfold W; positivity
  have hprod {r : ℝ} (hr : Real.sqrt t ≤ r) : ∏ μ, w r μ ≤ C ^ 4 * W := by
    refine (product_weight_le ν ν' z C ((Real.sqrt_pos.2 ht).trans_le hr)).trans ?_
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add hr le_rfl) 6)) (by positivity)
  have bounds (μ) : ‖a μ‖ ≤ w (Real.sqrt (max t 1)) μ ∧ ‖b μ‖ ≤ w (Real.sqrt t) μ ∧
    (1 ≤ t → ‖a μ - b μ‖ ≤ w (Real.sqrt t) μ * (Real.sqrt t)⁻¹) := axis t ht (axisDiffKind ν ν' μ) (z μ)
  have size (f : Fin 4 → ℂ) {r} (hr : Real.sqrt t ≤ r) (h : ∀ μ, ‖f μ‖ ≤ w r μ) : ‖∏ μ, f μ‖ ≤ C ^ 4 * W := by
    rw [norm_prod]; exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun μ _ => h μ)).trans (hprod hr)
  have ha := size a (Real.sqrt_le_sqrt (le_max_left t 1)) fun μ => (bounds μ).1
  have hb := size b le_rfl fun μ => (bounds μ).2.1
  have hd : (heatHessian ν ν' t (castVec z) : ℂ) = ∏ μ, b μ := by
    rw [heatHessian_eq_prod ν ν' ht]; simp [b, Complex.ofReal_prod, castVec]
  dsimp only
  rw [mixedSecondDiff_latticeHeatKernel4, ← Real.norm_eq_abs, ← Complex.norm_real, hd]
  have hm : C ^ 4 * W ≤ 2 * C ^ 4 * W := by linarith only [mul_nonneg (pow_nonneg hC 4) hW]
  refine ⟨ha.trans hm, hb.trans hm, ?_⟩
  change ‖∏ μ, a μ - ∏ μ, b μ‖ ≤ 2 * (2 * C ^ 4) * ((Real.sqrt t)⁻¹ * W)
  rcases le_total t 1 with h | h
  · have hs : 1 ≤ (Real.sqrt t)⁻¹ := (one_le_inv₀ (Real.sqrt_pos.2 ht)).mpr (Real.sqrt_le_one.mpr h)
    refine (norm_sub_le _ _).trans ((add_le_add ha hb).trans ?_)
    exact le_trans (by linarith only [mul_nonneg (pow_nonneg hC 4) hW] :
      C ^ 4 * W + C ^ 4 * W ≤ 2 * (2 * C ^ 4) * W)
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW hs) (by positivity))
  · rw [max_eq_left h] at bounds
    refine (FiniteProductEstimates.norm_prod_sub_le_relative Finset.univ a b (w (Real.sqrt t))
      (Real.sqrt t)⁻¹ (fun μ _ => (bounds μ).1) (fun μ _ => (bounds μ).2.1)
      (fun μ _ => ((bounds μ).2.2 h).trans_eq (mul_comm _ _))).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right (hprod le_rfl) (by positivity : 0 ≤ (Real.sqrt t)⁻¹)]
end LargeTime
end YangMills.Construction.FreeKernel.HeatKernelGreen
end

namespace YangMills.Construction.FreeKernel.TorusGreenSecondDiffProof
open MeasureTheory YangMills.Construction.FourDimKernel
open YangMills.Construction.PeriodicLattice.ShortDistanceTwoPoint
open YangMills.Construction.PeriodicLattice.VectorClasses
theorem sum_inv_sq_natCast_le_two (A : Finset ℕ) : ∑ m ∈ A, ((m : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := hasSum_zeta_two.summable.sum_le_tsum A (fun _ _ => by positivity); rw [hasSum_zeta_two.tsum_eq] at h
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  simpa only [one_div] using h.trans (show Real.pi ^ 2 / 6 ≤ 2 by linarith)
noncomputable def supNormInt (w : Fin 4 → ℤ) : ℕ := Finset.univ.sup fun μ => (w μ).natAbs
theorem exists_coord_eq_supNormInt {w : Fin 4 → ℤ} (hw : w ≠ 0) :
    ∃ μ, (w μ).natAbs = supNormInt w ∧ 1 ≤ supNormInt w := by
  obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    (fun μ => (w μ).natAbs)
  refine ⟨μ, hμ.symm, ?_⟩; obtain ⟨ν, hν⟩ := Function.ne_iff.mp hw
  exact (Int.natAbs_pos.2 hν).trans_le (Finset.le_sup (f := fun μ => (w μ).natAbs) (Finset.mem_univ ν))
theorem sum_inv_supNormInt_pow_six_le (S : Finset (Fin 4 → ℤ)) : ∑ w ∈ S, (((supNormInt w : ℕ) : ℝ) ^ 6)⁻¹ ≤ 162 := by
  -- Count the points on each shell by the enclosing cube.
  refine le_trans (b := ∑ m ∈ S.image supNormInt, 81 * ((m : ℝ) ^ 2)⁻¹) ?_ ?_
  · rw [Finset.sum_comp (fun m : ℕ => ((m : ℝ) ^ 6)⁻¹) supNormInt]; refine Finset.sum_le_sum fun m hm => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
    have hsub : (S.filter fun a => supNormInt a = m) ⊆
        Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(m : ℤ)) (m : ℤ) := fun a ha => by
      have he := (Finset.mem_filter.1 ha).2
      refine Fintype.mem_piFinset.2 fun μ => Finset.mem_Icc.2 ?_
      have : (a μ).natAbs ≤ supNormInt a := Finset.le_sup (f := fun μ => (a μ).natAbs) (Finset.mem_univ μ); omega
    have hc := Finset.card_le_card hsub; rw [TorusMetric.card_symmetricIntegerBox] at hc
    rw [nsmul_eq_mul]
    calc
      _ ≤ (3 * (m : ℝ)) ^ 4 * ((m : ℝ) ^ 6)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine le_trans (b := (2 * (m : ℝ) + 1) ^ 4) (by exact_mod_cast hc) ?_
            exact pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by field_simp <;> ring
  · rw [← Finset.mul_sum]; linarith [sum_inv_sq_natCast_le_two (S.image supNormInt)]
theorem norm_sub_term_le_of_hasSum {ι : Type*} [DecidableEq ι] {F : ι → ℂ} {a : ℂ}
    (hF : HasSum F a) (i₀ : ι) {B : ℝ} (hB : ∀ S : Finset ι, i₀ ∉ S → ∑ i ∈ S, ‖F i‖ ≤ B) : ‖a - F i₀‖ ≤ B := by
  refine le_of_tendsto (hF.sub_const (F i₀)).norm ?_
  filter_upwards [Filter.eventually_ge_atTop ({i₀} : Finset ι)] with S hS
  rw [← Finset.add_sum_erase S F (hS (by simp) : i₀ ∈ S), add_sub_cancel_left]
  exact (norm_sum_le _ _).trans (hB _ (Finset.notMem_erase _ _))
theorem abs_coord_le_intVecNorm (x : Fin 4 → ℤ) (μ : Fin 4) : |(x μ : ℝ)| ≤ intVecNorm x := by
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  refine le_trans ?_ (HeatKernelGreen.Continuum.realVecNorm_sq (fun i => (x i : ℝ))).symm.le
  exact Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
theorem half_mul_abs_le_abs_translate (n : ℕ) {a w : ℤ} (ha : |(a : ℝ)| ≤ (n : ℝ) / 2)
    (hw : w ≠ 0) : (n : ℝ) / 2 * |(w : ℝ)| ≤ |((a + (n : ℤ) * w : ℤ) : ℝ)| := by
  push_cast; have h1 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hw
  have h2 : |(n : ℝ) * w| = n * |(w : ℝ)| := by rw [abs_mul, Nat.abs_cast]
  suffices h3 : |(n : ℝ) * w| - |(a : ℝ)| ≤ |(a : ℝ) + n * w| by nlinarith
  · simpa [add_comm] using abs_sub_abs_le_abs_sub ((n : ℝ) * w) (-(a : ℝ))
theorem image_weight_le {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) {z w : Fin 4 → ℤ}
    (hz : ∀ μ, |(z μ : ℝ)| ≤ (n : ℝ) / 2) (hw : w ≠ 0) : ((r + intVecNorm (z + (n : ℤ) • w) / 2) ^ 6)⁻¹ ≤
      4096 * ((n : ℝ) ^ 6)⁻¹ * (((supNormInt w : ℕ) : ℝ) ^ 6)⁻¹ := by
  obtain ⟨μ, hμ, h1⟩ := exists_coord_eq_supNormInt hw
  have hwμ : w μ ≠ 0 := Int.natAbs_pos.mp (by omega)
  have hL : (n : ℝ) / 2 * (supNormInt w : ℝ) ≤ intVecNorm (z + (n : ℤ) • w) := by
    rw [← hμ, Nat.cast_natAbs, Int.cast_abs]; refine (half_mul_abs_le_abs_translate n (hz μ) hwμ).trans ?_
    simpa only [Pi.add_apply, Pi.smul_apply] using! abs_coord_le_intVecNorm (z + (n : ℤ) • w) μ
  have h : (n : ℝ) / 4 * (supNormInt w : ℝ) ≤ r + intVecNorm (z + (n : ℤ) • w) / 2 := by linarith
  refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h 6)).trans (le_of_eq ?_)
  field_simp; norm_num
theorem images_sum_le {r : ℝ} (hr : 0 ≤ r) {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n) {z : Fin 4 → ℤ}
    (hz : ∀ μ, |(z μ : ℝ)| ≤ (n : ℝ) / 2) {F : (Fin 4 → ℤ) → ℂ}
    (hF : ∀ w, ‖F w‖ ≤ C * ((r + intVecNorm (z + (n : ℤ) • w) / 2) ^ 6)⁻¹)
    (S : Finset (Fin 4 → ℤ)) (hS : (0 : Fin 4 → ℤ) ∉ S) : ∑ w ∈ S, ‖F w‖ ≤ 10368 * (64 * C) * ((n : ℝ) ^ 6)⁻¹ := by
  have h1 (w) (hw : w ∈ S) : ‖F w‖ ≤ (4096 * C * ((n : ℝ) ^ 6)⁻¹) * (((supNormInt w : ℕ) : ℝ) ^ 6)⁻¹ := by
    have hw' : w ≠ 0 := fun e => hS (e ▸ hw)
    exact (hF w).trans (by linarith [mul_le_mul_of_nonneg_left (image_weight_le hr hn hz hw') hC])
  have h2 := Finset.sum_le_sum h1; rw [← Finset.mul_sum] at h2
  have h3 := sum_inv_supNormInt_pow_six_le S
  have h4 : 0 ≤ 4096 * C * ((n : ℝ) ^ 6)⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 h4]
theorem mixedSecondDiff_apply {R : Type*} [AddCommGroup R] (ν ν' : Fin 4) (f : (Fin 4 → ℤ) → R) (x : Fin 4 → ℤ) :
    mixedSecondDiff ν ν' f x =
      f (x + unitVector ν) - f (x + unitVector ν - unitVector ν') - f x + f (x - unitVector ν') := by
  simp only [mixedSecondDiff, forwardDiff, backwardDiff]; abel
theorem hasSum_mixedSecondDiff_translates {p P : (Fin 4 → ℤ) → ℂ} (n : ℕ)
    (hp : ∀ x, HasSum (fun w : Fin 4 → ℤ => p (x + (n : ℤ) • w)) (P x)) (ν ν' : Fin 4) (z : Fin 4 → ℤ) :
    HasSum (fun w : Fin 4 → ℤ => mixedSecondDiff ν ν' p (z + (n : ℤ) • w)) (mixedSecondDiff ν ν' P z) := by
  rw [mixedSecondDiff_apply ν ν' P z]; refine ((((hp _).sub (hp _)).sub (hp _)).add (hp _)).congr_fun fun w => ?_
  rw [mixedSecondDiff_apply, add_right_comm z _ (unitVector ν),
    add_sub_right_comm (z + unitVector ν) _ (unitVector ν'), add_sub_right_comm z ((n : ℤ) • w) (unitVector ν')]
noncomputable abbrev momentumBox (n : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => momentumRange n
theorem mixedSecondDiff_torusHeatKernel {n : ℕ} (hn : n ≠ 0) (t : ℝ) (ν ν' : Fin 4) (z : Fin 4 → ℤ) :
    mixedSecondDiff ν ν' (torusHeatKernel n t) z = (1 / (n : ℂ) ^ 4) * ∑ N ∈ momentumBox n, mixedSecondDiff ν ν'
    (expWave (momentumVec n N)) z * ((Real.exp (-t * laplacianSymbol (momentumVec n N)) : ℝ) : ℂ) := by
  simp only [mixedSecondDiff, forwardDiff, backwardDiff, torusHeatKernel, momentumSet_eq_image hn, finsum_mem_image
    (momentumVec_injective hn).injOn, finsum_mem_coe_finset, momentumBox, sub_mul, Finset.sum_sub_distrib, mul_sub]
/-- Integrating each heat mode first cancels the multiplier. The remaining
Gaussian sum is covered by the same inverse sixth moment as the images. -/
theorem norm_integral_torus_tail {n : ℕ} (hn : 0 < n) (hM : ExpWaveDifferenceBound) (ν ν' : Fin 4) (z : Fin 4 → ℤ) :
    ‖∫ t in Set.Ioi ((n:ℝ)^2), mixedSecondDiff ν ν' (torusHeatKernel n t) z‖ ≤ 162 * ((n:ℝ)^4)⁻¹ := by
  let S := (momentumBox n).erase 0
  let ω N := laplacianSymbol (momentumVec n N)
  let F N (t : ℝ) := ω N * Real.exp (-(ω N) * t)
  have low (N) (hN : N ∈ S) : (3:ℝ) * (supNormInt N : ℝ)^2 ≤ ω N * (n:ℝ)^2 := by
    obtain ⟨μ, hμ, -⟩ := exists_coord_eq_supNormInt (Finset.ne_of_mem_erase hN)
    rw [← hμ, Nat.cast_natAbs, Int.cast_abs, sq_abs]; let k := momentumVec n N
    have hmem : k ∈ momentumSet n := (momentumSet_eq_image hn.ne').symm ▸
      Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_of_mem_erase hN))
    have hπ : |k μ / 2| ≤ Real.pi / 2 := by
      obtain ⟨hl,hu⟩ := hmem.2 μ; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h := pow_le_pow_left₀ (by positivity) (Real.mul_abs_le_abs_sin hπ) 2; rw [mul_pow,sq_abs,sq_abs] at h
    have he : (2 / Real.pi)^2 * (k μ / 2)^2 = (2 * (N μ : ℝ) / n)^2 := by unfold k momentumVec; field_simp
    rw [he] at h
    have hω : 4 * Real.sin (k μ / 2)^2 ≤ ω N := Finset.single_le_sum (f := fun i => 4 * Real.sin (k i / 2)^2)
        (fun _ _ => by positivity) (Finset.mem_univ μ)
    have h' := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans hω
    field_simp at h'; nlinarith [sq_nonneg (N μ : ℝ)]
  have hpos (N) (hN : N ∈ S) : (0:ℝ) < supNormInt N := by
    obtain ⟨_, -, h⟩ := exists_coord_eq_supNormInt (Finset.ne_of_mem_erase hN)
    exact_mod_cast (show 0 < supNormInt N from h)
  have hω (N) (hN : N ∈ S) : -ω N < 0 := by
    have := hpos N hN
    exact neg_lt_zero.mpr (pos_of_mul_pos_left ((show (0:ℝ) < 3 * (supNormInt N : ℝ)^2 by positivity).trans_le
      (low N hN)) (by positivity))
  have hint (N) (hN : N ∈ S) : IntegrableOn (F N) (Set.Ioi ((n:ℝ)^2)) :=
    (integrableOn_exp_mul_Ioi (hω N hN) _).const_mul _
  have norm (t : ℝ) : ‖mixedSecondDiff ν ν' (torusHeatKernel n t) z‖ ≤ ((n:ℝ)^4)⁻¹ * ∑ N ∈ S, F N t := by
    rw [mixedSecondDiff_torusHeatKernel hn.ne', norm_mul, show ‖1 / (n:ℂ)^4‖ = ((n:ℝ)^4)⁻¹ by simp]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    have he : ∑ N ∈ S, F N t = ∑ N ∈ momentumBox n, F N t := by
      exact Finset.sum_erase (momentumBox n) (f := fun N => F N t) (a := 0)
        (by simp [F, ω, laplacianSymbol, momentumVec])
    refine he.symm ▸ Finset.sum_le_sum fun N _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    unfold F ω; rw [neg_mul, neg_mul, mul_comm t]
    exact mul_le_mul_of_nonneg_right (hM _ _ _ _) (Real.exp_pos _).le
  refine (norm_integral_le_of_norm_le ((integrable_finsetSum S hint).const_mul _)
    (Filter.Eventually.of_forall norm)).trans ?_
  rw [integral_const_mul, integral_finsetSum S hint, mul_comm (162:ℝ)]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (@fun N hN => ?_)).trans
    (sum_inv_supNormInt_pow_six_le S)) (by positivity)
  have hp : (0:ℝ) < ω N := neg_lt_zero.mp (hω N hN); unfold F
  rw [integral_const_mul, integral_exp_mul_Ioi (hω N hN),
    show ω N * (-Real.exp (-ω N * (n:ℝ)^2) / -ω N) = Real.exp (-(ω N * (n:ℝ)^2)) by rw [neg_mul]; field_simp,
    Real.exp_neg]
  have := hpos N hN
  refine inv_anti₀ (by positivity) ?_; rw [show (6:ℕ) = 2*3 by decide, pow_mul]
  have hExp : (supNormInt N : ℝ)^2 ≤ Real.exp ((supNormInt N : ℝ)^2) :=
    by linarith [Real.add_one_le_exp ((supNormInt N : ℝ)^2)]
  refine (pow_le_pow_left₀ (by positivity) hExp 3).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]; exact_mod_cast low N hN

theorem norm_integral_Ioi_of_cube_bound {g : ℝ → ℝ} {K : ℝ} {n : ℕ} (hn : 0 < n)
    (hg : ∀ t, (n : ℝ) ^ 2 ≤ t → |g t| ≤ K * t ^ (-3 : ℤ)) :
    ‖∫ t in Set.Ioi ((n : ℝ) ^ 2), g t‖ ≤ 1 / 2 * K * ((n : ℝ) ^ 4)⁻¹ := by
  have hc : 0 < (n : ℝ) ^ 2 := by positivity
  have hint := (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) hc).const_mul K
  have h1 := norm_integral_le_of_norm_le hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      rw [(show (t : ℝ) ^ (-3 : ℝ) = t ^ (-3 : ℤ) from by simp), Real.norm_eq_abs]
      exact hg t (le_of_lt ht))
  refine h1.trans ?_; rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc]
  have e : ((n : ℝ) ^ 2) ^ ((-3 : ℝ) + 1) = ((n : ℝ) ^ 4)⁻¹ := by
    rw [show ((-3 : ℝ) + 1) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    norm_cast; rw [← pow_mul]
  rw [e]; apply le_of_eq
  norm_num; ring
theorem hasDerivAt_neg_inv_sqrt_add_pow_five {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : HasDerivAt
    (fun x : ℝ => -(2 / 5) * ((Real.sqrt x + a) ^ 5)⁻¹) ((Real.sqrt t)⁻¹ * ((Real.sqrt t + a) ^ 6)⁻¹) t := by
  have hp := ((Real.hasDerivAt_sqrt ht.ne').add_const a).fun_pow 5
  have hne : (Real.sqrt t + a) ^ 5 ≠ 0 := by positivity
  refine ((hp.fun_inv hne).const_mul (-(2 / 5 : ℝ))).congr_deriv ?_
  norm_num; field_simp
/-- The integrated envelope is continuous at zero. The derivative need only
exist in the open interval, so no intermediate time cut is necessary. -/
theorem norm_integral_sub_integral_le {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    (hg : IntegrableOn g (Set.Ioi 0)) {N a K c A B : ℝ} (hN : 0 ≤ N) (ha : 0 < a) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) N, ‖f t - (g t : ℂ)‖ ≤ K * ((Real.sqrt t)⁻¹ * ((Real.sqrt t + a) ^ 6)⁻¹) + c)
    (hfN : ‖∫ t in Set.Ioi N, f t‖ ≤ A) (hgN : ‖∫ t in Set.Ioi N, g t‖ ≤ B) : ‖(∫ t in Set.Ioi (0 : ℝ), f t) -
    ((∫ t in Set.Ioi (0 : ℝ), g t : ℝ) : ℂ)‖ ≤ K * (2 / 5 * (a ^ 5)⁻¹) + c * N + (A + B) := by
  let H (t : ℝ) := K * (-(2 / 5) * ((Real.sqrt t + a) ^ 5)⁻¹) + c * t
  let w (t : ℝ) := K * ((Real.sqrt t)⁻¹ * ((Real.sqrt t + a) ^ 6)⁻¹) + c
  have hcont : Continuous H := by
    unfold H; fun_prop (disch := (intros; positivity))
  have hder (t) (ht : t ∈ Set.Ioo (0:ℝ) N) : HasDerivAt H (w t) t := by
    simpa only [mul_one] using! ((hasDerivAt_neg_inv_sqrt_add_pow_five ha ht.1).const_mul K).add
      ((hasDerivAt_id' t).const_mul c)
  have hint : IntervalIntegrable w volume 0 N := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont.continuousOn
    · simpa only [min_eq_left hN, max_eq_right hN] using hder
    · intro t _; unfold w; positivity
  have hgc : IntegrableOn (fun t => (g t : ℂ)) (Set.Ioi 0) := hg.ofReal
  have hd : IntegrableOn (fun t => f t - (g t : ℂ)) (Set.Ioi 0) := hf.sub hgc
  have sub := Set.Ioi_subset_Ioi hN
  have hcast (r : ℝ) : ∫ t in Set.Ioi r, (g t : ℂ) = ((∫ t in Set.Ioi r, g t : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := g)
  rw [← hcast, ← integral_sub hf hgc, ← intervalIntegral.integral_interval_add_Ioi hd (hd.mono_set sub),
    integral_sub (hf.mono_set sub) (hgc.mono_set sub)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add hfN ?_)))
  · refine (intervalIntegral.norm_integral_le_of_norm_le hN (Filter.Eventually.of_forall h) hint).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hN hcont.continuousOn hder hint]
    simp only [H, Real.sqrt_zero, zero_add, mul_zero, add_zero]
    linarith only [show 0 ≤ K * ((Real.sqrt N + a) ^ 5)⁻¹ by positivity]
  · rwa [hcast, Complex.norm_real]
end YangMills.Construction.FreeKernel.TorusGreenSecondDiffProof
